import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1085498367919390896) (lf 8560172032700990390284) (lf 155653)) (node (lf 990895282651873420) (lf 918820090991370268) (lf 7969930289725995352120) (lf 990895282651873420)) (node (lf 1548459) (lf 7822230220953321111580) (lf 1548459) (lf 1548459)) (node (lf 103366625961301253300994070) (lf 963882478899740748) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 4899151881) (lf 1040481) (lf 8560172033800502018062) (lf 4899151881)) (node (lf 127005338427527) (lf 1008905283517022260) (lf 9076870055333542608976) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 8264961087021922041886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810587) (lf 828752501791981604) (lf 1810587) (lf 1810587))) (node (node (lf 5435924489) (lf 3211569) (lf 9076626829067826954262) (lf 5435924489)) (node (lf 26941189316623) (lf 10939777102) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 1008900882987483180) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990851) (lf 7305550239107557474312) (lf 1990851) (lf 1990851))) (node (node (lf 100615985488007) (lf 3178857) (lf 8707908128071660404772) (lf 100615985488007)) (node (lf 101716973625493) (lf 8264961083723387158552) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434573) (lf 864791192469504054) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429734148749317144620) (lf 8560262102494514708488) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 1597587) (lf 134706483601589) (lf 8781623033578455236620) (lf 1597587)) (node (lf 253977) (lf 783715955963707422) (lf 8560181070686570725444) (lf 253977)) (node (lf 12953559197) (lf 864776898818342940) (lf 12953559197) (lf 12953559197)) (node (lf 122609976533143) (lf 698140414741495816) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 11476787339) (lf 3482023) (lf 9076770939857856561166) (lf 11476787339)) (node (lf 15637880997) (lf 100064014393398) (lf 15637880997) (lf 15637880997)) (node (lf 98531217785703672605851654) (lf 8855337962174994251806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843421) (lf 891809493645049904) (lf 1843421) (lf 1843421))) (node (node (lf 1220629) (lf 3473723) (lf 9076734915458884042774) (lf 1220629)) (node (lf 7010555477762724118670) (lf 123153758814275) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 8855301942174068244526) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 6493929528659879837704) (lf 15638241445) (lf 15638241445))) (node (node (lf 5972893719) (lf 3187075) (lf 8707836071577133973542) (lf 5972893719)) (node (lf 34638307581975) (lf 900803496814116888) (lf 34638307581975) (lf 34638307581975)) (node (lf 131955422757064) (lf 8855446061760190873654) (lf 131955422757064) (lf 131955422757064)) (node (lf 8855504637150434525356) (lf 7231763265011608305676) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 13221568645) (lf 974965) (lf 7969669057857863204878) (lf 13221568645)) (node (lf 319523) (lf 1008893184392585246) (lf 9003056050843736145988) (lf 319523)) (node (lf 12953575607) (lf 8855392004271011168284) (lf 12953575607) (lf 12953575607)) (node (lf 5973385289) (lf 792718755963994124) (lf 5973385289) (lf 5973385289))) (node (node (lf 918820095354028164) (lf 3473693) (lf 7305793440084505690132) (lf 918820095354028164)) (node (lf 15772000427) (lf 1080969474624847936) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 963857190132301854) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321431) (lf 1071964473856475204) (lf 15101321431) (lf 15101321431))) (node (node (lf 99516071190661) (lf 3391821) (lf 7969741127546529169444) (lf 99516071190661)) (node (lf 11879702701) (lf 6346391613663047041048) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323595) (lf 7084369478396991160372) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798631) (lf 7674638242969750470664) (lf 7986798631) (lf 7986798631))) (node (node (lf 101715094462613) (lf 783715955561054232) (lf 8707746005082144538672) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 1080947481909264408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 963875879145553984) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268718) (lf 8559964867118130970636) (lf 131957436268718) (lf 131957436268718)))) (node (node (node (lf 2617434119) (lf 860249) (lf 7969741115451901263886) (lf 2617434119)) (node (lf 99517413499013) (lf 1080971124496269356) (lf 9003056051943247773766) (lf 99517413499013)) (node (lf 106115624304816) (lf 783713201815928862) (lf 106115624304816) (lf 106115624304816)) (node (lf 1008925627905638600) (lf 882783600545136654) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 95667109314694) (lf 3227943) (lf 9076897043945958047764) (lf 95667109314694)) (node (lf 95119232770189) (lf 109959619084355) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 7822284272944942678060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876645) (lf 5239505895649074839560) (lf 876645) (lf 876645))) (node (node (lf 47832447049751) (lf 3408215) (lf 7969876235535350530084) (lf 47832447049751)) (node (lf 12282388627) (lf 774702707247513624) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 8265060178308352278580) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145191) (lf 7969876220142187741192) (lf 16175145191) (lf 16175145191))) (node (node (lf 237595) (lf 1080947480969371672) (lf 8781695110963702595632) (lf 237595)) (node (lf 106115288719513) (lf 7084324429206577840156) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704738771093) (lf 963880277192065096) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161873) (lf 6789194529629104635916) (lf 7584161873) (lf 7584161873))))) (node (node (node (node (lf 1138821) (lf 111830139851395719213236274) (lf 7969885229540465754124) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 963856087936163868) (lf 8707836081472738623544) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 7379517370382741323804) (lf 1564827) (lf 1564827)) (node (lf 103367511432038389123694614) (lf 1080981565829988430) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 13490004103) (lf 8523620417) (lf 7969885230639977381902) (lf 13490004103)) (node (lf 11208532105) (lf 1080971125033140276) (lf 9076843038133824847960) (lf 11208532105)) (node (lf 112713432342661) (lf 7527136360068471586846) (lf 112713432342661) (lf 112713432342661)) (node (lf 1728715) (lf 936838890701586468) (lf 1728715) (lf 1728715))) (node (node (lf 401417) (lf 3424565) (lf 8560172038198548529174) (lf 401417)) (node (lf 91276186993368266130636814) (lf 1008922875703066708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 7822230230848925761582) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726437) (lf 8707502788712033533960) (lf 7315726437) (lf 7315726437))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 7969786164642314584102) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 7527136356769936703512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436465225) (lf 900819989488533558) (lf 5436465225) (lf 5436465225)) (node (lf 15906726093) (lf 9076770936559321677832) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1409359877) (lf 1103514964915290292) (lf 9076842996352382992396) (lf 1409359877)) (node (lf 794655) (lf 819744752982736926) (lf 9076689904751377694788) (lf 794655)) (node (lf 1548469) (lf 8855337961075482624028) (lf 1548469) (lf 1548469)) (node (lf 9076798002144061571222) (lf 828747552714588168) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 5167489035) (lf 3260681) (lf 9076861011850404134926) (lf 5167489035)) (node (lf 15637815433) (lf 918839882200670272) (lf 15637815433) (lf 15637815433)) (node (lf 118210990497927) (lf 8265060166213724373022) (lf 118210990497927) (lf 118210990497927)) (node (lf 14832803997) (lf 1071953478740197424) (lf 14832803997) (lf 14832803997))) (node (node (lf 46732801155093) (lf 3178821) (lf 9002983967960930648086) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 131954482593904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 8855337970971087274030) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 8781325793804024987656) (lf 16443547845) (lf 16443547845))) (node (node (lf 1677893641) (lf 3383707) (lf 9076843010646034153510) (lf 1677893641)) (node (lf 101717107957911) (lf 918817895323631640) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704933395) (lf 900825483825446976) (lf 5704933395) (lf 5704933395)) (node (lf 69826572574767) (lf 8559928838321111941132) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 11074183301) (lf 974953) (lf 6493992582353198022670) (lf 11074183301)) (node (lf 1466531) (lf 89620801896478) (lf 9076870048736472842308) (lf 1466531)) (node (lf 12819292319) (lf 1008892086894460956) (lf 12819292319) (lf 12819292319)) (node (lf 6510288921) (lf 936833944040112140) (lf 6510288921) (lf 6510288921))) (node (node (lf 918828892453707908) (lf 3473695) (lf 7674737328758622568468) (lf 918828892453707908)) (node (lf 8633859947400709554314) (lf 105561572532288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 7084333445201925619756) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843297) (lf 972886381565771846) (lf 1843297) (lf 1843297))) (node (node (lf 6641530511650192507012) (lf 3539277) (lf 7231916400593078714404) (lf 6641530511650192507012)) (node (lf 16174686383) (lf 7526983234382605828120) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323589) (lf 7379562419573154644020) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 8781442887394336833544) (lf 15638257863) (lf 15638257863))) (node (node (lf 119309428007063) (lf 864780748853870616) (lf 8560181059691454447664) (lf 119309428007063)) (node (lf 31339772813337) (lf 7084261378811794538524) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974708232082422267924) (lf 7896161332227578953792) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 7305649320498383061004) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 10134560903) (lf 1040507) (lf 7969786151448175050766) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 864786796906020910) (lf 9076897071433748742214) (lf 10846928735012479320070)) (node (lf 581699) (lf 783713205037154334) (lf 581699) (lf 581699)) (node (lf 1008925627905540248) (lf 1044920335231418382) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1006739465) (lf 3375405) (lf 6494001593950499291158) (lf 1006739465)) (node (lf 103915728511117) (lf 954875276826345539) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147973) (lf 864785694911365164) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 7231754255613330292744) (lf 1892581) (lf 1892581))) (node (node (lf 84023517546404981246148614) (lf 3539287) (lf 8707755005684329529380) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 783709903281045528) (lf 1482805) (lf 1482805)) (node (lf 61028197556295) (lf 954862085505450036) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080992019110461640) (lf 7674737322161552801800) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1269907) (lf 107212585287704) (lf 9076870037741356564528) (lf 1269907)) (node (lf 12416622745) (lf 7822194192156302082076) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 8855392028460266979400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 7969786150348663422988) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1138823) (lf 16577880275) (lf 9002902897670079692812) (lf 1138823)) (node (lf 999886538786652302) (lf 1080953531236483100) (lf 8781695115361749106744) (lf 999886538786652302)) (node (lf 855787295240175770) (lf 819740902544556060) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 122610110881991) (lf 1080980467258097748) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 13490135177) (lf 7584096321) (lf 9076689875064563744782) (lf 13490135177)) (node (lf 15637815463) (lf 900819985864613942) (lf 9076897081329353392216) (lf 15637815463)) (node (lf 7822338331541218279556) (lf 8265006123018195828766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810525) (lf 792724804284579878) (lf 1810525) (lf 1810525))) (node (node (lf 1204243) (lf 3408183) (lf 7674737329858134196246) (lf 1204243)) (node (lf 97318524477583) (lf 116559172321364) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 8855256906177794457646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 6493920521460625080328) (lf 7315693637) (lf 7315693637))) (node (node (lf 7896026205551422750854) (lf 3211631) (lf 7305793449980110340134) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 8265006119719660945432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 963870381587415094) (lf 6510223437) (lf 6510223437)) (node (lf 132507057823917) (lf 8781713103371979554824) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 2483134469) (lf 7986667575) (lf 6493920524759159963662) (lf 2483134469)) (node (lf 6509797401) (lf 864777994370547742) (lf 9002947964452679057476) (lf 6509797401)) (node (lf 1564735) (lf 7896125283639350624284) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 936833943771676680) (lf 1777753) (lf 1777753))) (node (node (lf 42334217805837) (lf 3457291) (lf 7969669061156398088212) (lf 42334217805837)) (node (lf 1044931881714614408) (lf 954868679756505152) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1035937878814244998) (lf 1080950779504345118) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1826911) (lf 891820483057057819) (lf 1826911) (lf 1826911))) (node (node (lf 86321931657363) (lf 3162439) (lf 9003056025554968707094) (lf 86321931657363)) (node (lf 3288719405) (lf 7084252369413516525592) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 1080959575597367342) (lf 59928551661581) (lf 59928551661581)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455))) (node (node (lf 48929945329673) (lf 3506559) (lf 7674674293757002055728) (lf 48929945329673)) (node (lf 135802102669463) (lf 8265096191712208519192) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 8855337980866691924032) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 6493920523659648335884) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1105927) (lf 7986815033) (lf 7674584203072756809742) (lf 1105927)) (node (lf 10773348923200854310916) (lf 878297596391964716) (lf 9002947965552190685254) (lf 10773348923200854310916)) (node (lf 4362543153) (lf 7527046288075924013086) (lf 4362543153) (lf 4362543153)) (node (lf 119311441764505) (lf 698140415144149006) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 5301985295) (lf 3178789) (lf 8707800032884510294036) (lf 5301985295)) (node (lf 33538393350181) (lf 109956397858883) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 783720901618548780) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709890961617) (lf 1044949473161969744) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7822230220957683957892) (lf 3457359) (lf 8560081973902582349860) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 8855148807692109463576) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323533) (lf 7896071253637961613364) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 7674674271766769500168) (lf 16040911015) (lf 16040911015))) (node (node (lf 119309428007049) (lf 900827138058944536) (lf 8707800048277673082928) (lf 119309428007049)) (node (lf 4362543157) (lf 7822131141761518780444) (lf 4362543157) (lf 4362543157)) (node (lf 134704738771155) (lf 8265105220901695832128) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856913489) (lf 8707601870102859120652) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11208351879) (lf 16376496348) (lf 7674674275065304383502) (lf 11208351879)) (node (lf 12282355879) (lf 107214061289518) (lf 9076770976141740277840) (lf 12282355879)) (node (lf 1630403) (lf 8264952079822667284510) (lf 1630403) (lf 1630403)) (node (lf 778323) (lf 738675560972320788) (lf 778323) (lf 778323))) (node (node (lf 122889) (lf 3506477) (lf 7305703369191469744150) (lf 122889)) (node (lf 6936768500368374268044) (lf 1080976073842098252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 8855337969871575646252) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876131) (lf 8559919828922833928200) (lf 1876131) (lf 1876131))) (node (node (lf 87421443301511) (lf 3473755) (lf 8707800041680603316260) (lf 87421443301511)) (node (lf 64325255864357) (lf 6715425574329711493144) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 1080962875072053300) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 9002902895471056437256) (lf 15906726091) (lf 15906726091))) (node (node (lf 6241361941) (lf 783715955829489692) (lf 8560172056890246201400) (lf 6241361941)) (node (lf 499739) (lf 774704906270769180) (lf 499739) (lf 499739)) (node (lf 1761367) (lf 8855446071655795523656) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 7231952416195958210572) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 1204363) (lf 64329148440629) (lf 8707800028486463782924) (lf 1204363)) (node (lf 2080612377) (lf 85770363232284) (lf 9076870042139403075640) (lf 2080612377)) (node (lf 4094074909) (lf 7822284264148849655836) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415255) (lf 96767426125872) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 80396297311661228071944203) (lf 3219847) (lf 8781587005880947834894) (lf 80396297311661228071944203)) (node (lf 12416589989) (lf 1080963977066709046) (lf 9076897090125446414440) (lf 12416589989)) (node (lf 1630279) (lf 900806792127774750) (lf 1630279) (lf 1630279)) (node (lf 6241820701) (lf 1044926383417786406) (lf 6241820701) (lf 6241820701))) (node (node (lf 14161191059) (lf 3178809) (lf 9002902903167637831702) (lf 14161191059)) (node (lf 131403384971407) (lf 1080981571400237142) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 864786791201767470) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 7969660047360073564168) (lf 6778560549) (lf 6778560549))) (node (node (lf 31337759301653) (lf 3482023) (lf 7969885243834116915238) (lf 31337759301653)) (node (lf 31339772698647) (lf 900803493592891416) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 954863185017077814) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906676941) (lf 9076897037348888281096) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 4630814725) (lf 135805928128694) (lf 6493929531958414721038) (lf 4630814725)) (node (lf 794649) (lf 86866653634590) (lf 8781623064364780814404) (lf 794649)) (node (lf 8523341879) (lf 1008892084881047580) (lf 8523341879) (lf 8523341879)) (node (lf 5973401673) (lf 1098963530357309448) (lf 5973401673) (lf 5973401673))) (node (node (lf 112710479093893) (lf 3277079) (lf 7231952420594004721684) (lf 112710479093893)) (node (lf 1400875) (lf 1008911876090232867) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 8855392005370522796062) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054815) (lf 936856482887630916) (lf 6376054815) (lf 6376054815))) (node (node (lf 117108525670547) (lf 3342663) (lf 9076897045045469675542) (lf 117108525670547)) (node (lf 4362477613) (lf 7895909108658213191704) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 963865986225324078) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535))) (node (node (lf 5973155865) (lf 734173610880778264) (lf 7305793455477668479024) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 8855401009271242670104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 8265060184905422045248) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058031) (lf 6493929530858903093260) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4764803079) (lf 958521) (lf 9002749776382260445198) (lf 4764803079)) (node (lf 11611185285) (lf 918841537910636588) (lf 8781623065464292442182) (lf 11611185285)) (node (lf 106115691389105) (lf 6641611579735509680158) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622493385) (lf 747682759824424974) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 96217938911371) (lf 3309861) (lf 8707908119275567382548) (lf 96217938911371)) (node (lf 59926403915789) (lf 963880277192015939) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 8855256905078282829868) (lf 57730333810761) (lf 57730333810761)) (node (lf 123709958095056) (lf 1108015258624950299) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 47830836387863) (lf 3424597) (lf 7674674287159932289060) (lf 47830836387863)) (node (lf 3557187603) (lf 7379472332187444281368) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 8265042163909842763828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 8781478916191355863048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7969822186296669536392) (lf 963877532842246168) (lf 8707836077074692112432) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 711654511487467548) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007239381) (lf 1008911878103760960) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856716849) (lf 7305658327697637818380) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13356032135) (lf 134156258083004) (lf 9076626824669780443150) (lf 13356032135)) (node (lf 15503646887) (lf 95668451393582) (lf 9076843033735778336848) (lf 15503646887)) (node (lf 46734412161093) (lf 7379517371482252951582) (lf 46734412161093) (lf 46734412161093)) (node (lf 104576584825608356753915930) (lf 738675561106538518) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 663567) (lf 3457327) (lf 8781442895090918227990) (lf 663567)) (node (lf 8707709974640019669132) (lf 123151745400899) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013061) (lf 7896125292435443646508) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892515) (lf 9076428662987640897544) (lf 1892515) (lf 1892515))) (node (node (lf 118207768879239) (lf 3514795) (lf 8560262117887677497380) (lf 118207768879239)) (node (lf 93091568025198314593222676) (lf 8855247886883911794712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644899552838074382) (lf 7822284278442500816950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986469458493610) (lf 8707800026287440527368) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 121506572181645) (lf 864776894858919964) (lf 8560181064089500958776) (lf 121506572181645)) (node (lf 1007667) (lf 783712105525526556) (lf 1007667) (lf 1007667)) (node (lf 47834326425623) (lf 1080976068271784012) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057660081) (lf 9076626823570268815372) (lf 132507057660081) (lf 132507057660081)))))) (node (node (node (node (node (lf 155655) (lf 1085498367650955440) (lf 8707745985290935238668) (lf 155655)) (node (lf 8117414155484147122316) (lf 85767142006812) (lf 8560226100085774745656) (lf 8117414155484147122316)) (node (lf 1548443) (lf 8264952078723155656732) (lf 1548443) (lf 1548443)) (node (lf 103367511432038939215151126) (lf 8855446073854818779212) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 9740205143286557491204) (lf 1040449) (lf 8707745986390446866446) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 8707908156658962727000) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 8855256897381701435422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027))) (node (node (lf 401421) (lf 3244337) (lf 7305793441184017317910) (lf 401421)) (node (lf 61026184060967) (lf 8456355907) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 6715425586424339398702) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990819) (lf 7674485120582419595272) (lf 1990819) (lf 1990819))) (node (node (lf 118208171532423) (lf 3211625) (lf 9076843009546522525732) (lf 118208171532423)) (node (lf 134702591025317) (lf 8855256894083166552088) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465229) (lf 900819986267308086) (lf 5436465229) (lf 5436465229)) (node (lf 110016382146554406048989228) (lf 8707836055084459556872) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 7158066364012550996100) (lf 16443547861) (lf 9002983962463372509196) (lf 7158066364012550996100)) (node (lf 4362330137) (lf 783713201077731358) (lf 8707755023276515573828) (lf 4362330137)) (node (lf 1581245) (lf 7527172387765978988572) (lf 1581245) (lf 1581245)) (node (lf 135804116066455) (lf 738675560167014408) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13624270987) (lf 3547567) (lf 8707908115977032499214) (lf 13624270987)) (node (lf 15637717129) (lf 107214598553654) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821732469624815622) (lf 900806795349000222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101304989) (lf 936845489918836784) (lf 15101304989) (lf 15101304989))) (node (node (lf 46730922074131) (lf 3506491) (lf 8560262110191096102934) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 123158389571680) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 864786794422992942) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 6789077433839769534472) (lf 16443613413) (lf 16443613413))) (node (node (lf 31337759301641) (lf 3219847) (lf 8781623047872106397734) (lf 31337759301641)) (node (lf 65424633159703) (lf 918817892102406168) (lf 65424633159703) (lf 65424633159703)) (node (lf 131956429430984) (lf 1008906380545622070) (lf 131956429430984) (lf 131956429430984)) (node (lf 1957999) (lf 7305550241306580729868) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10000375941) (lf 7986913385) (lf 8781325797102559870990) (lf 10000375941)) (node (lf 1351843) (lf 1080953531370700830) (lf 9076843027138708570180) (lf 1351843)) (node (lf 12953575599) (lf 8855401011470265925660) (lf 12953575599) (lf 12953575599)) (node (lf 48933972287513) (lf 792710508485935116) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 918828891447050372) (lf 3522845) (lf 7674728321559367811092) (lf 918828891447050372)) (node (lf 11745452171) (lf 1080969471201927232) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 8855446048566051340318) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101321375) (lf 1107993270875504708) (lf 15101321375) (lf 15101321375))) (node (node (lf 99516339626117) (lf 3440973) (lf 9002758795676143108132) (lf 99516339626117)) (node (lf 106114751783085) (lf 6420178589958019465240) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082829) (lf 8264961099116549947444) (lf 114912724082829) (lf 114912724082829)) (node (lf 6912794663) (lf 7969786148149640167432) (lf 6912794663) (lf 6912794663))) (node (node (lf 119307280507029) (lf 810731500307120152) (lf 9076680886557006659632) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 6346391615862070296604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 1008911876090347584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436235950) (lf 9076473701182937939980) (lf 131957436235950) (lf 131957436235950)))) (node (node (node (lf 4764917767) (lf 860217) (lf 9076545759876487626766) (lf 4764917767)) (node (lf 125906229502117) (lf 94568939765804) (lf 9076843028238220197958) (lf 125906229502117)) (node (lf 106115624272048) (lf 7895990176750040891422) (lf 106115624272048) (lf 106115624272048)) (node (lf 8265118743802991411352) (lf 891797947900542990) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 95668115988618) (lf 3260711) (lf 6125057705276382412822) (lf 95668115988618)) (node (lf 130303739125901) (lf 109964250038344) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 7896071249239915102252) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 827427) (lf 6124949611188743929864) (lf 827427) (lf 827427))) (node (node (lf 84022336846697872777953286) (lf 3424599) (lf 8707745998485074772004) (lf 84022336846697872777953286)) (node (lf 16308953267) (lf 6715398552731947221016) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806791) (lf 1008905279020580916) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175145189) (lf 8560172030501967134728) (lf 16175145189) (lf 16175145189))) (node (node (lf 253979) (lf 1080971123154092056) (lf 9076843016143592292400) (lf 253979)) (node (lf 12416639129) (lf 7379472334386467536924) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206597) (lf 1080973869248528456) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584161841) (lf 7231916387398939181068) (lf 7584161841) (lf 7584161841))))) (node (node (node (node (lf 1204357) (lf 16577896691) (lf 8560181039900245147660) (lf 1204357)) (node (lf 105014031999119) (lf 1008895937198424092) (lf 8781623057767711047736) (lf 105014031999119)) (node (lf 1466539) (lf 7896026204447548293148) (lf 1466539) (lf 1466539)) (node (lf 119311441748167) (lf 117656200593486) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 10268778629) (lf 925793) (lf 8560181040999756775438) (lf 10268778629)) (node (lf 15637733541) (lf 98966986276916) (lf 8781713147352444665944) (lf 15637733541)) (node (lf 125908377247941) (lf 864777995108745246) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728667) (lf 972867689868099620) (lf 1728667) (lf 1728667))) (node (node (lf 663561) (lf 3473717) (lf 8707745990788493377558) (lf 663561)) (node (lf 91277957943850287122169870) (lf 1008922871206674499) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 8264952088618760306734) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597349) (lf 8781289765007005958152) (lf 7852597349) (lf 7852597349))) (node (node (lf 7896026205551489900690) (lf 3195245) (lf 9076590809066900946982) (lf 7896026205551489900690)) (node (lf 9002857885867424759972) (lf 864774696573861912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965263) (lf 7896125297933001785398) (lf 7583965263) (lf 7583965263)) (node (lf 15906726061) (lf 8707908112678497615880) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 2483101701) (lf 2023543) (lf 9076861010750892507148) (lf 2483101701)) (node (lf 6510092319) (lf 819741998096760862) (lf 7969930296323065118788) (lf 6510092319)) (node (lf 12684992669) (lf 900805695837372444) (lf 12684992669) (lf 12684992669)) (node (lf 9076770979996205891734) (lf 882780298318929928) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 3020136461) (lf 3293449) (lf 9076870019049658892302) (lf 3020136461)) (node (lf 15637880969) (lf 918841539252813888) (lf 15637880969) (lf 15637880969)) (node (lf 127008023044231) (lf 8855355976573503766558) (lf 127008023044231) (lf 127008023044231)) (node (lf 1810637) (lf 1107982273275625499) (lf 1810637) (lf 1810637))) (node (node (lf 46732801187861) (lf 3195205) (lf 9076770944255903072278) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 5829873772398985314328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 900815591442022446) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 9076473698983914684424) (lf 16443547813) (lf 16443547813))) (node (node (lf 3825410069) (lf 3408255) (lf 9076861025044543668262) (lf 3825410069)) (node (lf 105015777091751) (lf 1008889885857792024) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150867) (lf 7822320312737077985344) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 8707502790911056789516) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 13221666949) (lf 974937) (lf 6789140487533087719438) (lf 13221666949)) (node (lf 1351717) (lf 86869874860062) (lf 7969930297422576746566) (lf 1351717)) (node (lf 12819226783) (lf 1080949680932519964) (lf 12819226783) (lf 12819226783)) (node (lf 5973286937) (lf 1044920335097200652) (lf 5973286937) (lf 5973286937))) (node (node (lf 1171471) (lf 3490079) (lf 8560181044298291658772) (lf 1171471)) (node (lf 1417261) (lf 107215269642304) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 7895990184446622285868) (lf 57729259986953) (lf 57729259986953)) (node (lf 6510288977) (lf 1044943975603830854) (lf 6510288977) (lf 6510288977))) (node (node (lf 7822122132367603810436) (lf 3359055) (lf 7305703376888051138596) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 711652309242986520) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724033677) (lf 7527136372163099492404) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 9076590792574226530312) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094446217) (lf 864774695835664408) (lf 9076689893756261417008) (lf 101715094446217)) (node (lf 3825655861) (lf 7379409283991684235292) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 8265096213702441074752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211053) (lf 7674584201973245181964) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 11208302727) (lf 1007731) (lf 8781442890692871716878) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 864786790463569966) (lf 8560262142076933308496) (lf 10847144907794593103878)) (node (lf 614467) (lf 7084360459103108497438) (lf 614467) (lf 614467)) (node (lf 778333) (lf 1071941932995690510) (lf 778333) (lf 778333))) (node (node (lf 122893) (lf 3391789) (lf 8560036930209727168534) (lf 122893)) (node (lf 130304007577741) (lf 963882476215304259) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 7527172396562072010796) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925349) (lf 7305541231908302716936) (lf 1925349) (lf 1925349))) (node (node (lf 84023517546408279848181766) (lf 3359067) (lf 9076689887159191650340) (lf 84023517546408279848181766)) (node (lf 31339638579237) (lf 8264925054926368129048) (lf 31339638579237) (lf 31339638579237)) (node (lf 43435743043599) (lf 8855401024664405458996) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 7969885227341442498568) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 734173611149213724) (lf 7305793459875714990136) (lf 1269899)) (node (lf 12953526425) (lf 7895981168451274506268) (lf 12953526425) (lf 12953526425)) (node (lf 8117540287063797563540) (lf 954873080621727816) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 8560081960708442816524) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 1204359) (lf 16577880243) (lf 9076689873965052117004) (lf 1204359)) (node (lf 999903581552459926) (lf 1080949679992627228) (lf 9003056044246666379320) (lf 999903581552459926)) (node (lf 4362575925) (lf 7379562406379015110684) (lf 4362575925) (lf 4362575925)) (node (lf 122610110881943) (lf 1008923972731666518) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 900803497552822404) (lf 3162371) (lf 7969930266636251168782) (lf 900803497552822404)) (node (lf 12416508041) (lf 900827140072210486) (lf 9003074085033454960744) (lf 12416508041)) (node (lf 8412634141899923931268) (lf 8855301933377975222302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321749) (lf 882796796832153638) (lf 6510321749) (lf 6510321749))) (node (node (lf 1543675923) (lf 3424567) (lf 7969885235038023893014) (lf 1543675923)) (node (lf 105015240155279) (lf 116556688949315) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769480) (lf 819750798149206062) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605))) (node (node (lf 1253401) (lf 3244399) (lf 7969876236634862157862) (lf 1253401)) (node (lf 9002857885867424645268) (lf 8855301930079440338968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965261) (lf 1080963973643878454) (lf 7583965261) (lf 7583965261)) (node (lf 16175177933) (lf 9003074032256896827400) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 4630618117) (lf 69826975031351) (lf 7305577264003856629774) (lf 4630618117)) (node (lf 532509) (lf 878307491057238046) (lf 9076734940747651481668) (lf 532509)) (node (lf 8523358271) (lf 8265060165114212745244) (lf 8523358271) (lf 8523358271)) (node (lf 48934106603593) (lf 972862740790706184) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 95118293049483) (lf 3195157) (lf 8707538824106122330132) (lf 95118293049483)) (node (lf 1044936279761125512) (lf 954870336271843392) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8486466154191170060422) (lf 86869874950174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338135) (lf 891820488761327684) (lf 6510338135) (lf 6510338135))) (node (node (lf 99516071190675) (lf 3211591) (lf 9076843001849941131286) (lf 99516071190675)) (node (lf 62125695688749) (lf 7379400274593406222360) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 95665967972398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944167) (lf 8707601867903835865096) (lf 7449944167) (lf 7449944167))) (node (node (lf 48932092846101) (lf 734172511369134104) (lf 7969822198936891752496) (lf 48932092846101)) (node (lf 135801968418983) (lf 8855392002071987912728) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 900825487046672448) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 7305577262904345001996) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 1006706695) (lf 7986683961) (lf 7969732108252646506510) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 864785690951942188) (lf 9076734941847163109446) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 7895981169550786134046) (lf 4362543153) (lf 4362543153)) (node (lf 123709622509769) (lf 738668406630473742) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 25840603750411) (lf 3195173) (lf 8707836061681529323540) (lf 25840603750411)) (node (lf 26941055082509) (lf 109964249645128) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 7084360466799689891884) (lf 57730333745221) (lf 57730333745221)) (node (lf 1013431976714764496) (lf 1071971070926241872) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7822230220957885309060) (lf 3539279) (lf 9076590807967389319204) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 711652312464211992) (lf 16174817457) (lf 16174817457)) (node (lf 121509793800333) (lf 8265006135112823734324) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 7969822176946659196936) (lf 16577781959) (lf 16577781959))) (node (node (lf 828746454143238280) (lf 918817891968114712) (lf 8781587024572645507120) (lf 828746454143238280)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530389) (lf 8855401031261475225664) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913457) (lf 6494001588452941152268) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13355835527) (lf 16376496316) (lf 7969822180245194080270) (lf 13355835527)) (node (lf 11745419399) (lf 963865983540813870) (lf 8707908152260916215888) (lf 11745419399)) (node (lf 1663171) (lf 8855247890182446678046) (lf 1663171) (lf 1663171)) (node (lf 1007711) (lf 792718756500865044) (lf 1007711) (lf 1007711))) (node (node (lf 3288457225) (lf 3522861) (lf 7674638250666331865110) (lf 3288457225)) (node (lf 8707709976289488486564) (lf 112158642372675) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906183) (lf 900814491930394668) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 8707493781512778776584) (lf 1925351) (lf 1925351))) (node (node (lf 100615985504407) (lf 3490139) (lf 8781587017975575740452) (lf 100615985504407)) (node (lf 64325255864341) (lf 7084360455804573614104) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465414) (lf 7379562420672666271798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 9076689871766028861448) (lf 15906726059) (lf 15906726059))) (node (node (lf 6241361933) (lf 810733699330375708) (lf 9076680890955053170744) (lf 6241361933)) (node (lf 1007677) (lf 7084333436405832597532) (lf 1007677) (lf 1007677)) (node (lf 65426915254343) (lf 1008916276150272072) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507191877809) (lf 7305739392490930634764) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 1335435) (lf 7852433461) (lf 9076734909961325903884) (lf 1335435)) (node (lf 253981) (lf 107212853723164) (lf 9076897063737167347768) (lf 253981)) (node (lf 4094009373) (lf 7896071240443822080028) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 698134917183275016) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9597722763) (lf 3293443) (lf 9076734911060837531662) (lf 9597722763)) (node (lf 11879620745) (lf 1080963973643788342) (lf 9076870070726705397868) (lf 11879620745)) (node (lf 47834058006599) (lf 7822320294045380313118) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241755165) (lf 1071947981182058534) (lf 6241755165) (lf 6241755165))) (node (node (lf 12013723795) (lf 3277113) (lf 9076689879462610255894) (lf 12013723795)) (node (lf 105015105872015) (lf 117656200593475) (lf 105015105872015) (lf 105015105872015)) (node (lf 7181279307) (lf 7822284274044454305838) (lf 7181279307) (lf 7181279307)) (node (lf 15906709733) (lf 8559955857719852957704) (lf 15906709733) (lf 15906709733))) (node (node (lf 48929945346069) (lf 3424627) (lf 7969930279830390702118) (lf 48929945346069)) (node (lf 65424767508519) (lf 7896107267041817853976) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353741) (lf 8265105215404137693238) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906676909) (lf 6051171644292049518604) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 9463472261) (lf 1112522164304265398) (lf 6789077437138304417806) (lf 9463472261)) (node (lf 794689) (lf 107212987547678) (lf 9002983993249698086980) (lf 794689)) (node (lf 4228243487) (lf 1080949679992717340) (lf 4228243487) (lf 4228243487)) (node (lf 48934106505241) (lf 1107970729612066824) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112711552835717) (lf 3408153) (lf 7305739396888977145876) (lf 112711552835717)) (node (lf 3154485291) (lf 1008911880586788928) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 954849990877544478) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604047) (lf 972885277557686299) (lf 8523604047) (lf 8523604047))) (node (node (lf 86321931657349) (lf 3408201) (lf 6494001601647080685604) (lf 86321931657349)) (node (lf 7583703085) (lf 8264843990133075312664) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939107644646129676) (lf 8855446057362144362542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927751) (lf 6789194527430081380360) (lf 7449927751) (lf 7449927751))) (node (node (lf 48932092846089) (lf 711652308504789016) (lf 7674728336952530599984) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 963853891597418520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610181) (lf 8855355995265201438784) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268774) (lf 7231799293808627335180) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 1543626759) (lf 7852597337) (lf 9076536752677232869390) (lf 1543626759)) (node (lf 15369347237) (lf 963864884029186092) (lf 9002983994349209714758) (lf 15369347237)) (node (lf 869299194305118384) (lf 6715398556030482104350) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709622493337) (lf 792718756098211854) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 96217938911367) (lf 3326245) (lf 9003056024455457079316) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 1008916274136809539) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852041) (lf 7379562415175108132908) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709958062288) (lf 1108015261108060268) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 47832447000599) (lf 3473749) (lf 7969822192339821985828) (lf 47832447000599)) (node (lf 7717953587) (lf 7527046284777389129752) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 8855337974269622157364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 9076626821371245559816) (lf 1908841) (lf 1908841))) (node (node (lf 972878684850667656) (lf 1008889885857701912) (lf 8781623053369664536624) (lf 972878684850667656)) (node (lf 12416639157) (lf 6420241642551826022428) (lf 12416639157) (lf 12416639157)) (node (lf 121510599237781) (lf 1080969472141819968) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584194665) (lf 7969741114352389636108) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 7305658333200028598407) (lf 8523800687) (lf 7305793436785970806798) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 107214061682734) (lf 8781713142954398154832) (lf 15503515783)) (node (lf 55531042086981) (lf 7527091324072197799966) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827037) (lf 792718756635082774) (lf 1827037) (lf 1827037))) (node (node (lf 5436219407) (lf 3506479) (lf 9076590800270807924758) (lf 5436219407)) (node (lf 8707709976289488437388) (lf 131952334995534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 918828890439909420) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990891) (lf 6051171642093026263048) (lf 1990891) (lf 1990891))) (node (node (lf 118209782161559) (lf 3162467) (lf 8707836070477622345764) (lf 118209782161559)) (node (lf 134702591025331) (lf 810731504266543128) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 7896071254737473241142) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 8781587002582412951560) (lf 1941613) (lf 1941613))) (node (node (lf 846763051944411276) (lf 878307490923020316) (lf 8707755016679445807160) (lf 846763051944411276)) (node (lf 94905178124558540946620442) (lf 7084360458003596869660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426781003799) (lf 112158642389068) (lf 65426781003799) (lf 65426781003799)) (node (lf 132506789224625) (lf 7305793435686459179020) (lf 132506789224625) (lf 132506789224625)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1085497268139327664) (lf 9076680866765797359628) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 107212853329948) (lf 9076734934150581715000) (lf 1302559)) (node (lf 1564851) (lf 8855247889082935050268) (lf 1564851) (lf 1564851)) (node (lf 103367511405016791359471638) (lf 1080976069211586636) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 10268778631) (lf 8523751521) (lf 9076680867865308987406) (lf 10268778631)) (node (lf 11879637157) (lf 1080962877555081268) (lf 8781695132953935151192) (lf 11879637157)) (node (lf 97926681115943859833552900) (lf 819742002056183838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827019) (lf 936838887815544859) (lf 1827019) (lf 1827019))) (node (node (lf 663565) (lf 3375413) (lf 7674728322658879438870) (lf 663565)) (node (lf 61026184060943) (lf 13087260750) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668971721) (lf 7084360467899201519662) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 7969633025762309292040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118209782210711) (lf 3309929) (lf 9076861023945032040484) (lf 118209782210711)) (node (lf 134702591025301) (lf 819738703521300504) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412361) (lf 8265042165009354391606) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177963) (lf 8781623031379431981064) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 1089541) (lf 16443547829) (lf 9076770938758344933388) (lf 1089541)) (node (lf 6509813785) (lf 810737553727979550) (lf 8781541999571487998020) (lf 6509813785)) (node (lf 12685058221) (lf 900805692616146972) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571270) (lf 747682759421771784) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7453250302387237781643) (lf 3178761) (lf 8781695092272004923406) (lf 7453250302387237781643)) (node (lf 12416589961) (lf 900825483422752832) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821735768159698950) (lf 918821190637289502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14832804045) (lf 972874286937866288) (lf 14832804045) (lf 14832804045))) (node (node (lf 29139004497941) (lf 3350935) (lf 8707836062781040951318) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 131952335110256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772246155) (lf 900815588220796974) (lf 15772246155) (lf 15772246155)) (node (lf 15906676933) (lf 7969669054559328321544) (lf 15906676933) (lf 15906676933))) (node (node (lf 48929945346057) (lf 3416479) (lf 9076770953051996094502) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 8265060162915189489688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 1080963974583681078) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856929839) (lf 7674485122781442850828) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 11074117765) (lf 7986913369) (lf 9076473702282449567758) (lf 11074117765)) (node (lf 1368227) (lf 1080950779504255006) (lf 8781713136357328388164) (lf 1368227)) (node (lf 12953575583) (lf 963856090620674076) (lf 12953575583) (lf 12953575583)) (node (lf 5973385241) (lf 882790748511567884) (lf 5973385241) (lf 5973385241))) (node (node (lf 918828892453707914) (lf 3359007) (lf 8560172037099036901396) (lf 918828892453707914)) (node (lf 15772016811) (lf 1080971125838446656) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 1008893186406088734) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967038111) (lf 936857579513495579) (lf 14967038111) (lf 14967038111))) (node (node (lf 117108525670533) (lf 3457357) (lf 9076545771971115532324) (lf 117108525670533)) (node (lf 132503030849709) (lf 7084261376612771282968) (lf 132503030849709) (lf 132503030849709)) (node (lf 112713566560397) (lf 8855256909476329340980) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463))) (node (node (lf 101715094462601) (lf 819744752580083736) (lf 7674737344151785357360) (lf 101715094462601)) (node (lf 1515577) (lf 6420178592157042720796) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 1080969471202017344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 6125057699778824273932) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4765048839) (lf 729145) (lf 6789194530728616263694) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 810743601377476654) (lf 9076861042636729712710) (lf 8412526040113556504708)) (node (lf 106115490054320) (lf 8264925058224903012382) (lf 106115490054320) (lf 106115490054320)) (node (lf 1008925627905638552) (lf 936833944174329870) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 95668115988614) (lf 3309863) (lf 6493992586751244533782) (lf 95668115988614)) (node (lf 97318390243469) (lf 112155421147203) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 8265006130714777223212) (lf 114912455614661) (lf 114912455614661)) (node (lf 843843) (lf 6493884492663606050824) (lf 843843) (lf 843843))) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 7674737337554715590692) (lf 84023517438318590189256710)) (node (lf 16308920467) (lf 7084333434206809341976) (lf 16308920467) (lf 16308920467)) (node (lf 44535523106831) (lf 98964502855732) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638241481) (lf 8707745983091911983112) (lf 15638241481) (lf 15638241481))) (node (node (lf 1286299) (lf 89620399243288) (lf 9076861030542101807152) (lf 1286299)) (node (lf 12953526453) (lf 7527046286976412385308) (lf 12953526453) (lf 12953526453)) (node (lf 121510330671253) (lf 109959619133512) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129454063665) (lf 7305703363693911605260) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 1335429) (lf 16443662547) (lf 8707754992490189996044) (lf 1335429)) (node (lf 122606218043535) (lf 1008892084880957468) (lf 9002983986652628320312) (lf 122606218043535)) (node (lf 1466523) (lf 8264961085922410414108) (lf 1466523) (lf 1466523)) (node (lf 135804250415315) (lf 131949851967566) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 110511187370117) (lf 925761) (lf 8781541969884674048014) (lf 110511187370117)) (node (lf 12416589991) (lf 98964502765620) (lf 9076861052532334362712) (lf 12416589991)) (node (lf 117111747289221) (lf 7822284265248361283614) (lf 117111747289221) (lf 117111747289221)) (node (lf 1663131) (lf 1071946881670430756) (lf 1663131) (lf 1663131))) (node (node (lf 5436219401) (lf 3522869) (lf 8781532967083465801750) (lf 5436219401)) (node (lf 97318524510375) (lf 1080980466318344259) (lf 97318524510375) (lf 97318524510375)) (node (lf 7969930299079227113608) (lf 810743598894448686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 9076437670186895654920) (lf 7047258181) (lf 7047258181))) (node (node (lf 7896026202252887867526) (lf 3244397) (lf 7305739406784581795878) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 7822284261949826400280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 8855355989767643299894) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 9003056017858387312648) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 4630585349) (lf 8523800663) (lf 9076897039547911536652) (lf 4630585349)) (node (lf 237593) (lf 878301993499017246) (lf 8560226106682844512324) (lf 237593)) (node (lf 1548461) (lf 918820091125661724) (lf 1548461) (lf 1548461)) (node (lf 9076798002144061472918) (lf 882790748243132424) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 5167620109) (lf 3326217) (lf 6493929535256949604372) (lf 5167620109)) (node (lf 828759099600830600) (lf 105558351306816) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575462789314) (lf 918821193858514974) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 14832738461) (lf 1107982273611743280) (lf 14832738461) (lf 14832738461))) (node (node (lf 83418980840614172431630340) (lf 3293509) (lf 8707908120375079010326) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 6346382606463792283672) (lf 1450033) (lf 1450033)) (node (lf 59928551710733) (lf 8855355985369596788782) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845))) (node (node (lf 5972893717) (lf 3441023) (lf 7231952435987167510576) (lf 5972893717)) (node (lf 101717107859607) (lf 1080947480969461784) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 7896107289032050409536) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324303) (lf 8781289767206029213708) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 13221798021) (lf 974905) (lf 7231862345302922264590) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 107212987940894) (lf 8560226107782356140102) (lf 10773132750418740527108)) (node (lf 864796144030826654) (lf 7084324430306089467934) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709622509781) (lf 1062926485121359884) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 3154370575) (lf 3522847) (lf 9076689878363098628116) (lf 3154370575)) (node (lf 26941055131685) (lf 918844280247222339) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852101) (lf 8264925065921484406828) (lf 48933703852101) (lf 48933703852101)) (node (lf 794705) (lf 1071965573368102982) (lf 794705) (lf 794705))) (node (node (lf 7822230220957885309074) (lf 3408207) (lf 7674638258362913259556) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 7895918115857467949080) (lf 12953460909) (lf 12953460909)) (node (lf 130306960662733) (lf 864790089736650804) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577847527) (lf 7231952413996934955016) (lf 16577847527) (lf 16577847527))) (node (node (lf 119307280490633) (lf 878307490654584856) (lf 7969930285327948841008) (lf 119307280490633)) (node (lf 4362543159) (lf 7526983236581629083676) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400518164) (lf 8855392024062220468288) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946225) (lf 7969732107153134878732) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13355786375) (lf 1007723) (lf 9076590795872761413646) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 878307492130979886) (lf 8707836094666878156880) (lf 10847144912192639614982)) (node (lf 680003) (lf 7379508364282998194206) (lf 680003) (lf 680003)) (node (lf 761939) (lf 1071934784895041550) (lf 761939) (lf 761939))) (node (node (lf 3288457229) (lf 3440941) (lf 8781397859094644441110) (lf 3288457229)) (node (lf 103915460010125) (lf 1008918473160097859) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013063) (lf 900814488709169196) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990885) (lf 7674476113383164837896) (lf 1990885) (lf 1990885))) (node (node (lf 87421443301523) (lf 3391835) (lf 7969930278730879074340) (lf 87421443301523)) (node (lf 29140480991253) (lf 8855220865286147522584) (lf 29140480991253) (lf 29140480991253)) (node (lf 61029271330887) (lf 8855446060660679245876) (lf 61029271330887) (lf 61029271330887)) (node (lf 7449976939) (lf 8560181037701221892104) (lf 7449976939) (lf 7449976939))) (node (node (lf 1286173) (lf 711654507528044572) (lf 7674728341350577111096) (lf 1286173)) (node (lf 864792845495992472) (lf 8264916049926136627228) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9003002018649834406036) (lf 8265105225299742343240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 8707655913298387664908) (lf 132507192107185) (lf 132507192107185))))) (node (node (node (node (lf 1335431) (lf 1108019665060905138) (lf 7969930265536739541004) (lf 1335431)) (node (lf 999903581552459918) (lf 1080971123422527516) (lf 9076843020541638803512) (lf 999903581552459918)) (node (lf 4362575917) (lf 7527136358968959959068) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415303) (lf 1080981566769725526) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1138699) (lf 3187075) (lf 8560226076996030562318) (lf 1138699)) (node (lf 15637880999) (lf 963877534855512118) (lf 9076861061328427384936) (lf 15637880999)) (node (lf 8412670170696942895236) (lf 864777998329970718) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510321741) (lf 891803996086911014) (lf 6510321741) (lf 6510321741))) (node (node (lf 10134659219) (lf 3506487) (lf 8560181045397803286550) (lf 10134659219)) (node (lf 131403519221903) (lf 1008923970718318659) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 7379562416274619760686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 7231790284410349322248) (lf 7852564549) (lf 7852564549))) (node (node (lf 1677910037) (lf 3285391) (lf 8707745999584586399782) (lf 1677910037)) (node (lf 1499191) (lf 864774699795087384) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 100064014483510) (lf 7583965257) (lf 7583965257)) (node (lf 16175177901) (lf 9076861008551869251592) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 2483200005) (lf 135805928259798) (lf 6051207674188580175886) (lf 2483200005)) (node (lf 794653) (lf 900806791725080606) (lf 8560262135479863541828) (lf 794653)) (node (lf 4228309039) (lf 8855355975473992138780) (lf 4228309039) (lf 4228309039)) (node (lf 5973401685) (lf 1044920334828765192) (lf 5973401685) (lf 5973401685))) (node (node (lf 112710479093899) (lf 3277077) (lf 7674584206371291693076) (lf 112710479093899)) (node (lf 1044936280432230536) (lf 963875879145463872) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1035945575395639430) (lf 7896161313535881281566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6376054863) (lf 936856480001851419) (lf 6376054863) (lf 6376054863))) (node (node (lf 117108257235091) (lf 3260743) (lf 9076861016248450646038) (lf 117108257235091)) (node (lf 4362477615) (lf 7526974227183351070744) (lf 4362477615) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 8855392014166615818286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986815079) (lf 9076536749378697986056) (lf 7986815079) (lf 7986815079))) (node (node (lf 3825410057) (lf 702645109250031640) (lf 8781478938181588418608) (lf 3825410057)) (node (lf 135802505322663) (lf 954846692342661144) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929188018558074372242) (lf 918839882334961728) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110620845065368920025317422) (lf 8559955859918876213260) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1543577607) (lf 958569) (lf 8560027918612425900046) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 900814488306475052) (lf 8560262136579375169606) (lf 88255274414894044026257412)) (node (lf 532537) (lf 8264916051025648255006) (lf 532537) (lf 532537)) (node (lf 123709622509721) (lf 738675560569667598) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 43432789794827) (lf 3227941) (lf 9002983966861419020308) (lf 43432789794827)) (node (lf 59926672416805) (lf 954873077803057219) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 8264952087519248678956) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764496) (lf 1044953871208480856) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1237015) (lf 3375445) (lf 7231952429390097743908) (lf 1237015)) (node (lf 1080969475564880044) (lf 6715389545532692463640) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 8855301945472603127860) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 972861642219094152) (lf 954846689523949592) (lf 9076734929752535203888) (lf 972861642219094152)) (node (lf 4362543129) (lf 8264852999531353325596) (lf 4362543129) (lf 4362543129)) (node (lf 134704470319301) (lf 963875881829974080) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211025) (lf 6789149493632830849036) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 11208417415) (lf 16376365244) (lf 8560117990604973473806) (lf 11208417415)) (node (lf 15503581351) (lf 1008901980485607470) (lf 8781695128555888640080) (lf 15503581351)) (node (lf 1728707) (lf 810734802801426462) (lf 1728707) (lf 1728707)) (node (lf 778267) (lf 882790749048438804) (lf 778267) (lf 778267))) (node (node (lf 5435940873) (lf 3359023) (lf 7969786155846221561878) (lf 5435940873)) (node (lf 8707655931444491223180) (lf 116553870327875) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125705) (lf 918828887218683948) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 8781280757807751200776) (lf 1990887) (lf 1990887))) (node (node (lf 118208171548823) (lf 3539291) (lf 9002947946860493013028) (lf 118208171548823)) (node (lf 64324987297813) (lf 810731501045317656) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 7527136373262611120182) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 7969930263337716285448) (lf 16040943819) (lf 16040943819))) (node (node (lf 85837127663780156267462668) (lf 819740898585133084) (lf 7674737348549831868472) (lf 85837127663780156267462668)) (node (lf 417835) (lf 8264925057125391384604) (lf 417835) (lf 417835)) (node (lf 48934106488855) (lf 1080973870188331080) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 7674674273965792755724) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 1597579) (lf 16443662549) (lf 8560262104693537964044) (lf 1597579)) (node (lf 4362330141) (lf 774708756708950046) (lf 7674737355146901635140) (lf 4362330141)) (node (lf 12953559221) (lf 8265006121918684200988) (lf 12953559221) (lf 12953559221)) (node (lf 118211661586583) (lf 698136016694919176) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 11476770955) (lf 3350935) (lf 8560262105793049591822) (lf 11476770955)) (node (lf 15637815461) (lf 1080971125167358006) (lf 9076897092324469669996) (lf 15637815461)) (node (lf 43435608825863) (lf 7896107270340352737310) (lf 43435608825863) (lf 43435608825863)) (node (lf 15101305045) (lf 828759098861748272) (lf 15101305045) (lf 15101305045))) (node (node (lf 14161207443) (lf 3359035) (lf 8560226081394077073430) (lf 14161207443)) (node (lf 131403384938639) (lf 117660831432790) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181295691) (lf 7896071250339426730030) (lf 7181295691) (lf 7181295691)) (node (lf 16443580645) (lf 8707529810309797806088) (lf 16443580645) (lf 16443580645))) (node (node (lf 1677910025) (lf 3252619) (lf 8707800042780114944038) (lf 1677910025)) (node (lf 65424767508503) (lf 8265042148516679974936) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 8855401025763917086774) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307497500845) (lf 6124958620587021942796) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 10000343173) (lf 135805122822326) (lf 7305586271203111387150) (lf 10000343173)) (node (lf 10625756967207314882584) (lf 963857187447791646) (lf 9076770969544670511172) (lf 10625756967207314882584)) (node (lf 8523341871) (lf 85770363322396) (lf 8523341871) (lf 8523341871)) (node (lf 5973401625) (lf 698136016963354636) (lf 5973401625) (lf 5973401625))) (node (node (lf 112711552966797) (lf 3375389) (lf 7969822183543728963604) (lf 112711552966797)) (node (lf 11745468587) (lf 1008911876090257472) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 8265105202209998159902) (lf 57729259987013) (lf 57729259987013)) (node (lf 6375989279) (lf 972885282054144068) (lf 6375989279) (lf 6375989279))) (node (node (lf 99516339658901) (lf 3457353) (lf 6789149506826970382372) (lf 99516339658901)) (node (lf 7583834161) (lf 8855139800492854706200) (lf 7583834161) (lf 7583834161)) (node (lf 100344827939109294114897932) (lf 1008901982499110958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719))) (node (node (lf 84628054252196339615170568) (lf 878288798956634136) (lf 7969876242132420296752) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 8855446045267516456984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 918839885556187200) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 7305586270103599759372) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 2617368583) (lf 7852597305) (lf 6494001589552452780046) (lf 2617368583)) (node (lf 12148056197) (lf 1008900880973979692) (lf 9076770970644182138950) (lf 12148056197)) (node (lf 869299194305118384) (lf 7084333437505344225310) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 119311307448473) (lf 828747553117241358) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 783713206178758790) (lf 3162407) (lf 9076843000750429503508) (lf 783713206178758790)) (node (lf 90673421238059478307651596) (lf 1080973869248479299) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 7527136367765052981292) (lf 57729796874249) (lf 57729796874249)) (node (lf 123709823844560) (lf 1108015258960576620) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 47832446984211) (lf 3539285) (lf 7305793448880598712356) (lf 47832446984211)) (node (lf 12282405043) (lf 8264916047727113371672) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 900818889976905780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584161865) (lf 7305793433487435923464) (lf 7584161865) (lf 7584161865))) (node (node (lf 972878684850651272) (lf 1008913529116033048) (lf 9002983982254581809200) (lf 972878684850651272)) (node (lf 101717107974297) (lf 6641602571436743295004) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704738771141) (lf 8265060189303468556360) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695729) (lf 8560036924712169029644) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1122313) (lf 115457101795695841518534718) (lf 7674728318260832927758) (lf 1122313)) (node (lf 100617059360903) (lf 900827139937992756) (lf 9003074071839315427408) (lf 100617059360903)) (node (lf 46734412128261) (lf 819741998834958366) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810643) (lf 936833944711200790) (lf 1810643) (lf 1810643))) (node (node (lf 106505) (lf 3522863) (lf 7969822184643240591382) (lf 106505)) (node (lf 1433647) (lf 131948912164931) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 1080958476085739564) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925315) (lf 6789041405042750504968) (lf 1925315) (lf 1925315))) (node (node (lf 100615985488019) (lf 3195235) (lf 8781623046772594769956) (lf 100615985488019)) (node (lf 134702322573477) (lf 7084369463003828371480) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523156041) (lf 8265006136212335362102) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722466349) (lf 9002947931467330224136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 990878240020267148) (lf 900805692213452828) (lf 8781541992974418231352) (lf 990878240020267148)) (node (lf 1564861) (lf 7527082315773431414812) (lf 1564861) (lf 1564861)) (node (lf 65426780905495) (lf 8855392030659290234956) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587536) (lf 7674728317161321299980) (lf 1085498367919587536) (lf 1085498367919587536)))))) (node (node (node (node (node (lf 1106053) (lf 1990771) (lf 7674737324360576057356) (lf 1106053)) (node (lf 2080563215) (lf 954848888547205148) (lf 8560262128882793775160) (lf 2080563215)) (node (lf 1564843) (lf 810733703289798684) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215052822) (lf 1080980466318344270) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 110511187370119) (lf 8523751489) (lf 7674737325460087685134) (lf 110511187370119)) (node (lf 12416508069) (lf 1080962874132160564) (lf 9003056061838852423768) (lf 12416508069)) (node (lf 117111747322053) (lf 7379562407478526738462) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826971) (lf 936838892849070116) (lf 1826971) (lf 1826971))) (node (node (lf 5436219405) (lf 3391797) (lf 7969876227838769135638) (lf 5436219405)) (node (lf 61026049777679) (lf 963886874261880899) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013001) (lf 810743595673223214) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 8559928836122088685576) (lf 1876069) (lf 1876069))) (node (node (lf 6715326495144419672198) (lf 3342697) (lf 6789194543922755797030) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 7379562404179991855128) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434569) (lf 8855337975369133785142) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 9002983960264349253640) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 872488965) (lf 16443416757) (lf 8707908114877520871436) (lf 872488965)) (node (lf 532511) (lf 810734798842003486) (lf 9002902928456405270596) (lf 532511)) (node (lf 12685058205) (lf 8265042150715703230492) (lf 12685058205) (lf 12685058205)) (node (lf 8191327264458147414166) (lf 792718755695558664) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1155085) (lf 3211529) (lf 9076842997451894620174) (lf 1155085)) (node (lf 15637881009) (lf 900827140743299136) (lf 15637881009) (lf 15637881009)) (node (lf 127008023060679) (lf 7896125284738862252062) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810645) (lf 1044931880975925296) (lf 1810645) (lf 1810645))) (node (node (lf 46731190542357) (lf 3547567) (lf 8781623039076013375510) (lf 46731190542357)) (node (lf 8781505959783715651726) (lf 131949851967555) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 8265042160611307880494) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676901) (lf 8707538817509052563464) (lf 15906676901) (lf 15906676901))) (node (node (lf 48932092846103) (lf 3359103) (lf 8707908129171172032550) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 8855355973274968883224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 7527172407557188288576) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574799) (lf 7969633027961332547596) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 13221601413) (lf 7986913337) (lf 6125057700878335901710) (lf 13221601413)) (node (lf 1400995) (lf 1080971123556745246) (lf 9076861041537218084932) (lf 1400995)) (node (lf 12819292335) (lf 8855446047466539712540) (lf 12819292335) (lf 12819292335)) (node (lf 6510288969) (lf 891797947766325260) (lf 6510288969) (lf 6510288969))) (node (node (lf 7527046286980775231620) (lf 3440927) (lf 9076680871163843870740) (lf 7527046286980775231620)) (node (lf 15771984011) (lf 105564056043584) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745223) (lf 1080950780444147742) (lf 57730333745223) (lf 57730333745223)) (node (lf 123160269340830) (lf 936857584546742342) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 117110136348821) (lf 3490125) (lf 6789194542823244169252) (lf 117110136348821)) (node (lf 12953460911) (lf 7379409281792660979736) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871693) (lf 819754096684089396) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577798375) (lf 8707655911099364409352) (lf 16577798375) (lf 16577798375))) (node (node (lf 119307280507017) (lf 878301993096364056) (lf 7969885249331675054128) (lf 119307280507017)) (node (lf 35737953558581) (lf 6715326497336932417564) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 105561572622400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 7231862344203410636812) (lf 1974385) (lf 1974385)))) (node (node (node (lf 9597689991) (lf 7047159865) (lf 7674638246268285353998) (lf 9597689991)) (node (lf 1368103) (lf 819750800632234030) (lf 9076870049835984470086) (lf 1368103)) (node (lf 565315) (lf 8855220868584682405918) (lf 565315) (lf 565315)) (node (lf 977398781112287384) (lf 972862741193359374) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 783713206178758790) (lf 3326247) (lf 7674584207470803320854) (lf 783713206178758790)) (node (lf 130304007577765) (lf 112163272900684) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502125765) (lf 8855301941074556616748) (lf 119310502125765) (lf 119310502125765)) (node (lf 106994141370981130044981282) (lf 6789032397843495747592) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84023517546408279848181778) (lf 3490135) (lf 7969885242734605287460) (lf 84023517546408279848181778)) (node (lf 8929043885775664726162) (lf 7379481339386699038744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806735) (lf 8265096207105371308084) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175145161) (lf 9076680864566774104072) (lf 16175145161) (lf 16175145161))) (node (node (lf 1302683) (lf 83571339976728) (lf 9003083061446384140336) (lf 1302683)) (node (lf 106115288703129) (lf 774704903049543708) (lf 106115288703129) (lf 106115288703129)) (node (lf 134704470204565) (lf 8265096218100487585864) (lf 134704470204565) (lf 134704470204565)) (node (lf 7583965233) (lf 7674638245168773726220) (lf 7583965233) (lf 7583965233))))) (node (node (node (node (lf 1597573) (lf 16443662515) (lf 8781541968785162420236) (lf 1597573)) (node (lf 855771350710796430) (lf 1008913529384468508) (lf 9076770962947600744504) (lf 855771350710796430)) (node (lf 1400987) (lf 8855256896282189807644) (lf 1400987) (lf 1400987)) (node (lf 119311441748119) (lf 8855401042256591503444) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 13490004101) (lf 794689) (lf 9002902898769591320590) (lf 13490004101)) (node (lf 11879637129) (lf 864791188510081078) (lf 9076870059731589120088) (lf 11879637129)) (node (lf 8412670172896167502018) (lf 7896071241543333707806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 999920077649821850) (lf 1098968479434702884) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 663601) (lf 3359031) (lf 9076680872263355498518) (lf 663601)) (node (lf 97318524510351) (lf 1080980471888609364) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 819750794927980590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 5534689829625983565832) (lf 7047258149) (lf 7047258149))) (node (node (lf 7896026205551489900678) (lf 3162479) (lf 7969822193439333613606) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 7896071238244798824472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 918834387998048310) (lf 5436448841) (lf 5436448841)) (node (lf 16175177957) (lf 9076842994153359736840) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1409392645) (lf 8523800631) (lf 6051198666989325418510) (lf 1409392645)) (node (lf 4362313753) (lf 864780749256523806) (lf 8707800059272789360708) (lf 4362313753)) (node (lf 1548445) (lf 7822338307344378200092) (lf 1548445) (lf 1548445)) (node (lf 9076798001593970114710) (lf 891797947497889800) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 5167751181) (lf 3440907) (lf 6789077440436839301140) (lf 5167751181)) (node (lf 1044936280432230564) (lf 107215269249088) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 963880284776317062) (lf 963857187447881758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1810589) (lf 936849887965347896) (lf 1810589) (lf 1810589))) (node (node (lf 83418980840616371656237060) (lf 3342661) (lf 8781695096670051434518) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 6420169582758764707864) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388872717) (lf 963865983540903982) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074085041038983332) (lf 7674584199774221926408) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 31337759285257) (lf 3473791) (lf 7305739412282139934768) (lf 31337759285257)) (node (lf 135802102669479) (lf 83571340066840) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 8265042170506912530496) (lf 14295916691) (lf 14295916691)) (node (lf 61030076637231) (lf 9002650696090946486284) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 7231862348606289805445) (lf 7986815065) (lf 7305649321597894688782) (lf 7231862348606289805445)) (node (lf 10773348927599370608674) (lf 783720904101576748) (lf 8707800060372300988486) (lf 10773348927599370608674)) (node (lf 1581121) (lf 7379472335485979164702) (lf 1581121) (lf 1581121)) (node (lf 119311441764553) (lf 698139315632504846) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 5301854223) (lf 3244321) (lf 8560226080294565445652) (lf 5301854223)) (node (lf 24741897609229) (lf 918844288233209928) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 8855220876281263800364) (lf 57729796874309) (lf 57729796874309)) (node (lf 123710025179345) (lf 972891879123910736) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7822230218758660702340) (lf 3440975) (lf 7969786163542802956324) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 8264852997332330070040) (lf 16174686381) (lf 16174686381)) (node (lf 121510062301325) (lf 7822284277342989189172) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911047) (lf 7305739390291907379208) (lf 16040911047) (lf 16040911047))) (node (node (lf 119309428007061) (lf 900803493190197272) (lf 8560226095687728234544) (lf 119309428007061)) (node (lf 3825655833) (lf 711654508266242076) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 954868682575216704) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211049) (lf 8560027917512914272268) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 10134610055) (lf 16443613373) (lf 7305739393590442262542) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 918829986596020270) (lf 8781623070961850581072) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 7896017198347805163550) (lf 1614019) (lf 1614019)) (node (lf 761931) (lf 698140415546802196) (lf 761931) (lf 761931))) (node (node (lf 5435940877) (lf 3457325) (lf 6789194535126662774806) (lf 5435940877)) (node (lf 130303739076749) (lf 1080976068271767619) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 8265042159511796252716) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 7969624018563054534664) (lf 1876163) (lf 1876163))) (node (node (lf 100615582834835) (lf 3440987) (lf 8560226089090658467876) (lf 100615582834835)) (node (lf 31339638464533) (lf 783709906502271000) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232104501263) (lf 1008905281033994292) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329101) (lf 878288799225069596) (lf 7969876246530466807864) (lf 1946329101)) (node (lf 499763) (lf 8855211860285916020764) (lf 499763) (lf 499763)) (node (lf 9003002017000365523092) (lf 8855401035659521736776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 9076590794773249785868) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 1597575) (lf 2007157) (lf 8560226075896518934540) (lf 1597575)) (node (lf 8191210140077751713934) (lf 89620667678748) (lf 9076861034940148318264) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 864776895597117468) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 1080987064327864416) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1006739467) (lf 3195139) (lf 8707800029585975410702) (lf 1006739467)) (node (lf 15637733513) (lf 1008906378532118582) (lf 9076870068527682142312) (lf 15637733513)) (node (lf 8412670172895966150788) (lf 7527172388865490616350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241820749) (lf 936839992360697894) (lf 6241820749) (lf 6241820749))) (node (node (lf 12013707411) (lf 3522871) (lf 8781541974282720559126) (lf 12013707411)) (node (lf 96218744414351) (lf 1080981565829988419) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 7527136368864564609070) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 7305577260705321746440) (lf 7852564517) (lf 7852564517))) (node (node (lf 13745439023113) (lf 3342703) (lf 7674737338654227218470) (lf 13745439023113)) (node (lf 34638441930791) (lf 7527172385566955733016) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556937) (lf 8855392018564662329398) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 9076870015751124008968) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4630683653) (lf 135805928259766) (lf 6124994650483552600078) (lf 4630683653)) (node (lf 532505) (lf 918821190502998046) (lf 8707836088069808390212) (lf 532505)) (node (lf 4228309023) (lf 918820094346887196) (lf 4228309023) (lf 4228309023)) (node (lf 48934106603545) (lf 1071941932593037320) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 95118293049477) (lf 3162391) (lf 7969786154746709934100) (lf 95118293049477)) (node (lf 1044936280432214152) (lf 963877535526600768) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1646665) (lf 8265096195010743402526) (lf 1646665) (lf 1646665)) (node (lf 8523604055) (lf 936856485035114564) (lf 8523604055) (lf 8523604055))) (node (node (lf 99516339626131) (lf 3293511) (lf 9076870023447705403414) (lf 99516339626131)) (node (lf 7583703087) (lf 702645109988229144) (lf 7583703087) (lf 7583703087)) (node (lf 100344827885064449117683724) (lf 8855401021365870575662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274567) (lf 7969741112153366380552) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972893705) (lf 878287699444989976) (lf 9076626843361478115376) (lf 5972893705)) (node (lf 135801968320663) (lf 8265105198911463276568) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 7896125303430559924288) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 9076464693983683182604) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 2617319431) (lf 958553) (lf 8781388847497343172622) (lf 2617319431)) (node (lf 12148121765) (lf 900827139401121836) (lf 8707836089169320017990) (lf 12148121765)) (node (lf 532529) (lf 774706005782396958) (lf 532529) (lf 532529)) (node (lf 119311441666201) (lf 738668412469018638) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 43433863667727) (lf 3260709) (lf 9076770943156391444500) (lf 43433863667727)) (node (lf 59926672416781) (lf 954873085252239432) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 123709958095064) (lf 1071984265065775208) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 30238650343447) (lf 3391829) (lf 7305739405685070168100) (lf 30238650343447)) (node (lf 3691421747) (lf 7084324427007554584600) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 864790092957876276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 8707691939896383438856) (lf 15503777959) (lf 15503777959))) (node (node (lf 972878684850667668) (lf 963853888912908312) (lf 8560262124484747264048) (lf 972878684850667668)) (node (lf 11511056563710617616408) (lf 8855148809891132719132) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 117112149942421) (lf 8855446067257749012544) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584210993) (lf 7231871351402665394188) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 13355901063) (lf 15839494332) (lf 8781478919489890746382) (lf 13355901063)) (node (lf 12282290311) (lf 1080971124630487086) (lf 9003056057440805912656) (lf 12282290311)) (node (lf 1613893) (lf 7084369466302363254814) (lf 1613893) (lf 1613893)) (node (lf 680011) (lf 936833944576983060) (lf 680011) (lf 680011))) (node (node (lf 401423) (lf 3408175) (lf 8560081966206000955414) (lf 401423)) (node (lf 8707709976289488486540) (lf 117653516173379) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 7822338316140471222316) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 9002641686692668473352) (lf 1892547) (lf 1892547))) (node (node (lf 100615582834823) (lf 3318163) (lf 9076734923155465437220) (lf 100615582834823)) (node (lf 93091568025198314593337364) (lf 8264952076524132401176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465358) (lf 864791189248278582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 8560226073697495678984) (lf 15772246187) (lf 15772246187))) (node (node (lf 103914386137229) (lf 864780749122306076) (lf 7969885253729721565240) (lf 103914386137229)) (node (lf 417819) (lf 8855220867485170778140) (lf 417819) (lf 417819)) (node (lf 65426915254295) (lf 1008918473160114252) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 8560117989505461846028) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 1335443) (lf 16443662517) (lf 8707836057283482812428) (lf 1335443)) (node (lf 6509813789) (lf 774706001822973982) (lf 7969885260326791331908) (lf 6509813789)) (node (lf 12953559213) (lf 8855301932278463594524) (lf 12953559213) (lf 12953559213)) (node (lf 135804653068487) (lf 698139315229851656) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 13624254603) (lf 3449251) (lf 8707836058382994440206) (lf 13624254603)) (node (lf 12416491657) (lf 100066497904694) (lf 12416491657) (lf 12416491657)) (node (lf 98530627489893313900199942) (lf 8265042151815214858270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101305037) (lf 882802294390292528) (lf 15101305037) (lf 15101305037))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 8707800033984021921814) (lf 7748434236364146507923)) (node (lf 131404458745999) (lf 1080987063388209219) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302214667) (lf 8265006131814288850990) (lf 5302214667) (lf 5302214667)) (node (lf 15638241477) (lf 9076464691784659927048) (lf 15638241477) (lf 15638241477))) (node (node (lf 3825410071) (lf 3449251) (lf 8560262118987189125158) (lf 3825410071)) (node (lf 30239992635415) (lf 8855337958876459368472) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329734856) (lf 963870384271835190) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906480301) (lf 6493893502061884063756) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 11074084997) (lf 1112522164304265398) (lf 7674521152677973508110) (lf 11074084997)) (node (lf 303139) (lf 963877533244899358) (lf 8707908145663846449220) (lf 303139)) (node (lf 8523341855) (lf 8265096193911231774748) (lf 8523341855) (lf 8523341855)) (node (lf 6510288981) (lf 792710503452598284) (lf 6510288981) (lf 6510288981))) (node (node (lf 774704907278172292) (lf 3391773) (lf 8707691946493453205524) (lf 774704907278172292)) (node (lf 11611234443) (lf 1008913531800387648) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 8855401012569777553438) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523603999) (lf 1044942876092203076) (lf 8523603999) (lf 8523603999))) (node (node (lf 117108525703317) (lf 3375437) (lf 7674593222366639472676) (lf 117108525703317)) (node (lf 11216124835161333678124) (lf 702645113209454616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912724082885) (lf 1080959576537169966) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798663) (lf 7305703361494888349704) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122774184073) (lf 774708756306296856) (lf 8560172052492199690288) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 1008889887871205400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995510293) (lf 954868679756595264) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913796782) (lf 7674521151578461880332) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 4764852231) (lf 7852466233) (lf 6789149494732342476814) (lf 4764852231)) (node (lf 15369281669) (lf 1080958479508570156) (lf 8781695123058330501190) (lf 15369281669)) (node (lf 106115624304824) (lf 7379481342685233922078) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709622395033) (lf 882790748645785614) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 86871016292486) (lf 3211559) (lf 9076861015148939018260) (lf 86871016292486)) (node (lf 130304007577771) (lf 1080973874818842696) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745161) (lf 864785691690139692) (lf 57730333745161) (lf 57730333745161)) (node (lf 843877) (lf 1108016360619688046) (lf 843877) (lf 843877))) (node (node (lf 47830836371463) (lf 3359063) (lf 7674728330355460833316) (lf 47830836371463)) (node (lf 16308936883) (lf 8855211858086892765208) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 7822338320538517733428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040712) (lf 7674728314962298044424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1269787) (lf 1080953530968047640) (lf 9076770958549554233392) (lf 1269787)) (node (lf 12953526455) (lf 6715389547731715719196) (lf 12953526455) (lf 12953526455)) (node (lf 119311307415701) (lf 954873077803106376) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194609) (lf 8707610877302113878028) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1677795335) (lf 1040497) (lf 7969876223440722624526) (lf 1677795335)) (node (lf 127005875364007) (lf 954862082686738484) (lf 9076861048134287851600) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 7896026205547059920926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810635) (lf 792723704772952100) (lf 1810635) (lf 1810635))) (node (node (lf 3288440841) (lf 3178801) (lf 8781478923887937257494) (lf 3288440841)) (node (lf 26941189349415) (lf 131954482479182) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906181) (lf 8855446056262632734764) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925283) (lf 7231763262812585050120) (lf 1925283) (lf 1925283))) (node (node (lf 118208171532435) (lf 3309923) (lf 9076770951952484466724) (lf 118208171532435)) (node (lf 134702322573461) (lf 7379517368183718068248) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412365) (lf 8855301946572114755638) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 9076734907762302648328) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 990895282651873428) (lf 900827138327379996) (lf 9076689898154307928120) (lf 990895282651873428)) (node (lf 1548467) (lf 810733700068573212) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151174) (lf 8855401037858544992332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587504) (lf 7969876222341210996748) (lf 1085498367919587504) (lf 1085498367919587504)))))))
set_option maxRecDepth 524288 in
private def p34883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c1ff838ea7fb1b0436a53fb82ea1b1431453f9827e1aa42f653f78c2a12b20c7c4fb0e3e1da20c5c18f0026062a9fac019016a4b029f9c6d70a0e1b629f8c6a10b3a1b62477c99911dd4fbe0fe8115258123ce49388f2a7db26044d093eb91ba24c413580d127554fa615d830aa7cf1cb413245d78bae1a3a9f2c09b017d085620183fd0d8608529f1c0af20310a0e224844b05054f869f08b93044e2d429f0c221046e324a9efc44707714ece08a8188a0eb162c9d95073a0e6218483a53dd90c642729edc941134a25329d9c0d10f564262100c1e50401465e222845e84031abc10050678e6e1ce48cb4251847e00c416c82509fcf04540a74fa5a7663f9c7d2810320cd4f6604d80e0a7af026c06e53d58136030a9e9c09b004520f64058828907320e437a883ca7a347448e987c9239d4f262228460a5a7079c969868ea77f079c33d93be827304e49e4536da6da2ef41148b50a6db088411c8cc2a6d71d541414b3da6da08b459e821b16a114f6221853c969f0a7c23146dda6d62d3a36dc6dd0cf61b6a9e7c3a7135a244e4cf8912a79b20c44168b84a79711bc39484970d52179c9504b4fa7962cec10d8b4ea79708841168bd4a7931aa495053c788de1cb49a38139092d4f169e193c5047608a45a253c5a7862d3c1138b90a787088411c823719214f0617982fb057e03029dfc0e104294ef60f28200a6d34da411d8239046a2cc29ddc6c30da92cae9dd8237044e08cc59553bba7762cc410d8b44a77708841168bc89fcf03dc0758fe6a773026c06053b783d6079406048158b5a20529dac09b01bd4ece07c8105021e3e7a9d8c247057e008a9d7c39b04d94eb617e87bea7571d0c9d4c4690941486e90d885d10b6483a90dd21b10ce4a429d3c10b20354e96234806509454e8e1ae84109e0f03e478353a1908e2114903539f8096052a9cec2450ea21c129cdc7c111494e6608e860f0b694e5e201868ea72b268c4534903933a240a9c9c75f04d64e463e0898091ff268447f538f8026006406f4959933e25629c6c46f0a02010424a538b988e086c661538988ce12029c3c8d1270b26844985383847e09429c0c06901254dfe07e810b02123f9a9bec1a9033a06d48574e6f9cde38840ca8e1e9cdf06a40ce8e6ea6f71d143b4537988ce1c342678480a6ef2034347537591ba268448c5373904e21d29b8c11502950326109844b01c90316062800901914af622492bc8cdf208c40e87048427079c109453d857a0d0c19345378a6e19bc29e536f913e231a9b6cb3d04422f5a9b5c239046a08a45955369a6d22cec1198b90a6d308b411b8c1c88cb1aac43b415390ea21dc40587230e0905360a6800b02a5118e23283fd08c54d9e02584909133001444c8896a6cb1dd42935363813e150c06144b580ee11c4311875309694d8638f848ea6bf1c3c128533588e24cd29aec5e10cc9178e30a84b28bab17542f1868ea6b70edc99e53598ea6202c1d8883aa6af0d8c20853558096053a9a9c37322e94d4600c8188a69f10a42168264a69b0794347534b822a06329a4d349214e42844339078a6934d2484e885120e54d26429884f20e9246e4ca891aa67711c499d534788de090c0268022a68b16ac347534389d24cda4c7c9a1131d4d06735868ea67f1cb40268492925b25dc49648d39346234a99ec80b10754cee30b84ed095d4ce627793378e924cba99ac61709da12ca46dc1170821227644e88da814b07ac05253338146037a998c471095d4cbe23884b0a65b1d3c995c75706454c8e2389322a6534bfc72d532784b2008a95cc401064d23262ba88a11191254695c8950a64b1dbc3dd53238eae12c2990c24505054c7e08a8186a63b165c36a52a38d464a8a98dc42b03fd4c660a28139004507fe35481fea62f11c425a531588e21d5c25a530983ca4c22989c2450eae0a0a983c42308c126360f29306929726a44a548b5932a22d2486c99d1319228e451890ca6231a84987c42910ed4c364d1892a92bf26a44af48a191422542475c9a511d5259e4bc8966913f227c4b1530b92ce25e448a52fd83ca4bf2984c6ad260f10841005305925a25dc46c52a58d5a4a92981c17503b54bf635792fca60324ac4d18982a5ff079c0f580dea5fb10bc10052fb868e4baa97cc2bd06454bde3a387688f3b0af43ce825b05e54bd63748836a5e71bd437d87baa5e31ba437587baa5df1d3441b52ed8436328a975c3eb08b54ba61f392a8a5cf0f0c205832aa5cb02e410052e3848e092420852e1857a0bda96fc5230d1d4b762008322a5b710b43cf8878a5b301bc06f48bf934a22fa96bc257084a0bc296ac0db04294b4e08e8212920f269448352d188e611d434752cf8c6a169c2e352cd8b4e180a965c0bb04c20be2964c35d057a109420852c7884e4b1609e92a0a58708dc1198b32a58308040fe8427029d4afe1ab83a6a57b079c0b98212a5771c743b4497b8e5212523e1c8d10f83268446e40e58f821bcc3e140e381c6004407248fd914623f244ac89512f61b9a95cc999135d4ade0bb81daa56b0c2c4d788f9933223e247ac9a911e94ace08a8022a563079c10a52af8b5617b2462c9a911894ab64d888cb92f2232a4d3c9a9134d4aae1f292a9883a116a953c42505e54a960f280bd254710ac10041ff83ca04fc0ff52a183ca07fa94fc5210aad) (ReplayFast.packedGroup 6 0x20c89f88ab12ee2394a4a93af21ce45dc9a8874908e21b8c36f8623096613a48af871522ea202c41d8395076e44fc02b940904d9525637186df29130e64136547f88de011ca44449f893e51d40c982e90e0e06d48ac80fd033a06a47e590e7216a0454a498043107a053c8af838528fd524e2ef85e128fe457aa46c6190762062a9f5c3850bc220a2187c30f0821127e8b2948105d21b7c14882a7227e456424f8059010622944d093eb20a2523404d87aea923015c148913ea75f09049d7548f834606ec8738e8722d9521e3b68782a907044c0b45465840a4ed2174c2e900ae520c89f47af81fa3f2a372c74104820e8c13688dd1342229404181a3054e4562174c2e922ca4d443d79177290644fc3a0824128ca439c743916d036e020c455897711ca09ac136839b22b21b94a339170a8cb1d0412083a304da23744d088a5284d3a1e3a484711d0d4d463a48471005a5192743c4f328211cfe37b86f900450ba602c87af22ee520c89f941d21ce0ba43d7917700b2520c89f941d21ce090439f8e870212453407880fd20a23f2c04d948d0106064c0da81a922b242d402181f7022a4d44a438936a6a311a425193510be2082c070818d061e0ea4208548d848222aca43c97711ca09aca35c2fd01c14d4623484a30be24d4406f541d88d20e8ca0e94592887510c49b543d81e241423d7d481054e45643d7948722c91ebea40943d054e4564148913f00ae1ebca35849f8002515c174849f22d951ae02b946a8f5f229c45688ab134624944bb897d127223943d793aaa91711c438d804709d252262aa8492a87b45c4a41913f00ae50f48b285e322da5224a439159036e1b94041548988e21d1c7438025005a50848af871f09d212cc249861b0c3e154e2a985450d1d521e2f19462a90b186c347449f893e439aa1ed483227e015c8b88109229a0a9c8ac943d290a45b40dd80830002127c17490e6893f06ec3a18057073217d40b4941f1172265424f5485a2e2520c89f805702124534a1e82a722b2515ca35c1b5010550f6455943d12ee0e54a3545e388e21d1c27985e2a9070a44a40c10922990b7e18782df01420b22a3fc71522e90ed6407841087670ecc1da8410a8fb1fa4a36547b8d0a1b62a3cc9a312fa1b9a9a1d34322bd51dea319158a8eb06dc8b654738bce0e144145471835242d2a33d46705fa1d24153914d060651b48b953af8e824ebaa37c76f0f41519e3f487f728ce45caa36c76f0f7d51ae4729458a69707049a547af8e86090413582fd08d21ebaa34c7e92649515616587a0907b11bca2a47af8e8e514437d88070dce1ebc8b987e90f7d1b9645389a312561b9499b84e922be119c0168483090216ec2de883d0b6e14c48ba90b522ee3f2c1c283a30086439c0e08fe6a8cf0c0c8a6483d88ce20f2310c6210d1d1b9602b8241114e22ac4d189771256239413686e50e8245dc99b84e922be20f601684830b7616f441e9175070a42d2a32d15f09d212c29cad395125520f601684830b7616dc8ba871d1079518e432916ca8c309043a083a304d9517e3a4847109e612c2a2ec45107ad51560259454a8b721348bb545984821d0c13640d582c60014102809501aa039c8285457804a00b401490b522be177c237871f28ab13fc24a543d8e8e1d0c1208469114e22b4455943d134624944bb87f112fa24e4472917328a21db440386e6a8a70c04135545188d209043a1826d09460e542f8883aa87b1d0c1208469114e22b445589a3124a25dc4be893911ca128c13585f105fa50f2a1fc937288609aaa1ec83b0df6201c3df86e70eda45ca9f6c4690e7e17cc2515067a7da419ca1f8f2f00da019c8b29051098e03dc8b6943d229950fe07884cb20a201cc8b25067a7da419c797806720a203dc8a6886122da50f6a14917510ba0a948ac5067a2e20144078905100e201cc037913f20ce4594a1f89a1130250f2a1fc4690482439c46e8931280e5094251839522ee17c441c53eb84824faaa0dc007002e1ca42ee8494a7db45c4028915f27da3cbc01684d701e24144038807300de419c8b290e7287e0674a0d544f854a4532a26c85522e9512e003801328931784a23c385029d4fb68af806d22ca019c828806b227e419c8b8805127d951164249176a88725dc47254418d0a155a9f6c241097a4fb4a1fc4bd287b1f6c3af543b85d6030c294855522be00b42405439800e004438491710e1a0bac8af8555018550de3a6883f286b1bec3e246138c26183c3475433a70a2602174c029216a0454016915f08de50840128e87021203c48a690510136008c124824703ee1044105831327ad07de17481f727c950c6181826a926b090439c86e68b77119c38a85bb0905127e2348205126a22a424f8083019e50849da90508c5b0da4414462b8c561a0c316542f80f24c8aa16c5ab0c5150ae2de8482a8531ca42ee938c92f711bc4bd5427833a020aa12c3a32825508e433885b22b20e148ba54218056009c7e5541f88d2128c0b293ff1269507639f85fd0945506e4c294198106505e4bb88aa87831d4c03684b2877f0efc20283c0a82b00ec9ea54138482501aa08c6170965503e0058007030d50360038188a81709041359409a736020aa03c73900c209b2a02c4710959500e120811303320e6413681692803238c9ffc99511710e4e03984b0871f)) (q (ReplayFast.packedGroup 6 0x175a136c3a31155000603f826d29520002136d343229a3cbca5c826d00ae22ae146913e8f4b0904183826a84db01fca22826d00021e94873807729723cbc3a983b128e25082136c0010f4a439c03b94b91e5e01fc45388ab28e6268c4bb913f12562394120873904da0e549a590b50052523403b934b216a01fc3a99403267a139c8ba915f0e16170449ac46709051e9649a91771e5e52e43d2807f108645d40ce8083284200a437a86e927d642d249acf2f0f4a00043a9819d28411e96000847100fe229c45688ab134624944bb897d130e2394a39913f04821ce4a12826b282645dc1ca8753267a20ec8ba88070e161d7ca2e9173060e1e94828893500e6119ca5284b2a8e752fca5c54398f9e1d7aa10c00108e24d0c8a68f2f00fe020c01680292842457c85a84e70bbe4d9c25985552872419aa1dc24104d945c612087392911000603f947300021864a224001a1ce3cbc8b28059297201fc39b846928e617c4251893712ee2394a5f913f048209ac0ce800085bf1dcc16f400185fa01fc39b84691e5e016425189311342229449989a31256020c01280012842507ca1d8205019a45c2a5fd343051a4532a39d48d28e652e4a5ec3b1107151c69a59470a87f0904a4c8307287d51ce8b294b9297a44fc8738f2f033a439ca5f94b91e5e016403f8083005a00a4a39915ea97f01fc455897711ca504c1ca8838a8bb01fc3a6945ca97b0ebc41c54bb8e9a51b29b5c075048a0edc9b5543ba6864534797807f002250e4a1d9066a97301fc4319158a96f218403f54b5805206c404154b38bea128aa18c241286152c603b84aea95f177c0e78666a95b17fca55c67912c7258c4cf896ea9531854a2254a7908645d2a52c4e722bd528e04f868ea94301cc98b549f8e1a1ccc3e9875ea93b210c8bb5473a16a5134405872928e5526e4289176a9271f8c03f548f90c601faa46d177290b212403f5481905e2e82a2ed33d2899516e089819b02d1187e30f9484a87b1d24a05c4b7265d3a1e03b8e868ba7174c347540388e201dc31184b2a2df0184a0147af8e9212c623884b080ff1ebc8b7874900fe12dc238940b096301b4258540b9e5e1ebca0587af00fe12dc99b916e8f5f50f43d7914ca87b50f479782a922dd1ebe3d7943d1e5e019ca2e543da87a516ca40498b9346262aa1ec7af22ca01fc25f915f096e13248b6941b22ea21648ac47af8f5e50f4a2dc2a722dd264e4ce8992a87b45bc155943ca8af0b5c3888531290d50f6a408f2ea6a70724a4649198032039a3d7d47722ca45bc48c87af05523cba3d7d16500fe45bc25f915f107a1ebca1e49978bba199a459c7b511ce24944cb483d8e3e20f23d7d165291e44fc8b7807f097e457c38f915928ae019425b90b5035e516c37c874722ee4ebc46f89a311661ebc23780470136125401185b70bba04449a9812ca8b745948b7807f097e457c38f8919096e1da41a493d90f5d2466a4794931e5e01fc25b9491291e524c7978919038e456403f84b722de526ca2d81c70e8e186433386690d3a20d440588110bdd526e02080929233523c89f806522b2439ca498f2f0e8601fc25b891922ee17f4a019497a92242d2a2ec0f720a1246603f84b7291e44fc0329159229a439c2f188dd134224641cc94931e5e524485a8199292e457ca14917506e65172a4bd48f29263cbc03f84b7292245bc3a3948f227e01948ac90e70bc6237c4d188b30e8642d40cc9403006e044c2f8949d292e526aa4ed0e7022645640cc85b7025a0dcc9cd9174a92701f4156548fa2de0a44a47483d8bbe20f248ec9a9123a0feaa47d14d22de0a5c9a1c1091e5d01fe03f934300da3cbca05c07328794d0e03f916f26860aaca055463a9264e348af540ba2de502c03f54538482514aa05cf2f26860a9ca40539b901620d29a1d39b22b2518c042806b00ce01a487391590a16067c89f915921ce0e648288b7f05524534180934316cd4f5e2fa93d6a7374594797947722b201449cd807500de44fc8289457036a1d0c234940b01060bf41808307115a22ac8a69173124a25dc3f887451272239425193af28b217c48bb83950f7e1bec41d539ba8ae456402890e72736523c89f539b83464e6aa4dd17506e6170409654998e7615c49d453d788d24f5aa4bc71d101620a441d835d08520e229cdc0832736178aa47c07128794f5e3a193d70bc70e64a2c407fa2de01fc797948f0bc552460e69465807a024a2f1c07f1e5e45bc155946522b20aa48a694910bc6024a11ec1ed0479524601d81031f9551968b2946521ce071ca3b5465a2b2018c0c98469052e0aa489f914d04821d0c1cc826d11ce238c4928995127222e425185f522da073485a80f70206044c8288fcb28ca058aa47c4710e9213dc25854758d861b62a33c195216950262378494a7af510c25153518d5207f29a1d3df088e102c1905171a7ae414247fc8ff11b91b9620083208dc711041dc83ff08b5178e2859462893f00dc2de8113090605a449482e9934222da03fd16f093e0ba403f90e71d0e51d203fc49f05d2523c8ac8295227e178c8bb807f26a21b94a4045e3a91e45640c985e322da06c40d290b521ce045431183b103190ba6a04849f05d24d4437186df052a44fc02b8083115625dc472826b28ce45c43889342a8134564174849f26a204248a694910522) (q (ReplayFast.packedGroup 6 0x25e60e7944892ef1f34a2b497580c252524b9c0652839178e03285e292e3210c9d0496f847e4d7a4a3c6ad25c9093e11f824e84ab08fc12a424d847e0932129c23f04a507d60f081f488ff119c23f448588ce1212104c1e3041109a61208268894711a4251426b848209aa493c44b25a921f6434887c8f3b0d043ce44a588d21292256c4d30959245e4938916919b249c46648c3924e230a48fc979123d24964bc8946915b2494456489b92ee226a49bc977126d224e4cc8892928b26644a2493d933224f2404c99f101124264cf89089163269445848af934a22ba4a0c9a5128124864d48920921f26a448748cf933a233a002c9a1000920264cd88088dcf25fc373467992ea19e24b6c96f0cf125ae4b88678924325ac33c491f92e619e2458c96d0cf10fee49083fa915f247c1fd4099915e0262449c8b10131001644980049137226c00253238e8601942b293a8a62707949a852db8e9e5012964c05f29314a8e0e7944aa2ef1a8c9dd517580ca51621e0c47107810e4e238839285070914141517384864f9a128c71304a145b623a9398a2cb01949d5515f88e64d928acc46f26cd453603b933aa27f090c9a750e788de4d8285ac0772669261e0f292a2823f07a408f42c9848e0b22293c4730a4d07ee0f281fa83fb07940fe420383ca080a132c24304c912462378490892f11bc24b44b388e212ca1b3c24906cd16d623a85b48423079c108421783ce085a107c1e7041d124e2378492891f11bc247492b8ea6500a16fc24705bd188e03c93128b7311bc99f44af8d564b6a240c05f00ca411a136c54b0925034e2058407077501fe03f916501a60194495913e81ab05b4011407f84da0354034847100fe45b427a8617095d01fe06a807f10ce213c42d915922ee45d4311935885f70454a2340d584da035403590e705f6018c8b28757265e01fc4c3915904da439c17d806322ca13d42dc42fb930e09b406a806b01a612043ab940a85eb0bd420082fa930f09b414980d5a1ce44fc4c380d52841248e33c83fb124625ca828c0610482516ca009406932b134ca1248b98ea64cba06ac26d00c2034c03684f501aa0654a4b40d584da018406980d522ee0e8c0e8807f2826238c4ca88b920a205a40888113216a00f4a2494a6a0a309b427a806d08e217c4257498780fe45642dc90e7227e456403f806101a609b406a949a89031204a3b44ad806e5092240c26d01a601fc4c380d522ee1cd4240893122e612b489f8897289d24c627a88e780da20ee3a7932e895b13d40369322890301fc13680d301aa45dc428915881ab13d423886150781034e03f8931291e4564069807f288a1864a5e40d381a6439ca3380d5229a523c8ac82a504d90356136916500fe120426384bd01aa45b2240d0e722ca01fc495913f283a45dc24087070e161c3441d917522be45b42f3880b284620a2240d16500fe034c39b8469095a2494473945902b61202744c72528fd3a1622392c8924725e449149a386d2053a4c3c26d00fe1c2c38691752852457a069c07f01a624c6430916c81a7034c03f948f22b252148bb89312899258e49288e6926309b40e6803d0bc20e144059449029a4fac010801f085e1abc37486eb02a523761ca85f1031922de291855c907709b403f87070e1a518a069c07f10c24594136807f22da034c25e80d5a2be50a4a2640d3a97245b4495913f216a459406a90e700fe09b4152914d01a65132256c07f0e6e261c25640d3a83a45dc089807f0e6e11a413694291016457c386803701a60e5444b91730e9a20ec2f88480912f090444b40d380fe1c3439b80d304dd035685a815522da090403f873704da0a948a680d522ea1c2c421917707621864a2e9173112f0c0c3e9939289434e443af40d584da0a948a6916d00fe1cdc234942922be1c3406a8481894624dc4bb898504df1f8c3af40d584da0a948a6824100fe1cdc2f880d528b209ac1ca8831060651c48bb40d584da45b4a14915f00fe1c3439b8e891d0a212424040d3848201fc39b846904da260c4c089a31342225c45b88dd126200140b1826f0942034c17e80d500ce4142495d4b9052609b22dfc0a301c116e6433916c890300dc23488df11ce268c492892b12721202241c03708d2260c4c089a3134224ac49884818902120c25184a10b7e16e435a85190cf2258c3014fcb80120382797d4330ebd12b6a49875e892b1ab49fa426d9e5e01fc00084b709ae132c26f915f22ca45b4237826d00a2015c02a913f21ce1d5ca08426d9e5e01fc00084d722be11bc26f916d0996459425b826d0bbe012c24a86e90e5245d42568615293909b6797807f0002135c8af84df22da132c8b284b704da185c23794b084db3cbc85a942b00fe000426f916d0996459425b9343229a439c08981971f9617c430a917704da05a445c899511c6504ca17913e9f9701fc797800109be45b4265916509ae457c25b93f700e6506c82891750e163f2a9fbc07f1e5e00042659165096e135c8af846f095d419e3a993f69f97419c074872528fe3f2aa38d45d22e550ae8ac8f2f000212dc03f84d722be132c8b284df285645b24abc9a512ad50ae237807f10ba21448ba9177283618543a984b2a84b119c386942a80030004a10d4b722d925f623494b2823b4ddc347811d0b6922ae18893d88bcb01e498a45d78bca) (ReplayFast.packedGroup 6 0x4e4c44b93e6a7274e4c26c924724fe09b43748392a8b717d426084a2a8b30a7c15193a0a8af00fc17a544f8e324e0c9828934a727133426984bb24fe4e4c94a5449a6ca040c8f25443a6ca03dc8f2541d8556485a8a4c4f12291504e431929482c70e640b153ef84da40aa9f3c83b25351ebe3d79264a743452c94a5393a67249929c8c8b511ad219e4339294a6cb0aa49b29294a6cf17840a75365854a4d864319216a6b704f421386ad25414d6601c870f0ebe260c98688d327124e0c29482cb28294cfe3e7929aa647219c946517180ce13c48b8927ea60345448f251718fca47943e8929b22a30c549ec514b90ce485a4d1c039126a094c2db89a2a29342a407c927e96eb1ce45ba456190b64a721b6c8a7114a234c3e08253270609aca1d841706da0aec21a88af12220e9a2adc55b0cfe1582365c7c1228645d400c86caa28f1d0c032824108d21f049c2914322ea128c04a815d000945163a180650606158c99d4e57806e395a8a1c74300ca44f63e0913ba8d609aa872c31d0ea24c826c1d3011b05438e22483bc8bb71cdc4c18981261a4e149bc85832751174e2ed85d282c7044c0cc816287830f049c9807e92fb018c4be50598eaa4d6a82bc41120ab0b8c823c773208d414e1b18814a09f0b14382504d860a1ed2825c5e7092d411e04e82c8a06b1d349b2502f8e8a51b272bc5bd08fd394e35088709bc301a49d943a9875206325cdc06122e1265e221845e89031d3c98b43c1878212dc240850b09ee0aa41558997227a21948a04997932e412c4329052932f01fc02e899722ce4d9c8a7499780fe265c371886522ad265e4329146890301fc4cb848120aa03ec8a849a58d3a17aa371c05d26cd12064cb83c1096e01fc24086e3208e412403087390fca2e6c827897320b621848298501209a1c349fa88971302415c3e093850e9a2694405941c973713d443090528dc701fc1e089971736416437183c0973712dc27a84eb173621848a04481932e0abc1e08089096e01fc6f090e31cae394c81a90472092413c39c87e5090221848298501209a1c349fa89810f824e148ba84a3072a20c49a58483205d438e03f83c1132e0abc6f086e320b303ec89d46e380fe12dc430873901f6452c8a793230a024e1437191489bc312dc27a84eb1bc22e6c81a9053109e216c82d935920b137868719141109e216c8a2935922852e6e39c8861229e45845bad4010fca4e424cbc2a528864154431904a8dc726043f093f48d970e540c643c1a67e1b2c5ba83c10dc640d4149828f2092412c0cf93608dc701fc99f86cb16ea0f04371806b25aa0a4c147899722962e6c8ab4d8380664e825cdc207033e11445a3944b170d1b8e14780fb21c90f065ba86cb267e0f04a218b9b0556411c81a904b073241240cf845116fe1b8c5c3499780fe15944cb8b988e2b1c5449a4b9b85520f024cbcde102b605646c1944919310f06a21904707820abc82a904900fe1f9439c933f206a01845ba86cb284a413c4cb8195034240bc82994af209a4fd44c087c1270a504c0ad84a2932f40d403f905520921f9439c8061173617d48298669132e50fc8268b4727ea05844c087c128750f06a219055267e2dd403f9035208e0f04827873900c20a94825917111ca24dc25185f520a64f1c3e08981289e40bc01e858b27ea1d7c826870727af177ca0443c18782416c42882a520954d3e386889696eb01fca218b75208e01ac96a829727dd2dd699f9443206a01fc36593d727ce508c9a7883d205e50a482c904f0e860aac825838f03320dcc8b7849b16e94f9e9f7905527ce0f04a14905b10864162a28c04128431c7c24953d780fe510c9eb90532846130482752c18896083a365c6cb2886509499f942100fe4e4c81a807f208e4b0403f904f039a40bc0e8904b289e0aa482a544f8e86018c8b8885d278e237c3e09059261a2604a14904d006e4fd42c09378a89b1084950544b888a083a365d4252886413c99f903520a617d4a10807f0d961b6c6f654498892083a9e3c399278d511e2de9410a84301fca10942501f24d3aa10c07f288650849f782a92581508603689a9284151163a3939aa88703e403f543f8d860842a19c113005e025c44c542b8bce25eaa12c06d2661508e03689a8a84341549eb81d12852412c42e90588a47148c05252e7888e4b9aa0fc40b0785501e2979388a69f413c25c904ca67f01fc9a7803b267d4c0698093f4a7234e449fa534f80d201fc9a794070125265e82a8997283b215482c4545813e15148af5411a7ea1c3401b8983261a24d2a03c1c501f2412aa01c7372751500602e830127ef1ce413553f58e1a1d7a9f7d0550986413a9f3d055099e41329ebd05309b241529e3d1652757510c8ba53a18a5e4de299dd33b22c94e663928492a7270a3c960536188a24d829b3d3230e860c0499d5365a5e620d29b0c463170d4bc6978937aa69f4d3c960807ea6bf11249a8c6c325614d3e154806900fe024c0e380f920a6219c82a53438d4607f299fc0f9020a3e6a99dc93912c609aa99ad33522ce12e48b05335899a13048ae52e58436309a96ac75709654b0607c810f209126a63a484b2934b0194a28449f8336127a08ed2d102392686031941e933f07949f7499d83ca4b0244bc739112d266e39d943e933301949eb497f809a4f1a136c46f04d9)))) (q (q (ReplayFast.packedGroup 6 0x11c9235413825e3e543a4839311b94e8603793d8a72704bc0da8f94a7031a8443b5375a4fe4d96097810b1f294b7609780fd1f2944ee27783929caf4ce499b927f09e614bc72b928c9f9704bc7ca82951d0e485c0dd928c9e5f04bc7ca84b7098a12fc9c948dd81e242a2467c12f033a3e523d7d0a9047b04bc0788f94825f1ebc01d812f047a485c0e888cf24ca01b427a8092919f08f490b88cf0e6e2372467c23d242e233c46ec2ab2529233e3d7803b025e08f490b936523ca44ec46e801100d6019c8d590a92802237c3e088d31302233c93f8507053e461479784bd248e152c24880c30bbe0b2c86f803512dd3cbe9b291e52276237403591ab00ce42a4a0087c1130209ba46ec7af007604bc11e921703a2024c89d87af025e4d948f284b70a0e140493f9247119e23744c091ab0f820194371826b21520bf49ec47af847a485c097936523ca40ac3d79135053e0aac1499185252a46ac16980310e7201844b788d10f82514c85480671e5e12dc27a914724c93cbe11e9217052646ac9b291e50f5e44d403082ab252a1ce414f9185205600c4169896f11a21f04a2990a900ce09ac17e812f03a22d6e7e58092919f1f94261875e8f5f40ac11e921726ca479414f82ab0526461494a91ab0e1e1ce49f788d10f82500485487af020e49fa3d7c12f0a0e4e848a692648d97071c9c0454f89721b8a11ec23d24fe153c854936501f647922a7c12f2826142c3d7936523ca019c2a7803b052e024ca4882a32356064c0e390df08a2461489a836f0732452c9ba83d68a9f4d948f2823d24fe041c815423d825e504c28587af26ca47945ad91ab047a233c3658f2f0f8e114ca2190a900ce4ce42cf926500ca09ac4708903067e0b2c2a7902b05a60a8c8c2454f80ce524401d854f01364ed49f280e12542112c96e4f2f847a04bca09850b0b451b2e11e812f2826142c36548cf825e142c9b291e506064a6c365c7ef0b4508f65ad91ab025e504c285936523ca216494e871d047a0c0c94d87450fde1da211ed36523ca504c097850b10b24a7438e86cb16b646ac36783c508c63cbc99c926500ca114436487af04d623844678903067e040c07b82cb292240ac85490df00764ed40d593e5040a08f2365c7c70fae1b2c3b44f2fa6ca479422891ab078a01a40339135077e08448548399040e31da5adc297282524c679793a891bb133c9b291e50fca360c81593f513024e145ad93a900be23723d7c12f0f5e4a543998737253624c493247af8f5e0a5c8d547af825e142c3a187aea7df00c41699382a7cf00dc1b78252a7430194034812f038e4d948f280930012009401f803b230a40ac169938326b344f4468514b80c20e64a1d513b825e1c34385924728524a725add36523ca1f9439b856511bb42a49ac82892309235e4ac896c916b19ec31448678dd24cba365c745253515862b0928c8ab7234c4c1875e895b15ec923824b23ca40ac17a855b05a614bc5ad42fb80721c648a4836f049b24bc44e8252825f4a349b291e5095a49949d09185025e0094020803d0076491c86f902b097616f4169944e825f4a3489d84ad24ca4e8417d929526ca479409784b7098212ec93f92470e3e09b4081902a825f4a3489d84ad24ca4e8417d9295230a01a49b291e50d961b7c38387190e2e491c94e8503229650ac04982972812437c0c991ab0b6e00d40328867049a234446b87c1116a514c09790a903de450c04d902a90cf0b4c815826d10cd1b2e17d9295230a1b2c9f788dd248e045401c90df229224bc44e825306de5072365c2fb252a46141b486cb038a219490b517180ca1d0ca1851498b7a24d2365c06926ca479404982970a12140c8d5927f248e01943a186e3007242a412986cb11a1237603493e711be24cc9f79247007245c4497889d04a6452414b91ab00ca1d0c8ba88dd094545260df81c522914fbe9b291e50a061c7c087810327de49fa9f3c069261a234c8b892470a06452c0498253037e00d486f5171807224d42db85bd21be06fc0a7514b80d2140c04982ab037e452690b836f21bd0bee8c2914905f6452a8a4d36523ca0094020803d0076491c86f902b0b7a0b4c8a442fb838a1c3c263873700d24d948f28093052646ac032885b253a0bec92384fd24fe1f9437191710ebd0bee9f385b70b7a0bec86f53e780721c3c8a4893512524c343e0898304d60ccc3af53a1a8b24a328b8d0a913021b2e9c286cb0be2128a433c10f24fd12b689d8069251a4d948f284ad004a010401f803d0076491c8c290df205616f4169886705a64e848a4c4d3289d219e25b944e895b44ec9469149215211c4034936523ca219c8d59171096e13ac27b84f1248e4a5493f870d0e721f943af8d83130640ac986809b26b212b48c290df04864aca9d0d3372529188630e862090cf01a43ab932f0526485c27b8866a29344ec94680cb229245c60348093038a485c4338069266d44ee89d9170a72749fc923871f04d945c6a2190a8a27751248159135251a4e4c89d91ab05260a5c9d0513b896e51648c2913b24ca13ac27b9247252a45c439c9358a277018404d80670bea1d0c251893912c644ea9c9d28d226a51248159459230a019c01d936523ca024c0c98865242e0a4c15583eb039646ac94a90df00c21ce438781132726499431584c70bea36b411389a0a727) (ReplayFast.packedGroup 6 0x1f8c9fa924709ca0bb6980927e85c30eac8c29295025e3e5424c88cf004a00b40148027248e437c815872d05c2158417694090ada073c2a5851285db0eac8c2872d252a0b842b0838105da15b22b0c5df0ac10b861d591850e5a4a543d7812d025e3b6c90b885d253a0e1c2f382650ada0b9417682b500e20b82176c265017a0532170c09b0e5a11bc1218023022e04cc13282ed05c2104418f80e0a1cb01c487248cf8756461494a88cf23560a1c9b048cfa52a04bc7ca84cb0756461446788a528561f042f192170532523aa15c3ab230a44d4a159449242e0a649fb545da48e2654946491980de24640c854498f5e01bc0978f95025a0f1415a915128b950ae1d59185050a4fde8f2812f02123e52467c12f1f2a020ca49948e87574a543d780cb025a1e8c0978f951db23b74125802b0756499402c84cb289201c48d582b1065a4fdc4678082a7ef1c3c01588a7114a234c3e0896f04a64fdc20b82bb2855233e3d7806f119e44d2a24d449025e092c3d7812d0136454415892dd863a03821d5c24b0f5e04b4097874f00e64c5c96e902b0136454415b82b121ca0c74a5283ab01ce1b1410954998f5e026c039812d0e9e4c5c0978f95293244d430b928d28c6015c8d594a5a1ca0c740c280e6a8c704bca318f94a93304b43d79365025e3e5402a80832602069493f84ed251952563d78073025a1d3c98b812f1f2a06ec0d1928d0c2e44d2a15c73900ae4fdca1d8357086a4f5e18588f907f54e8602180c2a6031ebc039812d025e3e54080810d260240aa9bac10d24fd4d96039883a83ef07dc8154995805252d49ca89948e2b170438a533f914225aa991c10d23c94c564828376a5371bec414514d923a23a416e50a986d2073c0a6423d8e5a08f2826c4c5097e49fc92387ef031d268e38c89a2931f1b14958497f896e1da21b3c80f06cd22b64b085fe8dc3011c248461189ce4f5a2b6c72d009a125a2b4d3170c2e4c8a187c6fb0dd620a211ec04d281104b6096944882cb1844305868e825b4e8494a812f1f2a059425b84dd0996137c26b927f24ca4a3492380470a9609b42dc84910e0e1ba439491850b6e177c85a929d0056437c89a8375032e044c096825282cb04bc7ca823d00ae46ac0b2828d291d059609793a102ca0adc0978f95047a014c854805723560144455423d847a4e8494a8165230a1c3c456929b0e6604bc7ca8083282e2614a1c423d825e3e5411e810b24fd08f62b49265025e3e540db819d251a453489a4165915a04bc7ca823d21be05948548053061e020c0d780f3242e0a648f2430f82ca42a42b4926525364e8494a8733114a505c4bf898f130a47943e993f50ebe491c3708707209a09b42b3927e82cb08f486f8045048622b42b4926508e24e8494a812f1f2a026c039802302224ed4102856d262a020c45287c105d20c3c2f8817f02ca44d298ac12f1f2a015402b9135235605fc98a456d825e06a47ca423d8ad2499411e81f721510c3e03980e1262e0bf43ab856c83ef0114238824300e6026c0118117025e3e5476d93b501c2112c08491e503ee0c3a4bfc12f1f2a014c9d09295253622943e0828523560c1c9fb48ad8ad249940978f95005600b48c292470e5a4dd4136c4e504d915a60978f9500b24a6c9d092950e663b6476e8569004a011c021924721be1c34456875f282226142de94170906065c04148dd8352020a456d3a1267e4a522b6d3f7235515a60978f9511ba4a6c9d092950e6604bc7ca809b26ca49fc4568569005600b40149185248e437c396854b04da4ee427c897f251a01bc4be91348ad34a6c0978f9500b24e8494a8733115a4ea42b6856909464d9493f80a71db23b74a1590df0352020c453930d11a651fc923854b27724f54165842b12de4a848c286a90e5a125aa15d29b27424a54399812f1f2a016445684a3275215b42b4936524fe026c0538ed91dba5254a4c928d2856491ca3f930d293b260ca4dc7cf27e950ae27c942aa8ff1c34a3f5499825e3e5402c929b27424a5439981b712fa020c89a88a5282e01bc08a898501c2450c8d582450622008c8f2846f0fa64fd49235495a53604bc7ca805927424a5439988ad275215b42b484a326ca4a74a4a885b251952569d09295253a1c2c93f80a71db23b74a4a8983261a51fc923854b09f2525e2ef9158a92b4e8494a929d0e164a6c3999438915b4d9493f812f1f2a016494d93a1252a1ccc49c8937115a2614a4a8083036a06740d481b7242e44d486f928d022a25e494e870b287152569d09295025e3e54015802d0052461492390df0e5a152c136849709f215862f38560a9270a649c9921692631ccc3e8856312614e860978f952742523e08491e4a91b1c648a454898e3e13ec1365485809650aa136c04704d951fe49a938928ef1a5c2d394738a7225144b554318e7a50c2a33c12f1f2a00ac150918486e30dc4a33547180ee4cdaa35c719271144ee3a4913aa8cf1c5c1295463836e020aa03c719280d517607e902aa8b3040481553a1a742512696e902aa88714843bc541d86ba0ef29c8c12f1f2a015c14891aa825b4e4409654138b7a513a9d0c2a7242e4e4c94d829123561cf40978f9500ae0a748c282a7242e504c135914b05fa0c1c89a93a12151504e0978f9500562394a0b8083096e3cbca0992649e5f04bc7ca8f2f097e)) (q (ReplayFast.packedGroup 6 0x8241d38913118d3f2e39484929f2b086c6094f2f8d464a8276ec3611db716bc08f4ed990fe36ca72bc6c10dad0de64ae88a306f1230e461895c972f08a497249a3a5fa1abc17588769333107c1a1856092eb16ac31349518d82195436b491b8a3215da460c8c111fb0d3446ec3eb08c5233e2d086da918308844608b9f119321fc5d048c1883e08841a88ba1087e1afc10d8b33254a2e5c2308b990886110406785190b062d9c5bf87b30aee22844d7948110f922a635088938f2a21da40cc82f074d202622084608fe31b0c95e47af8e9a20d23b5c753280917ee06b86bd10d21ecc2bb894d12a6228445888cd135e08242fd887c8ecb4ddc41446df8d7a058424d88c9041118b62b9895110f917e60a392a08bc724944d84569923e26c22b0c44308c1151631c925c8a5f1744347451f8d46513227dc6830dad0fee36083fa89ef105c34b80b1095b04ac0fa449f8d3a1b5a1d5c3ab03e90fee32686d687af23f44a943ab928a23021cfc96713610e5e3a984b086db149c34742ed88820f6495442e184e20c82168c6a313190b3e67e8df9016230ea166c6a32779083603b933083f311041f0845e83ef1c649f7417b89ee508a0aec1150386010c9b3412f80720dc498285ba825b010c0a881e503f21a3a04cc12d0f5e07dc04c936524ca04bc3a191ab05220a548f2820d05d904be29784fb095a127c09687af01324d94932817b03ee032c0978f951db23b74167913505c2479407f82ed052a46aca13823f08d2229c45288d30f824e149c191752752128c16882cd07420e7c0ae83fb1132147c44942ed8f5e04bc7ca84ad226a0b848f280ff2056026c125812d055a01c496e42e1825a1ebc04c936524ca07dc14882a705c246ac90b88a50f82178a167c52f095a127c09687af01324d94932817b03ee032c3d18ed91dba01bc1eb88a7114a234c3e0938304a6083420b91e505220a9c8a891ab242e40ac8ba826b06d60b3c1cb93d6841b04b43d7809926ca49941eb88a50f820eac45388d3261a0db486f811500de13ec256824b03ee04bc7ca8edb065a03fc815809b0086039c10682ed248e268c0e0817321ca0ab2176c0430e3e1514176452f86da437c25680990e321c5c923948525390f5e9fb82e189f6127c0fb82a705c2485a1b6c4ad093e04b43d7809926ca49940bd81f7025e3e5476c8edd09f60f5c90b829523561d0c297856106da23722b0c561013204b40fb87450e0e1da2297c561025a1ebc04c936524ca07dc27d849f02f61d140978f95032e14ba2b0c12d03ee0f5c90b82a723ca04bc7ca87ef26e914be04188a50f820eac3df86eb0ed10f5e27d84ad0496127c09687af013205ec0fb8745025e3e541b781af0106229c45488d312360dc4129929d0e0e0f5c95d81f7025a1fc422991e487af0f143a283d7072a43943b487f1055913ee09687af01324d9493281f70e8a04bc8268f94895b07dc8c2829d27ed127e09687af01324d9493281f7025e3e54012802b005a00a40139467230a491c86f902b242e090c145846f107a026c79791ab251a266489a847f80de4aca176c5d7281102660fb809909fe4a3425b817b05da518c0fb809909f649fc0978f950056461414e932285db07dc04c84fb24fe04bc7ca82ed26450eae0bd87af025a0bf418e91ab05ff1d0c13542ed914a1f040fb809909f649fc27492650f5e04b40978f9505220a9c8d592170bc644d4037915128b10ba64aa85ca813307dc3b38765096e04b43a287af025e3e54923802d0132479418a82a7053a485c8c287190f7e1bec17088a7261a234c49a837104a616dc316929c85c305ec0978f952726020a04cc12f1f2a491c016846703ee1d9c25b817b025a1d143d780cb1db23b74170926505d201c403791ab226a09043a182ed114e229498688d30f824e142f1917504d64594251897d242e05741cf82fd05fe17e494682a111321efc28291850a3e1dac93f871928f2501c49a82531032202404c42ed896e05ec0fb812f1f2a020c0d2810d251a141493f42e9825e3e5407f902b248e0b84932812f1f2a00b425b817b0f5e04b404d82e9251a518c452914301c20c748d542e9825e3e540fb850526e90b860978f95005a07dc25b812d0e8a1ebc238807309e613bc4679317251a49fc45388a50be24c3446987c105d216ec94e82e1230a0a8490b949505da44d41d5902b0a5e395c23f90df0b6e01241c3811525fa05421d5c1f7051646ac121812f1f2a00b40bd87af008a026c011811502fe437c073914905fa1b7c13542ed83ee0a8490b828b2356090c0978f95005a119c0bd87af12ea0e6424f938902d2437c297811100924f4c81542e1825e3e54016928d096e16ec94e81f70ece1d94096871904a624d41b485b725e620a20bdc12d03ee1d143d7812f1f2a014402a805700b24e4489a91ab24ca3f2c18e828b0c464d9427784e9230a4c5ca52927f02f6026c25641f7825a04bc7ca9295075646140fb805100aa015c02c91352356499414387510ad2485a0fbd29505c249940fb90df05da04b43a787af00e6502c9b2812f1f2a1394276945c83ef4a549b083ab230a0b84932812d0e9e1ebc039940b025e3e5414c91e50ac22614a0b88cf004e07da467c12f1f2a526407f902a8ac34a541d59185050e46ac39c829923ca0b84932812d0e9e1ebc039940b26ca) (q (ReplayFast.packedGroup 6 0x38b401f8e829cf307a40f38193035e065c7408e79075a061aa41c055032e520aa49d493060a0c0474d54938d1a1a1c340868b1cb20c0c9a0548f83d6079c073548188061a0443b53738d4e10a49b952fb84764beaa3cc27107c60ad2a37c2750eb1519e3ba868ea8c7091c1228320a8bb4bf40218414a8b305fc0c18022a89316ac32785eaa55b0e1c956542b85860c9aa13c46f08e6155aa11c78f0f0a1c12412c81f104a1c12a05c4490d8a061410954078dea1ba441453f7a5fa1abc21792a10086125c9e5878f10f14f5e2248173041d05d6362817504214f4e416849b0bfe4e4e2ba88a112c94dd6362817504254c8e2248181041d4c063c9855e9be31ca4a4294090172080a464c349119119463288df0a5f708d41148bc8a2a308d44fb502ba45a3ddc25f924c9abb1faca3744f7a2a213da464c271064922a63b8852689ef232427b88a904422e1a2e3c5a70c6e171a454c8c909ee22a4113902a882b1abc6ae432f882a0cbc69352ed8d5e4b762178874a56b1abc9e952ad8e56099294dc6af258d0ca61f1827705590c961948407064949fe09f93129a4f0aec16e48ef8f26155a454c8c909ee22a447791511a4d34ae2d389209a4f361c351842f25fa35740ff813b1a4e242c6d68db3105a36a40678da91b6621dc43a87231052202c93f87931a5549fe6d393d50b06426a693cd871a9210bc0ff8dab10361a8c6ae812125fa36cc4348d2725361b04367927f1b594a6e97e86a31aba04ec9b1929aa53b09c41df529b8d4607943478d5d026210bc0ff86d710ea19549bb85b4a52b1a8c36c5151844e13da6f8c13f0bd537ae0bc81da9bbb20b49804d878d464b1a615c8831855357621792a09ab310bc69392fc9a5721fc6d84d278aa21192185c7b3061533ce146832a92171b0432a86d491df086c1138c12919313dc45488c911de242a463c357118d33c6487890499df1ecc95a887c972f110c191490b87d6242c5a38cf092170fac4858b47172e08a46f84b9787d62d1c6ad841d04364544614490b9216105c1f581e308c60cb41a983471a52086c21d82bb1852108435182d103f2029c6fa8d8710d20d5c679914c921708a41f58b471be123be46484f7115223bc5cb8421045233bc19d890b0d5e4a8409e8d59082e327c6938df308760aec06687a9061623dc475867719e71dec6514c9f88864bea485c0a7015e4c246ee48ef9152232464f87c710fe4bb4615842103fe1a8c16892a11bd6029c090813d1aba105c0fc8d8906ae0f2c40d8377194633cc485877b088623bc33b8d2aa51b108c0fc4f95884207e2679cca308be325c0e785510db5328e2118876993f21fc6794b678d7e10fc4198b66993b10741f3845e9937035c1ebc30b07ae15da64bc87510ee31e639188fba5361e82464c4f711f608844644b99902216d2599c41d08bd23ee27b8b3311f52d9e0b0887d255a0822599c8a909ee2ccc21086a3254231e45ac8b9f17962e645d08b670d7a035c21f87b30576325c4d788f906620c2a64bcb9917962d9c3d9887d105e2dfc43a887708823e543fc846098f3088427b4b33845208845ce48fb8442086c59948cb919623ea1fdc69d07f531b6138832298bf18542594c4f8842117a27bd393190e22a462784f7082e31b41f2928d168f0d4c23149ab8e561c9c43c44f789ee4e4c643842308ca1e4c94644f7a726325c27b89ab190e108c5a38ca29797110c1a58460968f22fc63c8439105e2f2c230844318be2d1c94e887c979721fc1a98ca0968f1ecc64c48bf88820f7c22f467785760ccc16e44f7a726321c21184f70ef621dc35086af252a327a27bc8eb117e22a462793232726321c2118c9d0cee21d435086af0d4e327c5e58c9b046213dc5a383e718d919de4548c4f2726321c21188eb264632741f58b470cee1a843578c9f04622f2a33bc8a9189e4c8c9c98c87084619dc96e8c9ea647029c05892fd17954b7640b890711d64e4c64388a9189e32741e283eb168e08c45e592a102420e1496e8c6c8cef23ac45f842326ea19dc5e580b10d3607d464e83eb168e04940938c6d26e6326a64ec46308be0cb4221932305b919de2119375102e255c4a092fd2542029c09093d719361a5c33b85c70c6218d436b86c1193919de34b86770b4e14e464e857b25c94f5e9508121120e04fc2fc8b4718da0f4c96ed2dd06ee0cb41ab8461088231e29e9c42f10ed4e4e4418ca28ecb1e3c9b18764a72310bc0ff53758ef621da9b3c2dd06ee242447652dd91d6241c96e53618a3214e2991c2bb18bd4c062d386350c054b9636086d8a5bb0b741fa8376a58b1c8ca374f958db21b6c36088c18bc2199a454cf95118222a44468ca0a56709f49ef52a991361b9a454cf95118210b4454823b193d1e1e3c887870e094a7635d8c989f2b23046518f951102327a7cac8c11946321c20f88a91f294a5611a8bcaa51b3e54651526587be116a7cac87f194123064608227205649947ca527f8b4e1ae46d3869703c61b6c2bd8da91b66033c28c843f124219e44b58955119a22842e382090bea15d2932c42b11523b646d85247885a22a290bc74b0ed14796342855ca3571c94a04495d914625728c2c2770771454635192c4a26b1a8443a50df8a3214ca826c6a3130e4a8402180b30262008a815c2291b5d244e13383a4918f10dc35c81611062) (ReplayFast.packedGroup 6 0x40039339070200a400080071c8a011402180470bb6043414a892e932b1c649f3492f9d6e39dc03f8eaf05f63b3a2edc00728bd0e06000948103be043474b41df8e921c6c3fa84ef0ed100a6003943d000301f4a408e4b000212dc744952d0052132c26b94d91d66394400394d3265639c2014c0011c96520425b8e892a5a3afc2688ed12a4a001c014405384860114011400180020424753402981e65292000ce4b00fa52040f281eb03be11c42ed8053004a00b401580292a2654bc1c080c704da0bbc00040538bb6077c72580531c3224bc4ca8e1908e2544ca4a80471cf124be72581df0bb6014c70c8471125e544c0238e82925f392c0ef85db00a63864a4081e903d63a0c9a3826d00fe3b4c7518e970e1e24ba741d2ff1cf33a7c738c0f31cbd09b6392826c9c335204a978007276d014e2ed81df1c965204029800700e6549473c405380a6176c0ef8e19132b39c474192ff13293a0ea4087bf881e10243df4e71a902103c2048ea30f7f538c3df4e1980a61c342ed8e4b00fa38647518e51008a0ac2728d5252901386697f80f31cb23864497c057112d014e2ed81df08e2392c03c9513008624bc0798053295d24be03c92ff01e2396a029c05308e2544c022875700f21c340798e191ce21ccc3e98983130a504446994170b7a24bc04192ff1ca1014e2389513008a010c03c94951c9e014c73ccea3132b03cc7324053a90207942a894b3018a0b2c73c805301e626547524e799caa504c7334e4f9ce603cc7274e7585960312738d2ff1c32527c72d4e5180a639447324e198d1a1a1c340868b29ed24be73c812904a5176e2ed8007021a227607a93288bb72274725892f290207940f5810d0bb524be9db8e4a913b077c2388e4b00fa52040f281eb004a00b401580292a260e0439285551d12125c06384e705de3a2c7478e7087033a0c73a872705de09941c082b483bf392c0848ea100b252040f281eb298e52040f281eb03be03042edd525017e14a42aa8ea305960bbc74f93791cfe24bc44e896e83bf1cdc70c80a703be0794023804529863a7c73f85db018a0b2c4b788d111b24e1449693a909464e2428c86b50b0651fa2edc0471d3e530c39b94810a5215449c48ea31252176c9c293f50b164ea29c3c96f270e4ea2a97c5510aaa3adaa63c025005a00ac74f8e7f0aaa0bbc06352c98e1a4e22746ce5525923a32272c4e5298d54b675384d71d3d1cf639e943104d60c1c72d47bf8ede1d3c3f587beaa5715242dc431186223872a94c2eb0aa20312747c5e710b63a3aa80cecb097e3afa115d5011da1087e10f821d0456283a10fc9fb043e2afaa93c1e503ce549c519823313dd549e10d822713f554962a893b6aa0354047654e039c06220470255238fee1c6c3d0552183d207ac37e86ff0045547e3a687beaa3b01bc97f551b8e525342a8cc0470a964edaa8bc40f080607940f580c1018a01141795515897e4ea2a89c1e903d6091403c8022aa0b010c063431186225412a88c65f0caa5012a87c73f265d5436a868c8b04322e2aa86c22f043a2d2aa47c073291d542e00380e6aa0f1c243af550583d6079c03880e6a9f73a8c76994311d2d38f63d98b66820339a42618e6281df040471e80e901de38c271ece1b01ea3922080ce1d1c7a040473254e7802e00543b7800708061a04a738264a9df38bc26184c729b638c4a608e32a97b536c71a54a790c638a2725ce451c96390407e80eb1c4e019c72d4e4b8212040c07b8e1b00ce38f2722d4a71c8a02440f281e729de2caa722d4bd020652f40f384f71c8a523ca834e45a902529ca7d94bf081e1024725832706464cac7224e4ba902529ca7d94bf081e102497f883b0642391614b8e449c8f07940f38b2a9c8b391472584bd1c8d3b26a859505097a134c764550b9d663afc2638ebcaa0b541476555098ae229c2a5fc725008213f4a5f550781ee38f2a82c4bb1da9540e387855aa9ff130c2678eb2a9f753fca5e92ff29f603ec71e54fba9f653faa80c4b91d7d53ce207840929e553fe7248103297953f61f482aca9f7041ca5e54f98fd24deaa7bd2ff268153d6a7a8ebd09a23b3aa7ac4d509b63adaa68c4f929a153ce191948ea9e31d243b454ef8806102423054ed8fea1c6c2a487a10de6063aa75c571267238ba1b9c3731a1153a6a7484c9097e3af2a74ceb309aa3b22956c0492559539e4128874a9cb1faca3654e3a5fe0c82a70c8651c51537e0f384f6a9bb1d14a5c54d3896e20eca6d84df09ae132ca6954db9c5e12f471654d9a9b2135c26e8eb6a9b338c42678e2ca9af177442a8e38a9ab212471d532b881e10240f581e701ce4cac1c94e5180a6015473390b51ca151562949454a9a73af4a598eb2a9a3177424754a7a94e4bfca5e80f301fe38f2a53d4bd294e386aa67d2ff1c39533602c84a2a99707940f389b7137a08744e654c988de11c428854c78e4a52faa5ece4125fe52f2a62c1e903ce185c0c454c38e1a1c3c74f804d1cfd530639284f9297f1524249473f83d207ac39f48fb8a5216dc1b488faa97b03ac72d54b98e361fd42828768a96f07a4204840d03ce06240c881c9077552ce276883aa9630fa41c454afa5fe393aa54c7ef0b41529e97f80ed1c39529697f8e68a93319742f5549583d6079c18e80e69203234c4804e819d0201340208e229d03))))) (q (q (q (ReplayFast.packedGroup 6 0x4b60808029043e019c096822b1d8e03ec731422b843e00a4080806703ce08ac73284c309ed08ae10f8029020204b4035806900a20f6ca4081e503d608ac72580fb1d1202fc0608e4f1d6e0b2c294807f0e1a0e2a115c469290212f42618eb71d2e39f4392938d1d120904a0085df1c92237ca198e76825b1024035840f00ce0c840f38ea11d46396c26185651a4a033464c410187b63942014c12d0002520471a83db005204b476580011c6a3a9c10f94811da208ac033845d01f60402115c1e71c8a3a2411584f6843f04b425b8381043e140428383db04de3a9c7658ed108ba4bfc07d8e6888bb01ac0338e990dc639a21edc00700763912137c26f290207940f58e191c9509be72584b72902103c0f2868708121a2c0f580bf01820b2c294878d04de0f6c028806b00ce01a42a783212a3e18bc1e0870f07163acc75b8e930dc6397a1edc1e503d6030429480bf05960f6c386838b25fe39521edd2ff1cf10e2e01c85da84df39fc74f80391139087e0968001290207940f58e4b1c5e38d4137850f043e011c2aa80c705de0ac2137c7370002392c71384b709f209bc716424d8e2a0dd4126426f8e1a52042a881e52a4a031402282cb1c4624bc469898304dd0e0625b812d000252041c0838b1c96389c7178e351c4a01941ed95190fd638b49a78e3687b700041c5812d1c6a392ca40850f0e4a011c2aa94d7092d0e2ea40838b1c950e06a40838100d639141c5c03b1ce10e063e384b7025a0004a4081e51c9638bc71a8737043e54642a88e711c5a031402293f50596388c4c188d3125d087e71a8e2f0e6e091425b948103d207940f5850f1c6211bc39280470aaa008c24b80c700a201c42ef82cb05de387470f8e230aca00d49c3412d87021d9c00083810a1613fc7168e2f1c4e141425b94810e360f6c7128e730ede1d1409682a11c4600e410f88d1125224bca2a946a843f1d0c03287c1275a09aa096c74529021dbc000850b09fe38b42828e311c4e392c25b871b03d2100c0f2840903d6079c714838b025a090c177804529ce008c22d8451146627ec10f82190cbe532a1c5ce4b0e360ab412182ef008a09941c5882487b700041c0850b09fe38b42828e311c5e389c72584b729021c6c0f281eb048a1d2c14582951c521cf4096880b08ba38dc3ec856315fe1c1434683db0f121e2ca82468d8cba193c2f08bad20b2387c0cc8e2088bb202c3b7939d071738a47138403081211743f38453158904b67148e2300721c6434681e908061a1c206868b071638e41b888d9125a24d438a85b7025a387a39ec2950a16000471d884d1c510e06a40871b14d2485c53494810e364dec7258381000e07940f5873d059602fa39ed4810702001c000871b14d21cf40288a6d2a4a3a24033854f8a9e52040f281eb017e0bbc72c454f8d1a1a1c340868b1d363b047698ecd0a9e4d0272cce551cf224bc46887c1286253ec07d8e589cf33adc07d8e5e9cab01fc07d8e5494db0004a4081e503d6392c71b8e251d1250c47168e7311be154446980c705960bbc711892f80721c649c143818002520438d8a690e7a3914744892f00760e04739492fa90229a438d8a6c8e7b103c20483231c4e3a84748892f0e7a391401d8a6d8e7e1da239ecea100ca3aa40f3806700d2396c39e8e7b0ae20c1c4728c61126e0214252815916d129a6a4087e90fea000473c8e451d1229a4738803b1d0529a6a798a691d423a8c7548e911d3e396c03284b9133529a6a79840f08120c8c72281e9080607ac73994930076118422b8a6914da008a741ce27080610247178e311c6e38b42b184b9052a38a422e84531b5139e6a4080071ce2392a739ce2f1c6238dc7168e2509724512738c1e503d602fc3cb80c09cbb01cc97f4e519ca2392a727c1e503d6386617780be800352047258001132b07940f580c10f3e02fa497c73b0e863a6a44ed48103ca07ac06080bf0a520b2c1778e7f0e32176e9c49305270500a6a928e4a80030004a4080071c8a011c0148e9f0bb612fc26884d51d423a8c75287492971176e01485db1d42001c000948103be227475145db800e391402180291ce6011473f80471d3e0094a40800100b2265474e82951d063a4475494f31336396a014c0071c8a0114023802500025204014892f1c32176c73c82951d16016472e8e4f035e39c40418995114a4e147464e4f800e39140218e4e9cbb03cc72e4995932a06bca0c88d89d1703cc7314e79800e399e72281e72769176e3a580071c8a011ca7494b90bb53866000892f0e9651a4a40492f925e52040008e83000e53cc0798e58925f00a40038e45008e0004a40826700ae24bca748e191cf253cca498e67114a1f04a18826b0e863b32733c0071c8a010c012808301e6393c0d88e669cf31fd473c4e19800e39140238029125e53a4a4080010e3601f470c850d29f124be0149481000224bc1c08e191d071fa473cc745264939ae3a1933a9c33099c00394f301e6398c73291451cd50e060038e450a0a0e02497c0071c8a011c25b83810bb7176c25f84d11d8d176e75984c51d6d0e063fa85510b4100a60038e450002520401481df28be010c02383810bb6043473b45db808e53d402b8045004a176c453930d021a01fca468ece8bb752d40868ece87b71c6c201840d101620a441b83db07110e060868eb68053) (ReplayFast.packedGroup 6 0x388c70d82691c9d09be0148e351c6e1ccc71887d106e609bc7168d8327ea386c4c1930d11a60bec1678e2285f707940f592ad008a387c06380370a524de2167c0291c6a1c34a40872300724de449a88fb04a509be17d94810e4600a471a8e370e6638c43e883730bba09bc1674373805238d4000948105ce04bca818e22859f17740f4840303ca10340f59485283630a46f48e1f268e04ac0938d5b29622e7a137ce311c6e07942738e2f0ac633f461d818f03ca125c16780471c35063e2aa80ab1c3504060148e35048238dc399800129020404173812f1c46234c3878983287104061208e37005238d4000948103ce063c986803305f6040449b898504de38e4385885d1c5213dc27c8e2d049a0a64711426f84de00a471a873329a2526c716410185f652041208e3704de00a471a818f261a00cc3d086fb0e66079c43188491c5238ec9a98835106e38842f88615075e04042518e2e84d30094024826886e30094025825306ea387a019c54900650bee719802910c238d20c7c0291c6a063c4c180291c6a1ccca4087cf0ebe4fd43878e2d1d025302137c0291c6a1ccca4087070e4a1c9c3918e2d1c4638e4a4e824d8072093470f81e5261a234c2dd893506e2094c71985b7215238a2136c617296d09a638a8e1e84834c94a4041df894209aa0c7c8611c6500ce71685290aa24b240198e1a825f00a471a800129020b2c17582e71c36388c018896e80530004a40871b0fee04bc3a2897f031e0004a4087f7025e1d143b780291c5e09047128065275a39aa0c7d481000204bc3a287f728da0d040148e2f025e0004a4087f70e8a51b418a8e1d0aca38c41208e2500ca0bf417f88df053a388c3b7871b29da38b44bf81de825f38dc134826d0e8e00a471782411c4a0194a4080010fee1c6c0f581e70ed212dc1538e29025e38c42b18e6b278e0bf4710806f01cd04be00094810e361fdc3a382a71c520a747118769096e00a4343840d0d1607ac0f394b9031e037c0718e331c5a01bc09792b30c4e4cf471c426d84d238dc1208e25005238bca4080010fee1a1c204840d0d1607ac0f38e3b04da037c0378e21078618bc1d185fd1b3a1e9c6cf426d848200a4a8e8e3b1c4a38bc3438409081a1a2c71083c30c5e0e8c2fe8d9084d338dc0148e2f048238943a18065290200043fb871b081e102470e832b060e266c2b882ff096e239449b84a50ed21d1c71d882d1a6509061488000805300041488001290200a4277871b0e921fdc3b4421f873203be1038c5a805338943a4948100021fdc38d8e3101de397470e805d0ace00a471b82fd0ede0a74a788e2309e638cc12084e911be087c716424184820002077ce5d1c623894a4080010fee103c2048e1d01de38dc19583070faa34c2077ce1d00ba1d24a4080010fee1c6c3b7946d053a0bf471194f109e638cc077824184d609a43a08e3b096a38841cc82a71c5103be71880012902237c10f8e2d291603ba10fc4cd03bf00e498688d328d624bc29482cb2a4500a62b3947d1c6d0006000821f005238c4713824101f63872014c2410052000410f8e331c96520420781e50812154413781df06420c9c17d8e3506e638bc238951304da009402180451c5a534c70f8e23018a16f4165944e86e7000410f82fb1c6a090420481df28c609bc0148e331c96079c24c84c706e6011c28884f686e707a40f581e70046532427b42fb8482103c20481df0642000410f80291c660a54a7041df84de09040148001043e52040ef83810fea1d2c145946d052a38a472594891c5a388c1228e1d1c66389c0f481eb1c6e0c14a7583731c5e12ec53882fb0046010c70f43739c525224716874b1c66100c340840d0d1611c4a8984ef00864aec70f85eb071238e42de83728703077c122826f0002087c1208e1d005238cc7138e4b290238d41c08e37060a1f4c399838b1c5e11c4a89826d008638b470f84d3288d0e2e0f481eb0932131c2b88a711a4a008c02385108703077ca40875129c9077e1378001043e090470e80291c66389ca408e25060201740ef8e2f05fe239449b83811c6a131c4cd93ed1c6e38ec3f594ba8703000410f9481005238cc13782411c3a389402e81df1c5e392c3fa94891c5a12ec4cd902f1c6d077e7128e4b1c4e09b43df8e2d1c6e0e040ef8e3487031c34269889684df392ca4080072a49090672594811cce001ca928001043e399c0398e2f005238cc0378e2100e238943a186870d16189c0288e271c6213048a2945b12e638dc49c8e3b12c61d348ba8395267a215c71c422b87d60ab210fce4b29020f6c4ca410180c2018c74a4029820200a403684f507b6543a096c09303a20aba080c02908e20004a4081e51c96389c08084b709da13cc2738e311c6a38b43f2870d025a544c0128043008a387c711824d1c721c8c10f8983293e1d7c71b87350ede4e744058e3a843f4c344699379125e14a473a412d89ce38b42798e351c4e13b471887e5096e389439c8b7527ea38744c080730f8204b43a7948f262e0bf430b826b00c23882096c07329e50406a6f80011c9652047448e270052040471a94d92a4a001ca59932b01ee3872080ce4b0e361d240808e710ed10406003933680530004a4081e7043e00a40808e4b1d12536c27b41018052087ca4081e7020204b47228e8909ee53fc76384bd1d6d)) (q (ReplayFast.packedGroup 6 0x4ac404d8756912f04dc0a18022912b0f541e68b808e7f1d9c1a4873e90db007406f486ba8b2084a3e9c40b0802103c3e9485181b2008a427c13300451fb610992d303191f9e2468dca8fcb09cc06d83248fb304dc01147d3a5c6413c20847d1866a0ce466647bfa77a4a8402193d48f6f095c15842f985f20e423c1c7830f4b243446a475784264ac403780e08e83011c24b455780320632243c4870aad17be2d685ee86e31aa41b8473f84e2024415a473d8b064d8239ac5ad0bd10b061609442817b10ac05e82f68e670d143ff471588921042385c2c10ef11236213848c8dc70d242fc87fe8dbf0af495342f988160be2346c2dd0d0f14e4340c92511e119461ae90e28c37109c9504263884a0d141318611857a0bca2fcc7b70f721c122edc4370dbd0f0e35583c28b771ce4a83449580121252173c72905cd0a661a282988a9f0164a8a4329810a0ca2285c5ab0ca1140e3559300805f00bca6d44f3885a268a274c039289d0ea601b91488237046c1d444e780ba514a272c0711155129601c946a85ff019417f44a180ee5312246c6a90bf11226025861088bb11c4833440d888a4d421fcd21b10862144427920c87ef07944a343f383ce249a1bfc42103fd087e393821e812f0dfc04b405b8e52016a1f8c42327010f6e281945080f301e496a43c38a9214fc9cb8876871711149ba43818d86196c36b4373a77a51740614371a5424ef404d9318862309dc03382b085f709c49ef42e7891e1ab46f842e18ea6186c25942cf8856413214cc2750f724be2146c44705c10a160b98449077109be95884f684db17cc820424d982602b46d342418f3e119210fc04505de09920c7c283042504be435886d1129045e1fc83f712d504061f983f112d503be35a85a72726180204bc11706cd016e025904a80a701a408a81bf0319014626484df211500ce0f481eb00a500be26584d71d6500a60148e35000252040178033096e1fe4a6c8e31098638bc26c8e3310aa212471c8e3b28361d4c62f4033805238d4a408001005e1fb471b87330f8e21844318855109238cc7148e391c761c8c14c880b1c464fac3878e1f0ebe00d44c1930d11a6094c1b488290b6e177449a8e2c805f00a471a8001005e1c3c7118299294d00be02d80291c6a520404b800729de38bc01786f700a200cc71882fb1c6e1d34a6a405180a21cc446f893313064ea4251875f01de38dc2b887ab1c3a09ac0388e24812f016c717802f0dd200a471a948103d2100c20681eb0e7e025c08094db098e12f49a38047009615247198e811c36387ca68818f1c71040601780970002016c71781010e6200cc46f89332752128c07792ff1c6e15c470e40ef8ea21d347128e3b106245d2019c02f0de61ba40148e3529024c344698033025e1e8204bce3100b638bc0148e3509860004080802f0e7e025c077410180ca017c1888e24812f07ac0f385630aca38dc04b8e1c81df009402d8e2f005e1bcc3748731005238d4a4081e5275224cc98688d3025e1e8429492c91c5a3a040258489091a1c3c1298e1f184a04ac6ef4097862a039a02dc02f00b61d3c71b84090ea638ec3ab8e25081e103403980771c3a0cac71083c3060e0e8c6888d130f4e343a02dc02f0ea638ec3ab80291c6a016c136884f1c65016e017874f08121d4c71d8757081a38841e194cf1c4a0e8c71b840f0812079c0658307065603ba017c0291c6a090471b8101096e00bc71694d9297a119c26983931c66387485a8e21043e388c11f803904de0a1402d84b30c2a093471d405b80b600a471a8733290207940f5800700f24a8c7128e1f060e044c13588df11a6226409780971c3615440634285843e0404014802f297a0a1403c82b2850b38a40178e2d020200a4a5e8e3509a638cc25b84b30c2a214471d426f805238d471c826f10ba38a2137ce39005e38b410f8e230072040425b80291c6a5364a5e83931c3a134c71990b51c42016c38682411c6e1ccc00081e903ca0a34712830704d6237c469825306d20dd470f81cf029209a6003932e843f000414c8101005200bca5e8e3529b238b42698e33216a388425b83931c3a090471b8001081e102420681e71c520a14712832b07720c1c10f424d8052212471a402f820212dc0148e35290207a40f5802f0e1e1c2c7118e39268e54aca0d8e3109b238ca017c101096e00a471a802f1c72093471884c309b238bc719941b265d093608084b7290200bc71c8725005238d42a494d1092638cc00384c7265e38ba017c101096e52047448e1b08ee00a471a8403081a205c0178e810096013470f818f87220dd43ae81e503de3012017c817020212dca408e891c3611bc0148e35048238dc399800108061034a7791ab09ca38c426c87d11c66177c70f802f031e0b9c8b982990719063e70f95131c4a205c0f48403081a07ac711839106ea2a14129802311a2014403987c1059d04060148e35048238dc399948103d207940f581011c621f441b9826f1c721c2c3af898311a60934716846f0e4a09a471182fb06e2008ca908a1114be063c3d042fb8fa21ccc3af89810f82001c02889311c5e544c0398e25059f1e9470e4269805238d43e887330ebe26043e0800103d207ac9a38299050a01447148e251262452c71780771c4109360148e350fa21ccc385875f13064c34a40824d1b06) (q (ReplayFast.packedGroup 6 0x4564394838ea6571abc3df531fa63e1242711c71f28110be61c28e22809b013417c5329905e302a1bec42506f94c7e2138143008e07ea55dcabb26fe04140878ee4a60b090c12282b2a5d7090c9755301815a2f0a743c25d009d208641088148bb30024a85452f8bb214ba427c3e91d0e0ab4121884ea5df255c2e1484f8086213a975c24505594b56925926b09963dd2969c725091d1d0639287408c47188c15852cd815e02ac5e642f9884a011c02582f88723102c2008390a5931bd42da52c580de01c45cf52b3815a2f828d1c3311a390c1618283012345499618391daa437019c038921aa28b13148a2521b84ae53f2743c3e903ba0ad474381d2a41b3fa416c914ea16f43d47a18197216d479635985fe8aaf00442ab51858d72058410451738e021bbc4144cf199e20dda8a4d2ed258a4ad2871c6a70cde21d285ac22718e142a62109264a0e709e415a506783fe20a2285c6a90a15417e35493bca08f41cc43293dc9da701bc0c4496f84b225ba717c0b7027607ea55dd37f1dda040c7a04a0b941608cc55d4e1780764ee26d1c0091c5d3316004800701bd2ef600c801301b919de15782ad01221da2339cc030466354a184c933208e2ef4184867311fa2efa339c237044237648278cc4861324cc5de8d01208e385c19d905f177e4a6c6b7841725fa029c20a8121256a1dec9768817085e07e47548da3198a0d5c0f18ed3193e34f415d8677019a453447488ed0ce6231447a890904120c241cc8376a0bf08dc1108dd91d523312823cbbd1892086c1168233198a2efc6ec844508463b1e1f5845e9a771aec0688ec699ff1a9c43b44ad883212b2661c4150262411c9eb44ad8d3212b25decbbd1265311e070820e977b21fc2118869177a07e46d0843907d6108c0fc8da108c6117c196844508864e2c6618d3b256a13cc97e929b03c61dec67f80a71ada0aec20b835722992ef69b68bbd045a3aa4623504b8d5a04ec825436b82de0daa82cd0590466089c5ea5059983a086c6484b3387ca2cca435c6c510d535869528d60a09f13cc76741678872059a74ac1251d2941362098376a09702e40fe5047a8ba2142820c2eb06a940de97e945d06e64f54a15502f9cb629b276dc3eb168d3b4e21b843f1b4522be15d8417115d3b3e21093c89d9b141ca484ec78f6615da760c6f528693ade21788be9d67002400c814e9d5f1054a2e814e9d534ad4976842f03ca11148cb92fd082a11841ef80971c530d1c1a68e289d4710b42084ea184e20f8c1424e9f84b60aba542c76315093a7600d801501b93a6e00c801301c10e9e1e483a69cf73a6c73d8d529d370f441e58d7c9d330d04138844725f13a5e21c81671066056c9e74e39a6ea20e2120c365082105ae216824082cf1adc71c400382d6000c0b34e95825230fa749c25901160ada2bbc5190b0615da748c25901760bd2747c44525d53a363c988709d17162c2b94939901620dc97789388a0711bc2398e590a053a0e40588369d031a9c43a4561868e158273fc8831add39f6095881b06ed39ee1e68d42830b11240c24e799016501c41b4e778d4e20a273ac27125cd0fd61fa828c9ce70c8c1f183f588160bea1b5c36105f50c361a983df08c50b6e1fa836b05b5034e18680d29ce3006c00680c09cd710a46cd845e98b739ac62d8da29cd720bc4188e129cd3110c1a593069ccf10a4494499b9cb6266c0614e65957e2c8e4418b2292630fa44984e63800e052a72fc04b07113976849901501d23dd272dc011000e030a72cc01d001e02fa496c25d1259209e21488270d4e21e244ac8951cb1268e20e83d908bd225644a89a29cb322546be4e55a63e4a82291c2c3016a148a0c0c1812565394603a83249c9f019c9da4e4984ea0c9271cc83310f938de18b93de82fb06040be802292630d744984847908e3fe442e9028908f211c4218ff69c631a949a24e2f800e038249bc427028624da3ecc48d084e0794356935b07ee12543ec861a9c4b10f406887b30d76160c28c83d692e711244b9471586ba1c523e8c7d11c4a347a677c6bb19dd38a682384109c471aac7114e25866a0cc46724e238f2621e2710c06f030d387e2228c9c9a4b30744418c48926724cc6924e1d91063312185c43d01a20c2a10bc699024e19142e641858d8a061410b4e1b886a10f46d14e199062169c31a81610c0537c63aa88369bd319ec2f54933910624ca6efc0a30ead375e15e834105e5366e20a838525d9360e35792fd05d621e2692cd251bad356e033806b064105de0bb92b29a4b21fc6ec437d88160df41794d13824e171a687c6f70dfa1eea0c1c6c50306085a67ec40508bd33363ca87fe99331a1405980a498bf417c1ce903698b720b46cd4c29897a3da25cfc35d07712e06109806f25612dd60348186950b1d843824a6d8076024a534c06727b1297e034818c93470f3c5c848bb92ae22ea4cdc00b0319265613f832292ff3fa47a180e920d125ce0c0918484c71e44131496f816e0bc24b1c6372599251e3b082b0927309d4191493784ba0e22499c88d1c2d19863b38660926309c4142492d82820e22494c79308c9249e0e48212924b50bc315417982f212a4315490d8cf6479247dc797277103560b880d491e305b476d48e58b12126c2ba48d98f2e167a428c0db10a122ae1308141071d22769b582b29133) (ReplayFast.packedGroup 6 0x3bac25e84c71dd23bbca8d88551ded017e2ce84f700ba01645f9405d8b36031402c81130fde1fac3f9859d0f8e239c02f805d00ce0a0c097824f201a3f7c80180650e1a077c17e80e30d8601d436884a2849f1c24062812f00ce0a0c137807510c23f6a03ac067018a1ce43af898313024c3403a824f1ff640241d48fb3007a072c049424f8f82019c8a182ff0012024c1f5824e80eb1f04062846300ea0bfc127c457049d09be38480c5025e019c141857b0d9e1b4413784a31ff6115c28e88631fe5128e033873700ca1d7c0ef898105fa450c07180090d96084c1ebc3fd10ed09be062826f1f8a0a7c4318fd4825f019c141812f07ae3f6425e8fd687af019c1d5949107ae3fec7d98457006e128c28e8ff317363ef42adc6cb007e0aba28ec06703a2024c14f80091f92038416a82fd125e13ee480833e89471c2446f88d310c63fcc14f84831f910f5e3848067097a0f5c46f88d310c63fc40e8829f01263f1c012848385aa4e0a1ebc73900ce0bfc17e80e10012024c36581d11f76452c7f843ab875612f42638ffe87573fec2699008850716e4020849309220a0c04987290d3a0abc0e584fb0bd904be80684bd098e400c141901e80bb017c2ce88e70b36031402c81130fd6017407b8fa3097a131c7d08fa72a3621547d7405d8b3603142ce857b0f8e04bc387826f0e7201743af8fab13060b54469803484df1c3c7ef8fd905aa1cdc2ad8034825f166c2ce87c7025e3f7c7d58fd100ba16e43869002825f1f1c384826f1fb23e8c02ec05d025d09be384859d0f8e03dc7ce806503be115c27b840d049f0cc466d412f8602077a02fc59d11ce166c062805902261fac3e3831f0512120c1eb805f01ee3e6a02fc73708d203142bd823f0e1e1d7c4c18981261a234c9c2812f006a0b547268fab00be500c251856b0ade093c01c893528ee1292127c26f10c2407a01acceb17c633b41279383125e146434d8419006a0eac29a448390c20f5c25e826f1ffe0104249872910aa408a21ac2d51f990f5e07b8fa284df0f5c020826e87af01ac049865b092209be07b8fa082271fbc3f587f30b3616743e38ee51fda1c244738fe502263f4c035826f097a131c7f18fe905070104049865b092109be3f9859d0f8e166c3f787eb1fda1c240898fd3063e1d4403588611fd21b3c27b828304dd0c7e03590e5063a038c3f88b5a8227239c7f282670e720f5c21a88611fd21b3ca488fb109ee08142418fb91dc650ac0ca8113063e11244d085f10bfa50dc7f744839fd252447d880650e72390c71f81550d9601047f193f51092120a21ac06900ce3b8c21a43d791ce3f9472084bd098e3f8c7f485b900821b3c368812d092200442e7915f0d1d01662cd80c50fde1fac3f9859d0f8e01640848feb1fa63fb41eb84cb09ae137c7f28fe31fd21d3c41d94050c9a001c24843d79c821e8c1eb8fe50e9e20eca02801122be25f421ac8611fd10f5e39c80570b7626043e0943b270a260c38481df0af645949d28fe10d6a10d44c5870901a2261415d83d70a3214743bf498597c608cc1168cdb07d62d624bec6d102c9063e39492ae80b3166c06287f30b3a50bc02c81091fc901d6430900880b316742cd87f30fd61fbc06287c728721cdc26581091fda1c243af8981130a4e14a0b8fe100b2063c7f44059a99a17c402c93ed12fa52d47f78fb91f620ebc03a934a831f1d4436784f701e2063c7cf4fe190c63f82a1cc1091fd53b8e367821109ed2fce3f9859b018a3b943f7859d0f8e1b0c07b8ee117e650e415b82b1031f439403883ad031d2fce0628ef11dca03dc77093651dd61cdc22b85b91dd212f49fa89810f824e14a1e8ee321ca0c7414387f108c62e1c1168bf2a87b1b0c13382ff22ea4e9415a82fd06620e542f88cdb088a1c5c1f585570ead50e63a28751056150d63e385290efd077e39c81dea867107c1a88460a857084c27b47178d8611141094255806a1c5c12a48ff80ca0c0ca1888ff067d50660338092a74b1d0c9d25413a3ea12ec8f65411a3ee47ac26a8f4ea2af0ff41ff892b00f20ee28aad1550976455aa00cf4d09763d3a9f3c6c112e9398e0098e62a7bf108c439486b888a21aa957c69d0c9a4aba9eec42312514f4e3a49404a79f1e24a2153c9887e08229c3d38709ae132c8dc4d83885a360a70cc6b91c311cfe1f1873e892b079424a5185886e46121b5c3e306d523c62109196826b04d447843818d3a0e02201c40f00021dec20182f6a78f00ac03f53b78d764f4a64bc6a1192d17ee21f85fa848307a412053ad8c2e12ca932cf61099e3e02182c30524ca46229cec3fd077922ae38f88aaa72f46ec7a084bf23894e4e08580f91e194e367bf80f1213512ce03b84b2a717011c249497f92fe4de69bc8f0501fe3e9a3a0c5550e810b1e1638778a7133d3425e8f4ea70f46fc25f91c8a70347c425f91f8809b0134248537fa6724cee7b0933b1f014dee7a28f3d097a3cfa9bcc0ed01e63bba9b6c33119d1334619a833919a14d8600c800b01854d4e357887890430d7c410534f89ae48aa38ac1e70e294d1e23a87010dee20dc3125345912e4a82455c04728110df63d2878084c3109413088ab06fa0e2299cd339246a12fc92a5341a6723d8499dc4bd1ed54ce626584d7243d2fce5f98be1066a2f6a5f9c33906622fca1c7c5b9091e)))) (q (q (ReplayFast.packedGroup 6 0x24ba3d2c6ef001e0a7c9038453067e0b2c16b8265203a4d6c72c478188de48d4941871123ae0bf42258529001e12dc00b80570126071437792850f0212743d28289233e4be4135826511be4d6c4c593e512ee40723d2d2830e2245e438687a5125d1e06941876d0b4a1ed48cf89910512262c38694868b4b1cec45943ab896e005c23784711d9200742cf80df0d861a849684267896e003c00e83ab0aa2099c3ca80c28a9b2aac23c8ab2890719ec95043ab8756120c3fc87f51311120e23985a50a9a11d43bd848307561a3c25b85a300ae005c00e86c301be1e0449a82a9203a03ac84e49359fd203ac8344781803a005c36180df020603dc7d343ab8b4a15340e284b708e211bc25e83ab0f02040c8de87f908de005c00e85a30d86037c075907e8b4b12dc2d282670ff224d44c4d1d70206407249ac1c508e211bc25e83ab020646f2384c86323dd16963fa82668907015c238846f1d920aa40004267919e16920e2c05708e207148cc829323ee0a5c4c441c588e2015c25b8017001e099c8fb809308e20aac92a846f0dee07141f483e303962154424925b24ba45cc384933c84cf24d42388aa300ae2d641e2847122ce099c237921f065a0abc22887c70e3200e4087924b0fde1fd492c925706060b5427d8482926b11c45518057096e005c007893501262d6c8fb8b5904ce1bdc377832d0ced2d6e23882a507d6471c22b8ac496b3471c1548988926b11c43ae893524a92d3e2318ac49547015c151829f08e247dc4c4c86324a91dfe8e684b923791ce6238846f266a01fa386d17905aa4a0a2b7c2d3203d157e2af922b097a49aa2afc4c3097248d2145d26f097248e202bc46f08e20a2c1be877f0abe1fec08480568abf11bc238828b126a0df202bc057051611c423791bd097e471a02bc46f08e20a2c1be84b70dee1bbc3b4846f08e20a2c264805710ca504202bc28b09921354238846f0efe0df43f792250ff646e43fa87c708de132423884d524461db414a82a12322457402b82d50e1a237ca18437da672132426f84d524410a2e2af846f08e20a2c323864b10ca2774a0083eb1cc90a2e238846f0ade1f1c3bf86ef001e00747b08f6b15461fd43fd87ef256a3e0c7a18f850eda0df4798828b227e3cdc4948739131225dc0608eee86fb1c4401c82d506fa120a557c4bb098e3d8a4d0c49b155d1dfe3bf89a0954711c4237933a952b2c6424d8afe930b154497e456f88de11c425b86f70dde15bc9a087691f0115be37786f7096e11c42b784bb152915be37786f7096e11bc7b084711eba131c3b48f628abf157c4c284bb099211bc2638f63096e1bbc37b876908de157c4c284c909761dfc2638f630ff63cf42cd846f002e003c07b81031dfe15bc7744a9389a63db24c2c9850abe1dfc549847108de137c26a92210ff604248dc456f8ade4ee2549c47108de157c3bf89851eba134c7b687fb1e7e115c55186390c822a4a551c4710dee1c0423183df106e212c7b949858abe11bc23884b70dee1bbc4c28f5d152b134c3b48f6c930b157c2378471096e1bdc37784df09aa1da4910455f930a268454a847108de2a8c99c84b70abe1fec08491c68abf157c46784710aa203f4804455f88e2005c239846f08ea233c34f868f0abe1b0c9da80f121112a8e237800f003a12fc551869f0d46030407e8ffe954711cc23a868f0d8612fc00b846f003a037c078907e952b11c423793411f02268425b86f70dde1da400b800f003a1fec2cd8f430a3a040c777856f01812a4e55983fb156d2686238846f13423d847b584b91ee92686238846f13421314268921e934311c4237922b097e492a4c2c47108de53a4719498388964ac24c0c69f284d1e0623787809167019418188b3286124d625b883b8dee1bbc3b4477f8efe11c4237883a8f4b1e94a43490189ae30a241dc83b1eba13047af483b899a12ec7b4477f89aa1dfa3e1c44b04251e0675e92d08eff11c423784db099248723afc30714e11d568ef85fd21e91d4637486f30f411ce63e091708e1b1c4c4c587808e1316ac6f489748bdb071452f45bb88422f2a2b7c6a3276a15ae36186d68a3b147408480f71e09147683480f11e8513a69c3937a89471fc471c43a98bd63f2c2f6431f807224d202cc6a100b10a0e2d388d70b8d09be6ea87b31a39093e3aa883483bf210c04c4163905e2a4a097caa3105a2a52096c6552849044e97d905880eb185c106405f8dd220d202ec74309ce1f0c4974059884621d201ac59b0fe61fbc062805d1fd600d407b8fa8806b1fbc02e859b018a167402c8ef111ce402c3f98feb0fd6409c2bd8067063e0a0c800871100be407401a82d51f9e0a7c4328ff6806b12ec0628fdd00ce01d47e78039006a13a446882af0b6e16f48a391431f6a3f0400481cb26e101d67f5829f1fee114c2318cda80bf3f7403287430b3a166c033828320023fac813845700ea13dc102811319b62d3c02f411380ce52447da82d506623f3c135803f053e238c3658ff727fe058c7e040759fd6115c03394911f6a3f743a1807505aa3f3c01f829f01261b2c7fb84630cb63f048b7849b1b7e11e46da40759fd6115c03394911f6a3f74032874300be00fc14f86cb1fee118c7e0916f0936337a02fcfdd00ce3f3c096800926b224ba02ec0590b3603142ce811300ba017c07b8ee126ca) (ReplayFast.packedGroup 6 0x1d5407e81091fd91d567a381031de51ce607580f11de51cde78480fd1f551c2610d8a3a8b7b1e9c3d5855f0a7a29ea1a1c83b038b0d0c0e285bd0e122b12388c1e70f011c264418b288b7b1a840e2887f0abf2b2c23984752a4e089c34786c314990d0e36d859d00ae0714553805709ee08cc361830513fd07160e28b470bda007400b81c508c6157c06f86fd0dde0fc43d08343208e16f443f8647948e033453b45bd949a033453d455f8db61a7c2cb86d70abe1b0c2de44fb948e086c50a41c5838a13ec2af85bd0bdb1b0c2d1c6a10dad157e02b840d09ed13ee238846f054a14420e2c471004211bc0e2851107d60f7c14585ed0d824d1a145c017003a1c5c14580df107213ec4ec8221147d13ee145855f138e28b4097815909f5157e41884fb02b605844de44fba1f6114e07b904486031d548e3428b88e211d4133c6c10c4d07161f581c50dee005c1f283df04ce0b441f89307043e110c99082b084cf015c4ff89d10042003c1f28a7d02920494180917315ae191440d90d4838b005c007809280af005c00784b700ae024c1338057038a0aa42298462838b071413383eb10ca0a2a169c445131d099e16981c50b460b4c0e282670d3a1904559426785a6099c36b83ab8d82268455b42678c8e099c2af84530dde015c37b82a905a6071425b847108de1da43e387f50fde0a8c14b886522aa46348d791fb23fa0b541d5830309f5191e2af8453038a11c4237886523d5157e0e2846f08e2157c43092208abf015c25b8017001e157c04945bd802e21b22afc471038a134c2de855f23f116f60e284d300ae11c40e590cb0b7a015c0e582d3038a0fac55983010b47191c55f455f90ca0712133c1c508e2157c13384bb09a61334926455f80ae07142d184cd08e211bc2af45a388e211bc2d1921d00ae0aa408791b88b470714238846f0982015c2afc2ab10ca504a229c2ab00ad0b4e0e2805708e20b4c15282ab08a612ec26984572391114e238846f08a6131c22b91b888a7115c8df433f8d860c1635186d6860311bc23a89a485a7071402b847108aa0a2c15482d308ae46ba169c28b055211bc25d845723590a2e237828b0976131c8f8428b88e211bc8fc84d323d5099e238846f04ce488426c921c84cf131c260922c838b015c23781c504ce157c15482ab0efe0c04229846f038a099c2af828b00ae0aac18082d3060a1bdc3808acb106a220455f86a127f90c1602b846f038a099c2af82a90556118a169c46f109a48f2145c46f038a099c2af84b70dee1bbc3b481c50972099c182926d00ae11bc2af829723360a8c39c82ab06020aa43bf800f003a1f1c3f4828b08a623fc16582d3202a1e4c0614305838a099c02b846f0abe0a5c25c919b0e860194151873905521dfc00b801d07560c64468913d21250c068f784b92401099e0e2805708de099c18082a3052e0aac2d1830523de463c904915b0756019446887c128621c2490543058b46015c18082ab05460aa413381c5001e11bc00e830500ca0cfc8bd91610fbe1c442298b4f0fde45f4a18876d11fe237c16582d713163f34a1a80c28e131fbc687433f8b46114c0e283050602099c25b86f70dde21343b487c70fde0cfc94588ff05960b4c3af901e867f0c0437786f7096e1da43f787c7038a0c142d180570546099c380846f05aa23fc947873711a21f0438443058b46015c180829705460aa413384b70dee1bbc00b846f003a464c8a091a105aa0eac3ef845311aa240c19f82fd0ed21fbc18280e120c11cde91c917d07564a2a384d175072a20da2d1c05706020aac14b82a9038a46cc8c480650b4623443e09175275e0e548ef870910b24772384c6f71d05168e237805706020aa48de82a3229e099c8ec892f04a20b2c3af8fe887570b54497431985aa0172180c5a304ce0eac18c909d0e12467c0e280570602475c3f983490e6e4a12180d28308de48d43e3830105960b5c80e875fa56a3962180c74309ce2384481830100ba0cfc8bc8453053e481a384c057051e03dc8eb45a388de071425e805707560c6483f85a30ebe464c14987088ebf11bc3af80f723791d7e23787f3069e0d2491c830714a1168e0e284bd08de015c1d5831920fe099c91b85a322c20b548de828f0fe60d248c992390e6f15c43af45a3853e1c221d5c31908de099c0e285a3097a41fc91b86fd0dee11bc3dd83ab2471168e18c8267038a42749418d0f250a0eae2b887cb15fd0c6618c83ab0b46343c94245a38756099c94187cb002e007406f800f096e005c02b80930632168c56281c507162a522d1c319096e11bc2388ec908e611d439b85a10b461a7c3c0c6c30d1d1cde1138a468757005c00e80e1038a12f418c846f0756343c91c43ab85fa099c23781c5097a48dc39b8319001e12dc00b8057012600743e4876d0756464c032826b11c2264c3da849b01be2c64386c44b26e90eae237923705260a3c144827123de46f48b08a9d05aa29846eb841f084a2b141e38a888633003c25b801700ae024c13381c508de007406f80e108960d241d584bd0ffe0d2418c886310aa21248f7923b247a0f8c49c43ab803a005c07081c507561cec3a19285063a467a1d5c2672506007400b8057075603841a491d708de48d417e80df0f8e003c25b8093038a1e0418e919f00ca09ac46f88e111a6240c3d291790e1a)) (q (ReplayFast.packedGroup 6 0x864939196801f00842de800f005100be836918b060e47a200bc4452865003e00b8351001e1f243ca93dd27be264420f93c10706118a00bc0210b7a005c017812e802f1abc3e48421002e1bf43778877130a1e82073c11b082100be46e8353004216f4014c88b0c8d005e014801727ba008432385bc805300844d24017804216f4017857f08de005c118922f08e2493c014802f0dee1c0407382ab07be3de441b84bf15c6058c04c40e788de005c118922f08e2493c014802f001e0074073829705223de48e884bf01fe4064063842108b6111427b40e7802e08c4237922f053601fc38c847324f611c49278029233a019407382a923a20c0ca1888df11a64fbc80c9415212e0c94a8440e788de005c118922f08e2493c01780e68537005c1188471249e11bc9178029005e0a8c073cf79097e039a118c6fd0dde1e845a380210b7a1bf437787a10f920fac097c881046100a637e86ef025e00a43d0412f802e00bc238846f249e48bc93984bd01cf2b3c52b800f003a030c9f14017805e00842de8473002e003c00e877b07ca1ff414d80571326039c1a380c30d964bf44e38445188d039e1f2812f0ef611cc07387dd27a1039e1f2802f08e61dec3fe829b025e00842de86ef001e11bc00e8af114c227fc07382d700fe09944138b0f08f2030c7fe43e58ef611cc1f28801005e20ea1f2c02f0dee1bbc1a98768825f1dec01784730ffa11cc93a846f245a25dc8e7812f13260a6e52b8acf0efa2b7a097c46f245a003c00e829b00fe0f9452c8531025d25de3bd86ef001e1f345788adf14c211e416a8b0f00fe209c132464791022ca21f2c00f003a0b64097c0c3202d039e16a87dd14c100be37e86ef01ce1e8421192b527be328c35383e5132e00ba073c76700530d4c014402f804216f400b801d138e11149df402988e6200a010c6a1038a00a436084730042016423a86470dee1bbc380883512ee04bc073802f07d60f944f186590ed21f52017c02107e2191c017846281cf008423a8647002e003c00e8e6927ba491c1a980e7018e3e923eac7d50fc21f3c94047d5a4f21f5494b4977884622fa388c4c309ba3d72017c6fd0dde2d1c1a689d90f4100a636c802187e21dec02c842308ea191c0e286ef0e021b3c968840908be4fac0e28021002e00a432f86530a0e06243888e6f136d00a600082a7002e003c27b802903a2024a014c47108de00a40179500907f0f845a34711845a086c4de464788424a844bb89cd038a1bbc38084750e22016436093eb189e110441f8b2915fe29dc3238a47163238f454e483f838a1c443678017003a11d406e8473107e260453d9075160920fe38886c108ea005c37781c50e0201649f58c4f08821b3c00e80dd0dee1c0441f8473025e4a0407c90aa939b071437787010886313c9f5805893031ea43d38a7092ef079496886c3038a1b3c36085bb084211cc37b8471002e1c0423783531006118c23082ab088220d49908767025e25dc91492531ee6134427b4977802e0074073847312ee47a485580fb250125de00b801d01ce25dc836909b1e1a451483149778ae225dc51d458d8892084a239c9e90b7a11cc3518d0f003a491c217855992520dca239c9e90b7a1634687859b13021e5c23784730d3e39642ac458d9a1e163437e86f708462f2c3e2458d93d216f4007801d06862aac4fd80c1015a273456581c50dee1c0423786550cb6197c55b88350a9a20b4802458588aa115c8d8434391060d0a2a6c54d154d15fe2bf8ae70b1a2b4a2bfc57f0b0a2b3a4ffc47108de16348e791bb097a47124f4c9ff140908c650d823113d128164478881159527fe37e86f70f8a39a468743e587ca45ca4f7c0cd066240e24f1ca15148e08644f14709a5da178420a421d843a1c244f749dd8caa07e441c49cd845a2732097c12f105e20c458e49d988e611bc72c89d18d5615624e3c235045227ba4d2c88b0b7906be0d790b0932711c42378993205612f44d0c4cb1ebd264e238846f243a24049264991885a23bc3ca8cff22e5263e3c992b493171d9c04949898bc2080a4bbc0cd14e11f263e492fc8b7b2c8c55f85bd141e4bf43e4830892731a6449ac81b259d240e357842f256a22ce49488b291df10b43ca8872912710b4449450382d6140a145c6ab051522ce3ca83728f6b1ed49c08f548b7b22cc1f585bc91c31e5465148d586a60c22459cb47061118463ca861090db0f9423147c9801e00749ee80c30f771e5495a438d883a0e323dad3890996135c8f547a58bfa44a2388c1e50d5e4b421c6c35d07b20e32384c21d146608bc4de45bd846a08b44ee428b88e611bc47741c58516071427dc59d0db50d0e1198a1a843b08744e6821913f50876111821d136d0a2e35080570efd071636d81c5068614242de828a88eb1a8423984750e210a2e36d83430b2e1a8400e86d70d86291c27d8227085e0dcc56284f3051516f636d83430b2e1a84007801d0dae1b0c2de80c3018210b427992ed05161e9438492c7263645ca3d2c221046e28ca384c9bd044e2732145d2ed0d421b5c36186c10dde008400b870108c2118c2208d9b032220a41bf828a8b7b007400b80df0dfa1bdc3dd86a10dde4bf43c087090b7a1e9c3d083f10abd1c263848a048f031e0477a80f11f591e0607e80eb1e151dfe2b584f68ebf14642c185fa8eab) (q (ReplayFast.packedGroup 6 0x23841b94243801a090c18440bfa56a02fa115c309073a08ac560439d91222214563424391162204592400d80361a84121842f001a491c2ac400d873a003200ad1e9236a479c42281cf23b50036121842f001a26f497e400d802a00341d242f1870a0fb2006c24325da10bc4c282d10cea110c22c82f1137a00343788a2104422702378c6ff0df21ef474e86f1120e41d440c46f1964a41d4580401584864bb42178015137a1bc476782f10e0621fc483c9e313bd1c0e524822113c91bc6121842f002a26f41d242f18de21c0c6c39066802b4bf4121400d8df21bc4006801505e2165c3b48093260924162da836c8e73173c8b6448786560d52178c6ff0de20fc41a687a084871a8437f87030036121c12189b7139a079c36189c90dae1b642cd85270d1e45b432d89b2848f1fac3fc83248487121c00fc0bf06a6091c121842305e2007a243c4870e7221fc524821b142d206643f8afa890f121c33ac1e71301121e1ce83a5958221fc563439d91062234592436f8ca61b6a124c1550c0109163558e8c8457222459240dd8d5e07f200fc86d003d023606e822b011a43ba115c3a3073a461a06ed1b7073a43ea00fc4870492110c22084450862005400f80dd143a28945248a2914420aec1ab8417120e061c4dc83c9045620bc122890506ee0484092841513d5091643489a7121e24741d28675132508ae222844114520f24524886906ae10c437c8703106e20bc75590fb123a065498a40dd8492110c2208445048a0054121801b10322a2c5318a9f14f2244411583eb01ba0334198904920ba41941cc903906de06fc81849118492110c5318441153e111400a801f030e27940ab8a79002a006c06e89ee9033121c1248443120e244440c8a4e9223241c00f82490882005422281870886006c06e86f90e0620dc48882211389244612280cd12220cc411089be9223417483683a32071241e37c86f1048a090c1f58b470ced2066220844314ce29941ab84311382055c1e4890712222062483c4410886299c1e48357082e241c1bb8121024a10544f849ff8f66035c5b344878492205c02c83fd090e21d435388811516206c5884487902e2a0440d8e81161111962cc84868493003412380150492006c211898508220004722877b08ca031a115c245048608aa4c0c445130127ee3fc86da93ef06ac78749e993d206b40db81b91e2527a64f48f5303563c624f4c1b5035242f24ecc9d913d206740d490b093d3276478c81951e49278e1108a4293b306b40db81a11e1d27263618015003650fc109844b01c126ce4d989c8939b08dc11689f6936708cc4d949b7936e28bc11989ea8e73290c10d8a108e6f1ce439b43a790660e9a4e3c1e30d7a265a4dec00d0036491c49480c2817f003400d80bf02d639c24dbc227043627da4d2c6970ebd265e28c947293270c0c43e4611868a18424c8c5970db526160f28247049210bc208498188464b8a4bbc3fd0771246e223832a874f0d5c1d348c18b02246a44bc0af015a2fc2435caaf1eb9214600880070181039e22286c317021c5c20681e708460fc4983845f05be039a427c161079620c421b92be8a8b126c2a240bd8f3e02f241dc44b26a1209e16293ce801f112c0074825904a35fc4418da4904b209c64186af104a4b1c1108b82904b4bb43578421104a3684950809705a24ad40f2883b1c52118241dc83b08c6209c641822107d62e0a41dc4431a224ad44128da105a235146d280a70ef60cb42798cd9082e0aec16e88e911ea0c2c6c9475f83c61d7a3eec4210d460b343ee92a0904f108454c8415104a36843ee82cc904b22046d2480194be002c36547dd8e2e1f4c20643f38d860fca007c6c326a2003c10947d9885221d21cec39d0732462a046d0fb073643a2043c08d010e008a3e9c09b0086003a3e4d2b107fa4ef23c3c6a10d8610bc95082cd28ba4d44109809b001d1df63a688770ede054a18fc71900564e5418f477180e64cc2382d39327191c060238741092e1bf6394887888ff1dc404f8526801f003c23f46f7801e21aa377c00f26891b8e007884e8cdf003c8714647801e225a0bec00f02f9035600780d48bf3003c66145e9801e1f622dec00f10a115fe00787d286e3003c1b842cf801e0b3a2afc00f0f0d153600785f88a07003c3714475801e5162239c00f284511c6007882488df003c98c445b801e4ec21f2c00f0cdd054e00781528757003c3824023801e008a1c1d32f0de6149a1a8c5df26a90d0e9618b87045a304a041c041092100ae015805501050c1e00792eb15090a2e14583071a6e1e9c69c43078f661eac70a428b9c1634bc3d48e08846300f403481bf012508762d5864d0bd1071600782f705e6026c9934163a6fa3c4c0ca8f228067003c0198e448237002ca0640579bda18d46f34029847e1c6401c92a8803b11240b983dd2839003e08d81c505160d0c0078231154e015c00e81630b7a195455b865b00521bdc238870108de2b2c41a821d105a1a842a68ec324520eac9684029801e00a214dc959128500a602b8029051700746c386a30cb645cc96e4231803a058c2de865f03890876007850310fe2b1200ec00f0052003ca9381c50d4211d42af92d1043a1b3c00e887f001e4f8200ec42f0d420074923828b06e5058e0078a04825f105446092ec8237003c014ca050b79) (ReplayFast.packedGroup 6 0x28445278a31143a19544e5864d156218c4a058a8f0c5a1aec564462d9422119c236846908d618b49a880cb0aea25343818957139918b6234846b0862112c5648a6b105e1ecc3164a4f943a19545088221139529362c18ad094930e8c8284a1d8d82168a508c8831422287250fc46d08d2287a508c88d1422263c4418b26948f206c2e44a119422220c5794a43808e25ea51fc5950b162b4251dc93d09c528e6a0293310dd2001c2494a3389260872517c077265d28464418a11145e0cfc50e4a2f844e292a007c42b130e02cc95080b7001d28761198a1890cf1244247800710cd2846233846d08d618c44418233143228bc58986971422292c11189e71b0e2a3440d85c3256a4bf44ad877b014e2872508c883145e08cc50c888d164e284429486c3163619b423386671b0e4af420a93f7151a2a8441c81cf07a220c48f94a2f9106196c11b89e6915b229445644e388ce11a404084e29423220c32a89e70c9a220c318866d08ce11a42358ae1162602042c78697045e138c50c893b14224ad2516c6bf124128a635d8af6944b123c969872910e1235e46b85c4944701b40494a218a660a6c2e144e18eba1382483c907092128463bd8a1092a70784458466d8cda16744a98a21164d254e44689528cdb1b6c4a9865f0cda220c4f3822f12a519b63368a211496264c50c4a219106254a50fc8a512c21802502c82d140a172250ec9450a75286e4aa85c2942f292c3ee8a1893bf1aec234846b0f4e3a2a4a9c95313be19b451886c3142b1a8436c49df8cda26a45258a3913be491c9ee8a1f146e26dc7348a22940b17fc4f5c95f12a9277e4d4866d10fe29124a9c66d0af6165c2ce86a113be0fc43bd89a9146e292c4a98a389353108c35084450e2e1b0c22f86d70392194c073495390d21aec4a981e11409254e33689530d76119c234846b142627ac3d386971351254e35d846708d211ac3ee898d148a029c3d389530a6d27ae33689ed140e1b0c4f1c6590dad277e336846908d62b245548aad158628c443486bb0f4e15cc4a689df0d361a5c4fc8ab10cb20cfa4efc94108ce11ac452853503c2029c97e89f8935314cc4a9d3db0ae519b64f1866d044e2b22336c6a11352278c58189df13221b6c36b8af30af61b044e0894d12a6088410d80cf12822334336460988da11a4416860893c727ac4f185970b3a21fc5774a11928214ca4f5c9a909f627aa507c46908d6160c2ba49eb8a521afc43486a11352078c234846b13d6283c5058575129a254c4a088a5119a1a6c34b8221044e284472b866c9423272c558939113f1283e0678a0b90fe2bf2502c46d08d61a6c056947293e311b423488330c1127be2ce891c93d727ac2c1858b15dd27ae572859315f9279634f931c93c726a436d49df8d7a1afc58149c188d211ac0678574935318c432986590cbe08844eb89d50d7211b423489c10bfe25844d486970d32274c4da842f13ce21fc49489e0939b27e434c81270b89085e2338ac900b2205c2e482170242147c50c49c988ce016440b85c90242147c50093dd1425271643f8b16938711b423481590c01270641689e6937f205c02c49a988da1a844ab84670b86205c40d87d9138519b623383f108461dec29b80a705a228244da918503f227d22e6c41d2745034e069832a8b93172433685cc921f243c06880cd1961243e69880cf18cd229e15e83ff06c20bcc473804500452296235846d116119ae336866b10f320b42ff47898f120eaa2a7c42f0d5e40da252c3cd079e0f2c5b943a180e626a218fc6a110f10bfe1a0828c805b1b0c0be821280571d0c38c802d063e00ac45388a5261a234c3e09385094a24bc129917505fe53342a78697082e0aec1ab83a1121d26f62a492d2937310bc99549b785760cc471249b3804605240a780b320bd1f4e21593bc801b00343e94087801a021a3bec00d0ef9003e006800e8fbb00343ee41c5801a071237bc00d0ded0fbe00683ee8cdf00343374647801a191a0bec00d02f9035600680d48bf300342fc45e9801a17a22dec00d0b790dc600683708abf00342af454d801a1532281c00d0a0511d6006847488e700342394471801a11c2237c00d08dd0b3e00682ce87cb00341f24153801a054a1d5c00d0755008e006802280c30184a3043b5876a21d24d3c5190c21266e0cd81b11e41264e3619294930b1a8c48547f78fee4ad24c0c429105124e62cd86d884b7096c6eb46ab8d5621e2496c8030ede201248ec65327f9120e241821292231bec3d04801838e2002487c5a70d6a14644914907800e4cc2480c09f0a86457a473c34525c12396217935291671c7438d88709123173c34748198bbe1d02352c00b000e06320cbd0bd032e3d4a232c6a508c91fb609589388f1b13245574787899e2402381c9850f0d087634e821c84ab0dd412a46ff8d7e4f222bfc4070afd151e4128c0e88ff151c23f42c18f1a0b0237cc4f111cd1bc65c087ec8ddf18e49db46758846325a2fdc557133509860f185fa82830504130404da5a601321f7c4270ddd0b6e1f782da8c231ad44724559887a33ba1cec48d263d08ae22090a8817f0fa4496401f9d12037200dc77b2569003600d800d003e0e7497e80bf04560f1e21786af11650e961e3835720990e76006801f141608ec8a84243885a184200fc01b0486007c9ee84230d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ca2c3d3dd15c915ce505853d0d6e14dc251846908d6161c4aa894b0aea15cc06587a7081a270452245878a7a19ac0f886970d6e14dc251846908d6161c4b288a10ae61e9c4e4466b83e21a5c33686310c661b6c4fe8d591599161e29e84690cd514f64348537094607c410b84670b0e282429e86a30fba513451e81210d221a5c5758d5900b22bdc36d89c1102e18c44a689570b911a4610b84a30fba28f40f18537114a25344e08af68b0f21a429b84a303e2085c234846b03c21a642c388a5129a2bdc2ba857301961e8c3d387b3162e29cc2218bcb06964ae22c3c217145114de29b81f10d321a5c251866d0b0e27f449c93dd1401161e2518059102e108c2bd85370d221b6c318858703e21a5c10b866d08ce11a4a2681210b9225544af86ef0cd62baa377c929147e2b742c48afc8b0f14dc0f886990d2e19b45798a19131e28fc59345378af6085c33686db0c6214dc56c8ae10d421b643618609146914de25185371606161c2be8b2727ba2bca29bc57b0d421b6436186b10db618c40f885b7042e19b429b86670bfe1bbc0f089d28ddf27b4304c1e313a517fe25181f108ce11b4234944d084204840fc85c512aa257c27185ff03c620cc51545378946085c57b85870afa2c5c9ee8aea894707c410b8a110cda11b4234846b154a2ad431984a313962b2443486b70a6e28c436187f1151e20cc2ff89610c1215ec4c986d913f21a444a9460994222ab45088ac9042e2ad425189cb0a6e28c43f88a8f03e219b4552863308da11a435b88330bfe227c4d6816712ca228423585750f66032c41d8a6a8a6f29445088aad042e2ad4564866d154a11b423580cf0ddd138e236846b10d21adc49044a383e2085c5088ab50cda2a9431984a312ca24f452884e28947085c5088ab515921adc0f8866d154a18cc236846913861804518815502b61b0c25141f183e2284456481f10a6e182450c866d15c2085c58d869d045a279c32d8639251a15ac41c8aa114962c0c41881610a8a083489548ad88da11a4456460983e22c4a29bc1f10a6e2c4c1bf86a303da19b438486d70db6285c4f38ae10d6215ec31d89c31476259229bc1f103e7085c58d41f1842e07cc304891703e22c1c51e821706fe08844eb41f183e6245c16880a703e214f4336846708da11a449d8ad5105a18e42ff896110fe250458683f1131e1dec5748af50afa14da49dc2d10e121b6c6ac86db0cda0fc4744821708ce11a441685a1248e1fe472d93072662110441c9228922f18240f881f30a7a085c336846d08d2281c4fe8a0913da18e441685ff12d2245c211937313e6213c45f89f48c1307c40f982170fba281c1c080e683e707c45088ab113f228440f98a310e120cfa0f9c21714222ad435b846d08d219b45528639105a17fc4b0894108ce21fc56181f3256a491c554877b14a6163c05785368a7b085c35b86bf14121f7451e44a38b1a2a3a0f8ca110a7a24ec0f88ab1155207cc5188a11070208b44e541f38d6e11b4234882d142219b455286390bfe227c4d6869d087e21f443f87a31586166c4948793080221c43fe93cf0ec20f920f8c1f1127620b435b853d08da11a425186390bfe227c4d681f3146e10fc43e887f15de39a453787b315c9128e336853d159a07ce0f8893b105a1adc336846d08d24f740f9928d09ee18e42ff8969122e21fc5868a4515364dcc4278a8683e721fc522821913c107c649d882d0a7a078410b871702aa18242f680e7088a1c5c23384a303e607c432d81c315d23edc863855507e124ee10b853d15d6085c5088ab527ba2712458c441134514f60f0869b142625ac4ea8a1d0a7a085c0f0869b14262874583869d0d8624ec36b453d842e19b456c869b03c221a4236846908d628f435f88b115ee25342be85750ae6032c06b87a30a7a29ca50eca130cda274c304863902aa1c5c27b49d5842e19b452d89d514a9284e10b8a110cda2a9455a89d58c72274a4b5c9d50bda25aa304c86908da11ac35b94ab0c1125ae058869b03c219b44b589d30c7213da4b5c69b03c221a410b866d08ce11b42358ad9147a1afc4b5894515ee15f429a49d58d36078410b86311276274c5838a3d0cb608644eb49d390d211b4234846b0d6e20b4a56493b8c621a6c0f0871702aa24ec4dfc8690d6e287a49dc217160e196c07349399426161c501462d8d824a5214dc6970a6a0a6c2e242178c5a287432a864d0c62119c10b8939149e275457489d309c624ec4ab89bf0d420164500944d102e04842e449d5949e24e43168a1d0caa19343188467149a2754271893b1282295c50382d1014e14dc3bd83f094af119c23580ad0d3614d2526c9391499293e49c8217143a19343368acd15aa293634b862d143a18c4233846d08d60fc402c877b102e288249cc66d042e24e45268acc9273085c2c7858915c9085e50e864d042e24e4586887f162524e634f84e18d8224e210bc217137e256c49e82170c5a287432a86310cda4f74116846708d2273c4f0859509c126fe34c862d143a18c4233846d136b26fc2e14217949e14a43168a1d0caa18c4508866d136a27f452b84e31276255c4e4887f042d295e3368a4f13fa16245014a4f8d3e1b046ac86d893831af44e0462d942219b45528a4f0c592946508866d154a293e2c48aac8c5b28443168aac939b26f4a8d88708c5b) (ReplayFast.packedGroup 6 0x111421180e70042168a0fac69f0b3651d205ec2bd068202f20f8c42d02d6123c969872910e5007e394848e8037007c11a801a83af108c337413d858605f200fc1f1003e2af44418b20803f07c4590801b003e1a6c1248aec803f07c4590886900360784236846b003e248448f88a5117a26c448a894d12c204f44ed8203162a086c520844515f2277c58f801714ba106c05581f502423274541883f152e10e4419816706ae27c445687a30f66248c0aa863114ea0ae40eb834b06460f14489420383e2006c09e89db0716086c520413d845a006a00fc1f104062c8200dc1f1027a2c8409e81f1141a006c00f8a41085e0ba40ff89db0c7a0a6c58a42e983e204f450692ed256a1c8c00f8a41003618c458586450c6a276c58a929b281620a473c880d27f5007e0f8813d0442276c506801b256a0ba456d86390c822c54585850b027e007a174c1f1027a28349768817256a10bc357822113b6006c233846911062af41bf92c716164bf420a81f90c6a1d040908131152e39e458a82e9105e125491484a901710ba6233846d05d2078c236846b10d228b2173c08b06d6021401142258bee48a209ec22511020ddc09e801a822f152c0f940ef885e03bc173811701b902e605a80b900450fde38e871b11c90dde00d8881272219244f342d3808e4f2a09ec63f1625040636285ab0d52079410887c9294611d2077c04b290a46ac472401b80362204080401b820203bc00d81f1162a04f44ed82d3157a089c520817525fa026c4438903163d0b4e0f880ef0202006c58a81f1027a276c1c58a410d7e078c1bf8869082a048416993dd061104f60f8813d046e2af209ec1f1027a088452042d383e2119c236846b1616125446b4249a7ba092214dc883027a2af2101c6bb15f1045e3a088e4820307c4590888f0202045c564413d8d8a0b4c22292fd082a00341094117822e08e44f34117871608a452541019636006e00d80ef83e20894506401b81de0fdc080801b2722125200dc1f115da11b4234801b1296257c57c86b5141e180406580cf01a2055452092c114e9006e357846708d624fc4aa81170406006a08bc1f108ce11b4090813f0b8a2c2a080c0ef07ee040420a86b308ce11b42348121027e125457485c512aa257c3008155047608a45548a37209e26e4a25410181de1acc233846d08d211ac2c88695082a048409f813d25fa029c29a829b127e250c4a28a7f12be2424080811723ca4bb440b884d06ed080e0f880a7015e080c2158a5c892f0354107449583e21254585869715d91256349869515d1006e00d853a8867112c2de820e87ef03bc0f8898f0612263c35983f7111e222c56143f7931e4ad4233837f082a4bf46ac81210aaa10cc24a83f711162c3224ac6cd1d7110ce3668eb487ef119c236846b0d26235a077c0ef13ce07c444089da81df08e4077422591022862077c0ef03e22834585822516410e362379312844b07c435b846d08d22be411289ad113e21e2112c6b7105a07c41128433087a2af453a8e69049321fc58f4225882a10bc35481f108ce11a443e87a70e124bb443b8b1f103a179c239921f0ea648f2077c1f1044a0e3450680ef0d6e16dc233846d08d21abc21781f325424bf409087410d56205c50241f3885e1abc38080dd0096016c24b872511c903be0f881f3071a290450682250b6e17c423380ef094609247b084950d2e2bb41fb9107046e056c0cf8abd152e0f7c8f744958d6e21a4233846d09c6287c4aa81950b8909262f885b704910fde2178415092a0fdc0be8052894707c423384691d763ac471584f50cc503be1c681f108d211ac0ce810b01e203bc57c438d91020892124c1f10cc908960f882391641085e0948a4683e71ae44e1896112ae07c42338225141a105409092ed102e17220f8c21704922c6c0f9838d049214dc25181f10cda11a42358ae11432285c2108b03019e176c0778aa102b207e44f3429b88ce11b4235829a83e709240f8866d03e618cc570438d871a07ce12481f2871b09241c686b90a6614f42b9815913cd15ce2518249071a14cc35c853d02c24a34550453d83e21a64251846708da11a4300896112ae26d2299c63503e10e360f8866d0a6628d431a838c8a6707c4124863314960e361248537094607c4234846b081a1c5c065815501de2c0a124c4a303e2119c23688690a7a1adc12481e10d32138c4aa85330ae618cc4df88ad0b8a170c0aa8833024204ac40b871714560e3451345738d6e21a44528961094607c43368a350e2e05544df89f10c6e2a443f889ce8a6719b410284f7049214f40f8869903c218cc4e942498a7a1adc0f8866d0ae614cc4fe8a030c66182433689fd094611ac4f68249081a259406588a10c2114ce299869f0ae614f435b8537094607c4336846708da1f74a2681210af228d431985ff0b8a26ec51d895a8af3128c299869f289a04842b9853d03e219b4233846d03c6138c4aa85790b8914ce2b985328493128c0f8866d08da11a44fe89ed0c66092438b45338a7a14dc0f8866d0d4214cc2bcc6310c661dfa299c4a300b2205c1f8877b0d6e07c4233846d08d211ac2e1895512b6257c27189450c02078c29981550e2e28da2b9c53d0cd607c434b86b7094611a423585730f8e161c3488a010fba16ec4e48a3714de255406b87b3129615e2348c4a327ba)) (q (ReplayFast.packedGroup 6 0x20bc5be493d927a348419d8cc8927b0cdc1988ce692771ea46e24939a6da348a491c8811b8d0b1e29282c6923f0cf419a8339199d245e31b8a2280930994024804501b91cbe357945d277a396c0494637807618da12fc25f0e5e010415848c1855e0ad401f809280670af4019440380022304201491387f24a1a488c3f70ed123be95a86af11dd2426440888b178123ce4458cc691df0ed430848db8ec60eaa13ec84b0a39092673b88ee806709f412480330821235e0008e4b11831deca8b424986c609fc12448b58f4e2da2456c67b288114ce29982f6914b1bb497a489ba0e246c40798f50827304e42bb406d8b56226c03680929137010401e85ea80db01a403689748dab50bc36a874905691b5615a86d50559226622d81c48e7b2264066873c913332cc0688c6890f30df4782878d1e011bde6d186f690e701c403382b48def111436281e704261bdc0518612907f07a446d480f90a229b2403c803125a1f123d6c0cd01a22d2a2eccbbd0bb2053a3bfc0230aee029239ec0cf1a6514d63b185348e77137c2698f5e8e57223c440888b1bb51c866bc8d7508f235ca377c7210dde322a390c0cf01a2317237fc425259501362478729009918962d5862500ee50b2377c0cd1a311b9e20387568aeb10b433e85b110ea15d443b46d58e421da235dc42b25411ace3c58695861e2392349c335067a2db2348c7750cd7028c29344a58d2212943354691894a1a4212bc257069e4a9a348c3d507a22dc2335cb7d07a63502324c67d116919063bc83aa88eb40ac3c389a1243902de05980b708e916a615e83410b510db636280d906da16f231bc03d01b917260a78023016603722dbc01906db16cc1b645a9885625ba2bbc0b30c6d15d63cd882886c30d847514533880e2e0422d417f8d8a112c958821302fe16f20bcc65702f113964408bd888d7195c01180871bd50d2e11d823911022e52172c073004509be11d823500a7220461040518036014476d92ed00361abc651872300a20dfc9638829280e263410f8423082a04c4029826f069631e46ac80b90cda4bcc32f81cf039a1da422f82b3088601c4235828b09ca0b921a5c01b11fa01420ebc6ed122101462ba801b27ba1abc4708423131a1054976945d2796328c3c28e5b26c226e4734805306a62d1c6cd89791d5e075c3b0834b0a661b6c235859d14da4cc428e84f70f1a0144780457580a615d41108bb910fe2eea2baccbf10fe3302137c26f061114ce5db8221197913960858f0a895f004c003814e85cb0a2c072909884df222c4408e1480a73aa400dc0530036172460d821b191d006e02984af082a4bf409080a705ca1924481898f256a4bb404a809b013a1dec40b92ad0036089c11b8c53195e329c5a68d87272231bc65a86970e7a250c4a4890911e60e941978c7f18c6018e1a4828c80374ad43c2878f0ef610bc976945d131e4f2c97e80a703ca1a846478dc11b6e078c1108583019e1af428c8b8f1b0e4e446e486970e7a24fc462894b0aee15d439d9407105237541378153100e0ed443486ff0f5a111ca3980630bfe16a4842801b20b50dde9768c7925690b9602984af248e0b94113888d197d0b9629984ae80a712bc35086c305ca014c27287f106ee168c9f886d90702166c0628523139a16dc119866a8b6f20e46db8dad1b9217fc23c900486ef014c2db864080a74bf402980b5120612bc172866306ee10bc016883906aa0a2c07291e90bce22342ff4053895e0b943318377085e00b420a869113720d5414580e5287e41ac02980f11e910b96257924705ca14cc2dbc233111a310a299d2470c8113962728233046e2ce2272cc1b045a2e3a172c4af248e10b436186a10cc600b42db88390516039417286d90dae13cc28291e910924782172c4af0cc6491c20a842d005a039414585b725fa4a9436186a10b421b542998d8305ca17843338d87039e070c0e69407287e4aec27282b28a6720e48f491d30bce164c2994691a48e0cfc09784151372070ca1f466d9ab21b6a324c6410c92220c70a466b91063112331c44b0e05192644686419ba621fc6ea44af895e37444418e128c7f10441b392ec895f223c4408dd4858312bc121872b057a079c2258ea30532203c2a682c1075518de05b80228c231e6c3c583aa8c131eac4604601865a23722ffcdd5105e35ea2e2c44718d90dde1bb85c48bcf38544178d9c8b9308cc1138bd28b8b332c19a8ce28b87112c15e842b0a76120c21985bd01aa3264958448382da04c424145b78b6e347419e8d368b6f0cd419b8dd28b2321449da45878ad6249c23145798cbe27922b9c41f069a3a3a2aec3fd113115564c9853d8cbe1682173c76306920b9ca3c453b885638ba271c3eb11e1128e25184e28a6f4ca46224535869e3a7a235c46b18c6034465742e985d23302299ce01105e362a291c523015e02b45f5452399f202ac61840e7879e4402007c6a3001d00a607394088037006c014400580360012271c01b0dcd128e00d889a892b20bc6c8446d8a2e1572235c0cd019e34ba234c6e122b24d0a233c4270059106e2de852286ef0ce48d1434b845208e45a642e9905e31fa097c6c30b464fc409742b9889620ec109816d0b7900b635182cd2542010c224802d01364d4214dc415001a4bf2124c55f114d080e35788e081cf002c2da40218d86) (q (ReplayFast.packedGroup 6 0x131c7b448e7a4ca3dd2457c04b09250e7e08a939e82cf22bc1cf8166919742dc4cd90ad034a3c42461c74d07551e6e3cd882311c90ee6203840b07c60ee2183c3ab060e41ca457c6b711cd191e323841490f320b42ac481b8e9e4cba3f6c3ff12ed11b634c83b30fda169c053895508da24821d3c6b7074e20cc0ad88ae8f7b1ef40da819f1e511ef67ac819d21fd0de6095881b06f21fb22c0c7ed12ba1602397c0d70f56461446593e88def111c4d14049885e1abc4d580488d0f38649b791848bb3501c9cd4581883239f21d9c4ad11861fb21bbc6970d0d0b8e35792c727220dda09ccce501623072097c581025e0ecc1718139087310343608e690d421bda171c2e302710ece09c86c10bb20ecc5a4821b0e5e2cd21d9c7bd0bb210e4734924707651ef609c85d90d821cbe35182d10a3e0c1436c8043248e0fc402c93610ff225e423145d98bb22cf443f872e85c71b0450a82e30b451cbe21c85d98d4604e4360830506671b64171c6530b4104e6010813905c60ccc5d18b490436033c2ec8b348667008439781391cd2491c1d983328f5b1eb45b480cf16851cbe09c924702720b441718e5b0fba108416883f100b21c244fd85d905a61b6c07b859d0fea29b427b933109d117662dd87dd01c61084168924707e201643848e5b05a61b6c2ce87f514da13dc998887885c717641718b35043600845a445d982720b8c1998e69248e00841d9c3b3043628421d9c953165d0cde28c87b30e5d0cce010843885c704e4168924726c23abc13fcd9b168d04e609c827f175104e601082e30272176213dc87f167904e602c881d00420fc4168870900a21b6c19984f31332184409c930701ca038c2208839076609ec19b433380a20b4402c83f10e460084350842306e6357404e89f3066622fc1d9c87f07650b8e01082e30bb32cf443f8439967e086c5a942e380a2147c168802100b20fc448d84f313321e2c17184630872366c41c85d9280e12bc3de9321066e21fc5a88bb316da26945d6433797822e145b78831066e00ba48dc2d100b20fc439186a108460dcc3d0809d0ede27cc199887f16be27d45b6433386662f02397c6970ad321a441685a70ad221f2199ca0f16c20ccc5b743b396a22eb45b689ff170509fe43f8ba6825f16044ef812f248e09fc5ca8b570766280c062940b171202bc36089410d42168c9f883fb0db22e2c5c38b8d139a26dc23c900516ca18643e143b384fe2cac35189ef0d821a8c2d1842f28ba4bf420a92b525da1cbc36c93610ff21fd49568979056d09fe9238b8916ae02bc5ca801b0d6e1a845c589b716ca09fc3618a03089620ec2d193f10db2031401a8213019618c45c3807502aa126c4d3900f129e21ec44f860684ff2e545c48b57136e2d942c1801b16562d140f2842f25fa4ad448189b9019e4d8472d809d105a06241d9909b208a1fac0b0827f16f90ece3be88390766246a097c9df025e1602501c6c3248e2812097ca0311061b0c0f38a170d42491c0974a039106280a50fc82f08f247ca50ec697259d286635a8d2a942f08cc59f4a03844e2d4a500c22717290cce1998bae8b032804501844506122e947348b6b28661602501ca010dba0c245d28e6904062dac2c0cb5d14062efa199c5810d7a0cca4fcc6c3081a1a844fc4a13888a2cca508cb41168626dc5a549fba56a1c244fd4a0f8fba2d4a506c40105860dca505ccc52831282640f847293c32784a024a0788e621da502c6a303ca04be19f812f12064bf44dc809f0c260842501c9b7175528065c88883177d27f6361840d13f3008437bc6f70dad27d64db8bac93e7110c230845f0f7e33ca4efc9df178227c64418b9293db48b493584d51eed279e216879b04b527863b8874e86c30af42238360916b278445a8b6e90d74dfc1be886a93cb2cc45c6812b16e51d3e3a7942f064927863d587a9175d277e446887f1729276e19b869316c9275e0678bac93ab1ea445a49d39dba008a4e7c15b02b231ea4e5c9cb17fa04a461749cb824a049c6af488b9102222a4e4cd77093635ca4cac15b02b231da473c15b1066258a457d30b12c50d1669189391a4d00ce1a284490856079c15e8032914f0b0c4d94791885e0a344df82c50cdd04f609e871485b70b6c457403380664d5c3c8855f0a9a2652019c345057a112421581e511ce0bcc059803308220c8406d88a68c07056c4188602938b51747f38414938720c464249c182b605644168c8493631a444d885268e4b1c9439493de84ff10bc357837305864bf49b081e5088e4b9c4d9935704fe3abc9768473058e0f924dfc3490f7239224ddc881111e33a24dac271056526ce22393a2907f20fc4d949b1858a0c8a4d1c271283e0a324d0c47921bd26364478dc686670ccc15d843b0a321eac64d48f3910223ca21cc415084207942208439107e3aba4b7c88116dd25ae11a8b3e92cb08d4596495b847222041148b529117222c6b84953965a25364db8b3684570d4c115493d815e4c0248fc33118ad1dfe05680af17b5173661d8bf70f66312a2bacc610f4e31a210bc643042d116e22d877e894716ac2ba447d923e24f209cc42b027110e622085cc874f10e41d342ff857a0bfa1d3c15b074d11c6214847110e9085e23c821688f711f423d84a2929711e483e49499102348a4a2c1271a9d250e4408c949283) (ReplayFast.packedGroup 6 0x149c34785b5101a4bb2017c41b00a602542278609066a0da42f886af085e10549c892fd131e224c97692b50e021efc72d830f280e4f5c3e2815326420cbc73d802f0fee1fe438281cd054a024490791f3242a134c02b441b812a0dde304805306d20794357842f27224bf44c7889312064bb495a80a7013a501c3bd8473076a11143088dc286b7155419f432f80a6316a04ac32f08360252197c47b06b602544c7924727224bf495a80a70ef6220c1138cad1966315c65d85190b060ddc197447b86b6025402982270f76263c62a8ca925da4ad405788170ef60cbc476895900a64e4420a85b7196d106e441822718d10d6e04a8883012a089c0afc88d198d025604a8edb02bd0d660678538868b0584419904482bf02541a2815f0c120ca6356944d251a356433680e3039a17c441c882d0e09057e04a88fd05c502561a28095131e057a16dc8eb05b5057e952847d06aa038c072826f0dde41aa04ac34506524e4497e841503e6029c0908095248e26e497692b502be322462e8c4d136e322a0afc77b10d21bbc1ac83690be2501c9cd815e86b3345c68d8d190b4e1a5c2c189c682bf057c6da8cdd105a0b761988209857615620afc15f19c226dc6df415f83c61adc43485a70d2e1d7c66f882d126a0cc4842841b12d90256029841502424bf405386af0d6e21a455c8c911b72347c6e581e3087e03342d3869725da4ad44818893102e1dec04a8ce5082e0cc415d914d05ba0d6c1ac88e911da231447a892112b208244a4851b0b96057c3d8847a86530ca4304444d90fe324a194d39125fa4ad41b4821f20aa410497682e3280e0b3c2ba832908991a368ef81cf236d0d161a2868d26121ab4a26837f06d217c49ee860900b24a346ac866d02ba038c39e865f1072501ca0289a10d92162c2c48df48d9338342ca8de48d1b014c1a2842f1bb20b3495280b512061cac64a8d23019a376c1aa80e301ca180c83544e5819a1a1a1a2c3451db61392340c5390d0e363a29cc5a70b061a5c4e389a11cc2167444544e5a56a4bb41bf836911fa31e21a2d2b50ef613943dd8dc727224bf40538dcf1b7a33a42c185190d2e105c29c8681068918460298db91a3e372c67285830a321a5c20b833105761a32272cdc727221392304c053061116de0908a1c89cb038c35a8c951a46373c6de8ddb0e7a03940f186030b4e1a5c28c86091cda4cfa271c0531b8509be49d826e86970f94829426f9a421e9c68c42398c22375a114c229178908d608c814e845303445e74053845209bc11c80530b6e4a6c11a84e484df08a411c8053127d08e636482390bf208e4484842304723b1c222822911e508ee2118c9e847308e41a5823904de1b341b4823b04521abc21792ed256a240c9c892fd1126501c187809b1376054c4a1816d02ea4f5c271801b11120cc449980d112d908e6137822904723b6c754894e84df09bc11c8881129a23f411a89b4929b1b2436e801712c92206734898d047208d4440896b166a25345974881846a08a4440842317b20fac8cb498da7ba09ba491d2b319b923061fa8873118122264c68889124514de5018536936b22045f849a1a13640fc2fe908692ef0144621496da0da1fe484d495b87fe4e724a2c81d08e524fe4408c74927327944778944926720b44188d8091e3035410848ef824a04a460c488b88f213da3b9c519143224fc4d046958ee61a52295c88b0a56319a301c93b12ed106631e860286f310641bc473b8f8e276a2bac42b0ae91cae66889388e4b1a64689465d8d6e377231fc6310e7517e6395893286c307a41b0455b8ab6342a2dbc36912b50db60f3836c805712fc015457583ca23ba2b7c1e90b6d13e627c89cc810f021c95b80228a57222c2ba4435a7ba1c9424742d78a56483416b84348a5745ec2b791d8890723c40ee4433a80e239220dc9590a5625b20e9c3e3136905460ed81d30cba0542027c549009d05b608f844b03ce105435785f9085e04c41b982c30c7d047e825811f02da106c06a411f889610cc109813109061a0c08f4a0f87c64a72502c88317e1280e4168831182116061ab83cb0b01270e41689c293f715fc3bc496b847225aa49ec93d259a31424fac06f1ca1229e0f588a690d709cc1594437887e10dc5c2478da71e3b4a1bed37f10d60df43c68a9293e7131492a42c5858a0c9a4f7c6af023a23924d1d23d0bfa441a4adc05312b525be06b8686929f22045a941af835e3c924a4c33127d1222e44587b30f56331a445c88b196523c600681da91171ea4658455b9116156c029929b045208d45e2488f849e2e7a445c8811a19221674d89a28ab708e44b744e3911e2522029c4e300a6223c4458017129d138e4f7805311e2156c44784e31aaa22146ab48f180a623c411a8881180d23c64f789f3084223c4494841513720704a2549f380a6223c4a749ef80a608e44408b7a929f22046ab455b8ab622144a7455b846a301215ac55b056926ae6d19418934f01c499149a38142008a49dc7b3127517fe41685fe80a7268c44782351c3e4a6c02949a5a5de25824d1ca130695257615d833112b9266e4188d9492ef1eac6e3495d90661562484c2391211254e01d93e4929f08d460348e78e76239a08fc3ff023d002e0058007032125067ab81a9217d1cee4a0873b13d9250626684d909b63d8a48dcf7725aa)))) (q (q (ReplayFast.packedGroup 6 0x17e2077c1172722105400a805125da4ad439180ef039a06fc1ac40ef80a60054028813b25da4e44a03811701de4bf402485f9131e26e472d859f265e072c73d81d308aa05d40f641cb8f6a0ae208bd2fd082a04c49c8813b085e1abc00a80510cae4bb495a9407061e1c8c3a08153105205e42d880b927f626e41718117039614543fc841b044e014c70e441b80a632446e1851d019e218442590a6822f0054028809125fa517420a813108d6027c32b93910d5e07940ed86210a26045c2884413a56a4bb421786af027600540288e890a16501c1878911074b054c4c7862b1cb64cba1bbc54b0dc10d6e473863f06b627b4268923486b713749a74359a80e20a440584b10c550b0e02982c31b5d0ca602987d0859f3cec8d684d123610b0e0298dcb1bb235f450f8db88573014c6d781f380a6220c6f941ed80a6372c68f8c911b5e36e4066858f129505de44d80fb021a3bf209fc70b075504ee00a8051011a047e32a86c106090236357802b80a6023200ad29b002a00ac09d81ed02ee005408f813f08f6089c0f6c13f02ee263c0f64177858604fc1678cd31a9602bc00a802b057217c43319391082a4bf40f989b918d6353c0988e5b02ee4ad40af8d4d266220e40c8877b06b10b3e015924705730ae4161c13f005600543318554857304fc0f6c55b1aad075e36182b8827f005409f8421193d05b642a928882bf197c27d413f80561a8c2f882c302be04fc32d931b24fe0e0436d86d70d0617ac9fc854b0e52011c72d93610926064427e81d482bf00540af83490056057c2f882c310720054331841525fa4bb495a898f248e048409880a702da205ca03877b0e8226e472d86b103224c5c0eb882d110607b464583290b3a1b3c2a284f683db20b40f6834502c203dc87d41ed9aee35e41ac8d7483af17c441c81d7082607b465d8c8518ae32cc65685a710620e9419c86970a32228c7558ead0cf107b62f8883906b636546cc80cf0d01075e64a8d811b9e371c067868682bf0b0c015801503ae4bf497692b5280e087c20a813125da4bf40af82e30cda02e432f92a325760734435415fa5da4ad43918415026251740f682cf06820214139867705620f144bc81c112221b6c277807b0196057c43f88830a8e231c649415f86ee231c0af8c9486ef20944468d80858700540158177888e1a8c0f2842f27221054a2e92ed256a04c4391882906c64d5c15e82c3141a008c33692a302ed0d6e1ab83cb19e2213a09dc51f026204ec221837f0b760fc402c8c4f133231e44bc866c83ff204c3dc883483af047c1ad41719106331a015c0150056014c21785f1061207fc97e86c702db1abc0f292ed256a501c23f851a819309c4739408d91260c22015c5c302d900560468d87002a00ac0b8837f1a121f7462c928d1a0603243434171802a02346c3802b1a0a220c68640c9819e341a015c08d005600547ca8d870fba0dfc06481711db6075a194c6db039a1c120ebc08d00b20fc41bf87dd1b0e0ca463c417191fa00aa064cc751ad213946a3402b8aba0ddc19a802b0be202343f880151072361c20a93910a724bf40248355019220b420d809b137203840eb806700e20ab2064cd691a8e18d441883cd0d1900ae2ae8335011a0b3c1bb853b0d86261c05988f100e2019c039817100264c6c952842b0be21fc400a88390d46361c0f281930a721acc0f980c90a4e1a3c2da880d063e360c177857510d220b47a5918b2396470c7559153005643ea2bacd471ae2359441887ab23d115760468377002a361c6ab85390ab721fc6aa4377811a361c00a83770aab089c23dc88318e90dde6c38c6b1aae0334416837719a60cc415d85591a990dde6c393911a9e31ac21d86b903c64a946a583371a99023600a808d2536156a046c053002a02342aa85f11c360cbc23d844506ee2354974437780a635bc35b8d6301a20dda23dc01508f5155602993d7257a032c33d86b1258e35bc6b1882d087a0dde3d9887d135e23e445089491a76358466a408d802a1554046929b06ed155600a8f9508f7025494d80531cfd0236029808d06fe4a6c6b3408d812a4a6c046443380a61f9a1bbc0531a861394638409580a64a6c6a9408d80a642d202bd43f04260ff43df402f8d461b0c9a1855d2541005604a802f0fba00541b4853900ae220c4468d3e80af348c43f8d20805f014c00a80951a7a220c1bb4015805e11ec19a80950fe217c441c87dd0d860da40f6841527224bf4a2e85390262015c9528579017202d4072835501de05c4478807100e6019c0eb808d110600520ebd2fd082a04c405c945d0d8602d4478806700e24a9402485792722073c15891771222154421940158be220e41b480151b12501c95d84e880af025420a813106d214e497e9391085e1a8c36185f103ca015c4dc8373287e027c34789ef03ae16d200ac5471b2a0f443d5801488f700bc04a836908f614e635186c303ca4e4497e945d248e264c97687652569146e9bb847288f7025401787f10fba24cc2f888390d860da40c9841527224bf4a2e847b026202d4952857901720354478804906aa11f407790fb00e201cc033915323863aac756918b239600ac7a5447b812a1fc42f888390fba24cc20a805706aa11f44dc841ba87e41b40df80f11e95015e20a813125fa4e4435185f10d860da40f286b30166) (ReplayFast.packedGroup 6 0x5433a8d371ab2242a0d8c16326fa27da0d7c1b1035e06ec0d98f0e83633c8c87e81b1215d0b6e44b80ab186d0b360ac815b190507b621086af10ea147c166804326c23abc4bc80150dae1b04028413d86a6118204ac941036a06ac78e401d88aa04f427e801d0afe025405fc2cf017e0e9414c86091cce13ec4db84e2812b04f427e8299003a15fc2ad80bf074a025441786090e1a20e429d801506d602ac431886526e6399c06290290cc2409204ac369012a044a00ec609027a13f41e281ed003a044c141c44704e20d240b98ea107ea0ee41b180d918da0b9c2a6401d827a13f414c81ed003a11ac3048283014e044a141c2cf087a0dac0f08869074a0ca405582bb05b623dc18584e2803b044c05f93d7003a24c41d280cb10560b3c194827d8576156427141ed823e0da404a413d878a064c2ba83d507a611ac1ae829926d24f0c0cf81ab03ca24dc2138433089225cca0585e90a7613ec32e869712c2255c2e3881701ce04f417d40e791ca10bc82b92fc81af18c42148875102e21dc3bd833301ae37146e68dbb1ba61a5c28c85a70d6a039c6d8865f025e07b44af84191afe376c434865d143205640f08c93005a307a0f6c69712aa171c392827c82cf1a5c51040e78a321a5c23c857d1441035e31884290042039c09783e71b0e4a3432f89dd08be0e3c218844301ae32e47038e0f1c22365c4ff8d3481af059c14180d7195632845eb81ed198d0a0e0728dff0bce37bc14584792491035e35e81e301ae36946c683371a21035e34384f701ae34fc5fb8d2d03db15f40f64167996237e46f18e091b261a5c23c85a7134a3862073c0210326199c212816719623834704882d02b208644588c3b0a8e062c41c8d9b01cd059e010816703c21a640938219197e32ac66386b50a3221a41414167804213b465f8bd7198e39ac22184410a56059c64144ed89da312c70a8e6b0886110469f896f0a8d13b60108977087e1af40c98159105a19744b4889f116223344d68547031620e48c2887d0ace15c489084ed223510960108cb91c0e383c7088219188239ac22184411a6a27fc2a343338d820cca13ecc1f024209820e7c42504fa31cc0f386c30d42073c6aa80210e2e103402c83f1142a168c1fd861301460c3c2a085268b871f740a0427d84fa086c602405380a63a522dbc0531a4904be029812e8273014c09c457f80a639ea2bac053112915b60298c648abb014c6c2455b80a635f22aac053176115160298dca8a77014c6e8453980a62f5229ac053195114ce0298c808a37014c638450b80a6324227ec053172113ee0298db889cb014c6d7449780a63352240c05316ed11ee0298d6688d7014c6a9442580a635b220dc053177d104e0298b3a87f3014c5ce43f780a6335a1d9c05318a90e960298ce486f3014c5f6436b80a630721b2c05318910d7e0298c2686b3014c619432780a6300a184c053187d0c1e0298c3885e7014c5fa42cf80a6347a14cc0531bb10a1e0298d00850b1b0432a85a284fb014c6b686a304422de413e89511ad509f6110801516f1092e289824b0a1d096e12d8c230b1230b212dc58f0b063092125c6590ad909065ec82331929050635192c7023d04d62a6857f064d035624886e100823bb2053c79502760504053834f01aa3a6c216802b02d619ec9dc853281ab050405382bd089616f414c80d5085a09042af82bd069e09046eb825b0a9a0a1c19140d580a6112c0a080a701b203541098685027623f4161824b0e1a0cbc41c801b053216f415e80bf1cf60d3c8db8103057e3fe409a93b907fe0d943cb879d0a9a1902125c141014e092c1b585bc849705cca0583e30282029c1a78e9b04960a1429a83bf07fe0d8c41a87af0de61d84401830710e6024446c88988497029c74d8141069e269c3ca842d1131090e0298c0d046635f20bac0530ce5050605382590486368a053c34f017e23f409d817527ae006c125808b04b220e419782c302821c14203879525623a4417a86830cf6167c0538043008e526415f424b84fa23f40ba93d7069e02fc09d814180a6006c73d8795085a0bcc1258140857f014c4418dcb183a0ecc6a9414180a600ac3538d250466372c1bc8d52817f014c47e813b02260c2405f814104fa1e5412b427d880e0afc24b4141817e0d3c13e82bd057e3a6c90d8022817f0d3c21283e91d26050405f876106be157a161c053189208cc6ec42b981c63e9213ec34f04ae23ec96b42618d46186a0f6c1e10d3621a428c827d04c207b213ecd290ee634d20f6cca10ee632e20e7c8831ae1072e4418bd8837f01cc24041778f2609144568a43121904c6098817682f31a8c00a895100a105de48983f92426214c94c4131902e25c41fc928910be485208fc01500a2047c05c40ef8796353205cc0ef0172105497e81cd037e024420940b981de04ec00a80510d5e10bc20a92fd07ee4e44a2e80b928124bb495a9407061e24440a9898f0fee1fd43f489b91cb605d499b8131039e0704315413180a604c44648e7b058607cc0bb82ce8263014c19484f7272e16242c78df681731054098939101de0fdc09d92fd085e1abc00a80510cae4bb495a9407061e20a40a985b102f24fec05c93b505c6548c3fa827d0e09045e04f80c281df04ec00a80510d5e10bc20a92fd2722045c07781cf03824bb4a03830f074a)) (q (ReplayFast.packedGroup 6 0x8269988011002624120b1c9d9025d04ae0b1819f0361049e34286d680a7014c209848102561552029c053024e0c9a0c7c4f706be05fc6158c12827304e46b9855d09ee3aa4604822d16fe0e2c010417f8d86079c3508717004217b41f884390db211ec2a083f48273220c6c441378a4e1dd416241358926063c24840c9888e0322090c9bf02690406080810902164752080cf4b021e3dfa05fc1b305d901263519343254229b40338214803b1824024801d025e02fc4c78412817f04bc9ee823309f902e618482330a890076304801d017e399c09082c101721e4c9ee81010b6e091405581370272207441185030a9a209c2f5413980360afc16141378e1a048605c892927ba0ff49ba801b04860b0c441857c817f02fc3044101850e0e9200ec609003a02fe05c8edb022502e676d85ca815f0e8c81d401d8c1202bc00e8369017e08cc05c40bf803a02bc1b4811f09f6138c2c180a70272031412182c3105e08241a4870d1072406c7f7859f0212024477c40af88460d4c747401d9db6029c00e810125360fa40578243018a13ec2f182c3017e20bc38688391ff1040608f8174815f08cc94d85b6809302bc110810104fe0bcc357802b0326182411b855b0a160e9414c804908d6176c2198645082a51744178137024209f4167412182fe16f441c8665214101261b480490ab60f242858299074a10bc35781e503260fb44178307059e112c1a49065236e036c0908317076a37c2183c55b053220bc13e42f3815e0bc213fc0af0442064c3049369011a09fc19c828791060a1a13fc32905e6263c97692b504fe142a179d2b50f0a263c3578471137226fa13fc32908961e14179842f0d5e07941968049060e0d5c00d86c504fe15bc06c836d06ce149c31b841126ee0c5c4a3847286af0d5c1e4829903260e9c74b85450f460f943f283ed04ea0482183c46b0672125a178c19326d10406057819326d24bb49e180cb03261054a2e801d02020bc424682370a8a0a642ad882f0c8a0c1c0bf832f89c60344167430790724d749074101803a10540c983ed0202006c197883926ba18f49074101a8ba1b1408089c504210bce2ad833907ed0abe14c83a509c613ec4db82ce84ff1b144c14121855a0abc31b898a815f0884304827f03260bcc2118bcb27ba08b40578445027902be1d985390a3614cc29a856d05760cc40578417256a4bb420a835707921dec40b812126cd09fe0c982f3045a09fa179c203002e1b7213fc2f304fe14e2179c42317964f7475482f303760d941ac89b7060d190605185d28aff0f4c0e7440b881638da047c089011e11bc0be89d28afb0a6441982098532138c16780d1014e0e94194820889631d3c258457593824f3227ac4f50afa15d42bf8f6a8c7f0adc90b82ac8c6b4cb499746218fae44ba30dc15902b631f2276c4ed139e362a308c19d1e39127e0a685d3093d017e376805e85b70b2c16d421d843a28ca301c5e3124602ac60a437b927223bc5fd421d843a012c9574125839e04941bd4531a012495c298921e8bff123c96986fc8bf329b4a2b45eb8ec2236a2f4d0cd03523dca23dc6d10c25049e093847a8bc702b405781ba8bb712349b445cba536047a05cc0b911060d922e3c7990f1115fe2be84c31f0115f627a857509b213047b6457589ba136c4f944f592364b5426f84c9249910c627a942484df10c41378dda837315d40dc819f224d15d690581a121fd0e7e2ef839e88eb17cc2fa9132887710ec23a87870e2112862508e6e8a7705646ea44ed939e055c653431f8e520c7a24ac87f1929115643f8c20884b08f472f8424887711d421d84d109723db221dcf63098a4882218c26f0c06348a1a5c34b075510968d5849112f61aaa20ec67f28f50f9e50c8a1a86ff0f9c655837f0833088409743e79c060f9c6dd83f58d8628544d485a0879727ac4b1437f87ea380c1bf81cf1b0e0f2c61a437f87ce380c1bf86c10caa10641828c34883336ec1bf838b043632aa1bfcdbb083237fc1bf8cab1d5230d42c0841d1bf90dfe427891512ce38646fe837f043630d220ec3811c0510669468d8c87eb36ec1f3c8831c090f2e1f3841d0436465c655437b839e04a462043799ab216821b5c8b1039d0cce35087d885cf1ea43d58d9485c717fc4998dd4842f223476c41bd905a12520ddc379037a06ec2f68bc2837b0dac5f881bb17860de40de8b2d0702195417182e6837b0de40dd8bc3140a2f840de83fb004106f61bc81bb178607d45f2871702aa18c41998be905c604a4a05865317be2f8c1e58081042e22ec0de433386662f740dd8bc306f21074222840d03ce4aac22f805907e20dec1dcc2df08210e3e34e89e283770ccc0dd836b97de21fc5f842e791062f820ddc20503760b9c59641bb86f206ec1718beb0cb6057c36d8be30af6166c5f38be5019e14642ed928d17bd06ee1bc83fb03750cce5028be085cf08845e142e386f206ec0108bc2837739a45ed843b06f22fa41108b2d02be2f8c1f893dd251a2fc43bd8be517be2f9c35f869708f220bc3d9857d21be178c43e41b386a618241a381bb13f206cc43f8c6883770d1c0d981bb06a60d3443f821b04422fe4171812e83770d1c0d9821b044221fc3508bf916de356448580151a7106ce1a68353068e1a840d989fd18cd06ce350821b04422fdc5b6837f2536) (q (ReplayFast.packedGroup 6 0xed480244df89b21a7c19686c30896161a26ec3b51ecd120e2418eef1dd617cc77c44db865a237400d44d98b860314361844b04261c343f881030212168c19681c9038e118c7738839003611444998ef889af08cc5eb44d5842e36d2269c5430a4d134614a81a2899f1b0471844cd81c6038403787168997001ca0444bd889e12f40a08237025d13264418cfa898f3e3493b83e924c1125e43192188783189499741b7834244ac0ce8f88834306dc0d08f2a8627125c189436f8b3a0dba185c2bb0615042e03f83c1021603e477d4475a75611d2262c80b1185130e20f81f8892f125c3d29290872f19f4324839704cd126e10d849a898308cc19c44bf867212f61138bcc897730641138bd087530104248869d075112e61ee83b9246112de8f191df07ea472a093c67f024d12766458233179d126e1198c8c892f17d42f99138890346fc8e483b523ad11ee8de83f5237111e64d1921e88eb12dc9d4402189aa0082238c4d7004111b6269802088d7163c010443d8b12008221dc595004110e62688020886f133c010443389b60082212c63b0041105e31c8020882718cc01043f9899600821fbc4c900410fd6263802087d3131401043dd898600821ecc4c100410f2625f8020877312f401043b5897600821d9c4b900410e9e24e8020873f137c010439b89ba008219bc4d900410cc621e833684df0cc413742f3a65a0bca090c34902410e662148424872b0af4506428385062792184c4ff06110e2e0c98e4686431a9c190438583860e7a199c333017d07860f0846c866f1ad419b437d8d6e15a21bdc3490f210db605189b086cf1c7c4574365899a00821afd2a5025d0d769528354815f0d740579045073241e2057c39b015d0d7662f906286b7190c010435986b242540788f7686b3042c783435790ee260443843459946006a1a1cc1f0436324a19ccc8904363052180c3010bea17cc87d433188ea448c2fe9288862749a492d91190c5617dc02c801a861304bc32d90e685bb43c418085f7239509be88a92550bee498a115c23704dd016e288824d0b2e016a040c0810041033e168812f019e15441f840cf819e21fc18480cf04560e5475482dd16a218b4028818b1066058441c912085bb0c24067822b072a04bc9528ea90d4616ec27080e30f5a01440c5903f106605845a58b4105ba2d0a184cea908420c243d68bcb13ae2d42184c0cf045604bc9528ea90d460c245a88b4b168216ec2708b4312ba0142184c0cf04560e540978ea90d460c240108589175a16ec27080e300a2062c41c83448613033c115839505a204bc75486a3061201440c58839279a058408583451c9e3caa067c22b025e3aa43518b53019e15ec1988bc10b7613843d68baf0db601442c480210cb20c4a198c0cf0b162eba189c6871769033e11583951d522d4c21b812f254a2d8435184210a3e07941f88059131e3564972809717822ebc028818b0676033c0b0872f21e640fc5b78313077108ae1158eb7170908ae43f834308420ce409792a51d521a8c2dd84e10f5a01441158b8516aa2d8c15d8331279a15621a1c12f27ba2eb219cc8bf17050b6e2f182da864f0bbc3d042db85b633ea0eac041062d06c60348a5f26be06220d1c1dd13d204ba0cbc197034606c20d7c0190291058e0ea8162834b1d74010419ba80e4cba0cbc1af032e066c0d28f128643207439a431f86b6145401041a7911a21fc29d8c94834706640d381a31e310c5e9cc831f09250c262cb891c85db4ad41764307860e1f8c3104307a1f21f3c87b42f989d20082179c5e529420c82172c6a913110b1624d80208307112c996863513c20e4c0c1428383260dea13ec7b90ec251ba0fac1f50039093628984f50041083e1f182828303263c97e8047085e4f2c976417d8a1e10ec01040e786fa008205fc01d049a02fc45893c4817f0d74126842901ce0bf4453817d0302191c05f936882fb079c0738e8508521c5412683d926d21abc20a860905f22832073c44903ce0d74126817d07b24da420a838501cd05f6126817d28ba0b120bec4290e2a1124126827d2562083c33d817d013a4ef4162c8b126d109f69628884849b10a4126801d07ba112438a93d702e60284962840b01c1093600e929b1162044a10bc479004107ce30386710c09063e05182e48273192c010c1f3004236cc13e81f30042139409c84f707020d0a09cc02103e613943508139058a15ac643413985e6199c01081f3042e36c41798dad058a321c13e818f1b5613943f881390b02352401081f31b560bcc6d685a70d6e13941628c870d8609f40c7869910d20784350842912521b6443b8da91b4e09342bd877b132d085e010821685e707cc01084e50d4209f44a8834285db4c3c0a642c584fa086c0c7402184fa063c01082c502fe13da162c22d07f10b0600e82bf861a1822010c2bf050a13dc01082bf9db6182213ec27d1d5213da143cd59142909f60f9827d042e263c6d8427d83e613dc7548da9050e09f468a4287857e13da13ec4f71d5207cc1438db31b4e26dc13e42bf8cc60a1e0f984e50c120d4c0f984e5084209fe404801c83e707cc119818e83e7113c0f98141046e220c5d0416d84fe215c420816c84ff09fc94c884b250d09fe4248861252109f6441887f19b6491c6d84209a80a1bd437982088487178c61780ab19ed) (ReplayFast.packedGroup 6 0x10e47c543a7886e11c47bc4375889a325212acf7308e248a211fc1ad1f063d942368f8a835b06b491b839f247d06b623880212505048e21c8433246d0356931924307923e3a054c4d90bcd014e375848b0a4d009601281a9032a3c9a012c6112165001600289cb010211ac06a81f10bc5001624787290326014c00292d30da221c2002c081091e1ca43748491004a001c04186e125a61cb44e5932f035a3e1c7988f831dde3dac11f837505b207bc5ff8c0104aa0e9c09188d101520012147c28f077d12ee16085b6893b480c8f683b923e91206162924c88f704bc9ee841e885b21fc1a1441f868621fc20dc34313e218240678b3d02fe18221e8c7db16790e8639d869317250d0e19c8b9506862d4c19a844908361c0c50b433586862d4c216833508960ce45ca841b0d8608cc109829b167d0cd619a83d117810cd620d812f0b360cd42168339248e399c4c783a116c22ebc6d183ed167e02ac21e93e51fe90cd619c8b95025e0cd44c78a16866b2f0420d812f0b2e0ce45ca8b6f066a2ebc45a80e50b16107c8e9442d88360d0c5a986c306722e54097869f10761b645b78baf0b360cd40688bc101ca22d4835841f84660d549528b3e87a30ce44468b9487430ce45ca812f1cce0f445bd434394020ce619c8b530836033c10d8b3e867305fc20d427f9e860f248de424987ee0ed479e41c5890211ec1dc846d238d05ce1fe86e482a342943f090988227032c2cf40db869e0312065c59d0686032c05f801d26d2044c048873f07c605449eb40cb8b3a166406d8343019604bc11b801d055e111c1a492b50fd6153a06dc59d01b6107c1a7827e82a305cc74d8da302a104fe2af813e81b70ce4216859d093a036c1d081c51d8202fc1248892838b1ba437587c481b70d3c74c82bd05fe1fac1b080db038912762ce812d825a4f121d0c34f0ece33321a1c59d05810ce62ce801c84db111c15e8d5a843f087c13685f70bfa4222136c26d2079087e84890a10bea41120ffd13b0fde0c920ebc0ff01e6075c01081ff22763e820ebc0ff26f23ffc89d81d683ff03fc01083f71ff5075e1e4900883833ba477583b51ddd05060a0907f21120ee484e4141828241ec236908a82830ed41fa90808213042480e900b076a4002084c1091ffe0ee4804410987ea11b47fd40bb8c0207fa03cc0790cbe195c00a8601009e044a00ac01500a1022e77583b91dd101e6300804f065a022c0ff865b0caa050400d8109021e070419c80bb00f23de404d87cd1ef606fc0eb409b8686089c26b40799576026c0a08e89074205f403c80730dc6087c15843a180360e840ebc1d71ed102ee027808b03fe196c0a0865503820ce40818109065a02ec22b83430fbe1f5c3f187551dea537477840bb8382013c0a085a10212006c2a880c10ee20b147b787df01750ce60b0810f020603dc0848ee11e060ddc77f821708ae0ce41a185510fbe3c220e0c04f02820584087810301ee042424e8ee11e060ddc2cd8eff042e070224ec01b028203043b882c51ed23bac2cd859089373d9c1d98f72890748cc92983c91efd114604f84d284b3282419941ff809e04b608980cb817e047a064d2db02f9022e04581cd009e1054089408b8116032432a801b0282196c0e881cd009e075c09680ca83af0b1406041c1898212f419c4161893612ea065c10301ee40cc837845701963e8c1bb907a8197058424d82170b821304847884d10c6032a0b0cc19042e170442688630672423c065d0912116166c3a392ba8183127411380c08193022c32a801b028202140e8804f266203dc08790710192421a045c65503a2022c0428141009e043c081801b26624ed48038ff501930b14228849d0183086c60b408b8116013c0e381d1010a196c32a814101c61b44367810326664bfc9da938f0d1e16d45cc880d0dda1bd4507876907e6211c81640bb88ae0d0a045c04f038e0744042865b0caa0504071832d26624ed405d808b0b36020c41c801b02060fcc7fc90051f86404c2288721058a058464540bb8192283c0ff82fa8117491c41c89530206043c1f9901a809f013c04585c30fe202ec06081d70cbe196c32a880103a220e4a1f87170196019c00d83f30206043c5348ff9203611442cd93310106070480282c509aa36fa0fac1f507ea0ed492141f5a5120ee491e41c1a026385c84840c183ae070405d808b0fe21b0c2e1804f0caa249c22280c083af17b404541c1811602ec196846302021fc42e1804f0181040632a930281830cb441c810901ee040c1f98ef902023c3404d859b1b4603020c7c10902063bba077c69d0b5625d40c7868e8177013c300847d01161b0c350816b0dae14f436c408b8c12029c02786010651013e0fa8609009e197c2f6404f88964dd4077857300360cb415e82f303ae096404586c3042620ec3f881f510720424081804f124e279c31f404f84b2022c36d84830b42070405d804f1d211366418882d1b4907d60fa820f00390fce17182330a6d07d692380ef8fe213640fa83f30e1a1b0c26c857926621a7c225821303ae1fc40818109065a136c26f808b09ca0724274825d008a3bac77382c508a203bc4e444e98c7e22cc15b44e583ae137c045870d09b60fcc36184d90af24cc434f85c32776105c08181091dde3dac0228551058a3cc47c182d5037608cc66f44e1a04a))))) (q (q (q (ReplayFast.packedGroup 6 0x99e32c801c8497195400e42498ca6007211cc69d003908d632f801c84671b0c00e421f8b360072101c597003907b636c801c837f1b5c00e41b98da600720d9c6d10039061e351801c82bb1a8400e41518d3e007209dc6db003904b609691bd08e23d0a096c39f08da3cf2077c0ef025a3dfc21b8f8e825b11c421c927881f31ba4a0440efa4863d9c1cd923281cf0f741fc8f7e819f0fec00e40898d1e174c11a400f801e016e923801c801f007402d8273068209c42d48999027610ac15e800f03ca12941f68089019e03bc34484110636116c2d980e681df007400789990682033c02d827104ea09cc2d4842b0d4603bc741887481df007409d83ed094a10ac3518e55003a039c36086290c5e194c04986d4811304ec02d82730b5210ac15e8405107e0222073c0e70035035e797801c81a3020479182371329033e09d835e817b441488883b9223902d61dc9112811300742158f2e80b7007402d813b001e035c07780b501122dd408a8414816b007431b813b0c9a194c05a80928113007405e80ef0276022448b84a304cd022600e8637011203449f384eb094e033a068c01d0d8204ec35180d081df007409d899907da129405e812f248e003c00d834101cf20e40c580e7220246dc4ca833d0599039e0c582e3015215d419e90ee81af007409d805b13320fb421586a306820ab49de82ef2569033e00e813b0d461b0425480cf01a31acc2b785c8819f007436086a303ca1e6c2d5832128921a3c1d5852508dd02d60098eae80b70d8409d82ff05363abc00e83610b520bfc74c80bd068210ac92381e5057a111c9ab80b505e640d41df80d106e20074923842b0d46019c18880cf277a4a842d082ef0cb2016c47240d185421d1411c40cf803a05f412583168173144407340b5803a1b0432680ee816709fc0598249237102ce13f824900423cfa00ec2c1003902be15b82b107da09c413b93d8803b00740964033873e472200ec033003902761a48271056a230204bc0f9208901765e58806805701741a9860902f24ad497e809d0aa21b6c01580b51d6e025c22181b31d52116414386c10316033c10780e501c61ef415480af20ee067c82140af90720394487873d01a206f43ea4097882a1abc2108875012e17840f28e6b0822158405c409d884222fc02e83530c1205e420a92fd00564d84357842106e6027495a87512292396c4dc80cf10ea3aa422781e5012e061c74184110886116499081b302ba3abc05980d7015e1ef41548ecd02a221fc39e40af8a5602bc173415d8bc202ce10781b880bb10842308441003a4bf495a847f1d521084230844301c611042318d9b00561abc43a8415255a1c8c0f28179019e02cc2f0815d27d6206473c8eb303da4ddc76083c70aa21b0402e8051037e038c3828221015215d4295833b21f102ce0bc8ea90842118422180e3088200ac3578875082a4ab497e85a30db61b046ac80510316396c41c821f2662042a015d2b50d5e108443a87231d520b2c01582030f3e1e2c168851f027604bc4cc82d309e60c9c0598463260e366c22084cd08fe01742d188cf0db61b04028818b043f20e408584f109de188a085c2dd01ee087a02ec0e503ca17840ae93eb2546501c73c937726421b3c360810b00a24c5c02e81bf855606fc107c2210a5506fe0df87d5059a44da0dfc0a90aea0c1a02ec0e50e0a08842ba852b221a445c82190ed00ba43e20c2d3630c25060626084be82eb0ebc492411f88e6394a089c43307b20d947ae40d989aa4bda066c8770176171c2d040bf8d72258a055c5e319ea02ac61640bb8d42281a053c5a708260f9a047cf4f1eaa0ee427f407d80ca11d2019c609061a02ec0198237053100ce441807d01b20ca4304832d04e202fc05386a90892079c01985ab0d8a0614347898f06d900ce03e80d90652182419684e3017600cc09c8081017e064c00d80cd13c20b140478f6a81b318243dd80be806702fc4418032817f0bc405d407d8176064c03e9368811b1e4c232407d910602ec0c9860900fa00cc4c784fb08d6023c089808d06923d02047c98f014e18dca0c837b011900ce30480a7131e00cc047808d01b20dea019c609131e06043b380cb0066029a03ec0a70176182403e808101961d9c4c7818100670c7c0be864f011a263c053844900660dec1a481bf0a9d02ee05f80a70d4e00ac304888309fa0e9405d820f059e0aeca0584e3065e21e400d40bf814e0d0c161848d023d02e634a82c8814f182415f80a6811b023415740a7814e02fc9b4898f25fa3abc0469360814f02fc08f812d01720b0c08f84bb046605d405383a5015612b445e88f5003a12ec11980a7074a02ec10784e306160b3a287c4151d66240a180d1bd1472471a16ec30105b9142e7a78f591eb60b1443d84571b8d015e35186c300ad13fe7a691eb07f247c2193c727064d13de1548297064513d634f88b689d313543b4443b887611ac1bf44e59e2642ec1e490b8819b005433440af819a02ba26fd1691e660f248b144db838e121608d86ca807300e424244d99ea647bc1e491f689af135c9158f5f07ee487226bc4d700420f2492544d79ed20ed47ba44d58ec61c7438d8e530c1109fe13f91c689a7187c3b544c98992337225ec8af0bae014e374805300224cba24ac88d0929122e43f8dc682db017c0b6444da4e6) (ReplayFast.packedGroup 6 0x50648484125800a01040c98125007e0f740f7920504aa506484d41ef8082067c0f74255854a03dc8ea41ef8d964482092c0052852010401f81b30d9604940c9804128320a840498013297e02641bb8083133a087c1e841258bbe215487081952271001601f8139078e019c00280e784aa0ee41fc8f6680cf039c7b9839b24a5001600285dd0bbe17a41fc8066809b11a4a604005800a02047b94005937a026411e837707f238ec77c8f350fb60b6414f804b1e3e03740ca81ef1e5606ec092804d00090496025827f036614fc10f868f0c26049408e83910dfd0a7e1fc897b00cf21547cc403f8272064c9449263007e3e3c1e483e9248649e40d9819d035244cc86e83850bbe012c08a8377133900fe01f926303260a7c92183b3083a019c8998069046229b486e902903564854152810323c5019e09c9289032a067c86e92151d9a0a9403391e301ee429a14fc139251201048d586cb0bbe44cc0ca90dc807f498c0c9803f24f20ecc9218041053e44cca0c90a7033e485407d82a523c50a7e09c9289007e49e41d9924300821b2a01fc09902724a240c984a724860a7c899823100d21b2c86e8a6d007e06ac81480dd230648540f782d9054a17e40dd429f82724a240ca819f21ba48547668293054a0a7c03391a923c6460c18c90a6894f04e4944819300821b2ca0c9133214e06540cf90dd242a177c15280eb01ee0ddc7f5449b82ba0d121b3c3671ee60fd47c7436787ee0e7c93141f7843e13a20d0c08103ee3e24a3881a083ef04e40fb42fda23608c4866426ba21e08c486341f7832649741b38f8905520f6c14b82a323be48f48d2917f00ca1d0c0fb88d10f82139c13590a105fa26aa0fbc1f7125e1384165902e86cf49741e4923d06ce06a486b44839e96470c1e491ca8873120c24d843907d248a2240cb390902302a206d0151ffe0ecc80443b5a00e0ed47fe403380661032251c23904fe2242250c0b328e2232a019c4a107ee00ca250cf3f07ea3d1224fc27f0366002400385271c8a1a3a1e0c74909d1047634585d102390c0611c83011d4e3d148eb83f707824722180c23908ee0c047a18e2707ea3cfc1e0d32f147201dc143861f28590c0611c839f07f23a9418091c7050e187c1e0448182b6055c5e94479837a266a23ac4a1025d11ce2d7866688d300244544467802a0fcc156828a885710ac233843707664982233d22707ba490216bc2d7219d11961ee910888b73eec7df83b31f790e3606e8641071911662b78009133910ae93b84b924a110769299279077248ca209c0c1071e1202208c1e70542084c0398771089616fc0b2440da3ae3d0c1fc91c6878f3e2494483f924b90e3e0d2809a87030e3c1c0412d825a46fc8eb80211e890dfe08d8162844b11e411285f30bea443a112c22522050b5e86483b921850a9e16b82f5099101b6143823900d9047e1bf811e8227135c08984d7078e3d841d98f6a851720b412041018516172c1f3828b02020946120887f01350406145825104664af415482a702020fca145c285081a0aa415381db068e0f9c3a2828b08220aec946817f0276154448c8780882310ec2d084d685170d1c15482a7081a09441f3828b082e213426c440d854e0aa40ee948500b10fee10d852a87e3030412087a70135094620683fb0e8e094415484dd1ee509461f883e70b420fc420687450e8e1044209948904a20aa477c441385523e5a208c29d05523cd2206c3fb07e21d143a3802107ee499c914948920260a748b5840d04a314a42a480990eda1c4c12882d90f961e0a206c3f107ce16821fdc74705523e2492e83f1079248f4a4480fd20490fc63a383f107f649741f482a91f110fee1f8874707b210cc1548f7287e31d1c938925307ee0aa47bf43e78ff604ea1e3c4d707d210e490f438f871e481c1da91f0871f12641dc838e84830904113821b18410e061c091f8875705440df43a982a216821d2c3ab0a9a27ea1cbc67d037d0e068f5846d23ed0dfe1c0833706fd0e061c083d906ca48821c0c38124590e3e8f783f523d50e061da924c86ff047c1fa846d24390dee645858b19250dc62c5837e86df05440f592de86c30d841bf858b1b690d862c985831b890d7e14385d4823f047c915921f07ba48d208fc11f24960ee4935411f876610dc92a401d823e0072066c0cd003902ee05d801c868313d400e405780ae007219fd31100390cf6729801c86770e5c00e417982f20072197c36f00390c4e189801c865b0ea400e4329899e0072080c10100390c26184801c836306c400e41d583aa0072193d1350039049e093801c826b04d400e4321930a007210ec21d00390c7e24f801c8093012400e417f82fe007218dd2e500390a16142801c862f119c00e4311883a0072185c38f00390c1e4a8801c84c3098400e415f82be0072017c02f00390c16234801c85ff285400e42f38cc60072178c305003900b6016801c85df264c00e42e78b460072171c56b00390b764c8801c85a720ec00e42d1867e007201ac03500390b3e38b801c80b3016400e42c992fa0072161c40d00390b061c0801c857f51d400e42bdaa22007215dc3f100390ad6168801c85634d4400e42af919e0072156c7f100390a86a1f801c842b085400e429ba7e2007214cd3f300390a1e360801c84ff1b3c00e42778c9a007213ac65b0039)) (q (ReplayFast.packedGroup 6 0xccc40b8181048203040b088690a320b1434b82171d8a029a04ac111087a02520cec15d046a09d40f68177144a08cc125843103a22d1c00d81c7002a06740d6883905520a2c20e41ad88620a3c0ef85d9033506760ae823504ea07b40bb8a25049610c40e88b47038e06740d681df100a200c0cd886f0ef9077ea2282970fda0c9a0d6c15d077e256c43b88750f1e501c4148363077a111c14b8806833b16141258839003624cc03c91d4833700dc42c842a80ff08d412582bd00fd025e0bb81ec812b04d404a80971106066c0ce8db4833715ec1a9819b194a06760ce846a833708cc22284630276249c0cd41a984720afa0cec15f033708b40974097812a025c09a8bcf04b608cc14d4095812e081404a80c0832b096419f4095840a025c09a857b02ba0254211835317960ae204bc57b030e0c6c04b4129830e0c6a04bc57b025204bc09a8051032a3aa4210813d0b761104071818b1072186c4168096832b15ec094812f110605a611082ef191504d60b481951c1a04d461d802b033504d60ca8169026a04bc0ce8219196106760ca81691c1a05fc0cdc88306c106562c9816910fe37ea0b4c58306e104d621d82350af604ea094c3210029037605e81950155030e35d80c301b9008e0f581e503d211d4731802282473564595411785520a5c505832481f30b346ce8157197d03c6119858c817b02f407c80f1220503d67a785fd1eb5023e07a81a90356023a088c43d08d637ea023c0470096037207cc4370766445207bc53f0d1d03d6095807509ca06d478d8f1507723c5a078c4650179008607880f51daa008475f40f5873e11c475e40f19c6a38cc2368e2c81df1734077887f187903be3d387ab17f103a603880de81af035c662849081af33149da80df23560d02033c06724f23e3c1f492628157095416b4095a7ba2384062407fa7a61dac0774065844208b45e940618472079498986bb0d1e011c08b405386a6200a01cc2c5015500de24e8037076610dc8fc4037a3e20f748f540318352433a012c221045a2f3a00fc1b304fe1a3c25187390dda123a001cf47004a025414a8f391f221f5c22b80031ede01947b28f1d006e001c3aa804509be1c64a1888ff11be03dc165930d11a63c2412993b50416368c09483230072100429480d70189000e0018477003e08fc01880531f161174424809880a701d423881b304fe03c407e90a3204e01cc20893b48063007c00183a70899007e9e982870e920e4c99b94810e6e033c00f81bf060e182c0f6802789d2007c00380110d1e087c293877726c6214435d8257095d007e0c3815110a1000e0298003006201fc00f942f234e520407482bd00ea117489680990746018446f88e311a64ffc07a85f1050e182c13b94830aa608f486c90272302122401387070dd2094c9978369095d03d60749481035a49cc3b880f5214503a6a1791a702a25204941843324e614fc074809901f208341a285f7225903e6a4085f1050e1a3c30e912d0746018447193ff2906211486c94852525007e03f801f00a501fe001923f0e92014c0fb8003247e1d241c99083006203d49174053800600c4a408055247e1d249e994710726420c03f922f00a6048a03fc5a10ff603cc8e0405594720a1c02a81350012001c99783830dd2123c2ea821c80a7092c0ce812e8063000c7b28f8b0e3e1d2400f82690925007e0a8871f29024f4c99b8287000e502413b83290a7e06e2001d48100063d940188f83066e3de40298f93290a3c7400f81510a7e03a4a1780991e7201fc2f882870d1e18745248f26803f1ca400f84930012001c51c838306bd03a60a8853f09a501fe1a2820d0bee3c9a029c03110b63e0a018c0530c2e00c4a4b8025040d00c60298277047a3ccc38786171e4e185404c860b050e52042a98ef3285e00c479c806111be234c129836910863e4ca0d819a80a70a942ee81df1f25000e001808100a5015625e915880a70e6c1cf805524da014c51c87710a96427c074901e80a70e7c1cd805524da5204143807f047216ac347853f00a6124c0048007070501fe433942f23420ddc80f82870be252040a8853f0d1e187c30e8099224a0e8c03088e327fe520c07490d3213e012c07c839280ab0e6ca408207035a0af416c85f104ee185430b823d0132447c03f93c7285e0154387919d0746018446f88e311a64ffc129948302d20da4868811106a10b66a408207035a0a942ee927d03bf11740ef42a5a6620a94a0242bd849609d415e9331054b1ba42654207825e09d41258906835b06cc13f853f09461a3c3059331280a004c964400387361d6c0d6922f054a01d488582d9025e087ca17845d0836465404c87cf0746018492288e326ca4b6c9ff90830be2081c00142d98eb606b4125877101e2420a152c075033b442c0ce8f64853f1404041425584aa0f7421b90c084ab432c1d990c4824b1e4c9b984290bfd00fe09c925d000a20f486685e903560aac8ff4005824a001401f819304aa0ee413591ff054a472c07b9091283200ec081901284d7067c0d582fc84ab064c12a91f3033e06ac1354255854a470c07b9085283200ec081900483df07d492e4125800a04e40c98041024a024ca0c8069214244ac0f782a501ee12da0f7c139033e483a092c005007e064ca14812524d207bc42e91fe83df010415291cb01ee) (q (ReplayFast.packedGroup 6 0x18640958e6f0d1e149c8af86fb0de61ddc41b8447075e0caa036ccc5008e01040418033043e04bc065806d015a065ca0783b7125602e4a5487fb064902b66628007008e01040418033015a0ec4a0740ad843e032c064868905c216c405c94a90fea1fec073832502ea2292036c0410066087c1bf404780d60184023828705e1011e035806105e20104035801b00da032c019821f025e109403080472842124c3748083060a1a141a4818f060101b60658033043e04bc2128083073a003c030804727aa0d2428e4061843e032c182827f292e173c030406b80662caa020c06b0fd601b402081b30066032c041821f015a02d4428902f072a095c00740b5810600cc0658349141602b4139817304022caa056c06d008206cc01980cb015901ae03680410366020c01980cb14160d24192806b015b519453681fd165501b601980cb0106087ca5481168083020c01980cb14160d24258821f025e02b4020806d0926024c00d872900be01a41898005108609ba056c0830066032c50583490962087c0978141038a02b400d842501da024c03480b504da40bc06340b59072060413782250aea02d2076c0cb0066020c1a48a0b096207140a0803b018d02b6041803301960d2450584b1038a05040568a6d018f03b408440ad81960d24258827300d20c940b9833b0efa18aa041c0c7010600cc10f812f045a0884114408381c600cc10f812f045a08845e28bcf025a02b402d80fc80db020c13b806c825b087c0ce40ad825a032c019821f025e02040af87ef0fe61fac17a85b9015a3b847d48fa10df20ee47d140ad843e02b20afc12d019600cc10f812f0102057c056ccad015a2f620afc0cb1dc23eb41a78f9f06063e7414b8289285e3ea417a8fa3297e0ee47d0412d843e00cc49e80c516560d4c48f8f9e81fb06ec5e289b71799031e10f802b006604bc11b8221192a322c6448c5d136e016c62640b3808606bc06340a78e82099c744409984ce04ea04bc1871655013e37d83e5102a0ffc337403981324e9c77c403382be025c07e828500661fd424d80fd0066087c01c94210012439c160800701be52241ed857b082e029a01ccedb082e0a1407e803327a61fec3f787f5002a087c3e3803905460a5c02d80c5054e178c2988fe9203e40847ed876d058a169201cc417050a03f401993d30ff6005410f80b300b603140eb8f6b00723bba019c12d050a03f4019876b043e28e4a12804f08ce105c944923d08e23e22027c28501fa00cc10f8a39284a013a096c0fd043e0a140198a39284a006c027c3530c0204b2019c28500663b6c00d40338066013c14280151db6119c060841703020b1492a883907c6218c1c0403381fa087c14280330082124c394816c809f013c15682851072074c0d681c506a6119a0d6c03301fa087c0d641d3806603f410f8181035b0b04041418183ea07bc914846d24c500ce019816784660b9a019c28502ce006c1a986010065059e07e80b9082e06b41629255043e0a140b38849030106b607e821f017216e41428167030211e441681d307c6038c39e934883030d9c1e341678b72017c41c88af03a60f8c44e81d882c305840b3900707ee3bb20b3c43307b23baa0b0d01520120fa47774151881a0ed41ec83651ff5044643b833d288a256a082c4c7020a0fe41ee8f7c820b3dc41cd925081fb025c09d40e78a9a0e943a583e7064903261438627117218a2053ce5d0ff625fa04cc10501fa3dfa04bc099043e025a04cc099014e0324125801b046a09d40ae8a2501ce05f4233807e81cf08d413a815d144a092c00d801504fe039c03a876b08220824233818102c2085c76140e7846a09d40ae8a250496006c08887f9067a0cfca0384672736035607380d4822308d40b340c9814e0264125823506a604440a880c882cf01e417c40c98192200a0a8c353049608d413a827f036601e446b820905f1029e76d824b0036119c11a93d303260c2404c801504ea054441c82ad07c6029a0a8c23508721fec03c8482812f08d413a8151012d044611a8275086902661258111086209d410f829f04fe07445a3801b038e005411a80990426029e120818102c2030443485190d2e085c16291eb1d6221640534099822206cc1fe887702221dec125809910720ab41fe821f036615ec0e88b47002a21d440b81ad02ce146406041678496006c00a823504ea18c40d681610b4e085c0b341ad849600540c0409987fa101404c824b022210c40d981d1039a08d413a81ad03be1fd443a80cd0f1e20a43ac82890711077e1fe8111036621da0d6c3fd022206cc43b81e90df61bd420483fd035a092c0888275043e06cc13f81d1168e006c0e380152972016c43a93770cd60a840ef82db127a078c0c0816101820cc43bf41e980b6112c37a840907fa06b4125811104ea087c0d9827f03a22d1c00d8015046a21d443b881726ee52e428b81df05b624f443481e3030205840608697042e029a0efc241105a3fe44319028813304440d987eb07ae044410f824b002a016c01a82db0fd61e8c13f81d1168e006c0e382750426077c0f1843f013220e43a6883510260bec7604099905a02640c081610a5a1a5c1be41df843e24f401a41ad8496044410f8015033b016c0624177887a0302088c24b03a22d1c00d8015046a09d40ae81ed086208cc0bb8095033a) (ReplayFast.packedGroup 6 0x1124021801700ea006400d86670aae17ec41c81470ba6457c1a783ed094a142c79d4019830e079c05b8184802f0b440074011809200f4118941905410026065803300121fe400b83491356004400781b3042a21da00bc0090692005c0d980cb00121fe4007823303ce00cc00c866710ee0cf41fe82151bbe14ba00cc0170012003ca05827703660d4c3fc87fb0066087c09780cb067a0cfc1768a25280e0fb404793ad0255005e0658033043e04bc09c800906a6087c00b80190c06220c16d4019869e002200bc009043e036c7774013846650640498211002606c2004c0090023059c0074009802e003c11981e7043e032c0d980090d1e004410882b100ea184c2248019107200cc10f812f01960fcc00240118366003c06581e7001200cc10f801f00421fac00889ab1b464ee4a60802702ca008a013c0210012007c06587eb0022368ca60821f277200cc4d58771004500460078033019606cc11981e70d1e004403687e50f86018c309818d04e2171404e83b108021d6405d40218366003c11980cb03ce0024347801f0066004403687ff00421f0c28185bd063a184c08e825e8043032c004801f0ffe4d9401981b3001e08cc0f3868f043e26ac6d193b90042173c01140218922008a00fc0cb0366003c11981e70d1e087c00cd4a90fea00cc00882330ec2135400c85eb0ef20b1c37340118b62004200cc23303ce00cc3e183a50c2600462d686668013003c10f80cb00660024051866b0d2222a43bb87ff002226ac22584f68023087c0048691014622a43ff800f0366005c119803300220f5c3ab40118cd61ddc37986eb0df6028c454869108960db42e28295106e0cfc1ab84a504ee0fcc7ad40098366003c10a80090fea21da004c0cb001e08cc1088075043e00443ff847f009a22a401180090d95004600782b1080e032c119821100ea085416986890366079c10f80330fd6519c480915f0f8a127c17b80110dd2024c24980210069005e007844508c2100495582331702087c00b80c505860b3c2318033025e032c00c94a928e20a545cb80e113563a6c6d180a30292508400f84a10206070200fc00f088a0b3c11981e7006606cc309830d0de10066007844508c21004955821f002e031416182cf08c6079c0658033003206cc03a801f004626ac186829310020db430940238042022c778401f801e0b0c16781e7043e032c00f804d0d221ffa010c10305f10066062823303ce04bc0df81270cfa08e418f80210032090c1ad818f1e8500864d5832d03060714081810880333bc477783f508da3bac02a8ee8801f020c7348019001e049a00cc0190066025a00cc0470082003c01080b90fea008c00c803305d90086013800f008e010404180cb006601cc0108b2b030e1a3c14380a0804f003c0134073819650bc3fd81fe804f1a0c1cb40238046004401989031655008e11c800f008e010401980cb037e0a1c99880b90fea4ad4595400f80662cac01181b304fe006402080830066087c09780cb03ca0e5400780cf028e11bc2e9801b27660d24051828d07da1294068400f804606cc00c808325fa010c0139363013e0fbc007402780324bf402180230066032c333802703ca06cc13f80830d1e0224306827d0329009e0f281b304fe087c0658033265e0b24379838308a21162011c1b300320104041821f019600cc009800700f650bc0398247015a199c257814b133a008c164860b0956240401340ad819e02861a489e080f7006402080830066028459580110366087c03d868922be149c45486fb0dd61bcc013800f06e60ff4090402783ca001c0098011036609fc10f80cb0066051c213899d06e6009c399407b83ca001c0098011036609fc10f80cb00661a3c2e980890cce267430985b1274201ec13182810a9a04fa050c007002206cc13f80190082020c019821f025e03a405083150fde1a441c580ad01121edc9ea40a1800e004c0d9827f0032020c10f80cb0066028403581e50d1e174c0448667133a18342d893d504c609f409f40ad800e004c0978b2b0716174c4ce40a1802203a413f80190106087c06580a1088e0d241b640a18a4e1bcc37d88a90d124b6401988370c5e199c2f0833c80db16cc23940638d161a240b289e0803300cc59580a1036609fc0368041010600cc10f812f03ca1aec06181fd072a09840088019013e4f5434780ad0256018c1f640ad8c1e0622050c0470082020c10f80cb006602b405a80a10ff602e4010942f041a01dc30e932f050e1bcc5958187018e114434740c7830e07ec9a683fd080219ac19540a18106010402380ad016a00cc10f89f5018e037c9c78e210142111c19183ad0345031e05680830082011c05a89f5043e032c192881b09a202e205ac0cb0fde1ee451780b8815b010410f816280db010410f806d02c600cc08d828700da025c0df406d998a001c0048083043e00cc13f81b3015a01b4a07860f088e02d409b868f03ca391420180c4816b0d24041406d80da331402080830066087c097812b016a0d2437b40b580660fb41308b2a815b01b466280470082020c019821f025e032c333811b02560d244df86f707da123412e88211d0e03142af86de80db33140048041010600cc10f812f00da09fc0d980ad0236017c41c8e6f088e0d24090813710221a3a056c1b304fe00cc10f812f0c1a)))) (q (q (ReplayFast.packedGroup 6 0x4c0be811f0002199c18889d114da01a406e85e100b24bb45954013823e00040be841f0066009401d8013005e263c035402580060092017d3dd006611ec0178003023e199c11c82bf090a02f4005804300b640ba021c15900060d4c496880500460ad41a9803300b60164211878f127a13144048575202500be00580030066014400d802f101e016c211852303aa401c80584371ff5002e00180330932002c022812f0082014400d880f06a6016c211817f0a46075440481511072062c333845b008613b43b0846b000a212480b403180b64bb4217902f05c9002e02280310932000c01980470016199c3b08041008708e41a289450085011e02380310e3e4e2c24c800302c20104028805b0a45011e01890e70bba0104021c059003500c6018843d001d00c624c8003049a00cc333817d0bbe010c7bb80450061010e24c8042808b0104017404380060934019866702fa177442a8104806300c40974041858a003a01ec1cb179100e643f8035845a08845ec402fa7ba006a014c82d0e79009618889d08047000c02940218ed6117414381b88017143408940078e461312000c00102ba08d400381ed046600f2003c025046a09d412580070042002c01a402184fe05744de83c30a7e047419e400b849608d401282ad107201d4000801f0496006c010823508ce0352003c001004a070c20a815d046a007c0108275049613e401a82ad00ea0fcc41c80d48003001c13f8235006613a437a815d09aa09d41ab877b004a45b43a592f1003e16840b5836f0046079c204840f00024b642434007846a00cc274874b09aa0364978815d004a072401082750496007c01481ed047a07c471182330c7e0d54003800b01ae111c0694029806608d41e080d9003e092c00d802108ce10e2012c2350066009406c92f10496007c2e5801b08ce00a40f383f11dbd00a600f824b0036119c2e582350066009427486f50782135406c802104ea00bc0d9827f0b4200a4013807902d61f0c1aa8482805300a407b402f803e092c00d8467046a00cc01283c101b2008413a8439115600e2012c01f0496009400d827f004208d401a82ad0542084c23388390ee20ff406a81b3046a09d44de8876804b08d4125802f004a00f2017c01f0496006c11a802108ce00ba010c1c7004100f600f85cb0496006c019838f007a10c43b883588043008401a82330f85009e00f8026807b05dc209402182ba00841428431004207440e68275050a02140488033006a079c11982ad042620e420283fd10ea00f407280410eb2501c1518388808307b4019887710ea1684066880d004500f614493210712501a01ac01f02f2009e019825080430a140428091003e006c0bc803300420b8c07283f10136090499880e301820b1484688870ddd008609d809100660ea200fc3eb02f208ec0108235050a00cc946817f006a009c01e801e804f0fac211845f08124a3414280211072009c23182bb00b2057411a8275006613a437a86f30e92501c1a6829d0552548c1cc8389087204cc2da8022803f0a140bc928d02fe0fac11d8033003d00d629b821b13860ba200fc83901ca007c01a403d82fe00f441c80e5003e125a01ec1a5015100d6908884d252d00be03f8066804709fc2a0868e804304ec0bf802107d6108c22f844301c623741428015057654a4a5f82a901225094011402787fe33f2012c2ad1071008e0a080eb021100861f5846307d60084142802303b6083405c81dd00960094a42834705664dac09840258e5a08f49b9834d04c9008e0bf812700420094126820301720a1400a802307c2130c0fc81dd03b60314200804b02de021c052834701c500961f582850bca07740ed811500ee12d4012817f0321009622083bb07fe07e2010c02107c2118c012802107c211040fc83ff05220eea010c02111ba009c011c2dd00462372013c033020213a2011c285002a0d341a380c507d6076c1428015006605fc07289190045009694682851071008e00f878080430084277813a80431d2401984e8803f0fec077400f801e007c1a9802110da3592010c3690042007c1a9800300461d9c02c8423280e0172011c0210066007c001800d0cce04a40078c3d068608640bf8cb2804300cc00f800308f608e415f800f044232ca00fc00f1b8e003c001801f05de30f4019800f045e0d0a00fc033001e0d0c1118cb2801f003c119801780060bfa007c017001e009200cc00302ba0c6a00bc033001e2cdc23d950c801f003c0198011931e04ba007c00305de00cc00783530252108409e8441031620e40de80510c36448408790fa801f220c0018168801b000c09d40098b42000e0658033043e04bc040800f00120b4400b80330196003c00480111d52061c119821f025e0184006802f0d7607f413087c306920e549ea8045015e52a43fa80030b8a1a941f684a50c323cb479d8f591eb60b5411b887b19d1003600b80330196003c00480111d5200340a181450086368c333834928160fb42528f3b02063b9a006c0170066032c007800900223aa40c3823303ce087c00684110f86084c02b8e9b080e11243e9857700e200641f6814f094a09dc791801b107203d200cc00f069e00cc065801104ae1fd43db400d830e01bc006838d133d005e01980cb001e00240088ea9030e08cc0f3821f05a60a843e482b1005e) (ReplayFast.packedGroup 6 0x5e0028c4a802b000c0f6400b800a002a008c0030755003e0bc89c4801b05e4757400780020b8a002c0170007000c0098233000a001c01a40058006001400f823304f6001e0158002800b001c1438003002608cc18680050442270a003c2870006004c119805100c9000e1438003002a08cc0134003800e000c1198b2b04420042003c007046621fc9f04007800608841a140038466000c00e8c94800708cc59588830032003c0018287003620b400682330cf6001c217805b131e31346448583136e481462e88390efa0a1c1198349119217143c6840a803308cc01b400d84662cac14380250032199c006813b1ab20aba00cc0250032366c2874019805a09fc95a8025050e006c1198d9b25da105497e83ed138a3abca0384af271e4c949cd93171cea0064820802308fa4a9409a89a1005208ac9404023803208ac01191d2805b04ec217867b256a080c20a8025050e006c11982011b364bb44e28eaf280e0c3c63c84af271e054c17593170215009601282330276000c01681230b4100b609d80030466080c024812e804b08cc0124023846608dc110837a8033106c1a1812f0466038c07289d50f5a0e8400c906a804300043334005800a004c00f802102b60564116802b178d0086028822d0901001600f818b107200141a98013068e03941079136800b20e400f818b000a448487d810d020e03ec7958fc31c9e4112002c01f031620e4002801321f6080c011913300423cac28388612255008601580208047142428281b6804303cc07f90450b223f0a002d0fb0026118c00282ab01023caa002c0050ee2114a00ec237068500661ae8b2a801709240054013803e11ea005c37905dd001e0038019000e0a1c0058013003a007c20d83cf045a151a009c00b000e0a1c43f8013003b00b401882e68027007c19c83cf02fe00ac642821b1821002e00383c5001621fc009801f0672502c2208c4f0069004e005887f000e00b400e83428017002c0038013005a2e4c0bc82ad0135004e00383c5003e502c2208c4f1679002e22783cd07aa22344418343006605e46d28c4b055a086c01b40078016001c010803102ba004c20d817905c6026a009c00b000e0084018801302ba21fc19a817905c6009a010c0130016001c1ea83cf008e21fc6bf4013800e002c42c884d078a004c01083d5008e15fc6e986b726e60ccc6e6881f0092374c18b80450082307a010c013000e106c00ec179055a009a009c00b10fe010c1a182ad02f20902005c00710b221341e2801f08f60f3c1e9800b0882313c1b5817f10fe007c01a847a8017007c23d800b1b4a073c6ce85470d6e05fc9b982cd0076365a005c01f08f621fc015817f0069001e431885910ca007400582bb00b2001ca228022801700cc1e2803f025e0f541e9800b0ece004c133804d27361d4c001880b0f5e200c017886f00be20a441c800f00964934765925f0ace0084845404b801e000c40587af100600bc437805f105220e402592751da215c401090948097003c2b28563009501369768333029a0a0c86d404b80be20e4001880b005e1ebc414886f1006429476b802185be1c544d980e28027000c9359287001e202c9cd87af0ea64a142b1925480170574001800b0026008404a924a8027002c41c805b02ba000c019866726e6352c669801325da0cf41938bfb0f0a455c0589261202217ac05380b30bdd004e2ee939b288a1d4c009403f8f260914017c80b00061ebca2287fc803b000c01983c502ba00fc00e812f1cce1e4c122898f125212941ff83fd06860eec434888304f22cc45c78b730d6e07845c683e5253e1774006401d90c6213401f8859005e0074023402f806612940ca8761005d01060aa803a807f0f145a3401d80060f4c1ea83c502ba00747338793048a263c4948d5117f60ffc1fe895b0d6e0eec0aa82790076353c411834b0a424a7c0468041041a00fa00ec02f078a1d9c005801d02f609aa00ec4d502ba000c0c981a10cce1d841a5804f0f0a007408885dd096610e2017c15d0006064c0cf81ab036a07b489990dd1f1e08cc6f0402d808e21fc1e783d50326218c01684a51afe05741978e6726e6065419f8003024a1c846ba876108d648b2016c04710fe0f4c00c81cf085200bc0168049844200da017c15d050e07b401781be808f0f3c1ea8d810086502c0244043808625844ab83d5079e36041e98d5710b2011c024c2211929011e6ea831718421c949b98dce80870f546ea83cf1b020f4c6ab886510b2213443183c50086376c199881f26e6373c0238317008a30840aa803b0d6a122a023c495034e02fa022c449111e1942021cdd51b02010c022815901e23252022cdd503e6002c3b39123226644c4133880b2736373c127873112c643ac35a807c8087000c6ea815503e6002c04c8dcf12c61ad4007403b87961c92003c76f000d00c600089de805f0004001841f045a08dc22a8c1e804b1c245954013823e0004333817d002600ec012802f00d60004018402582fa047c01d84db017a0004009812f004a006c0ac803786ea12540b84025804a004c01d811f000204bc333817d090a0f7c05e8037033202ac2f0819a804b004c01d811f000204bc0be8801017a03e443f80251982055c6cf403b823e00040d486668027047c000866704720afc0094025800220e42ba80048027)) (q (ReplayFast.packedGroup 3 0x4ad40ae82f300160bbc16892fd04c2366c0108027070e008c28282b6801b007c116800f007a00a40f2815d03264bf420a800d1d664d8408c86b30a4e006a007c01705e6003c0068e9b0541005e1168017003100a60178029045a006622a8018805308b401780179106223400b401f8436007a012c42d0051007e012802b040a009400f801d004a007c0184025804a223443f802d184100c6110842c805b00b4017c1871ab20052016c179083100961028227003205e4012400b80160b42002c005006d00a6002841a8007000c1854027800a4102012c00527c1008e0018298803b001459e401b80061a3a00cc005183d) (q (ReplayFast.packedGroup 1 0xc00880010049001600f80050026000e001802b0326002401c801c801305fc001c0290006002c11c80090029000e001800b803e005c006800525da) (ReplayFast.packedGroup 0 0xa00040ae800680030004001812e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34883 : (runProg 6 (evenMask 217) (s34883,get4 s34883 0) p34883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h80 h84 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2890 u128 128),Z6995,(R u1 Z5 1)⟩,⟨(R Z721 u80 80),Z4155,Z7705,(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),Z5120,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2211,(R Z5806 u127 127),Z2211,Z2211⟩⟩,⟨⟨(R u8 Z159 8),(R u64 (R u60 Z3270 60) 64),Z7131,(R u8 Z159 8)⟩,⟨Z981,Z4450,Z7813,Z981⟩,⟨Z1735,Z5253,Z1735,Z1735⟩,⟨(R u109 Z2317 109),Z6358,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3546,Z7351,(R u8 Z366 8)⟩,⟨Z1154,(R (R Z4646 u103 103) u127 127),Z1154,Z1154⟩,⟨Z1859,(R Z5502 u127 127),Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z6739,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z555,Z3793,Z7552,Z555⟩,⟨Z1347,Z4997,Z1347,Z1347⟩,⟨Z2033,(R Z5662 u127 127),Z2033,Z2033⟩,⟨(R Z2756 u62 62),Z6863,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2982,Z7018,(R u65 Z32 65)⟩,⟨(R u16 (R u8 Z782 8) 16),Z4198,Z7735,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1529 93),(R Z5147 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2233,Z5966,Z2233,Z2233⟩⟩,⟨⟨(R u65 Z232 65),Z3335,Z7156,(R u65 Z232 65)⟩,⟨(R u84 Z1030 84),(R Z4511 u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1788,Z5273,Z1788,Z1788⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6458,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z459,Z3594,Z7375,Z459⟩,⟨Z1195,(R Z4707 u127 127),Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z5538,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),Z6767,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3866,Z7613,(R u16 Z572 16)⟩,⟨Z1377,(R Z5020 u127 127),Z1377,Z1377⟩,⟨(R (R Z2079 u72 72) u103 103),Z5698,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2783,Z6891,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u60 Z3053 60) 64),Z7061,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4235,Z7756,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5174,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u60 Z2256 60),Z6054,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3455,Z7248,(R Z295 u72 72)⟩,⟨(R u93 Z1077 93),Z4538,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R Z5302 u127 127),Z1823,Z1823⟩,⟨(R u109 Z2409 109),Z6554,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z499,Z3672,Z7494,Z499⟩,⟨(R u84 Z1228 84),Z4922,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1953,Z5587,Z1953,Z1953⟩,⟨(R u49 Z2590 49),Z6821,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z594,Z4066,Z7647,Z594⟩,⟨Z1411,(R Z5053 u127 127),Z1411,Z1411⟩,⟨Z2156,(R Z5726 u103 103),Z2156,Z2156⟩,⟨(R (R Z2837 u103 103) u127 127),Z6926,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R u60 Z3069 60) 64),Z7100,(R u1 Z102 1)⟩,⟨Z926,Z4356,Z7784,Z926⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5227 u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2289 u124 124),Z6131,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3501,Z7290,(R (R Z349 u72 72) u103 103)⟩,⟨Z1127,(R Z4587 u127 127),Z1127,Z1127⟩,⟨Z1839,Z5457,Z1839,Z1839⟩,⟨(R u49 Z2491 49),Z6713,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z531,Z3718,Z7524,Z531⟩,⟨(R u93 Z1292 93),(R Z4965 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z5620,Z1976,Z1976⟩,⟨(R u84 Z2661 84),Z6841,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4107,Z7674,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,Z5091,Z1445,Z1445⟩,⟨Z2178,(R Z5762 u103 103),Z2178,Z2178⟩,⟨(R u64 Z2857 64),Z6971,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2916,Z7002,(R u65 Z20 65)⟩,⟨Z750,Z4167,Z7713,Z750⟩,⟨(R u93 Z1491 93),Z5128,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2215,(R Z5824 u103 103),Z2215,Z2215⟩⟩,⟨⟨(R u84 Z177 84),(R u64 Z3274 64),Z7138,(R u84 Z177 84)⟩,⟨(R u84 Z1018 84),Z4456,Z7821,(R u84 Z1018 84)⟩,⟨Z1751,Z5259,Z1751,Z1751⟩,⟨(R u109 Z2322 109),Z6371,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3566,Z7356,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1169,Z4654,Z1169,Z1169⟩,⟨Z1863,Z5514,Z1863,Z1863⟩,⟨(R u49 Z2523 49),Z6743,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z560,Z3810,Z7571,Z560⟩,⟨Z1354,Z5003,Z1354,Z1354⟩,⟨(R u8 Z2037 8),(R Z5671 u127 127),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u126 Z2768 126),Z6867,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2996 u124 124),Z7025,(R u1 Z37 1)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4206,Z7739,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5153,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2238,Z5986,Z2238,Z2238⟩⟩,⟨⟨(R u8 Z251 8),Z3355,Z7165,(R u8 Z251 8)⟩,⟨(R u84 Z1034 84),Z4519,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1800,Z5280,Z1800,Z1800⟩,⟨(R u109 Z2362 109),Z6478,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z475,Z3632,Z7380,Z475⟩,⟨Z1199,(R Z4720 u127 127),Z1199,Z1199⟩,⟨Z1924,Z5547,Z1924,Z1924⟩,⟨(R u113 Z2556 113),Z6775,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3881,Z7621,(R u16 Z576 16)⟩,⟨Z1389,(R Z5028 u127 127),Z1389,Z1389⟩,⟨(R u45 Z2090 45),(R Z5709 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2796,Z6895,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u60 Z3057 60) 64),Z7083,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4250 u127 127),Z7764,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5186 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u60 Z2261 60),Z6070,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z299 u72 72),Z3464,Z7257,(R Z299 u72 72)⟩,⟨Z1091,(R Z4551 u127 127),Z1091,Z1091⟩,⟨Z1827,Z5420,Z1827,Z1827⟩,⟨Z2435,Z6574,Z2435,Z2435⟩⟩,⟨⟨Z506,Z3679,Z7502,Z506⟩,⟨(R u84 Z1234 84),Z4928,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨(R u113 Z2604 113),Z6825,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z601,Z4078,Z7654,Z601⟩,⟨Z1416,Z5062,Z1416,Z1416⟩,⟨Z2160,Z5732,Z2160,Z2160⟩,⟨Z2841,Z6950,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 (R u29 Z3121 29) 45),Z7111,(R u65 Z116 65)⟩,⟨(R Z957 u20 20),Z4378,Z7794,(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5234 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2293 u124 124),Z6146,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z3527,Z7320,(R u8 Z354 8)⟩,⟨Z1135,Z4595,Z1135,Z1135⟩,⟨Z1847,(R Z5463 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z6721,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z536,Z3724,Z7534,Z536⟩,⟨Z1307,(R Z4971 u103 103),Z1307,Z1307⟩,⟨Z1989,(R Z5637 u127 127),Z1989,Z1989⟩,⟨(R Z2675 u124 124),Z6848,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4120 u127 127),Z7683,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),Z5095,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2183,Z5770,Z2183,Z2183⟩,⟨Z2867,Z6975,Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2933 113),Z7006,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z4174,Z7719,(R Z772 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5137 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2220,(R Z5849 u127 127),Z2220,Z2220⟩⟩,⟨⟨(R u84 Z187 84),(R u64 Z3284 64),Z7143,(R u84 Z187 84)⟩,⟨(R u84 Z1022 84),Z4475,Z7830,(R u84 Z1022 84)⟩,⟨Z1760,Z5263,Z1760,Z1760⟩,⟨Z2329,Z6402,Z2329,Z2329⟩⟩,⟨⟨Z406,Z3574,Z7362,Z406⟩,⟨Z1180,(R Z4670 u127 127),Z1180,Z1180⟩,⟨Z1868,Z5528,Z1868,Z1868⟩,⟨(R u49 Z2528 49),Z6752,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z564,Z3820,Z7588,Z564⟩,⟨Z1358,Z5007,Z1358,Z1358⟩,⟨(R u8 Z2045 8),(R Z5681 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2773,Z6874,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u60 Z3009 60),Z7041,(R u1 Z41 1)⟩,⟨(R u16 Z790 16),Z4211,Z7745,(R u16 Z790 16)⟩,⟨Z1553,Z5159,Z1553,Z1553⟩,⟨Z2242,Z5998,Z2242,Z2242⟩⟩,⟨⟨Z267,Z3366,Z7181,Z267⟩,⟨(R u84 Z1038 84),Z4527,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1814 u103 103),(R Z5288 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2382,Z6533,Z2382,Z2382⟩⟩,⟨⟨Z486,Z3642,Z7385,Z486⟩,⟨(R u8 Z1204 8),Z4910,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1943,(R Z5562 u103 103),Z1943,Z1943⟩,⟨Z2575,Z6799,Z2575,Z2575⟩⟩,⟨⟨Z580,Z3885,Z7635,Z580⟩,⟨Z1396,Z5037,Z1396,Z1396⟩,⟨(R u109 Z2121 109),Z5713,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,Z6905,Z2805,Z2805⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z3061 60),Z7087,Z88⟩,⟨(R Z906 u20 20),Z4316,Z7773,(R Z906 u20 20)⟩,⟨(R u16 Z1623 16),Z5213,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2272,Z6106,Z2272,Z2272⟩⟩,⟨⟨(R u8 Z310 8),Z3488,Z7267,(R u8 Z310 8)⟩,⟨Z1106,(R Z4559 u103 103),Z1106,Z1106⟩,⟨Z1831,(R Z5430 u127 127),Z1831,Z1831⟩,⟨Z2472,Z6606,Z2472,Z2472⟩⟩,⟨⟨Z510,Z3684,Z7506,Z510⟩,⟨Z1242,Z4933,Z1242,Z1242⟩,⟨Z1966,Z5602,Z1966,Z1966⟩,⟨(R u113 Z2614 113),Z6831,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z611,Z4084,Z7662,Z611⟩,⟨(R u60 Z1426 60),Z5066,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2165,Z5738,Z2165,Z2165⟩,⟨Z2846,Z6954,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7120,(R u65 Z126 65)⟩,⟨(R u84 Z967 84),(R Z4392 u103 103),Z7801,(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2302 45),Z6178,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3533,Z7334,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1142,Z4608,Z1142,Z1142⟩,⟨Z1851,Z5469,Z1851,Z1851⟩,⟨(R u113 Z2510 113),Z6725,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z543,Z3738,Z7541,Z543⟩,⟨Z1322,Z4979,Z1322,Z1322⟩,⟨Z1996,(R Z5649 u127 127),Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z6853,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z684 16),Z4134,Z7691,(R u16 Z684 16)⟩,⟨(R u29 Z1471 29),(R Z5101 u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2189,Z5779,Z2189,Z2189⟩,⟨Z2873,Z6982,Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2956,Z7011,(R u65 Z28 65)⟩,⟨(R u16 Z778 16),(R Z4187 u127 127),Z7728,(R u16 Z778 16)⟩,⟨(R u29 Z1506 29),Z5141,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2225,Z5907,Z2225,Z2225⟩⟩,⟨⟨Z218,Z3320,Z7148,Z218⟩,⟨(R u84 Z1026 84),Z4498,Z7840,(R u84 Z1026 84)⟩,⟨Z1765,(R Z5269 u103 103),Z1765,Z1765⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3581,Z7367,(R u65 Z441 65)⟩,⟨Z1190,Z4680,Z1190,Z1190⟩,⟨(R u45 Z1873 45),(R Z5534 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2532 49),Z6757,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z568,Z3830,Z7598,Z568⟩,⟨Z1368,(R Z5013 u103 103),Z1368,Z1368⟩,⟨Z2068,(R Z5692 u127 127),Z2068,Z2068⟩,⟨(R u126 Z2777 126),Z6881,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3048 u124 124) u127 127),Z7056,(R u1 Z45 1)⟩,⟨(R u16 (R u8 Z795 8) 16),(R Z4223 u103 103),Z7750,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1566 29),(R Z5167 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u60 Z2250 60),Z6018,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z291,Z3427,Z7238,Z291⟩,⟨Z1042,Z4533,Z1042,Z1042⟩,⟨Z1819,Z5294,Z1819,Z1819⟩,⟨(R u45 Z2395 45),Z6539,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z492,Z3651,Z7395,Z492⟩,⟨(R u8 Z1215 8),Z4915,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1948,(R Z5576 u127 127),Z1948,Z1948⟩,⟨(R u49 Z2579 49),Z6813,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z584 16),Z4054,Z7643,(R u16 Z584 16)⟩,⟨Z1407,Z5043,Z1407,Z1407⟩,⟨Z2145,Z5720,Z2145,Z2145⟩,⟨Z2820,Z6920,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u60 Z3065 60) 64),Z7092,(R u1 Z92 1)⟩,⟨(R u84 Z921 84),Z4336,Z7778,(R u84 Z921 84)⟩,⟨Z1637,Z5222,Z1637,Z1637⟩,⟨Z2279,Z6118,Z2279,Z2279⟩⟩,⟨⟨Z340,Z3495,Z7278,Z340⟩,⟨Z1114,Z4567,Z1114,Z1114⟩,⟨Z1835,Z5450,Z1835,Z1835⟩,⟨(R (R Z2485 u80 80) u128 128),Z6681,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z519,Z3710,Z7514,Z519⟩,⟨(R u29 Z1260 29),Z4956,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,Z5612,Z1972,Z1972⟩,⟨Z2626,Z6835,Z2626,Z2626⟩⟩,⟨⟨Z615,Z4100,Z7668,Z615⟩,⟨Z1440,(R Z5072 u127 127),Z1440,Z1440⟩,⟨Z2174,(R Z5746 u127 127),Z2174,Z2174⟩,⟨Z2850,Z6962,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 (R Z3209 u125 125) 126),Z7126,(R u65 Z130 65)⟩,⟨(R u84 Z971 84),(R Z4418 u127 127),Z7806,(R u84 Z971 84)⟩,⟨Z1723,Z5248,Z1723,Z1723⟩,⟨(R u45 Z2312 45),Z6238,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3540,Z7339,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1146,(R Z4631 u103 103),Z1146,Z1146⟩,⟨Z1855,Z5475,Z1855,Z1855⟩,⟨(R u113 Z2514 113),Z6729,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z547,Z3763,Z7546,Z547⟩,⟨Z1333,Z4987,Z1333,Z1333⟩,⟨Z2003,Z5656,Z2003,Z2003⟩,⟨(R Z2731 u125 125),Z6858,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z715,Z4147,Z7699,Z715⟩,⟨(R u29 Z1479 29),(R Z5114 u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2204,(R Z5792 u103 103),Z2204,Z2204⟩,⟨Z2882,Z6990,Z2882,Z2882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2891 u128 128),Z6996,(R u1 Z9 1)⟩,⟨Z722,(R Z4159 u103 103),Z7706,Z722⟩,⟨(R u93 Z1487 93),Z5122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2212,Z5807,Z2212,Z2212⟩⟩,⟨⟨(R Z165 u20 20),(R u64 (R u60 Z3271 60) 64),Z7132,(R Z165 u20 20)⟩,⟨Z988,Z4451,Z7818,Z988⟩,⟨Z1736,Z5254,Z1736,Z1736⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3547,Z7353,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1155,(R (R Z4647 u103 103) u127 127),Z1155,Z1155⟩,⟨Z1860,Z5509,Z1860,Z1860⟩,⟨(R u113 Z2519 113),Z6740,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z556,Z3794,Z7555,Z556⟩,⟨Z1348,Z4998,Z1348,Z1348⟩,⟨(R u8 Z2034 8),(R Z5664 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2757,Z6864,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z2989 126),Z7019,(R u65 Z34 65)⟩,⟨(R u16 Z783 16),Z4199,Z7736,(R u16 Z783 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5148,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2235,Z5974,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z233 65),Z3339,Z7158,(R u65 Z233 65)⟩,⟨(R u84 Z1031 84),(R Z4512 u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1789,(R Z5276 u127 127),Z1789,Z1789⟩,⟨(R u109 Z2359 109),Z6462,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z463,Z3595,Z7377,Z463⟩,⟨Z1196,(R Z4708 u127 127),Z1196,Z1196⟩,⟨(R u109 Z1906 109),(R Z5541 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),Z6768,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z573,Z3868,Z7614,Z573⟩,⟨Z1380,(R Z5021 u103 103),Z1380,Z1380⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5701 u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2787,Z6892,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 Z3054 60),Z7064,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4238,Z7757,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5179,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2257,Z6055,Z2257,Z2257⟩⟩,⟨⟨(R Z296 u72 72),Z3458,Z7249,(R Z296 u72 72)⟩,⟨(R u93 Z1082 93),Z4539,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5303,Z1824,Z1824⟩,⟨(R u109 Z2412 109),Z6562,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z502,Z3674,Z7498,Z502⟩,⟨Z1229,Z4923,Z1229,Z1229⟩,⟨Z1954,Z5593,Z1954,Z1954⟩,⟨(R u49 Z2591 49),Z6822,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z595,Z4071,Z7650,Z595⟩,⟨Z1412,Z5058,Z1412,Z1412⟩,⟨Z2157,(R Z5727 u103 103),Z2157,Z2157⟩,⟨(R (R Z2838 u103 103) u127 127),Z6930,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 (R u60 Z3070 60) 64),Z7105,(R u1 Z103 1)⟩,⟨Z927,(R Z4366 u127 127),Z7785,Z927⟩,⟨(R (R Z1657 u80 80) u128 128),Z5229,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2290,Z6134,Z2290,Z2290⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3503,Z7307,(R (R Z350 u72 72) u103 103)⟩,⟨Z1131,(R Z4588 u127 127),Z1131,Z1131⟩,⟨Z1840,Z5458,Z1840,Z1840⟩,⟨(R u49 Z2494 49),Z6718,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z533,Z3719,Z7526,Z533⟩,⟨(R u93 Z1293 93),Z4967,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1983,(R Z5627 u103 103),Z1983,Z1983⟩,⟨(R u84 Z2667 84),Z6842,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4108,Z7676,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1447 84),Z5092,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2179,(R Z5764 u103 103),Z2179,Z2179⟩,⟨(R u64 Z2858 64),Z6972,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2921 113),Z7003,(R u65 Z21 65)⟩,⟨Z767,Z4170,Z7714,Z767⟩,⟨(R u93 Z1493 93),Z5132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2217,(R (R Z5827 u103 103) u127 127),Z2217,Z2217⟩⟩,⟨⟨(R u84 Z181 84),(R u64 (R u60 Z3281 60) 64),Z7139,(R u84 Z181 84)⟩,⟨(R u84 Z1019 84),(R Z4466 u127 127),Z7823,(R u84 Z1019 84)⟩,⟨Z1755,(R Z5260 u103 103),Z1755,Z1755⟩,⟨(R u109 Z2324 109),Z6374,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3568,Z7357,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1172,Z4655,Z1172,Z1172⟩,⟨Z1864,Z5516,Z1864,Z1864⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z561,Z3811,Z7576,Z561⟩,⟨Z1355,(R Z5004 u103 103),Z1355,Z1355⟩,⟨(R u8 Z2040 8),Z5674,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u126 Z2769 126),Z6869,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2999,Z7029,(R u1 Z38 1)⟩,⟨(R u16 Z787 16),Z4207,Z7741,(R u16 Z787 16)⟩,⟨(R u93 Z1534 93),(R Z5156 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2239,Z5989,Z2239,Z2239⟩⟩,⟨⟨(R u8 Z261 8),Z3357,Z7168,(R u8 Z261 8)⟩,⟨(R u84 Z1035 84),Z4520,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1811,Z5281,Z1811,Z1811⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6485,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z478,Z3633,Z7381,Z478⟩,⟨Z1200,Z4904,Z1200,Z1200⟩,⟨Z1925,(R Z5550 u127 127),Z1925,Z1925⟩,⟨(R u113 Z2557 113),Z6777,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3882,Z7625,(R u16 Z577 16)⟩,⟨Z1391,(R Z5031 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2110 109),Z5710,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,Z6896,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u60 Z3058 60) 64),Z7084,(R u65 Z70 65)⟩,⟨Z883,(R Z4251 u127 127),Z7769,Z883⟩,⟨(R u93 Z1593 93),(R Z5189 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u60 Z2262 60),Z6078,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z300,Z3465,Z7259,Z300⟩,⟨Z1095,(R Z4552 u127 127),Z1095,Z1095⟩,⟨Z1828,Z5425,Z1828,Z1828⟩,⟨(R u16 Z2453 16),Z6578,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z507,Z3680,Z7503,Z507⟩,⟨Z1236,(R Z4929 u103 103),Z1236,Z1236⟩,⟨Z1963,Z5599,Z1963,Z1963⟩,⟨(R u113 Z2605 113),Z6827,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z605,Z4079,Z7658,Z605⟩,⟨(R u60 Z1417 60),Z5063,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2161,Z5733,Z2161,Z2161⟩,⟨(R u64 Z2842 64),Z6951,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 (R u29 Z3124 29) 45),Z7114,(R u65 Z117 65)⟩,⟨(R Z959 u20 20),Z4379,Z7797,(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5236,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2297 45),Z6154,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3528,Z7326,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1137,Z4599,Z1137,Z1137⟩,⟨Z1848,Z5464,Z1848,Z1848⟩,⟨(R u113 Z2507 113),Z6722,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z537,Z3733,Z7537,Z537⟩,⟨Z1309,Z4974,Z1309,Z1309⟩,⟨Z1990,Z5639,Z1990,Z1990⟩,⟨Z2681,Z6849,Z2681,Z2681⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4122,Z7688,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1456 84),Z5096,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2184,(R Z5773 u127 127),Z2184,Z2184⟩,⟨Z2869,Z6976,Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u113 Z2934 113),Z7007,(R u65 Z25 65)⟩,⟨(R Z773 u80 80),Z4175,Z7720,(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),Z5138,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2222,(R Z5856 u127 127),Z2222,Z2222⟩⟩,⟨⟨(R Z189 u72 72),Z3317,Z7145,(R Z189 u72 72)⟩,⟨(R u84 Z1023 84),Z4476,Z7834,(R u84 Z1023 84)⟩,⟨Z1761,Z5264,Z1761,Z1761⟩,⟨(R u45 Z2330 45),Z6410,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3575,Z7363,(R u1 Z408 1)⟩,⟨Z1182,(R Z4671 u127 127),Z1182,Z1182⟩,⟨Z1869,(R Z5531 u127 127),Z1869,Z1869⟩,⟨(R u49 Z2529 49),Z6753,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z565,Z3821,Z7590,Z565⟩,⟨Z1359,Z5008,Z1359,Z1359⟩,⟨(R u8 Z2046 8),(R Z5683 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u126 Z2774 126),Z6875,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3018,Z7044,(R u1 Z42 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4212,Z7746,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1557 29),Z5160,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2244,Z6002,Z2244,Z2244⟩⟩,⟨⟨Z281,Z3413,Z7183,Z281⟩,⟨(R u84 Z1039 84),Z4528,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1815,(R (R Z5291 u103 103) u127 127),Z1815,Z1815⟩,⟨(R u45 Z2383 45),Z6534,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z488,Z3644,Z7386,Z488⟩,⟨Z1205,Z4911,Z1205,Z1205⟩,⟨Z1945,(R (R Z5565 u103 103) u127 127),Z1945,Z1945⟩,⟨(R u49 Z2576 49),Z6801,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z581,Z4050,Z7636,Z581⟩,⟨Z1401,Z5038,Z1401,Z1401⟩,⟨(R u109 Z2122 109),(R Z5716 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,Z6908,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u60 Z3062 60),Z7088,(R u1 Z89 1)⟩,⟨(R Z907 u20 20),Z4327,Z7774,(R Z907 u20 20)⟩,⟨(R u64 Z1624 64),Z5216,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2273,Z6113,Z2273,Z2273⟩⟩,⟨⟨Z314,Z3489,Z7273,Z314⟩,⟨Z1107,(R Z4560 u103 103),Z1107,Z1107⟩,⟨Z1832,Z5432,Z1832,Z1832⟩,⟨(R Z2482 u128 128),Z6614,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z511,Z3688,Z7510,Z511⟩,⟨(R u84 Z1245 84),(R Z4936 u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1968,Z5603,Z1968,Z1968⟩,⟨(R u113 Z2615 113),Z6832,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4087,Z7663,(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),Z5067,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2166,Z5739,Z2166,Z2166⟩,⟨Z2847,Z6959,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7121,(R u65 Z127 65)⟩,⟨(R u84 Z968 84),Z4399,Z7803,(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5243,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2304 45),Z6186,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3534,Z7335,(R u8 Z359 8)⟩,⟨Z1143,(R Z4619 u127 127),Z1143,Z1143⟩,⟨Z1852,(R Z5472 u127 127),Z1852,Z1852⟩,⟨(R u113 Z2511 113),Z6726,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z544,Z3739,Z7542,Z544⟩,⟨Z1323,Z4980,Z1323,Z1323⟩,⟨Z1998,Z5653,Z1998,Z1998⟩,⟨(R u113 Z2714 113),Z6854,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z686 16),Z4139,Z7695,(R u16 Z686 16)⟩,⟨(R u29 Z1472 29),Z5104,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2197,(R Z5782 u127 127),Z2197,Z2197⟩,⟨Z2876,Z6983,Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u60 Z2962 60),Z7014,(R u65 Z29 65)⟩,⟨(R u16 (R u8 Z779 8) 16),(R Z4188 u127 127),Z7730,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1508 29),Z5142,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2229,Z5954,Z2229,Z2229⟩⟩,⟨⟨(R u65 Z221 65),Z3325,Z7150,(R u65 Z221 65)⟩,⟨(R u84 Z1027 84),Z4499,Z7844,(R u84 Z1027 84)⟩,⟨Z1770,Z5270,Z1770,Z1770⟩,⟨(R u45 Z2338 45),Z6434,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3585,Z7368,(R u65 Z446 65)⟩,⟨Z1191,(R Z4691 u127 127),Z1191,Z1191⟩,⟨(R u45 Z1879 45),Z5535,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2549 113),Z6758,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z569,Z3837,Z7605,Z569⟩,⟨Z1369,Z5015,Z1369,Z1369⟩,⟨Z2070,Z5693,Z2070,Z2070⟩,⟨(R u126 Z2778 126),Z6887,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3049 u124 124),Z7057,(R u65 Z62 65)⟩,⟨(R u16 (R u8 Z797 8) 16),(R Z4224 u103 103),Z7751,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1567 29),(R Z5168 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2251,Z6022,Z2251,Z2251⟩⟩,⟨⟨Z292,Z3433,Z7239,Z292⟩,⟨(R u29 Z1044 29),Z4534,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R Z5297 u127 127),Z1820,Z1820⟩,⟨(R u45 Z2396 45),Z6541,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z496,Z3653,Z7489,Z496⟩,⟨(R u8 Z1217 8),Z4916,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1949,Z5577,Z1949,Z1949⟩,⟨(R u49 Z2587 49),Z6818,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z585,Z4055,Z7644,Z585⟩,⟨Z1408,(R Z5046 u127 127),Z1408,Z1408⟩,⟨Z2150,Z5721,Z2150,Z2150⟩,⟨(R (R Z2834 u103 103) u127 127),Z6922,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u60 Z3066 60),Z7093,(R u1 Z99 1)⟩,⟨(R u84 Z922 84),Z4347,Z7779,(R u84 Z922 84)⟩,⟨(R Z1653 u80 80),Z5223,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2281,Z6122,Z2281,Z2281⟩⟩,⟨⟨Z343,Z3496,Z7280,Z343⟩,⟨Z1116,Z4571,Z1116,Z1116⟩,⟨Z1836,Z5454,Z1836,Z1836⟩,⟨(R (R Z2486 u80 80) u128 128),Z6682,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z522,Z3712,Z7515,Z522⟩,⟨(R u29 Z1261 29),Z4957,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,Z5613,Z1973,Z1973⟩,⟨Z2628,Z6837,Z2628,Z2628⟩⟩,⟨⟨(R Z616 u80 80),Z4103,Z7669,(R Z616 u80 80)⟩,⟨(R u84 Z1441 84),Z5088,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2175,(R Z5749 u127 127),Z2175,Z2175⟩,⟨(R u64 Z2851 64),Z6964,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3216 64),Z7128,Z139⟩,⟨(R u84 Z972 84),(R Z4420 u127 127),Z7808,(R u84 Z972 84)⟩,⟨Z1729,Z5249,Z1729,Z1729⟩,⟨(R u109 Z2313 109),Z6246,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3542,Z7341,(R u8 Z363 8)⟩,⟨Z1147,(R Z4634 u103 103),Z1147,Z1147⟩,⟨Z1856,(R Z5480 u127 127),Z1856,Z1856⟩,⟨(R u113 Z2515 113),Z6734,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z548,Z3765,Z7547,Z548⟩,⟨Z1337,(R Z4990 u127 127),Z1337,Z1337⟩,⟨Z2030,Z5657,Z2030,Z2030⟩,⟨Z2734,Z6859,Z2734,Z2734⟩⟩,⟨⟨(R Z718 u80 80),Z4148,Z7700,(R Z718 u80 80)⟩,⟨(R u29 Z1483 29),Z5116,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2205,(R (R Z5795 u103 103) u127 127),Z2205,Z2205⟩,⟨Z2885,Z6992,Z2885,Z2885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z2892 u128 128),Z6999,(R u1 Z18 1)⟩,⟨Z724,(R Z4160 u103 103),Z7710,Z724⟩,⟨(R u93 Z1489 93),Z5123,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2213,(R Z5813 u127 127),Z2213,Z2213⟩⟩,⟨⟨(R u84 Z175 84),(R u64 Z3272 64),Z7135,(R u84 Z175 84)⟩,⟨(R u84 Z1016 84),Z4454,Z7819,(R u84 Z1016 84)⟩,⟨Z1737,(R Z5257 u127 127),Z1737,Z1737⟩,⟨(R u109 Z2319 109),Z6369,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3563,Z7354,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1158,(R (R Z4648 u103 103) u127 127),Z1158,Z1158⟩,⟨Z1861,Z5510,Z1861,Z1861⟩,⟨(R u113 Z2521 113),Z6741,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z557,Z3799,Z7559,Z557⟩,⟨Z1349,(R Z5001 u127 127),Z1349,Z1349⟩,⟨Z2035,Z5667,Z2035,Z2035⟩,⟨(R u126 Z2762 126),Z6865,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z2990 126),Z7020,Z35⟩,⟨(R u16 Z784 16),Z4202,Z7737,(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),(R Z5149 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2236,Z5978,Z2236,Z2236⟩⟩,⟨⟨Z244,Z3351,Z7159,Z244⟩,⟨(R u84 Z1032 84),Z4515,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1791,(R Z5277 u103 103),Z1791,Z1791⟩,⟨(R u109 Z2360 109),Z6466,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z471,Z3613,Z7378,Z471⟩,⟨Z1197,(R Z4718 u127 127),Z1197,Z1197⟩,⟨(R u109 Z1917 109),(R Z5543 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2554 113),Z6772,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z574,Z3875,Z7616,Z574⟩,⟨Z1382,Z5024,Z1382,Z1382⟩,⟨(R Z2082 u72 72),(R Z5704 u127 127),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2791,Z6893,Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z3055 60),Z7066,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4239,Z7759,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5182 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 Z2258 60),Z6062,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3460,Z7251,(R Z297 u72 72)⟩,⟨(R u93 Z1083 93),Z4540,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R Z5306 u127 127),Z1825,Z1825⟩,⟨(R u109 Z2421 109),Z6569,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z503,Z3675,Z7499,Z503⟩,⟨Z1231,Z4926,Z1231,Z1231⟩,⟨Z1957,Z5594,Z1957,Z1957⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z599,Z4074,Z7652,Z599⟩,⟨Z1413,Z5059,Z1413,Z1413⟩,⟨Z2158,(R Z5728 u103 103),Z2158,Z2158⟩,⟨(R (R Z2839 u103 103) u127 127),Z6946,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 (R u60 Z3071 60) 64),Z7107,(R u1 Z104 1)⟩,⟨Z934,Z4370,Z7789,Z934⟩,⟨(R (R Z1658 u80 80) u128 128),Z5230,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2291 u124 124),Z6138,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3505,Z7308,(R (R Z351 u72 72) u103 103)⟩,⟨Z1133,(R Z4591 u103 103),Z1133,Z1133⟩,⟨Z1845,Z5459,Z1845,Z1845⟩,⟨(R u49 Z2497 49),Z6719,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z534,Z3721,Z7531,Z534⟩,⟨(R u93 Z1299 93),Z4968,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1984,(R (R Z5631 u103 103) u127 127),Z1984,Z1984⟩,⟨(R u84 Z2670 84),Z6843,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4118 u127 127),Z7680,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),Z5093,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2180,(R (R Z5767 u103 103) u127 127),Z2180,Z2180⟩,⟨Z2859,Z6973,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2927 113),Z7004,(R u65 Z22 65)⟩,⟨Z768,Z4171,Z7715,Z768⟩,⟨(R u93 Z1494 93),Z5133,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2218,(R (R Z5834 u103 103) u127 127),Z2218,Z2218⟩⟩,⟨⟨Z182,(R u64 (R u60 Z3282 60) 64),Z7141,Z182⟩,⟨(R u84 Z1020 84),(R Z4467 u127 127),Z7825,(R u84 Z1020 84)⟩,⟨Z1756,Z5261,Z1756,Z1756⟩,⟨(R u109 Z2326 109),Z6386,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3570,Z7358,(R u8 Z372 8)⟩,⟨Z1175,Z4659,Z1175,Z1175⟩,⟨Z1866,(R Z5520 u127 127),Z1866,Z1866⟩,⟨(R u49 Z2525 49),Z6746,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z562,Z3813,Z7579,Z562⟩,⟨Z1356,Z5005,Z1356,Z1356⟩,⟨Z2041,Z5676,Z2041,Z2041⟩,⟨Z2770,Z6871,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z3005 60),Z7034,(R u1 Z39 1)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4208,Z7742,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5157 u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2240,Z5990,Z2240,Z2240⟩⟩,⟨⟨(R u8 Z262 8),Z3359,Z7176,(R u8 Z262 8)⟩,⟨(R u84 Z1036 84),(R Z4523 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1812 u103 103),(R Z5284 u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2364 109),Z6487,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z483,Z3639,Z7383,Z483⟩,⟨Z1201,Z4906,Z1201,Z1201⟩,⟨Z1934,Z5555,Z1934,Z1934⟩,⟨(R u113 Z2558 113),Z6795,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z578 16),Z3883,Z7633,(R u16 Z578 16)⟩,⟨Z1394,(R Z5032 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2115 109),Z5711,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2801,Z6897,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u60 Z3059 60) 64),Z7085,(R u65 Z71 65)⟩,⟨(R Z904 u20 20),(R Z4252 u127 127),Z7770,(R Z904 u20 20)⟩,⟨(R Z1604 u127 127),Z5211,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2269,Z6081,Z2269,Z2269⟩⟩,⟨⟨(R u8 Z308 8),Z3467,Z7263,(R u8 Z308 8)⟩,⟨Z1096,Z4555,Z1096,Z1096⟩,⟨Z1829,Z5426,Z1829,Z1829⟩,⟨(R u64 (R u16 Z2455 16) 64),Z6586,(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨Z508,Z3682,Z7504,Z508⟩,⟨(R u84 Z1238 84),Z4931,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1964,(R Z5600 u103 103),Z1964,Z1964⟩,⟨(R u113 Z2612 113),Z6829,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z606,Z4080,Z7660,Z606⟩,⟨(R u60 Z1420 60),Z5064,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2162,Z5734,Z2162,Z2162⟩,⟨Z2844,Z6952,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 (R u29 Z3125 29) 45),Z7116,(R u65 Z118 65)⟩,⟨(R Z960 u20 20),Z4380,Z7798,(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5237,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2298 45),Z6155,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3530,Z7328,(R u8 Z356 8)⟩,⟨Z1138,Z4603,Z1138,Z1138⟩,⟨Z1849,(R Z5465 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z6723,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z539,Z3735,Z7539,Z539⟩,⟨Z1315,Z4975,Z1315,Z1315⟩,⟨Z1994,Z5643,Z1994,Z1994⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z671,Z4123,Z7689,Z671⟩,⟨(R Z1462 u124 124),Z5097,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2185,Z5774,Z2185,Z2185⟩,⟨Z2870,Z6977,Z2870,Z2870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2942 u125 125),Z7009,(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4176,Z7721,(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),Z5139,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2223,(R Z5859 u127 127),Z2223,Z2223⟩⟩,⟨⟨Z194,Z3318,Z7146,Z194⟩,⟨(R u84 Z1024 84),Z4492,Z7835,(R u84 Z1024 84)⟩,⟨Z1762,(R Z5267 u127 127),Z1762,Z1762⟩,⟨(R u45 Z2331 45),Z6414,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3578,Z7364,(R u65 Z434 65)⟩,⟨Z1184,Z4675,Z1184,Z1184⟩,⟨Z1870,Z5532,Z1870,Z1870⟩,⟨(R u49 Z2530 49),Z6754,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3823,Z7592,(R u16 Z566 16)⟩,⟨Z1360,(R Z5011 u127 127),Z1360,Z1360⟩,⟨(R u8 Z2049 8),(R (R Z5686 u103 103) u127 127),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u126 Z2775 126),Z6876,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3046 u124 124) u127 127),Z7054,(R u1 Z43 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4215,Z7748,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1564 29),Z5161,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2245 60),Z6006,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z282,Z3417,Z7207,Z282⟩,⟨(R u84 Z1040 84),Z4531,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1817 u103 103),Z5292,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2393 45),Z6537,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z489,Z3647,Z7390,Z489⟩,⟨(R u8 Z1209 8),Z4912,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1946,Z5568,Z1946,Z1946⟩,⟨(R u49 Z2577 49),Z6804,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z582 16),Z4051,Z7639,(R u16 Z582 16)⟩,⟨Z1404,(R Z5041 u127 127),Z1404,Z1404⟩,⟨Z2133,(R Z5717 u103 103),Z2133,Z2133⟩,⟨Z2810,Z6911,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 (R u60 Z3063 60) 64),Z7089,(R u1 Z90 1)⟩,⟨Z908,Z4331,Z7776,Z908⟩,⟨(R u64 (R u16 Z1625 16) 64),Z5217,(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨Z2275,Z6114,Z2275,Z2275⟩⟩,⟨⟨Z315,Z3491,Z7275,Z315⟩,⟨Z1108,Z4563,Z1108,Z1108⟩,⟨Z1833,Z5438,Z1833,Z1833⟩,⟨(R Z2483 u80 80),Z6630,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z512,Z3707,Z7512,Z512⟩,⟨(R Z1251 u72 72),Z4954,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1969,Z5604,Z1969,Z1969⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4095,Z7665,(R Z613 u80 80)⟩,⟨(R u60 Z1432 60),Z5068,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2170,(R Z5742 u127 127),Z2170,Z2170⟩,⟨(R u64 Z2848 64),Z6960,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7122,(R u65 Z128 65)⟩,⟨(R u84 Z969 84),Z4403,Z7804,(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5246 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2305 45),Z6194,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3536,Z7336,(R u8 Z360 8)⟩,⟨Z1144,(R Z4623 u103 103),Z1144,Z1144⟩,⟨Z1853,(R Z5473 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2512 113),Z6727,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z545,Z3741,Z7543,Z545⟩,⟨Z1327,(R Z4983 u103 103),Z1327,Z1327⟩,⟨Z1999,Z5654,Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z6856,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z696,Z4143,Z7697,Z696⟩,⟨(R u29 Z1477 29),Z5110,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2198,(R Z5785 u127 127),Z2198,Z2198⟩,⟨Z2878,Z6984,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u126 Z2978 126),Z7016,(R u65 Z30 65)⟩,⟨(R u16 Z780 16),Z4194,Z7733,(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),Z5143,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2230,Z5958,Z2230,Z2230⟩⟩,⟨⟨(R u65 Z226 65),Z3328,Z7152,(R u65 Z226 65)⟩,⟨(R u84 Z1028 84),Z4500,Z7846,(R u84 Z1028 84)⟩,⟨Z1772,Z5271,Z1772,Z1772⟩,⟨(R u109 Z2356 109),Z6450,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3589,Z7371,(R u65 Z447 65)⟩,⟨Z1193,(R Z4692 u127 127),Z1193,Z1193⟩,⟨(R u45 Z1885 45),Z5536,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2550 113),Z6759,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3854,Z7607,(R u16 Z570 16)⟩,⟨Z1370,Z5016,Z1370,Z1370⟩,⟨Z2073,Z5694,Z2073,Z2073⟩,⟨Z2779,Z6888,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3050 u124 124) u127 127),Z7059,(R u65 Z63 65)⟩,⟨(R u16 Z800 16),Z4231,Z7752,(R u16 Z800 16)⟩,⟨(R u29 Z1568 29),(R (R Z5171 u103 103) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u60 Z2252 60),Z6030,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z293,Z3451,Z7241,Z293⟩,⟨(R u93 Z1070 93),Z4535,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5298,Z1821,Z1821⟩,⟨(R u45 Z2397 45),Z6542,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z497,Z3656,Z7490,Z497⟩,⟨(R u8 Z1221 8),Z4917,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1950,(R Z5580 u127 127),Z1950,Z1950⟩,⟨(R u49 Z2588 49),Z6819,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z589,Z4056,Z7645,Z589⟩,⟨Z1409,Z5047,Z1409,Z1409⟩,⟨Z2151,(R Z5724 u127 127),Z2151,Z2151⟩,⟨(R Z2835 u127 127),Z6923,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u60 Z3067 60),Z7095,(R u1 Z100 1)⟩,⟨(R u84 Z923 84),Z4351,Z7780,(R u84 Z923 84)⟩,⟨(R Z1654 u128 128),Z5224,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2283,Z6126,Z2283,Z2283⟩⟩,⟨⟨(R Z347 u72 72),Z3498,Z7281,(R Z347 u72 72)⟩,⟨Z1119,Z4575,Z1119,Z1119⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R (R Z2487 u80 80) u128 128),Z6683,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z528,Z3715,Z7522,Z528⟩,⟨(R u93 Z1281 93),Z4961,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,(R Z5616 u127 127),Z1974,Z1974⟩,⟨(R u60 Z2645 60),Z6839,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4104,Z7670,(R Z617 u80 80)⟩,⟨Z1442,Z5089,Z1442,Z1442⟩,⟨Z2176,Z5756,Z2176,Z2176⟩,⟨Z2853,Z6965,Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z141,Z3237,Z7129,Z141⟩,⟨Z979,Z4432,Z7809,Z979⟩,⟨Z1730,(R Z5250 u103 103),Z1730,Z1730⟩,⟨(R u109 Z2314 109),Z6262,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3543,Z7346,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1148,(R Z4635 u103 103),Z1148,Z1148⟩,⟨Z1857,(R Z5484 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2516 113),Z6737,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z550,Z3767,Z7548,Z550⟩,⟨Z1342,Z4991,Z1342,Z1342⟩,⟨Z2031,Z5658,Z2031,Z2031⟩,⟨Z2750,Z6860,Z2750,Z2750⟩⟩,⟨⟨(R Z719 u80 80),Z4151,Z7701,(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),Z5118,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2209,Z5798,Z2209,Z2209⟩,⟨(R Z2887 u128 128),Z6993,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2893,Z7001,(R u65 Z19 65)⟩,⟨(R u16 Z729 16),Z4163,Z7712,(R u16 Z729 16)⟩,⟨(R u93 Z1490 93),(R Z5126 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2214,(R Z5819 u103 103),Z2214,Z2214⟩⟩,⟨⟨Z176,(R u64 Z3273 64),Z7137,Z176⟩,⟨(R u84 Z1017 84),Z4455,Z7820,(R u84 Z1017 84)⟩,⟨Z1749,Z5258,Z1749,Z1749⟩,⟨(R u109 Z2321 109),Z6370,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3564,Z7355,(R u8 Z369 8)⟩,⟨Z1167,Z4651,Z1167,Z1167⟩,⟨Z1862,(R Z5513 u103 103),Z1862,Z1862⟩,⟨Z2522,Z6742,Z2522,Z2522⟩⟩,⟨⟨Z559,Z3800,Z7567,Z559⟩,⟨Z1353,Z5002,Z1353,Z1353⟩,⟨Z2036,Z5668,Z2036,Z2036⟩,⟨Z2764,Z6866,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z2991 126),Z7022,(R u1 Z36 1)⟩,⟨(R u16 (R u8 Z785 8) 16),Z4203,Z7738,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1532 93),Z5152,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2237,Z5982,Z2237,Z2237⟩⟩,⟨⟨Z247,Z3352,Z7161,Z247⟩,⟨(R u84 Z1033 84),Z4516,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1799,Z5279,Z1799,Z1799⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6470,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z472,Z3620,Z7379,Z472⟩,⟨Z1198,(R Z4719 u127 127),Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z5546,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2555 113),Z6774,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z575,Z3880,Z7618,Z575⟩,⟨Z1383,Z5025,Z1383,Z1383⟩,⟨(R u45 Z2084 45),Z5708,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2795,Z6894,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z3056 60),Z7082,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4240,Z7761,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5183,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2259 60),Z6066,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z298,Z3463,Z7255,Z298⟩,⟨(R u93 Z1088 93),(R Z4550 u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1826,(R Z5309 u127 127),Z1826,Z1826⟩,⟨(R (R Z2433 u103 103) u127 127),Z6570,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z504,Z3677,Z7501,Z504⟩,⟨(R u84 Z1232 84),Z4927,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1960,(R Z5597 u127 127),Z1960,Z1960⟩,⟨(R u113 Z2603 113),Z6824,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z600,Z4076,Z7653,Z600⟩,⟨Z1414,Z5061,Z1414,Z1414⟩,⟨Z2159,(R (R Z5731 u103 103) u127 127),Z2159,Z2159⟩,⟨Z2840,Z6949,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u60 Z3072 60),Z7110,(R u65 Z115 65)⟩,⟨Z936,Z4374,Z7792,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5231,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2292 u124 124),Z6142,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3506,Z7312,(R Z352 u103 103)⟩,⟨Z1134,(R Z4592 u103 103),Z1134,Z1134⟩,⟨Z1846,Z5460,Z1846,Z1846⟩,⟨(R u49 Z2505 49),Z6720,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z535,Z3722,Z7532,Z535⟩,⟨Z1304,Z4969,Z1304,Z1304⟩,⟨Z1987,Z5633,Z1987,Z1987⟩,⟨(R u84 Z2673 84),Z6846,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4119 u127 127),Z7682,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,(R Z5094 u103 103),Z1451,Z1451⟩,⟨Z2182,Z5769,Z2182,Z2182⟩,⟨(R u64 Z2860 64),Z6974,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2928 113),Z7005,(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4172,Z7716,(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),Z5134,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2219,Z5839,Z2219,Z2219⟩⟩,⟨⟨(R u84 Z183 84),(R u64 (R u60 Z3283 60) 64),Z7142,(R u84 Z183 84)⟩,⟨(R u84 Z1021 84),Z4471,Z7828,(R u84 Z1021 84)⟩,⟨Z1759,Z5262,Z1759,Z1759⟩,⟨(R (R u109 Z2328 109) u125 125),Z6390,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3572,Z7360,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1177,Z4660,Z1177,Z1177⟩,⟨Z1867,(R Z5524 u103 103),Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z6748,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z563,Z3818,Z7581,Z563⟩,⟨Z1357,Z5006,Z1357,Z1357⟩,⟨(R u8 Z2043 8),(R Z5679 u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u126 Z2771 126),Z6872,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u60 Z3006 60),Z7039,(R u1 Z40 1)⟩,⟨(R u16 Z789 16),Z4210,Z7743,(R u16 Z789 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5158,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2241,Z5994,Z2241,Z2241⟩⟩,⟨⟨(R u8 Z263 8),Z3365,Z7177,(R u8 Z263 8)⟩,⟨(R u84 Z1037 84),(R Z4524 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1813 u103 103),(R Z5286 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6502,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z485,Z3641,Z7384,Z485⟩,⟨Z1203,Z4907,Z1203,Z1203⟩,⟨Z1937,(R Z5560 u103 103),Z1937,Z1937⟩,⟨Z2574,Z6798,Z2574,Z2574⟩⟩,⟨⟨Z579,Z3884,Z7634,Z579⟩,⟨Z1395,(R (R Z5035 u103 103) u127 127),Z1395,Z1395⟩,⟨(R u109 Z2116 109),Z5712,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2803,Z6898,Z2803,Z2803⟩⟩⟩,⟨⟨⟨Z87,(R u60 Z3060 60),Z7086,Z87⟩,⟨(R Z905 u20 20),Z4314,Z7771,(R Z905 u20 20)⟩,⟨Z1606,Z5212,Z1606,Z1606⟩,⟨Z2270,Z6102,Z2270,Z2270⟩⟩,⟨⟨(R u8 Z309 8),Z3471,Z7266,(R u8 Z309 8)⟩,⟨Z1101,Z4556,Z1101,Z1101⟩,⟨Z1830,Z5427,Z1830,Z1830⟩,⟨Z2466,Z6602,Z2466,Z2466⟩⟩,⟨⟨Z509,Z3683,Z7505,Z509⟩,⟨(R u84 Z1240 84),Z4932,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1965,Z5601,Z1965,Z1965⟩,⟨(R u113 Z2613 113),Z6830,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z607,Z4083,Z7661,Z607⟩,⟨(R u60 Z1423 60),(R Z5065 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2164,(R Z5737 u127 127),Z2164,Z2164⟩,⟨(R u64 Z2845 64),Z6953,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z3202 126),Z7119,(R u65 Z125 65)⟩,⟨Z962,Z4387,Z7799,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5241,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2299 45),Z6170,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3531,Z7332,(R u8 Z357 8)⟩,⟨Z1140,Z4607,Z1140,Z1140⟩,⟨Z1850,Z5468,Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z6724,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z541,Z3737,Z7540,Z541⟩,⟨Z1321,(R Z4978 u127 127),Z1321,Z1321⟩,⟨Z1995,(R Z5646 u127 127),Z1995,Z1995⟩,⟨(R u113 Z2708 113),Z6851,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4124,Z7690,(R u16 Z682 16)⟩,⟨(R u29 Z1469 29),Z5098,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2187,Z5775,Z2187,Z2187⟩,⟨Z2872,Z6980,Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2946,Z7010,(R u65 Z27 65)⟩,⟨Z776,(R Z4186 u127 127),Z7725,Z776⟩,⟨(R u29 Z1505 29),(R Z5140 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2224,(R Z5865 u127 127),Z2224,Z2224⟩⟩,⟨⟨(R u1 Z195 1),Z3319,Z7147,(R u1 Z195 1)⟩,⟨(R u84 Z1025 84),Z4495,Z7838,(R u84 Z1025 84)⟩,⟨Z1763,Z5268,Z1763,Z1763⟩,⟨(R u45 Z2334 45),Z6418,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3579,Z7366,(R u65 Z440 65)⟩,⟨Z1186,Z4679,Z1186,Z1186⟩,⟨Z1871,Z5533,Z1871,Z1871⟩,⟨(R u49 Z2531 49),Z6755,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z567,Z3825,Z7597,Z567⟩,⟨Z1365,Z5012,Z1365,Z1365⟩,⟨Z2067,Z5689,Z2067,Z2067⟩,⟨Z2776,Z6879,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3047 u124 124) u127 127),Z7055,(R u1 Z44 1)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4219,Z7749,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5164 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2246,Z6014,Z2246,Z2246⟩⟩,⟨⟨Z290,Z3422,Z7231,Z290⟩,⟨(R u84 Z1041 84),Z4532,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1818,Z5293,Z1818,Z1818⟩,⟨(R u45 Z2394 45),Z6538,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z491,Z3649,Z7393,Z491⟩,⟨(R u8 Z1211 8),(R Z4913 u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1947,Z5573,Z1947,Z1947⟩,⟨(R u49 Z2578 49),Z6811,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z583 16),Z4052,Z7641,(R u16 Z583 16)⟩,⟨Z1406,Z5042,Z1406,Z1406⟩,⟨Z2136,Z5719,Z2136,Z2136⟩,⟨Z2817,Z6915,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u60 Z3064 60) 64),Z7091,(R u1 Z91 1)⟩,⟨(R u84 Z920 84),Z4332,Z7777,(R u84 Z920 84)⟩,⟨(R u64 (R u16 Z1626 16) 64),(R Z5221 u127 127),(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨Z2277,Z6115,Z2277,Z2277⟩⟩,⟨⟨Z320,Z3493,Z7276,Z320⟩,⟨Z1111,Z4564,Z1111,Z1111⟩,⟨Z1834,Z5449,Z1834,Z1834⟩,⟨(R (R Z2484 u80 80) u128 128),Z6658,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z518,Z3708,Z7513,Z518⟩,⟨(R u29 Z1255 29),Z4955,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z5607 u127 127),Z1971,Z1971⟩,⟨(R u113 Z2617 113),Z6834,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4099,Z7667,(R Z614 u80 80)⟩,⟨(R Z1434 u20 20),Z5069,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2171,Z5743,Z2171,Z2171⟩,⟨(R u64 Z2849 64),Z6961,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7124,(R u65 Z129 65)⟩,⟨(R u84 Z970 84),Z4408,Z7805,(R u84 Z970 84)⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨(R u45 Z2306 45),Z6202,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3538,Z7337,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1145,(R Z4627 u103 103),Z1145,Z1145⟩,⟨Z1854,Z5474,Z1854,Z1854⟩,⟨(R u113 Z2513 113),Z6728,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z546,Z3756,Z7544,Z546⟩,⟨Z1330,Z4986,Z1330,Z1330⟩,⟨Z2001,(R Z5655 u103 103),Z2001,Z2001⟩,⟨(R u113 Z2726 113),Z6857,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z714,Z4146,Z7698,Z714⟩,⟨(R u29 Z1478 29),Z5111,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2199,(R Z5791 u103 103),Z2199,Z2199⟩,⟨Z2879,Z6986,Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 Z2979 126),Z7017,(R u65 Z31 65)⟩,⟨(R u16 Z781 16),Z4195,Z7734,(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),Z5144,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2232,Z5962,Z2232,Z2232⟩⟩,⟨⟨(R u65 Z227 65),Z3333,Z7153,(R u65 Z227 65)⟩,⟨(R u84 Z1029 84),(R Z4510 u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1787,Z5272,Z1787,Z1787⟩,⟨(R u109 Z2357 109),Z6454,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z455,Z3591,Z7372,Z455⟩,⟨Z1194,Z4695,Z1194,Z1194⟩,⟨(R u45 Z1886 45),Z5537,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2551 113),Z6762,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3861,Z7612,(R u16 Z571 16)⟩,⟨Z1374,Z5017,Z1374,Z1374⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5697 u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z2780 126),Z6889,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3051 u127 127),Z7060,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4232,Z7754,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5173,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u60 Z2254 60),Z6053,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R Z294 u72 72),Z3452,Z7243,(R Z294 u72 72)⟩,⟨(R u93 Z1076 93),Z4536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5299,Z1822,Z1822⟩,⟨(R u45 Z2398 45),Z6546,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z498,Z3671,Z7493,Z498⟩,⟨(R Z1223 u20 20),(R Z4920 u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1951,(R Z5583 u127 127),Z1951,Z1951⟩,⟨(R u49 Z2589 49),Z6820,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z593,Z4062,Z7646,Z593⟩,⟨Z1410,(R Z5050 u127 127),Z1410,Z1410⟩,⟨Z2154,(R Z5725 u103 103),Z2154,Z2154⟩,⟨(R Z2836 u103 103),Z6924,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u60 Z3068 60),Z7096,(R u1 Z101 1)⟩,⟨(R u84 Z925 84),Z4354,Z7783,(R u84 Z925 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5225,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2286,Z6130,Z2286,Z2286⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3500,Z7285,(R (R Z348 u72 72) u103 103)⟩,⟨Z1125,Z4576,Z1125,Z1125⟩,⟨Z1838,(R Z5456 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2490 49),Z6694,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z530,Z3716,Z7523,Z530⟩,⟨(R u93 Z1287 93),Z4962,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z5618,Z1975,Z1975⟩,⟨(R Z2651 u20 20),Z6840,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z618,Z4106,Z7671,Z618⟩,⟨(R u84 Z1444 84),Z5090,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2177,(R Z5761 u103 103),Z2177,Z2177⟩,⟨(R u64 Z2855 64),Z6966,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R u64 (R u60 Z3269 60) 64),Z7130,(R u8 Z146 8)⟩,⟨Z980,Z4443,Z7810,Z980⟩,⟨Z1734,Z5252,Z1734,Z1734⟩,⟨(R u109 Z2315 109),Z6354,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3545,Z7349,(R u8 Z365 8)⟩,⟨Z1149,(R Z4636 u103 103),Z1149,Z1149⟩,⟨Z1858,Z5499,Z1858,Z1858⟩,⟨(R u113 Z2517 113),Z6738,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z551,Z3773,Z7550,Z551⟩,⟨Z1343,Z4992,Z1343,Z1343⟩,⟨Z2032,Z5659,Z2032,Z2032⟩,⟨(R Z2755 u62 62),Z6861,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4152,Z7703,(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5119 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2210,Z5803,Z2210,Z2210⟩,⟨(R Z2888 u128 128),Z6994,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34883 ok34883)
