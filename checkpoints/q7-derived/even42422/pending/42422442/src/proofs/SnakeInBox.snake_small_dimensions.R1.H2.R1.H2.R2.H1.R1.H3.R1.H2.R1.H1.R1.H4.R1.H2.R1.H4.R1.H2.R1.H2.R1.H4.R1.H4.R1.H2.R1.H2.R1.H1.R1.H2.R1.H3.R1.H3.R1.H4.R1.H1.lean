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
private def s38049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131407344877742) (lf 9076626824669780443150) (lf 57349)) (node (lf 122606218043535) (lf 3539315) (lf 9076689904751377694788) (lf 122606218043535)) (node (lf 1007667) (lf 8855355975473992138780) (lf 1007667) (lf 1007667)) (node (lf 119311307415701) (lf 10403102742) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 10268778631) (lf 135805122822326) (lf 7305649325995941199894) (lf 10268778631)) (node (lf 1044936280432230564) (lf 10603749406) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 119311441666201) (lf 9076428662987640897544) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1225005487863463944) (lf 3277079) (lf 127555697705016) (lf 1225005487863463944)) (node (lf 8781505959783715651750) (lf 109964249645128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 7527136372163099492404) (lf 128107132035269) (lf 128107132035269)) (node (lf 6510288977) (lf 6124958620587021942796) (lf 6510288977) (lf 6510288977))) (node (node (lf 7895918115861830975622) (lf 3522881) (lf 9076843009546522525732) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 810731501045317656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364581849158054887438) (lf 13422411848) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15638257863) (lf 8707745985290935238668) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 7158066364012550996100) (lf 7584161873) (lf 8707908115977032499214) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 864780748853870616) (lf 9002947965552190685254) (lf 10773348923200854310916)) (node (lf 4362575901) (lf 7895981169550786134046) (lf 4362575901) (lf 4362575901)) (node (lf 103367511432038939215151174) (lf 16375832692) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 13624500363) (lf 7852597305) (lf 7969885235038023893014) (lf 13624500363)) (node (lf 24741897609229) (lf 1080971124496269356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 7896125292435443646508) (lf 1630279) (lf 1630279)) (node (lf 778315) (lf 107761266884616) (lf 778315) (lf 778315))) (node (node (lf 46730922074131) (lf 3473695) (lf 135253218738246) (lf 46730922074131)) (node (lf 106114751783085) (lf 117660831105102) (lf 106114751783085) (lf 106114751783085)) (node (lf 7181295691) (lf 131953475846196) (lf 7181295691) (lf 7181295691)) (node (lf 1925349) (lf 7305586270103599759372) (lf 1925349) (lf 1925349))) (node (node (lf 10330428896601853558792) (lf 3391821) (lf 8560118009296671146032) (lf 10330428896601853558792)) (node (lf 135802102669491) (lf 7896125281440327368728) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192781) (lf 14227767374) (lf 62128917192781) (lf 62128917192781)) (node (lf 15638241481) (lf 8781713105571002810380) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 11074117765) (lf 1085498367919390896) (lf 129752305074196) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 878300893853155356) (lf 9076843033735778336848) (lf 10847144912192639614982)) (node (lf 4362592303) (lf 864777995108745246) (lf 4362592303) (lf 4362592303)) (node (lf 122609976533143) (lf 828759096714264624) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 774704907278172292) (lf 925761) (lf 101166076067876) (lf 774704907278172292)) (node (lf 103915728511141) (lf 918841538447507508) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964805) (lf 8855247898978539700270) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810525) (lf 7305739390291907379208) (lf 1810525) (lf 1810525))) (node (node (lf 99516339626117) (lf 3440941) (lf 135255903092846) (lf 99516339626117)) (node (lf 12148170899) (lf 15033983072) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 8265105215404137693238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852597349) (lf 6125057699778824273932) (lf 7852597349) (lf 7852597349))) (node (node (lf 972878684850667668) (lf 3408215) (lf 8781623053369664536624) (lf 972878684850667668)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 882790748243132424) (lf 1728595) (lf 1728595)) (node (lf 13429734148749317144620) (lf 107761669537806) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 4765048839) (lf 16443662517) (lf 90170020102166) (lf 4765048839)) (node (lf 11879637129) (lf 1080971123422527516) (lf 11879637129) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 116558836432926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 48934106505241) (lf 1044943975603830854) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 783713206178758790) (lf 3178761) (lf 134151559610406) (lf 783713206178758790)) (node (lf 34637770711055) (lf 954870336271843392) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933703852041) (lf 8265060175009817395246) (lf 48933703852041) (lf 48933703852041)) (node (lf 1810589) (lf 9076689871766028861448) (lf 1810589) (lf 1810589))) (node (node (lf 84023517546404981246148614) (lf 3522869) (lf 7305739405685070168100) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 7527046284777389129752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306960629901) (lf 1008911876090347584) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443547813) (lf 7305703363693911605260) (lf 16443547813) (lf 16443547813))) (node (node (lf 10478164998020038606860) (lf 3309923) (lf 8560226100085774745656) (lf 10478164998020038606860)) (node (lf 106115288719513) (lf 7527091322972686172188) (lf 106115288719513) (lf 106115288719513)) (node (lf 51132995510293) (lf 738668412469018638) (lf 51132995510293) (lf 51132995510293)) (node (lf 15906676909) (lf 8781388847497343172622) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1204357) (lf 62129856946257) (lf 8560172033800502018062) (lf 1204357)) (node (lf 999903581552459918) (lf 3219847) (lf 8781587035567761784900) (lf 999903581552459918)) (node (lf 1548459) (lf 10469621788) (lf 1548459) (lf 1548459)) (node (lf 134704470204565) (lf 11812429872) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110511187370117) (lf 7986913369) (lf 6494001593950499291158) (lf 110511187370117)) (node (lf 1044936280432214152) (lf 878300894926897196) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681079912863791333380) (lf 7896071249239915102252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622395033) (lf 5534689829625983565832) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1225023082331209736) (lf 3424537) (lf 135252279214136) (lf 1225023082331209736)) (node (lf 8781505959233624260750) (lf 13422362691) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 105565196386356) (lf 128106595131529) (lf 128106595131529)) (node (lf 1013431976714764496) (lf 7305550241306580729868) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7896026205551422750854) (lf 3293509) (lf 7305739406784581795878) (lf 7896026205551422750854)) (node (lf 1499191) (lf 7527091320773662916632) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 131954818023496) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911015) (lf 8707754992490189996044) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 2483101701) (lf 132507192107241) (lf 82473304375316) (lf 2483101701)) (node (lf 15369347237) (lf 107212584894488) (lf 9076770970644182138950) (lf 15369347237)) (node (lf 12953559221) (lf 783713201815928862) (lf 12953559221) (lf 12953559221)) (node (lf 103367511432038939215052822) (lf 792723704772952100) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 5167489035) (lf 729145) (lf 8560262110191096102934) (lf 5167489035)) (node (lf 59926672416805) (lf 810743601377476654) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 963864884029276204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 104576584825608356753915930) (lf 127552476479496) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 46732801187861) (lf 3195173) (lf 130855843250256) (lf 46732801187861)) (node (lf 132504104607919) (lf 1335374) (lf 132504104607919) (lf 132504104607919)) (node (lf 15772246155) (lf 105565330604086) (lf 15772246155) (lf 15772246155)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351))) (node (node (lf 84122774184073) (lf 3539277) (lf 7305793455477668479024) (lf 84122774184073)) (node (lf 101717107859607) (lf 7896161310237346398232) (lf 101717107859607) (lf 101717107859607)) (node (lf 7583965257) (lf 16107044942) (lf 7583965257) (lf 7583965257)) (node (lf 16040960235) (lf 6493920524759159963662) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 13221798021) (lf 111830139851395719213236274) (lf 6789140490831622602772) (lf 13221798021)) (node (lf 12282290311) (lf 900827138327379996) (lf 9076870055333542608976) (lf 12282290311)) (node (lf 4228243487) (lf 105563719991326) (lf 4228243487) (lf 4228243487)) (node (lf 9076798002144061571222) (lf 972874286937866288) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7527046286980775231620) (lf 3162371) (lf 118758262374436) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 12080144436) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 100067235512366) (lf 57729796874311) (lf 57729796874311)) (node (lf 6241820749) (lf 8781478916191355863048) (lf 6241820749) (lf 6241820749))) (node (node (lf 7822122132367603810436) (lf 3408175) (lf 7231871364596804927524) (lf 7822122132367603810436)) (node (lf 8929043885775664726162) (lf 6346382606463792283672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 123157516910646) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693605) (lf 8560027917512914272268) (lf 7315693605) (lf 7315693605))) (node (node (lf 1269787) (lf 3359067) (lf 9003083061446384140336) (lf 1269787)) (node (lf 35737953558553) (lf 8264916049926136627228) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430150867) (lf 10403020812) (lf 14430150867) (lf 14430150867)) (node (lf 13429734148748914294828) (lf 127552879132686) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 13355786375) (lf 16443416757) (lf 107762206408726) (lf 13355786375)) (node (lf 15637733513) (lf 783715955963707422) (lf 15637733513) (lf 15637733513)) (node (lf 106115624304824) (lf 131951999451166) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332287332377) (lf 1071971070926241872) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 95668115988614) (lf 3457291) (lf 108863462883376) (lf 95668115988614)) (node (lf 91277957943850287122169870) (lf 1008911876090257472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135164195684672269221896) (lf 1080959575597367342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6510338079) (lf 9002947931467330224136) (lf 6510338079) (lf 6510338079))) (node (node (lf 100615985504407) (lf 3359035) (lf 8781478931584518651940) (lf 100615985504407)) (node (lf 134702591025331) (lf 8855211858086892765208) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132620) (lf 8265096213702441074752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944167) (lf 8707655913298387664908) (lf 7449944167) (lf 7449944167))) (node (node (lf 846763051944411276) (lf 3211625) (lf 8781623057767711047736) (lf 846763051944411276)) (node (lf 12416622745) (lf 7896071240443822080028) (lf 12416622745) (lf 12416622745)) (node (lf 102762974708232082422267924) (lf 882790748645785614) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856929871) (lf 6789149494732342476814) (lf 62129856929871) (lf 62129856929871))))) (node (node (node (node (lf 1204359) (lf 62129856913457) (lf 8560181040999756775438) (lf 1204359)) (node (lf 417827) (lf 734172511369134104) (lf 8781623064364780814404) (lf 417827)) (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 9003002017000365523092) (lf 13153894427) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1138699) (lf 974905) (lf 8560081966206000955414) (lf 1138699)) (node (lf 11611234443) (lf 900827139401121836) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 7527172396562072010796) (lf 117111478853765) (lf 117111478853765)) (node (lf 977398781112287384) (lf 8707529810309797806088) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 10134659219) (lf 3391773) (lf 127556503011396) (lf 10134659219)) (node (lf 62125695688749) (lf 954875276826345539) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107668906121) (lf 8265060178308352278580) (lf 128107668906121) (lf 128107668906121)) (node (lf 123709958062288) (lf 9002650696090946486284) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 48929945346069) (lf 3227975) (lf 8560262118987189125158) (lf 48929945346069)) (node (lf 65424767508519) (lf 7822284261949826400280) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750412361) (lf 8265096220299510841420) (lf 53331750412361) (lf 53331750412361)) (node (lf 9076870068535266164902) (lf 8707800028486463782924) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 2483200005) (lf 132507192074417) (lf 91269397528596) (lf 2483200005)) (node (lf 125906229502117) (lf 1080971123154092056) (lf 9076843028238220197958) (lf 125906229502117)) (node (lf 12685058221) (lf 95668115193886) (lf 12685058221) (lf 12685058221)) (node (lf 122610110881991) (lf 972867689868099620) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 5167751181) (lf 16443613405) (lf 8707908120375079010326) (lf 5167751181)) (node (lf 90671650296583557193433100) (lf 954870335063883822) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023044231) (lf 8855392013067104190508) (lf 127008023044231) (lf 127008023044231)) (node (lf 1810587) (lf 8707601867903835865096) (lf 1810587) (lf 1810587))) (node (node (lf 117108257235091) (lf 3326245) (lf 130856380121176) (lf 117108257235091)) (node (lf 16174817457) (lf 1080980466318344259) (lf 16174817457) (lf 16174817457)) (node (lf 59928820162629) (lf 7896125297933001785398) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891))) (node (node (lf 119307280507017) (lf 3539279) (lf 8560181059691454447664) (lf 119307280507017)) (node (lf 135801968418967) (lf 8855446045267516456984) (lf 135801968418967) (lf 135801968418967)) (node (lf 132505178579145) (lf 131955623329876) (lf 132505178579145) (lf 132505178579145)) (node (lf 15772246187) (lf 6493929531958414721038) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1543577607) (lf 16577880275) (lf 7674674278363839266836) (lf 1543577607)) (node (lf 127005875364007) (lf 89620667285532) (lf 9076843038133824847960) (lf 127005875364007)) (node (lf 12819292335) (lf 8265060166213724373022) (lf 12819292335) (lf 12819292335)) (node (lf 1777753) (lf 1107982273611743280) (lf 1777753) (lf 1777753))) (node (node (lf 3154370575) (lf 3293443) (lf 135250937036836) (lf 3154370575)) (node (lf 8707709976289488486540) (lf 12215148598) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 7822284274044454305838) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101305037) (lf 7969876220142187741192) (lf 15101305037) (lf 15101305037))) (node (node (lf 7822230220957885309060) (lf 3178801) (lf 9002758795676143108132) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 85772107743256) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510062301381) (lf 8855337980866691924032) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709733) (lf 6789149493632830849036) (lf 15906709733) (lf 15906709733))) (node (node (lf 1286299) (lf 3490139) (lf 7969876246530466807864) (lf 1286299)) (node (lf 4362543157) (lf 7822203199355556839452) (lf 4362543157) (lf 4362543157)) (node (lf 14430134419) (lf 1062926485121359884) (lf 14430134419) (lf 14430134419)) (node (lf 15906726061) (lf 135249460641806) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11208417415) (lf 7986798647) (lf 127553416003606) (lf 11208417415)) (node (lf 12416491657) (lf 918823944785068062) (lf 12416491657) (lf 12416491657)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 6510288969) (lf 5534653800828964536328) (lf 6510288969) (lf 6510288969))) (node (node (lf 5435940877) (lf 3440913) (lf 129754184122416) (lf 5435940877)) (node (lf 97318524477583) (lf 1080971125838446656) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 116559910174766) (lf 110514274869385) (lf 110514274869385)) (node (lf 15101321431) (lf 8707908112678497615880) (lf 15101321431) (lf 15101321431))) (node (node (lf 118209782161559) (lf 3506491) (lf 8560172045895129923620) (lf 118209782161559)) (node (lf 103916265447573) (lf 7084333434206809341976) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523106831) (lf 117660629778496) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927751) (lf 7674674273965792755724) (lf 7449927751) (lf 7449927751))) (node (node (lf 8117414155484147122316) (lf 3195245) (lf 9003056044246666379320) (lf 8117414155484147122316)) (node (lf 499755) (lf 7822320292945868685340) (lf 499755) (lf 499755)) (node (lf 119311307530389) (lf 1044920335231418382) (lf 119311307530389) (lf 119311307530389)) (node (lf 110620845065368920025317422) (lf 7231916388498450808846) (lf 110620845065368920025317422) (lf 110620845065368920025317422))))) (node (node (node (node (lf 1335435) (lf 7584194665) (lf 9076734911060837531662) (lf 1335435)) (node (lf 1466531) (lf 878296495538143256) (lf 9076843027138708570180) (lf 1466531)) (node (lf 855787295240175770) (lf 131951865233436) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 65426915254295) (lf 13288562758) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 11476770955) (lf 958569) (lf 9076626829067826954262) (lf 11476770955)) (node (lf 15771984011) (lf 1008900885470511148) (lf 15771984011) (lf 15771984011)) (node (lf 7822338331541218279556) (lf 8855337969871575646252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761939) (lf 8707538817509052563464) (lf 761939) (lf 761939))) (node (node (lf 14161207443) (lf 3522845) (lf 118760544075846) (lf 14161207443)) (node (lf 7583703085) (lf 13690830915) (lf 7583703085) (lf 7583703085)) (node (lf 8560262138234951729288) (lf 8265096207105371308084) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 827427) (lf 7231790286609372577804) (lf 827427) (lf 827427))) (node (node (lf 31337759285257) (lf 3408201) (lf 7231952435987167510576) (lf 31337759285257)) (node (lf 65424633159703) (lf 900803493592891416) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223439) (lf 123158993305676) (lf 6510223439) (lf 6510223439)) (node (lf 132506789404873) (lf 8781623033578455236620) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 10000343173) (lf 132507057660081) (lf 108861583835156) (lf 10000343173)) (node (lf 56628540203047) (lf 734173611149213724) (lf 8781623070961850581072) (lf 56628540203047)) (node (lf 1548461) (lf 7527091324072197799966) (lf 1548461) (lf 1548461)) (node (lf 135804250415255) (lf 891803996086911014) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 112711552835723) (lf 16376365244) (lf 9076870023447705403414) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 13087653934) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 123156845821996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1728715) (lf 7305703361494888349704) (lf 1728715) (lf 1728715))) (node (node (lf 99516339658901) (lf 3309863) (lf 130857453863016) (lf 99516339658901)) (node (lf 7717953587) (lf 14362894422) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947140) (lf 1080963973643878454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819))) (node (node (lf 119309428007061) (lf 3424597) (lf 8781587024572645507120) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 6641539521041959993372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131955422757064) (lf 85221681618958) (lf 131955422757064) (lf 131955422757064)) (node (lf 59930564993069) (lf 90169483231246) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 2617368583) (lf 7852679253) (lf 8707836061681529323540) (lf 2617368583)) (node (lf 12416508069) (lf 954848888547205148) (lf 9003074085033454960744) (lf 12416508069)) (node (lf 1581121) (lf 1080950779504345118) (lf 1581121) (lf 1581121)) (node (lf 48934106603545) (lf 972885282054144068) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 43433863667727) (lf 3482023) (lf 114360350015526) (lf 43433863667727)) (node (lf 26941189316623) (lf 105564055650368) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745221) (lf 105564793733166) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810645) (lf 7969885227341442498568) (lf 1810645) (lf 1810645))) (node (node (lf 47832447000599) (lf 3375413) (lf 7305703376888051138596) (lf 47832447000599)) (node (lf 64325255864357) (lf 7895918115857467949080) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323533) (lf 8265060184905422045248) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443613413) (lf 7969741114352389636108) (lf 16443613413) (lf 16443613413))) (node (node (lf 1286173) (lf 3408225) (lf 8560181064089500958776) (lf 1286173)) (node (lf 106115288719541) (lf 7084360458003596869660) (lf 106115288719541) (lf 106115288719541)) (node (lf 64327135158341) (lf 10403037198) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175177933) (lf 7231862345302922264590) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 1122313) (lf 135805928259798) (lf 6125057705276382412822) (lf 1122313)) (node (lf 15637881009) (lf 963877533244899358) (lf 15637881009) (lf 15637881009)) (node (lf 1614019) (lf 7379508371979579588652) (lf 1614019) (lf 1614019)) (node (lf 119311441764553) (lf 7674476113383164837896) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 3288440841) (lf 3358995) (lf 107764488110136) (lf 3288440841)) (node (lf 96218744414351) (lf 13087801408) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 131953073193006) (lf 128107668906183) (lf 128107668906183)) (node (lf 1843297) (lf 8781713103371979554824) (lf 1843297) (lf 1843297))) (node (node (lf 100615985488007) (lf 3408193) (lf 8707836070477622345764) (lf 100615985488007)) (node (lf 103915996881045) (lf 95667712540696) (lf 103915996881045) (lf 103915996881045)) (node (lf 61029271330887) (lf 112163608428616) (lf 61029271330887) (lf 61029271330887)) (node (lf 6912794663) (lf 7305793435686459179020) (lf 6912794663) (lf 6912794663))) (node (node (lf 10551960982613777399830) (lf 3342703) (lf 7969885260326791331908) (lf 10551960982613777399830)) (node (lf 516139) (lf 918820091125661724) (lf 516139) (lf 516139)) (node (lf 121510599237829) (lf 738675560972320788) (lf 121510599237829) (lf 121510599237829)) (node (lf 1080995317913796782) (lf 7674674275065304383502) (lf 1080995317913796782) (lf 1080995317913796782)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1974385) (lf 7305793436785970806798) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 3252619) (lf 7969930296323065118788) (lf 855771350710796430)) (node (lf 94905178124558540946620442) (lf 112160655638556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 134704738771093) (lf 738675561106538518) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 110511187370119) (lf 1112522164304265398) (lf 7969732112650693017622) (lf 110511187370119)) (node (lf 1044931881714614408) (lf 13087522846) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734412161093) (lf 100067101294636) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622493385) (lf 78074452492296) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1225023080049508360) (lf 3293463) (lf 129754720993336) (lf 1225023080049508360)) (node (lf 8781442908838841073806) (lf 954873077803057219) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 864790089736650804) (lf 114912455598217) (lf 114912455598217)) (node (lf 12986944728738600517712) (lf 6493893502061884063756) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7896026205551489900690) (lf 3547567) (lf 6789194543922755797030) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 8264952076524132401176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364644900102929465358) (lf 116561655005256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638257831) (lf 7674737324360576057356) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 1089541) (lf 7584161841) (lf 8781695092272004923406) (lf 1089541)) (node (lf 10773348927598900822020) (lf 900803493190197272) (lf 8560262136579375169606) (lf 10773348927598900822020)) (node (lf 4094074925) (lf 8264916051025648255006) (lf 4094074925) (lf 4094074925)) (node (lf 103366625961301253300994070) (lf 16509747227) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 7453250302387237781643) (lf 7852466233) (lf 8560181045397803286550) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 11544059948) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834058006599) (lf 8265060173910305767468) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007711) (lf 108860778528776) (lf 1007711) (lf 1007711))) (node (node (lf 29139004497941) (lf 3490079) (lf 118761215164496) (lf 29139004497941)) (node (lf 132503030849709) (lf 123151745400899) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302214667) (lf 7379562420672666271798) (lf 5302214667) (lf 5302214667)) (node (lf 1990885) (lf 7674521151578461880332) (lf 1990885) (lf 1990885))) (node (node (lf 10330573028832560988180) (lf 3440973) (lf 8707691961886615994416) (lf 10330573028832560988180)) (node (lf 105015777091751) (lf 8265060162915189489688) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223437) (lf 14362001486) (lf 6510223437) (lf 6510223437)) (node (lf 16175145161) (lf 9003074034455920082956) (lf 16175145161) (lf 16175145161)))) (node (node (node (lf 13221601413) (lf 1085498367650955440) (lf 130851816718356) (lf 13221601413)) (node (lf 12282355879) (lf 864780749122306076) (lf 8781713142954398154832) (lf 12282355879)) (node (lf 4362592287) (lf 7896071241543333707806) (lf 4362592287) (lf 4362592287)) (node (lf 135804116066455) (lf 882802294390292528) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 918820095354028164) (lf 794689) (lf 107763145932836) (lf 918820095354028164)) (node (lf 97318390243469) (lf 954862082686738484) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 98967723868206) (lf 57729259987013) (lf 57729259987013)) (node (lf 6510321749) (lf 7674674271766769500168) (lf 6510321749) (lf 6510321749))) (node (node (lf 117108525670533) (lf 3457325) (lf 135256305746036) (lf 117108525670533)) (node (lf 16308936883) (lf 16107462768) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 8855401025763917086774) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181))) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 9002983982254581809200) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 6715389547731715719196) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167571) (lf 891797947497889800) (lf 5839167571) (lf 5839167571)) (node (lf 110016382146554406048989228) (lf 108861181181966) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 9597689991) (lf 134706483601589) (lf 91269531746326) (lf 9597689991)) (node (lf 15637815463) (lf 10940022812) (lf 15637815463) (lf 15637815463)) (node (lf 106115691389105) (lf 8855401012569777553438) (lf 106115691389105) (lf 106115691389105)) (node (lf 5973401625) (lf 1071965573368102982) (lf 5973401625) (lf 5973401625))) (node (node (lf 86871016292486) (lf 3211529) (lf 135251071254566) (lf 86871016292486)) (node (lf 61026049777679) (lf 963877535526600768) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 112161863598126) (lf 57729796874249) (lf 57729796874249)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911))) (node (node (lf 87421443301523) (lf 3359031) (lf 7969822192339821985828) (lf 87421443301523)) (node (lf 93091568025198314593337364) (lf 774702704026288152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 1080969471202017344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15369543845) (lf 7674638245168773726220) (lf 15369543845) (lf 15369543845))) (node (node (lf 85837127663780156267462668) (lf 3342691) (lf 8781587028970692018232) (lf 85837127663780156267462668)) (node (lf 12416639129) (lf 8264961085922410414108) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632900) (lf 747682759824424974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906480301) (lf 9002749776382260445198) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1335429) (lf 62129856946225) (lf 8707745986390446866446) (lf 1335429)) (node (lf 8191210140077751713934) (lf 3416479) (lf 9002947964452679057476) (lf 8191210140077751713934)) (node (lf 1548443) (lf 7896161312436369653788) (lf 1548443) (lf 1548443)) (node (lf 9003002018649834406084) (lf 12348489755) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 13490004101) (lf 7986913337) (lf 8560036930209727168534) (lf 13490004101)) (node (lf 1400875) (lf 864785697394393132) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008925627905638600) (lf 81372987424776) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1204243) (lf 3490073) (lf 108864805060676) (lf 1204243)) (node (lf 1450033) (lf 13423370312) (lf 1450033) (lf 1450033)) (node (lf 128107668971721) (lf 7822320306140008218676) (lf 128107668971721) (lf 128107668971721)) (node (lf 1013431976714764496) (lf 7969633027961332547596) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1253401) (lf 3342661) (lf 7969822193439333613606) (lf 1253401)) (node (lf 31339772796967) (lf 7896026202248525037592) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412365) (lf 1008918473160114252) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781959) (lf 9002902897670079692812) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 4630585349) (lf 132507192107217) (lf 6789077440436839301140) (lf 4630585349)) (node (lf 12148056197) (lf 954846689523949592) (lf 8707908146763358076998) (lf 12148056197)) (node (lf 12953559213) (lf 7895990176750040891422) (lf 12953559213) (lf 12953559213)) (node (lf 119311441748167) (lf 828752501791981604) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 3020005381) (lf 7047159865) (lf 8707836062781040951318) (lf 3020005381)) (node (lf 59926672416781) (lf 864786796906020910) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 1008900880974069804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827037) (lf 129751499767816) (lf 1827037) (lf 1827037))) (node (node (lf 83418980840614172431630340) (lf 3227941) (lf 135253889826896) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 639043) (lf 12953460909) (lf 12953460909)) (node (lf 1053954476615417994) (lf 900819986267308086) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1990887) (lf 96766418878476) (lf 1990887) (lf 1990887))) (node (node (lf 101715094462613) (lf 3359055) (lf 7969876242132420296752) (lf 101715094462613)) (node (lf 135802102669479) (lf 8265096191712208519192) (lf 135802102669479) (lf 135802102669479)) (node (lf 7584096337) (lf 117661971955796) (lf 7584096337) (lf 7584096337)) (node (lf 15906726091) (lf 82472901722126) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 7231862348606289805445) (lf 16577896691) (lf 8560027921910960783380) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 918823944650850332) (lf 8707908156658962727000) (lf 15503646887)) (node (lf 12953575607) (lf 900806792127774750) (lf 12953575607) (lf 12953575607)) (node (lf 9076770979996205891734) (lf 1044931880975925296) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 918828892453707908) (lf 3187075) (lf 127554355527716) (lf 918828892453707908)) (node (lf 6936768500368374268044) (lf 13087703092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 7379562416274619760686) (lf 44535120453641) (lf 44535120453641)) (node (lf 6241820701) (lf 9076626821371245559816) (lf 6241820701) (lf 6241820701))) (node (node (lf 7822230220957885309074) (lf 3457327) (lf 7305658340891777351716) (lf 7822230220957885309074)) (node (lf 1482805) (lf 7084252369413516525592) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 131953610063926) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852564549) (lf 8707601870102859120652) (lf 7852564549) (lf 7852564549))) (node (node (lf 237595) (lf 3391835) (lf 9076870037741356564528) (lf 237595)) (node (lf 4362543159) (lf 94568469331996) (lf 4362543159) (lf 4362543159)) (node (lf 16309199059) (lf 9396248588) (lf 16309199059) (lf 16309199059)) (node (lf 16175177963) (lf 129751902421006) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 10134610055) (lf 1103514964915290292) (lf 108861718052886) (lf 10134610055)) (node (lf 12416589989) (lf 810737553727979550) (lf 12416589989) (lf 12416589989)) (node (lf 106115624304816) (lf 7084333445201925619756) (lf 106115624304816) (lf 106115624304816)) (node (lf 5973385289) (lf 1044953871208480856) (lf 5973385289) (lf 5973385289))) (node (node (lf 783713206178758790) (lf 3162383) (lf 114361021104176) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 1008913531800387648) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614661) (lf 11677581358) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376054863) (lf 8560262102494514708488) (lf 6376054863) (lf 6376054863))) (node (node (lf 118208171548823) (lf 3391803) (lf 9002839860469435924516) (lf 118208171548823)) (node (lf 99517816152213) (lf 94568200896536) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854107422429315212) (lf 8855392024062220468288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986815079) (lf 8781442889593360089100) (lf 7986815079) (lf 7986815079))) (node (node (lf 990878240020267148) (lf 3309929) (lf 9002983986652628320312) (lf 990878240020267148)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 102762974726248130400518164) (lf 891797947900542990) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856897103) (lf 7969741115451901263886) (lf 62129856897103) (lf 62129856897103))))) (node (node (node (node (lf 1335431) (lf 7584211025) (lf 7969930266636251168782) (lf 1335431)) (node (lf 1351843) (lf 702645109250031640) (lf 9076770969544670511172) (lf 1351843)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 1761367) (lf 13154607172) (lf 1761367) (lf 1761367))) (node (node (lf 5033287691) (lf 7986815065) (lf 8781442895090918227990) (lf 5033287691)) (node (lf 15772000427) (lf 918828892922937388) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 900814488709169196) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008925627905540248) (lf 82472499068936) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 12013707411) (lf 3440925) (lf 129755526299716) (lf 12013707411)) (node (lf 4362477615) (lf 954875284275494988) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443769540) (lf 112162266251316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123709823844560) (lf 5534689831825006821388) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 31337759301641) (lf 3293511) (lf 8707836071577133973542) (lf 31337759301641)) (node (lf 65424767508503) (lf 8265006119719660945432) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843434569) (lf 116561923440716) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161895) (lf 8781587004781436207116) (lf 7584161895) (lf 7584161895)))) (node (node (node (lf 4630683653) (lf 132507191877809) (lf 96766955749396) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 10939990040) (lf 9076897071433748742214) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 8264952079822667284510) (lf 12685058205) (lf 12685058205)) (node (lf 122610110881943) (lf 1071946881670430756) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 42334217805837) (lf 16443613373) (lf 8781695096670051434518) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 1008901980485435427) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575462789314) (lf 116559775957036) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1827027) (lf 8707610875103090622472) (lf 1827027) (lf 1827027))) (node (node (lf 99516339626131) (lf 3162407) (lf 134154915053656) (lf 99516339626131)) (node (lf 1080969475564880044) (lf 14227767363) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925315) (lf 114358605185036) (lf 1925315) (lf 1925315))) (node (node (lf 119309428007063) (lf 3244369) (lf 7969930285327948841008) (lf 119309428007063)) (node (lf 135801968320663) (lf 123155503644696) (lf 135801968320663) (lf 135801968320663)) (node (lf 132506252353741) (lf 123159664394326) (lf 132506252353741) (lf 132506252353741)) (node (lf 1071986469458493610) (lf 6789077437138304417806) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2617319431) (lf 16577880243) (lf 7969822183543728963604) (lf 2617319431)) (node (lf 127005338427527) (lf 85767142006812) (lf 8781713147352444665944) (lf 127005338427527)) (node (lf 12819292319) (lf 112160789856286) (lf 12819292319) (lf 12819292319)) (node (lf 53332287348821) (lf 936849887965347896) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 5301854223) (lf 3326211) (lf 96768163708966) (lf 5301854223)) (node (lf 8707709974640019669132) (lf 12214362166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852101) (lf 7896071250339426730030) (lf 48933703852101) (lf 48933703852101)) (node (lf 1843421) (lf 8560172030501967134728) (lf 1843421) (lf 1843421))) (node (node (lf 1237015) (lf 3211569) (lf 9076545771971115532324) (lf 1237015)) (node (lf 64324987412517) (lf 6420178589958019465240) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323589) (lf 109964048269376) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443580645) (lf 7231871351402665394188) (lf 16443580645) (lf 16443580645))) (node (node (lf 1302683) (lf 3539291) (lf 8560172056890246201400) (lf 1302683)) (node (lf 3825639449) (lf 8264925057125391384604) (lf 3825639449) (lf 3825639449)) (node (lf 8929188018558074372242) (lf 1098963530625744908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130307900154029) (lf 6125057700878335901710) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13355901063) (lf 7986667575) (lf 129752439291926) (lf 13355901063)) (node (lf 15637880997) (lf 89620801503262) (lf 15637880997) (lf 15637880997)) (node (lf 581699) (lf 8855220876281263800364) (lf 581699) (lf 581699)) (node (lf 6510288921) (lf 76974940848136) (lf 6510288921) (lf 6510288921))) (node (node (lf 3288457225) (lf 3457297) (lf 130853695766576) (lf 3288457225)) (node (lf 131403519221927) (lf 12885426211) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013063) (lf 117659421818926) (lf 119311039013063) (lf 119311039013063)) (node (lf 15101321375) (lf 8781695088973470040072) (lf 15101321375) (lf 15101321375))) (node (node (lf 100615985488019) (lf 3522875) (lf 7969885242734605287460) (lf 100615985488019)) (node (lf 101716973625493) (lf 7527055291976643887128) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028331806735) (lf 8855446067257749012544) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449927719) (lf 7969822179145682452492) (lf 7449927719) (lf 7449927719))) (node (node (lf 1302559) (lf 3244397) (lf 9076843020541638803512) (lf 1302559)) (node (lf 499739) (lf 8265042150715703230492) (lf 499739) (lf 499739)) (node (lf 134704470319301) (lf 1071941932995690510) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192090799) (lf 7969786151448175050766) (lf 132507192090799) (lf 132507192090799))))) (node (node (node (node (lf 1597579) (lf 62129722695761) (lf 8560262105793049591822) (lf 1597579)) (node (lf 1351717) (lf 783715955561054232) (lf 7969930297422576746566) (lf 1351717)) (node (lf 1548349) (lf 6420241643651337650206) (lf 1548349) (lf 1548349)) (node (lf 47834326425623) (lf 14496522328) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 13624254603) (lf 958553) (lf 7305793441184017317910) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 1008900880973979692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 109962706092076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761931) (lf 90169080578056) (lf 761931) (lf 761931))) (node (node (lf 7748434236364146507923) (lf 3359007) (lf 127556637229126) (lf 7748434236364146507923)) (node (lf 7583834161) (lf 13691805772) (lf 7583834161) (lf 7583834161)) (node (lf 8560262142083443769480) (lf 116560312827956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 876647) (lf 7969660049559096819724) (lf 876647) (lf 876647))) (node (node (lf 48929945329673) (lf 3457353) (lf 7305739412282139934768) (lf 48929945329673)) (node (lf 93696104730989123407855638) (lf 7822320290746845429784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7583965263) (lf 131955086458956) (lf 7583965263) (lf 7583965263)) (node (lf 16175145191) (lf 9002983962463372509196) (lf 16175145191) (lf 16175145191)))) (node (node (node (lf 11074084997) (lf 132506789224625) (lf 114359142055956) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 774708756574732316) (lf 8707908152260916215888) (lf 10846928735012479320070)) (node (lf 1548445) (lf 8264961087021922041886) (lf 1548445) (lf 1548445)) (node (lf 135804116164807) (lf 936839992360697894) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 95118293049477) (lf 15839494332) (lf 9076897045045469675542) (lf 95118293049477)) (node (lf 97318390292645) (lf 819754099167117364) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 131952938975276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1728667) (lf 7969786148149640167432) (lf 1728667) (lf 1728667))) (node (node (lf 117108525703317) (lf 3326247) (lf 134155988795496) (lf 117108525703317)) (node (lf 7717969971) (lf 1080987068958376032) (lf 7717969971) (lf 7717969971)) (node (lf 100344237589254090412032012) (lf 12214452278) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 119309428007049) (lf 3473749) (lf 9076734929752535203888) (lf 119309428007049)) (node (lf 9076626847213796245654) (lf 7526983236581629083676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131956429430988) (lf 96767426125872) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722466349) (lf 91268994875406) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 4764852231) (lf 64329148440629) (lf 9002983966861419020308) (lf 4764852231)) (node (lf 11208532105) (lf 1008895937198424092) (lf 9076870068527682142312) (lf 11208532105)) (node (lf 4362592313) (lf 10603839518) (lf 4362592313) (lf 4362592313)) (node (lf 6510288983) (lf 1044942876092203076) (lf 6510288983) (lf 6510288983))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 118758396592166) (lf 81605370723245044522893318)) (node (lf 61026184060967) (lf 105558351306816) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166948361) (lf 7527172397661583638574) (lf 48933166948361) (lf 48933166948361)) (node (lf 14832803997) (lf 8560181037701221892104) (lf 14832803997) (lf 14832803997))) (node (node (lf 30238650327059) (lf 3391797) (lf 7969786163542802956324) (lf 30238650327059)) (node (lf 64325255864341) (lf 86871619387416) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 112163071557696) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676933) (lf 8707610877302113878028) (lf 15906676933) (lf 15906676933))) (node (node (lf 10478020865789331144716) (lf 3473761) (lf 8707755016679445807160) (lf 10478020865789331144716)) (node (lf 12416639157) (lf 7379508363183486566428) (lf 12416639157) (lf 12416639157)) (node (lf 46734814781461) (lf 9530466318) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177901) (lf 7305649321597894688782) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1677795335) (lf 135805928259766) (lf 6493992586751244533782) (lf 1677795335)) (node (lf 15637815433) (lf 1008893184392585246) (lf 15637815433) (lf 15637815433)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 119311441764505) (lf 7969624018563054534664) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 5435924489) (lf 3522835) (lf 108863999754296) (lf 5435924489)) (node (lf 105015105872015) (lf 918844280247222339) (lf 105015105872015) (lf 105015105872015)) (node (lf 119310502125705) (lf 7084369478396991160372) (lf 119310502125705) (lf 119310502125705)) (node (lf 6510338137) (lf 9003074032256896827400) (lf 6510338137) (lf 6510338137))) (node (node (lf 118208171532423) (lf 3440961) (lf 8781623046772594769956) (lf 118208171532423)) (node (lf 134702322458773) (lf 6715425574329711493144) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232104501263) (lf 963880277192065096) (lf 52232104501263) (lf 52232104501263)) (node (lf 108203214782563847118569510) (lf 7674728317161321299980) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10551960982613777399822) (lf 3457393) (lf 8560181070686570725444) (lf 10551960982613777399822)) (node (lf 1007679) (lf 7822338307344378200092) (lf 1007679) (lf 1007679)) (node (lf 134705007239381) (lf 792718756500865044) (lf 134705007239381) (lf 134705007239381)) (node (lf 1080995317913796782) (lf 7969822180245194080270) (lf 1080995317913796782) (lf 1080995317913796782)))))) (node (node (node (node (node (lf 1106053) (lf 62129856946281) (lf 7674728318260832927758) (lf 1106053)) (node (lf 999886538786652302) (lf 3449251) (lf 8560226106682844512324) (lf 999886538786652302)) (node (lf 1564861) (lf 1008892084881047580) (lf 1564861) (lf 1564861)) (node (lf 134705007206597) (lf 11007123492) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 13490004103) (lf 974965) (lf 8560027923010472411158) (lf 13490004103)) (node (lf 1044936279761125512) (lf 783720904101576748) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 55531042086981) (lf 7527136367765052981292) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622493337) (lf 6789041405042750504968) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1225023082331226124) (lf 3375385) (lf 130854232637496) (lf 1225023082331226124)) (node (lf 8781505959783715651726) (lf 954873085252239432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906181) (lf 7822284277342989189172) (lf 128107668906181) (lf 128107668906181)) (node (lf 123710025179345) (lf 6789041407241773760524) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7896026202252887867526) (lf 3178821) (lf 7969786164642314584102) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 98966247473176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644900102929432590) (lf 117661166649416) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577847527) (lf 7969885229540465754124) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 872488965) (lf 62129454063665) (lf 9076842997451894620174) (lf 872488965)) (node (lf 12148121765) (lf 900827138058944536) (lf 8707836089169320017990) (lf 12148121765)) (node (lf 4094074909) (lf 94568603549726) (lf 4094074909) (lf 4094074909)) (node (lf 103367511432038939215151126) (lf 16510050422) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1155085) (lf 860249) (lf 9002902903167637831702) (lf 1155085)) (node (lf 33538393350181) (lf 11543273516) (lf 33538393350181) (lf 33538393350181)) (node (lf 47833655336967) (lf 8855355984270085161004) (lf 47833655336967) (lf 47833655336967)) (node (lf 680011) (lf 114358336749576) (lf 680011) (lf 680011))) (node (node (lf 46731190542357) (lf 3522847) (lf 127557308317776) (lf 46731190542357)) (node (lf 12953460911) (lf 131948912164931) (lf 12953460911) (lf 12953460911)) (node (lf 15772262603) (lf 864791189248278582) (lf 15772262603) (lf 15772262603)) (node (lf 1876163) (lf 7969669056758351577100) (lf 1876163) (lf 1876163))) (node (node (lf 10330573028832560988168) (lf 3457357) (lf 8781478938181588418608) (lf 10330573028832560988168)) (node (lf 105015777091735) (lf 112160387203096) (lf 105015777091735) (lf 105015777091735)) (node (lf 7583965261) (lf 1080987063388209230) (lf 7583965261) (lf 7583965261)) (node (lf 1080992019110461640) (lf 81373390077966) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 11074183301) (lf 1085497268139327664) (lf 134150351650836) (lf 11074183301)) (node (lf 11745419399) (lf 864776894858919964) (lf 9003074071839315427408) (lf 11745419399)) (node (lf 4228309039) (lf 8265006123018195828766) (lf 4228309039) (lf 4228309039)) (node (lf 9076798002144061571270) (lf 891809493645049904) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 918828891447050372) (lf 7584096321) (lf 108862657576996) (lf 918828891447050372)) (node (lf 130304007577765) (lf 1080962874132160564) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 819750794927980590) (lf 40136939708425) (lf 40136939708425)) (node (lf 6510321741) (lf 7969822176946659196936) (lf 6510321741) (lf 6510321741))) (node (node (lf 117110136348821) (lf 3506477) (lf 6494001601647080685604) (lf 117110136348821)) (node (lf 12282388627) (lf 16107044931) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 117659958689846) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258149) (lf 7231862344203410636812) (lf 7047258149) (lf 7047258149))) (node (node (lf 972878684850667656) (lf 3473751) (lf 9076770958549554233392) (lf 972878684850667656)) (node (lf 31339772813337) (lf 7379472334386467536924) (lf 31339772813337) (lf 31339772813337)) (node (lf 7718215763) (lf 936833943771676680) (lf 7718215763) (lf 7718215763)) (node (lf 13429734148749316948012) (lf 114358739402766) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 10134560903) (lf 16443547861) (lf 96767089967126) (lf 10134560903)) (node (lf 12416508041) (lf 10469531676) (lf 12416508041) (lf 12416508041)) (node (lf 869299194305118384) (lf 117658348077086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332287332425) (lf 972891879123910736) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 95667109314694) (lf 3293449) (lf 101166881374256) (lf 95667109314694)) (node (lf 91276186993368266130636814) (lf 1008911876090232867) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745161) (lf 963865983540903982) (lf 57730333745161) (lf 57730333745161)) (node (lf 6510338135) (lf 8560226073697495678984) (lf 6510338135) (lf 6510338135))) (node (node (lf 100615582834835) (lf 3424567) (lf 8560118002699601379364) (lf 100615582834835)) (node (lf 93091568025198314593222676) (lf 7895981166252251250712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117504253868195217548) (lf 12885540928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9003074085041038983332) (lf 7969786150348663422988) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 103914386137229) (lf 3424615) (lf 8560262128882793775160) (lf 103914386137229)) (node (lf 12953526453) (lf 100066027552796) (lf 12953526453) (lf 12953526453)) (node (lf 102762089264516544363790356) (lf 792718756098211854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8855504637150434525356) (lf 9076536752677232869390) (lf 8855504637150434525356) (lf 8855504637150434525356))))) (node (node (node (node (lf 1597573) (lf 7584211049) (lf 7674737325460087685134) (lf 1597573)) (node (lf 303139) (lf 3383707) (lf 8560262135479863541828) (lf 303139)) (node (lf 1564851) (lf 8265096193911231774748) (lf 1564851) (lf 1564851)) (node (lf 8117540287063797563540) (lf 12349300792) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 13490135177) (lf 974953) (lf 6789194535126662774806) (lf 13490135177)) (node (lf 3154485291) (lf 900814488306286627) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 8855301941074556616748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8265118743802991411352) (lf 6789068426640514777096) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 1543675923) (lf 3522841) (lf 114362363281476) (lf 1543675923)) (node (lf 35737416622125) (lf 112155421147203) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311039013001) (lf 8265042163909842763828) (lf 119311039013001) (lf 119311039013001)) (node (lf 123709958095064) (lf 8707502790911056789516) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13745439023113) (lf 3162439) (lf 7969876236634862157862) (lf 13745439023113)) (node (lf 34638441930791) (lf 8264961083723387158552) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843434573) (lf 1080976068271784012) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781927) (lf 7969930265536739541004) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 2483134469) (lf 132507192107185) (lf 7969669061156398088212) (lf 2483134469)) (node (lf 15369281669) (lf 963877532842246168) (lf 8781695123058330501190) (lf 15369281669)) (node (lf 12953559197) (lf 8264925058224903012382) (lf 12953559197) (lf 12953559197)) (node (lf 135804250415315) (lf 882795697320525860) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 3020136461) (lf 1007731) (lf 9002983967960930648086) (lf 3020136461)) (node (lf 59927477723173) (lf 918829992434565166) (lf 59927477723173) (lf 59927477723173)) (node (lf 127008023060679) (lf 11543363628) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810643) (lf 130851011411976) (lf 1810643) (lf 1810643))) (node (node (lf 86321931657363) (lf 3260709) (lf 127557845188696) (lf 86321931657363)) (node (lf 16174686381) (lf 1597518) (lf 16174686381) (lf 16174686381)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 1892547) (lf 101164465455116) (lf 1892547) (lf 1892547))) (node (node (lf 119307280507029) (lf 3408207) (lf 8560172052492199690288) (lf 119307280507029)) (node (lf 135802102669463) (lf 116558433779736) (lf 135802102669463) (lf 135802102669463)) (node (lf 101553901350691461298487368) (lf 8855446078252865290324) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 15906726059) (lf 6051207674188580175886) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1105927) (lf 16443662547) (lf 7231952420594004721684) (lf 1105927)) (node (lf 15503515783) (lf 918820090991370268) (lf 8781695132953935151192) (lf 15503515783)) (node (lf 12953575599) (lf 109961766567966) (lf 12953575599) (lf 12953575599)) (node (lf 9076798002144061472918) (lf 1071953478740197424) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1171471) (lf 3195139) (lf 129753378816036) (lf 1171471)) (node (lf 8707709976289488486564) (lf 864791194952532022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745223) (lf 7527136368864564609070) (lf 57730333745223) (lf 57730333745223)) (node (lf 6241755165) (lf 7305793433487435923464) (lf 6241755165) (lf 6241755165))) (node (node (lf 7822230218758660702340) (lf 3506479) (lf 7969741127546529169444) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 7379400274593406222360) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 7822320312737077985344) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852564517) (lf 9002749775282748817420) (lf 7852564517) (lf 7852564517))) (node (node (lf 253979) (lf 3440987) (lf 7305793459875714990136) (lf 253979)) (node (lf 3825655833) (lf 7084333436405832597532) (lf 3825655833) (lf 3825655833)) (node (lf 14295916691) (lf 792718755963994124) (lf 14295916691) (lf 14295916691)) (node (lf 132507057873069) (lf 130851414065166) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 11208351879) (lf 2023543) (lf 114359276273686) (lf 11208351879)) (node (lf 11879620745) (lf 900806791725080606) (lf 11879620745) (lf 11879620745)) (node (lf 106115624272048) (lf 7527055302971760164908) (lf 106115624272048) (lf 106115624272048)) (node (lf 48933972287513) (lf 1071984265065775208) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1006739465) (lf 3375377) (lf 118759067680816) (lf 1006739465)) (node (lf 97318524510375) (lf 1080969474624847936) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502125765) (lf 8265096203806836424750) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376054815) (lf 8707836055084459556872) (lf 6376054815) (lf 6376054815))) (node (node (lf 100615582834823) (lf 3440955) (lf 9076626836764408348708) (lf 100615582834823)) (node (lf 134702322573477) (lf 6641611576436974796824) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898083468) (lf 116561118134336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047274567) (lf 9076590794773249785868) (lf 7047274567) (lf 7047274567))) (node (node (lf 990895282651873428) (lf 3342697) (lf 9076770962947600744504) (lf 990895282651873428)) (node (lf 864792845495992472) (lf 8855301932278463594524) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311307530437) (lf 936833944174329870) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856897071) (lf 9076545759876487626766) (lf 62129856897071) (lf 62129856897071))))) (node (node (node (node (lf 1597575) (lf 7584210993) (lf 8560226076996030562318) (lf 1597575)) (node (lf 1368227) (lf 878288798956634136) (lf 8707908145663846449220) (lf 1368227)) (node (lf 1466523) (lf 8855446047466539712540) (lf 1466523) (lf 1466523)) (node (lf 65426915254343) (lf 13154345028) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 80396297311661228071944203) (lf 7986815033) (lf 9076590800270807924758) (lf 80396297311661228071944203)) (node (lf 11745452171) (lf 918841537910636588) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 7822320301741961707564) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008925627771322520) (lf 6789077433839769534472) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 14161191059) (lf 3473693) (lf 135253084520516) (lf 14161191059)) (node (lf 7583703087) (lf 1008918473160097859) (lf 7583703087) (lf 7583703087)) (node (lf 7969930299079227113608) (lf 1008905279020580916) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 843877) (lf 81373255860236) (lf 843877) (lf 843877))) (node (node (lf 48929945346057) (lf 3342663) (lf 8781623047872106397734) (lf 48929945346057)) (node (lf 30239992635415) (lf 8855301930079440338968) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465225) (lf 117661435084876) (lf 5436465225) (lf 5436465225)) (node (lf 7584161865) (lf 8560262104693537964044) (lf 7584161865) (lf 7584161865)))) (node (node (node (lf 4630814725) (lf 132507057856721) (lf 101165002326036) (lf 4630814725)) (node (lf 1368103) (lf 10201096216) (lf 8560262142076933308496) (lf 1368103)) (node (lf 1548469) (lf 98966650126366) (lf 1548469) (lf 1548469)) (node (lf 135804250415303) (lf 1098968479434702884) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 95118293049483) (lf 16376496348) (lf 9003056025554968707094) (lf 95118293049483)) (node (lf 90673421184014633310388236) (lf 1008901980485607470) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 963880284776317062) (lf 117659287601196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1827019) (lf 6789194527430081380360) (lf 1827019) (lf 1827019))) (node (node (lf 117108525670547) (lf 3211559) (lf 135254426697816) (lf 117108525670547)) (node (lf 1466419) (lf 14228676692) (lf 1466419) (lf 1466419)) (node (lf 51132458639373) (lf 112162400469046) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925283) (lf 118756651761676) (lf 1925283) (lf 1925283))) (node (node (lf 101715094446217) (lf 3375445) (lf 8560226095687728234544) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 131951596797976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 131955757547606) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941613) (lf 7674521152677973508110) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4764803079) (lf 1108019665060905138) (lf 8560181044298291658772) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 107212853329948) (lf 9076870059731589120088) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 963857187447881758) (lf 12819226783) (lf 12819226783)) (node (lf 48934106603593) (lf 891820488761327684) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 5301985295) (lf 3350935) (lf 101166210285606) (lf 5301985295)) (node (lf 8707709976289488437388) (lf 13087719478) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101304989) (lf 8707745983091911983112) (lf 15101304989) (lf 15101304989))) (node (node (lf 30238650343447) (lf 3244337) (lf 6789194542823244169252) (lf 30238650343447)) (node (lf 33538930286629) (lf 7526983234382605828120) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912724033677) (lf 918839882334961728) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241477) (lf 7305658327697637818380) (lf 15638241477) (lf 15638241477))) (node (node (lf 1269907) (lf 3318163) (lf 9076680890955053170744) (lf 1269907)) (node (lf 4362543129) (lf 8855220867485170778140) (lf 4362543129) (lf 4362543129)) (node (lf 1744981) (lf 698139315632504846) (lf 1744981) (lf 1744981)) (node (lf 16175177957) (lf 6493992582353198022670) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 13356032135) (lf 135805995245751) (lf 130851950936086) (lf 13356032135)) (node (lf 15637717129) (lf 107212987547678) (lf 15637717129) (lf 15637717129)) (node (lf 614467) (lf 95669054717996) (lf 614467) (lf 614467)) (node (lf 5973286937) (lf 7231754255613330292744) (lf 5973286937) (lf 5973286937))) (node (node (lf 5435940873) (lf 3490065) (lf 134152230699056) (lf 5435940873)) (node (lf 105015240155279) (lf 12886237248) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035271) (lf 8855446057362144362542) (lf 128107132035271) (lf 128107132035271)) (node (lf 14967038111) (lf 9003056017858387312648) (lf 14967038111) (lf 14967038111))) (node (node (lf 118208171532435) (lf 3350935) (lf 8560181053094384680996) (lf 118208171532435)) (node (lf 134702591025317) (lf 783709903281045528) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028197556295) (lf 123158187999296) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798663) (lf 8560117989505461846028) (lf 7986798663) (lf 7986798663))) (node (node (lf 10551816850382935736334) (lf 3309933) (lf 9076897063737167347768) (lf 10551816850382935736334)) (node (lf 1007677) (lf 8855337961075482624028) (lf 1007677) (lf 1007677)) (node (lf 117112149942421) (lf 1071934784895041550) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058031) (lf 8707655914397899292686) (lf 132507192058031) (lf 132507192058031))))) (node (node (node (node (lf 1335443) (lf 62129722695729) (lf 8707836058382994440206) (lf 1335443)) (node (lf 55528894341157) (lf 810737553325326360) (lf 8560226107782356140102) (lf 55528894341157)) (node (lf 4362575925) (lf 7084324430306089467934) (lf 4362575925) (lf 4362575925)) (node (lf 52232641372183) (lf 15570526312) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 11476787339) (lf 958521) (lf 7969876227838769135638) (lf 11476787339)) (node (lf 1417261) (lf 1080958479508570156) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 918828887218683948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007709) (lf 96766150443016) (lf 1007709) (lf 1007709))) (node (node (lf 1220629) (lf 3408159) (lf 129755660517446) (lf 1220629)) (node (lf 11216124835161333678124) (lf 116561319460942) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8560262142083443753096) (lf 117659824472116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 106994141370981130044981282) (lf 82472767504396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 48932092846101) (lf 3539273) (lf 7674674293757002055728) (lf 48932092846101)) (node (lf 101717107957927) (lf 109961363914776) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395977) (lf 1008922871206674510) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638257865) (lf 8707908114877520871436) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 13221568645) (lf 1085498367919587536) (lf 118757188632596) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 878296495806578716) (lf 8781695128555888640080) (lf 10847144912193109418018)) (node (lf 1564735) (lf 8855256897381701435422) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 1071947981182058534) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112710479093893) (lf 134156258083004) (lf 91270471270436) (lf 112710479093893)) (node (lf 130304007577771) (lf 864790095440904244) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 1663131) (lf 8560081958509419560968) (lf 1663131) (lf 1663131))) (node (node (lf 99516071190661) (lf 3375405) (lf 135255500439656) (lf 99516071190661)) (node (lf 92487031301390908245950482) (lf 15033172003) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827885064449117683724) (lf 8265096208204882935862) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1876069) (lf 134149814779916) (lf 1876069) (lf 1876069))) (node (node (lf 828746454143238280) (lf 3539285) (lf 8560262124484747264048) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 8264852999531353325596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131956429430984) (lf 10402988040) (lf 131956429430984) (lf 131956429430984)) (node (lf 59930162339885) (lf 96766553096206) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 2617434119) (lf 7852433461) (lf 8707908119275567382548) (lf 2617434119)) (node (lf 15637733541) (lf 1080953531236483100) (lf 9076897090125446414440) (lf 15637733541)) (node (lf 4362575929) (lf 7896161313535881281566) (lf 4362575929) (lf 4362575929)) (node (lf 53332287348761) (lf 936857584546742342) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 96217938911371) (lf 3547567) (lf 127554489745446) (lf 96217938911371)) (node (lf 61026184060943) (lf 107215269249088) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259970569) (lf 109962840309806) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810637) (lf 8707754990291166740488) (lf 1810637) (lf 1810637))) (node (node (lf 47832446984211) (lf 3424565) (lf 8560081973902582349860) (lf 47832446984211)) (node (lf 64324987297813) (lf 7084324427007554584600) (lf 64324987297813) (lf 64324987297813)) (node (lf 121509793800333) (lf 954868679756595264) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676901) (lf 6789194529629104635916) (lf 15906676901) (lf 15906676901))) (node (node (lf 10478164980977407000588) (lf 3514795) (lf 8781541992974418231352) (lf 10478164980977407000588)) (node (lf 101717107974297) (lf 8264952078723155656732) (lf 101717107974297) (lf 101717107974297)) (node (lf 64327403610181) (lf 738668406630473742) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057627309) (lf 7969732108252646506510) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4899151881) (lf 135805928128694) (lf 6789140491931134230550) (lf 4899151881)) (node (lf 15637880969) (lf 1080950779504255006) (lf 15637880969) (lf 15637880969)) (node (lf 1663171) (lf 98967589650476) (lf 1663171) (lf 1663171)) (node (lf 123709622509769) (lf 8559919828922833928200) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 5436219405) (lf 3277077) (lf 114361557975096) (lf 5436219405)) (node (lf 131403384938639) (lf 918844288233209928) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 8264961099116549947444) (lf 128106595147913) (lf 128106595147913)) (node (lf 6510321753) (lf 78074720927756) (lf 6510321753) (lf 6510321753))) (node (node (lf 118209782210711) (lf 3473729) (lf 9076770951952484466724) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 7084360455804573614104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 61028197523471) (lf 1008916274136858696) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040927463) (lf 7969876222341210996748) (lf 16040927463) (lf 16040927463))) (node (node (lf 86441664369572064459407374) (lf 3482023) (lf 8707755023276515573828) (lf 86441664369572064459407374)) (node (lf 417835) (lf 7896125283639350624284) (lf 417835) (lf 417835)) (node (lf 121510599237781) (lf 882790749048438804) (lf 121510599237781) (lf 121510599237781)) (node (lf 131957436268718) (lf 8560117990604973473806) (lf 131957436268718) (lf 131957436268718)))))) (node (node (node (node (node (lf 1138821) (lf 7584211053) (lf 7969876223440722624526) (lf 1138821)) (node (lf 999903581552459926) (lf 3187075) (lf 8707800059272789360708) (lf 999903581552459926)) (node (lf 1548467) (lf 1080949679992717340) (lf 1548467) (lf 1548467)) (node (lf 121510330671253) (lf 11141341222) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 10268778629) (lf 7986913385) (lf 9076536757075279380502) (lf 10268778629)) (node (lf 1044936280432230536) (lf 810742501865848876) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734412128261) (lf 7822284272944942678060) (lf 46734412128261) (lf 46734412128261)) (node (lf 119311307448473) (lf 7969633025762309292040) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1225023082331226120) (lf 3408153) (lf 134152767569976) (lf 1225023082331226120)) (node (lf 8781505959783715618958) (lf 1080973874818842696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119310502109321) (lf 8265006135112823734324) (lf 119310502109321) (lf 119310502109321)) (node (lf 123709890961617) (lf 7231763265011608305676) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7896026205551489900678) (lf 3195205) (lf 9076590809066900946982) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 7084369463003828371480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 123158724870216) (lf 1712209) (lf 1712209)) (node (lf 16040911047) (lf 8560181039900245147660) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1409359877) (lf 111225344864161882050265136) (lf 8781713106670514438158) (lf 1409359877)) (node (lf 11611185285) (lf 918817891968114712) (lf 9002983994349209714758) (lf 11611185285)) (node (lf 4094009373) (lf 7084333437505344225310) (lf 4094009373) (lf 4094009373)) (node (lf 103367511405016791359471638) (lf 16509788278) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 3020005387) (lf 860217) (lf 8707800033984021921814) (lf 3020005387)) (node (lf 26941055082509) (lf 13087637548) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 112161729380396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007699) (lf 118756383326216) (lf 1007699) (lf 1007699))) (node (node (lf 46732801155093) (lf 3178789) (lf 129756331606096) (lf 46732801155093)) (node (lf 16174686383) (lf 131954482479182) (lf 16174686383) (lf 16174686383)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 1876131) (lf 90169349013516) (lf 1876131) (lf 1876131))) (node (node (lf 10330573028832560971784) (lf 3490125) (lf 9076626843361478115376) (lf 10330573028832560971784)) (node (lf 135802505339063) (lf 10201186328) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510223433) (lf 15033172046) (lf 6510223433) (lf 6510223433)) (node (lf 7449976939) (lf 6051198666989325418510) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 13221666949) (lf 7986913395) (lf 135249863294996) (lf 13221666949)) (node (lf 15503581351) (lf 900805692213452828) (lf 9003083079038570184784) (lf 15503581351)) (node (lf 4228309023) (lf 8855301933377975222302) (lf 4228309023) (lf 4228309023)) (node (lf 8191327264458147414166) (lf 936845489918836784) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 918828892453707914) (lf 211113749512256) (lf 114360215797796) (lf 918828892453707914)) (node (lf 130304007577741) (lf 12080930868) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852103) (lf 8264961095818015064110) (lf 48933703852103) (lf 48933703852103)) (node (lf 6510321693) (lf 8560117987306438590472) (lf 6510321693) (lf 6510321693))) (node (node (lf 6641530511650192507012) (lf 3359023) (lf 6789149506826970382372) (lf 6641530511650192507012)) (node (lf 16308953267) (lf 16107724912) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323595) (lf 8855446061760190873654) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693637) (lf 7969732107153134878732) (lf 7315693637) (lf 7315693637))) (node (node (lf 972878684850651272) (lf 3539287) (lf 9076843016143592292400) (lf 972878684850651272)) (node (lf 3825655861) (lf 7895981168451274506268) (lf 3825655861) (lf 3825655861)) (node (lf 5704933395) (lf 698136016963354636) (lf 5704933395) (lf 5704933395)) (node (lf 13429720636300764741676) (lf 118756785979406) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11208302727) (lf 16443547829) (lf 101165136543766) (lf 11208302727)) (node (lf 15637880999) (lf 13087506460) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 123155906297886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510288981) (lf 1044949473161969744) (lf 6510288981) (lf 6510288981))) (node (node (lf 95668115988618) (lf 3326217) (lf 107763951239216) (lf 95668115988618)) (node (lf 91277957880799342247591950) (lf 1008911880586788928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 99135754527527676485877828) (lf 1008901980485697582) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6510338127) (lf 8707800026287440527368) (lf 6510338127) (lf 6510338127))) (node (node (lf 87421443301511) (lf 3178809) (lf 8707691955289546227748) (lf 87421443301511)) (node (lf 101716973740181) (lf 8264916047727113371672) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707800064226900869260) (lf 7896161332227578953792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455))) (node (node (lf 121506572181645) (lf 3178857) (lf 8707836081472738623544) (lf 121506572181645)) (node (lf 106115288703129) (lf 7822284264148849655836) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762974726248130400632852) (lf 828747553117241358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 6494001589552452780046) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1138823) (lf 62129856913489) (lf 7969885230639977381902) (lf 1138823)) (node (lf 319523) (lf 3277185) (lf 8707836088069808390212) (lf 319523)) (node (lf 1564843) (lf 8855392004271011168284) (lf 1564843) (lf 1564843)) (node (lf 9003002018649834406036) (lf 12349038648) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 900803497552822404) (lf 974937) (lf 7674638250666331865110) (lf 900803497552822404)) (node (lf 11745468587) (lf 900814488306475052) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 105564659515436) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008925627905638552) (lf 7969660047360073564168) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 82814444134824463330082835) (lf 3375389) (lf 118760409858116) (lf 82814444134824463330082835)) (node (lf 3288719405) (lf 112163272900684) (lf 3288719405) (lf 3288719405)) (node (lf 128107132035209) (lf 109963242962996) (lf 128107132035209) (lf 128107132035209)) (node (lf 123709958095056) (lf 8781289767206029213708) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 31337759301653) (lf 3211591) (lf 8707800042780114944038) (lf 31337759301653)) (node (lf 31339772698647) (lf 100065759117336) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436465229) (lf 13690847308) (lf 5436465229) (lf 5436465229)) (node (lf 15503777959) (lf 8560226075896518934540) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 4630618117) (lf 132507192074449) (lf 90169885884436) (lf 4630618117)) (node (lf 99517413499013) (lf 1080947480969371672) (lf 9003056051943247773766) (lf 99517413499013)) (node (lf 1581245) (lf 8855220868584682405918) (lf 1581245) (lf 1581245)) (node (lf 119311441748119) (lf 891802896575283236) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 5167620109) (lf 1007723) (lf 9076770944255903072278) (lf 5167620109)) (node (lf 59926403915789) (lf 95668451000366) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 8265096202707324796972) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810635) (lf 135249057988616) (lf 1810635) (lf 1810635))) (node (node (lf 99516071190675) (lf 3309861) (lf 129756868477016) (lf 99516071190675)) (node (lf 132504104607917) (lf 1008922871206674499) (lf 132504104607917) (lf 132504104607917)) (node (lf 42336231399437) (lf 109963377180726) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892515) (lf 107761535320076) (lf 1892515) (lf 1892515))) (node (node (lf 101715094462601) (lf 3457359) (lf 7969885249331675054128) (lf 101715094462601)) (node (lf 100617327796375) (lf 117657945423896) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556937) (lf 123159530176596) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943819) (lf 6124994650483552600078) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1006706695) (lf 16443662515) (lf 7305739396888977145876) (lf 1006706695)) (node (lf 100617059360903) (lf 918841536836894748) (lf 9003056061838852423768) (lf 100617059360903)) (node (lf 12953575583) (lf 7896125284738862252062) (lf 12953575583) (lf 12953575583)) (node (lf 9076798001593970114710) (lf 1107982273275625499) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 3154239499) (lf 3219847) (lf 134151425392676) (lf 3154239499)) (node (lf 8707655931444491223180) (lf 963877534855512118) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166964745) (lf 864786791201767470) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305045) (lf 7674728314962298044424) (lf 15101305045) (lf 15101305045))) (node (node (lf 7822230220957683957892) (lf 3522863) (lf 8560036937906308562980) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 8264843990133075312664) (lf 31339638579221) (lf 31339638579221)) (node (lf 130305886871693) (lf 8265042170506912530496) (lf 130305886871693) (lf 130305886871693)) (node (lf 6778560549) (lf 6494001588452941152268) (lf 6778560549) (lf 6778560549))) (node (node (lf 221203) (lf 3473755) (lf 7674728341350577111096) (lf 221203)) (node (lf 35737953542169) (lf 7527055294175667142684) (lf 35737953542169) (lf 35737953542169)) (node (lf 16309215443) (lf 792710508485935116) (lf 16309215443) (lf 16309215443)) (node (lf 15906726093) (lf 134149948997646) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13355835527) (lf 7986896951) (lf 118757322850326) (lf 13355835527)) (node (lf 15637815461) (lf 900827138461597726) (lf 15637815461) (lf 15637815461)) (node (lf 106115490054320) (lf 7895990184446622285868) (lf 106115490054320) (lf 106115490054320)) (node (lf 5973385241) (lf 5460866824533992112136) (lf 5973385241) (lf 5973385241))) (node (node (lf 3288457229) (lf 3408145) (lf 127555160834096) (lf 3288457229)) (node (lf 97318524510351) (lf 1080969471201927232) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147973) (lf 8855392014166615818286) (lf 128106595147973) (lf 128106595147973)) (node (lf 6375989279) (lf 9076770936559321677832) (lf 6375989279) (lf 6375989279))) (node (node (lf 118207768879239) (lf 3473723) (lf 7969876235535350530084) (lf 118207768879239)) (node (lf 134702322573461) (lf 6715398552731947221016) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028331806791) (lf 8265105220901695832128) (lf 61028331806791) (lf 61028331806791)) (node (lf 7047274535) (lf 7231952416195958210572) (lf 7047274535) (lf 7047274535))) (node (node (lf 990895282651873420) (lf 3178861) (lf 8781695115361749106744) (lf 990895282651873420)) (node (lf 516157) (lf 105563585773596) (lf 516157) (lf 516157)) (node (lf 134704738771155) (lf 972862741193359374) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856700463) (lf 6789194530728616263694) (lf 62129856700463) (lf 62129856700463))))) (node (node (node (node (lf 1204363) (lf 62129856716849) (lf 8781587005880947834894) (lf 1204363)) (node (lf 1400995) (lf 774708756306296856) (lf 9003056050843736145988) (lf 1400995)) (node (lf 1400987) (lf 123155772080156) (lf 1400987) (lf 1400987)) (node (lf 48934106488855) (lf 13288824902) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 9597722763) (lf 7986683961) (lf 7969822184643240591382) (lf 9597722763)) (node (lf 15772016811) (lf 954870334929666092) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172896167502018) (lf 8265042159511796252716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778333) (lf 7969669054559328321544) (lf 778333) (lf 778333))) (node (node (lf 12013723795) (lf 3490077) (lf 114362497499206) (lf 12013723795)) (node (lf 4362477613) (lf 1080976073842098252) (lf 4362477613) (lf 4362477613)) (node (lf 8560226109437932765320) (lf 12080234548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 876645) (lf 6493920523659648335884) (lf 876645) (lf 876645))) (node (node (lf 48932092846103) (lf 3375433) (lf 8707908129171172032550) (lf 48932092846103)) (node (lf 34638307581975) (lf 105563317338136) (lf 34638307581975) (lf 34638307581975)) (node (lf 62128917192783) (lf 8855446073854818779212) (lf 62128917192783) (lf 62128917192783)) (node (lf 13282160193960349040712) (lf 8707836057283482812428) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 9463472261) (lf 132507057856689) (lf 107762072190996) (lf 9463472261)) (node (lf 30239724199943) (lf 13087473688) (lf 8707836094666878156880) (lf 30239724199943)) (node (lf 12684992669) (lf 7084369466302363254814) (lf 12684992669) (lf 12684992669)) (node (lf 119311441649815) (lf 792724804284579878) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 112710479093899) (lf 16376496316) (lf 9076843001849941131286) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 11678277678) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 8855446056262632734764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1826971) (lf 7231916385199915925512) (lf 1826971) (lf 1826971))) (node (node (lf 86321931657349) (lf 3260711) (lf 129757942218856) (lf 86321931657349)) (node (lf 3691421747) (lf 14362001475) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 1008906378532208694) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851))) (node (node (lf 119307280490633) (lf 3391829) (lf 8707800048277673082928) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 6346391615862070296604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159329734856) (lf 131956428636256) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722712141) (lf 9076473702282449567758) (lf 62129722712141) (lf 62129722712141)))) (node (node (node (lf 1543626759) (lf 2007157) (lf 8707800032884510294036) (lf 1543626759)) (node (lf 11879637157) (lf 954852741669879836) (lf 9076897081329353392216) (lf 11879637157)) (node (lf 864796144030826654) (lf 1008893184392675358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 5973401685) (lf 936856485035114564) (lf 5973401685) (lf 5973401685))) (node (node (lf 43433863536651) (lf 3449251) (lf 108862791794726) (lf 43433863536651)) (node (lf 1433647) (lf 918839888039215168) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 8855301942174068244526) (lf 44535120437257) (lf 44535120437257)) (node (lf 14832804045) (lf 7674737322161552801800) (lf 14832804045) (lf 14832804045))) (node (node (lf 47830836387863) (lf 3162419) (lf 7231916400593078714404) (lf 47830836387863)) (node (lf 31339638464533) (lf 711652309242986520) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960662733) (lf 7896125303430559924288) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241445) (lf 7674593209172499939340) (lf 15638241445) (lf 15638241445))) (node (node (lf 1269899) (lf 3375457) (lf 7674737348549831868472) (lf 1269899)) (node (lf 11511056563710617616408) (lf 95667980976156) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 48933972369477) (lf 698140415144149006) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057823917) (lf 6789140487533087719438) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 7305658333200028598407) (lf 135805189939383) (lf 135249997512726) (lf 7305658333200028598407)) (node (lf 12416589961) (lf 954870333990141982) (lf 12416589961) (lf 12416589961)) (node (lf 680003) (lf 7084360466799689891884) (lf 680003) (lf 680003)) (node (lf 123709622509781) (lf 7305541231908302716936) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 5436219407) (lf 3522833) (lf 135251742343216) (lf 5436219407)) (node (lf 131403519221903) (lf 12885450816) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 123156980039726) (lf 114912455614601) (lf 114912455614601)) (node (lf 123160269340830) (lf 9076842994153359736840) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 118209782145171) (lf 3375425) (lf 8560262117887677497380) (lf 118209782145171)) (node (lf 134702591025301) (lf 8264925054926368129048) (lf 134702591025301) (lf 134702591025301)) (node (lf 43435743043599) (lf 131954281152576) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798631) (lf 8781478918390379118604) (lf 7986798631) (lf 7986798631))) (node (node (lf 10551960965571011592206) (lf 3285391) (lf 7674737355146901635140) (lf 10551960965571011592206)) (node (lf 516147) (lf 109961632350236) (lf 516147) (lf 516147)) (node (lf 134704470319253) (lf 10403086356) (lf 134704470319253) (lf 134704470319253)) (node (lf 131957436268774) (lf 8781442890692871716878) (lf 131957436268774) (lf 131957436268774))))) (node (node (node (node (lf 1597587) (lf 7584194609) (lf 9076770939857856561166) (lf 1597587)) (node (lf 10773348927599370608674) (lf 819744752580083736) (lf 8707800060372300988486) (lf 10773348927599370608674)) (node (lf 4362575917) (lf 7527046288075924013086) (lf 4362575917) (lf 4362575917)) (node (lf 65426780905495) (lf 15973179502) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 13624270987) (lf 7852597337) (lf 9076680872263355498518) (lf 13624270987)) (node (lf 26941055131685) (lf 1080958476085649452) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778323) (lf 101164197019656) (lf 778323) (lf 778323))) (node (node (lf 29138736029715) (lf 3440927) (lf 130855172161606) (lf 29138736029715)) (node (lf 11879702701) (lf 117653516173379) (lf 11879702701) (lf 11879702701)) (node (lf 5302231115) (lf 123157382692916) (lf 5302231115) (lf 5302231115)) (node (lf 1892581) (lf 7231799293808627335180) (lf 1892581) (lf 1892581))) (node (node (lf 48932092846089) (lf 3375437) (lf 7969822198936891752496) (lf 48932092846089)) (node (lf 101717107957911) (lf 918817892102406168) (lf 101717107957911) (lf 101717107957911)) (node (lf 5436448841) (lf 1080980466318344270) (lf 5436448841) (lf 5436448841)) (node (lf 16175145189) (lf 8781695091172493295628) (lf 16175145189) (lf 16175145189)))) (node (node (node (lf 10000375941) (lf 1085498367919587504) (lf 127553281785876) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 783715955829489692) (lf 9003056057440805912656) (lf 10847144907794593103878)) (node (lf 4362592311) (lf 100066161770526) (lf 4362592311) (lf 4362592311)) (node (lf 135804653068487) (lf 828759098861748272) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112711552966797) (lf 925793) (lf 96768029491236) (lf 112711552966797)) (node (lf 130303739125901) (lf 900827139937992756) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453701) (lf 8264952088618760306734) (lf 44535120453701) (lf 44535120453701)) (node (lf 999920077649821850) (lf 7231952413996934955016) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 117110136316053) (lf 3391789) (lf 135255768875116) (lf 117110136316053)) (node (lf 12282405043) (lf 15033172035) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 116560447045686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726437) (lf 135249326424076) (lf 7315726437) (lf 7315726437))) (node (node (lf 972861642219094152) (lf 3359063) (lf 8707836077074692112432) (lf 972861642219094152)) (node (lf 9076653868811560468630) (lf 86871887822876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898653896) (lf 792718755695558664) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13429734148749317144652) (lf 101164599672846) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 4764917767) (lf 16443662549) (lf 9003056024455457079316) (lf 4764917767)) (node (lf 12416589991) (lf 1080949679992627228) (lf 12416589991) (lf 12416589991)) (node (lf 4362543153) (lf 8265096195010743402526) (lf 4362543153) (lf 4362543153)) (node (lf 5973401673) (lf 972886381565771846) (lf 5973401673) (lf 5973401673))) (node (node (lf 96217938911367) (lf 3383707) (lf 130853024677926) (lf 96217938911367)) (node (lf 25841409253391) (lf 954868679756505152) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333810761) (lf 7822338317239982850094) (lf 57730333810761) (lf 57730333810761)) (node (lf 14832738461) (lf 9002902895471056437256) (lf 14832738461) (lf 14832738461))) (node (node (lf 47832447049751) (lf 3506485) (lf 7231952429390097743908) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 7379472332187444281368) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130305886822541) (lf 963875879145553984) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547845) (lf 7231916387398939181068) (lf 16443547845) (lf 16443547845))) (node (node (lf 10478164998020038606868) (lf 3162467) (lf 7969930289725995352120) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 98966515908636) (lf 12953526455) (lf 12953526455)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906676941) (lf 8560027918612425900046) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 9740205143286557491204) (lf 1112522164304265398) (lf 7231862349700968775702) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 10940039198) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728707) (lf 7527091331768779194412) (lf 1728707) (lf 1728707)) (node (lf 123709622509721) (lf 8707493781512778776584) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 5436219401) (lf 3211543) (lf 118759604551736) (lf 5436219401)) (node (lf 7010555477762724118670) (lf 109956397858883) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311039013061) (lf 100067638165556) (lf 119311039013061) (lf 119311039013061)) (node (lf 6510321745) (lf 6051171644292049518604) (lf 6510321745) (lf 6510321745))) (node (node (lf 6715326495144419672198) (lf 3506497) (lf 8707908128071660404772) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 7379508360984463310872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100948774286038799349235726) (lf 1080973869248528456) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577798375) (lf 8560172032700990390284) (lf 16577798375) (lf 16577798375))) (node (node (lf 105014031999119) (lf 3506547) (lf 9002902928456405270596) (lf 105014031999119)) (node (lf 417819) (lf 8265060165114212745244) (lf 417819) (lf 417819)) (node (lf 134704738771141) (lf 936833944576983060) (lf 134704738771141) (lf 134704738771141)) (node (lf 131957436235950) (lf 8781478919489890746382) (lf 131957436235950) (lf 131957436235950)))))))
set_option maxRecDepth 524288 in
private def p38049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220604b80c490fb21f43958880a72f113c23552a383a64a8c35f539383a61aac9c94135826a4e5a9cec78d04a9150e22685428e270cac23547118e261aac38849738806260c4b94965940a25929cdc873171d4e6623c875f093e1b6c3049260a72f1b6c9305395859a0b5414880c2a7270394104539183a207ba9c7c6f30e154e3604b80c2a717075c0e880c290ab172c42a51a1812e038a178c2f123414e2610b829100414e1e1c88240a70b113423253838ef24e0623984a8a3eb47d4450889f23d947d68fa88ab24ad4dfe239806109554df619f8418a3cb222c44491e4a6f708543c4873aa6f3277c4705377823218bc2e9537588161afa740c0fd01fe3a02494c92926e728244714955940625529b8c797047e4dbe4ef89e692a3281c4a8536d931a281c470536b8022005c07149b9940a26e29b4c4790a0e00f424e536788e2122278cc02d006a3c629b2ca0713194d8e1068220a6c30194047535f8efa1e929aec4710e861354244535b909a1afa9acc3570e8a00c41115357851e02740705355a6aa03f40778fc4a6ab3bf407b8f32a6a721a445c5351822205229a7c20708aa1ff2065c51f0d8a14ea063c0c7000e032a9a6c5a302094a36229928ca6971b5c2478564a6930734223815503f14d1e0e6844901b207ea9a2c86510be1cea103c1d3040d150e1478321060914f629e869b0a854d0e37681cd02ae07dc99fc625267b235c48f446f8dba22ea0a8c8b91176212c3ac873a8297052c004815088db11bc202846c919f011c24c48cd8006233c466532f8f5e14aa960c09b0a92031225dc0730975471e19092c09213281448444bb88f6190c3c584baa34346f48d08897238d0bc6178919f112a4712178c8ab1126469a074c755092d0136028805300aa013c02680f901d23f0c83590e921ae0bc4131911b265e1e34890889504be43ea997c2632236085412f825521f60ecc44a9120896b1d1411040e981f20144029804f009a11ec25a8e011f56418c83282f10f1e03a425d92e90dea114c10344b581f203ec029804f009a12d48758fc521b20bc413192e904be44941d990fd112a44aa25ac0f900a6013c026932f096a1e3c98b825f267e4cf41319341a6823f2299fc78f04be4c5c178933f26833f1c4558fbea62f11ec98b532f88f6434c3c7932ea67f0bc41318fc8a67b4ba43c7847b01d205f425d533b8c061a3a99cc8330ff9181631a84b88be717cc30286bea66f1e2c42583ad10fd4cd61a38418a6670cfc1db5331808e0532812c29d0665407e08881849ffb3ff4812901f115640027fecffd203622547fd4ffd912e224c7fe44b5809a12d499890da896b11ec25a5331809a4c6c86e847b266612ec3c59330a667013498d90dd0c864cc644990e2a65f4c6c98784bb21de13cc32190ed112643da996c47904260124010532b8b921afa994c4ef26314c9e2a988390b714c966f986bea6474c7c4f453218ec6012424d498993aa262298fca0912514c76425887e896b18dc27984b4a63713d498cc781261d4c5e31b84f309714c560898418926301141bd814c91ab235449840a383ae028a989c09f01c54c4623d84b4a61f11ec25b530d8f0e4c2e3c78300a60311ec9805309a5a6379297bc2270041246e97b891aa60f15fc982c8d912414c0e3d487f6a6031e3c25b52ff842a095297ec11102fd4bee2d7870aa4d71b5493552f9886e07b297bca0d13ad4bd60a1813500414bce147830483db1b6c0f652f18dae1832977c78b25db11ec25d52eb88f61e3c25d52df83a24b7a974c2150f1e0952973c6d10b5e159296ec42f08d527ce0e892dc935728344d548fd93ee23f24b0ca0313e5237646e8960a5cb1b4c971c43511754b865048986937f28344df49af91ea276246cc8d9135d24fe505893e91af235c4e152d183a24b4296fc6df25bb10b40f752db93122754497526d8dbe49b296cc95d140a244a96bc16b03894b4637092d0a5ab261c50489e8a5a7074c0eb80e2a5a310ec0f752cf864a4afa966c28f06014b2e3bf87a4a5931c7c43d52c7a58e227c45090fea58f4404451912ca277441c89988ab22754b1639587310fed4b0e38f87210fed27ee46c89faa58310ac23252bf87d6119295ec3bf08260c2295dc2170432106295cc28f05a14ade4998a0713094ad629386bea567102418052b188721f8c45e52af80d6038a956c89321d94aae46c88f3020924464bc88f59416244246dc8db11e94aa61f690e4a54f089421882caa54b037c10452a38232081a950c36312f2256e505895aa53f11f423f86bea53b0cdc1b1529b8cae170c2f352998b86189294bc33f252b0a3c2188418a52710cc09c926091bf237c4df8624a52307bc0f5843302994a3e19b839aa51b074c0b48206a5171d4c3d252898ebe1272943c92713bf281c49947ff81b2277a3fec7fd0e521ffa4efc7ef1f99039e073800f01d1260646e8980929f23744a748cb9196277c38e528587c60204941c16d0389252e4fe894a928f28344a352818222008293fc1d3041149f62e4860ea4f7018c071527992ee49de506891a92472774491527587ca49ce2148464a4e310c4166526f8e3a279c50389dea4db074405f926b886e07ba934c8db122d499e0e580ad03c20414932c911141623ba931cf911ec6202c7c941ed83a204ec0f6526183a207b292fc5250ac5) (ReplayFast.packedGroup 6 0x1dea4aeca0512b923ee50588fa91d3282c47449a1941626824abca0d12ad043e506810e92c728344b149cb93ee283a4d9ca0313650cf6503833c8007281c0014849940221224e4c9ff10911dee4f2877a8e3b278c38e496f93c21c72354c9d30d5125b64e686a892d7273c354495793921aa247dc9cb0d51100e4b6840291f325bc20148e992d6100a19ec9570679043e47c810e919323ec087409591d20252001c8c900052346468800291a7234c00154838ef201842b8938092a307444a854818f0e12caa22c05b28894ff60dc93fca71f1b549c753cf8cee4f3aa04c06128110ef623d83bc8eeb133c3ba438788f60e1a12ac21504a94ed610993b484431d24110537788fe4dda9c1c06127053c660188f18a65f11f499753478dde4d1a467c479119d471e22691c681d311e4074531780e64c5a935c1d124d5046e0ea811a8537085c14d452b88fa14aa0f4c1d103d107ae0e881ea83e307440f84233842608ca24cc4790931127e23c849e897311ec25c434984320d222e9c47f0ba508160e982048417074c105420383a6080a24dc4790935125e23c84968c871e2c32142bd842e0af2974c07525d14c8623c9320a5631b74958547f80b601847e9547d8aaa126aa13c413081e0eda16ac16300410b3e167840905a94f56278930e93a301a497649718d52100c4b889d0a7a30174107942727a24f529f4c4d927d151ee3c5930ea8f300cc9f45477828e51d600b80c0a8e701a4a38c787261d51be27d847b0c6a0ef2a14c75b28514a5e2289296922f245c201897193ba25c2a36c34b029951ae4ec8702927725d449d54698d5a19129b8c5270ad10e761ce84189413083c16d881126e126369b78796930f208c3cb45e1830a12a600b80e48917027c0724489806611cc4f489e71412281c4c3898d0912122c25584a90bc2176c375851f13871aa44e18624a8cf001c0725465a7de1e5a9dfc6df277d4f1e3c593c6a8c727644dbca0b136d4fa6238874327d151864888460a8b311cca2c53f5a6b61afc08c85d2a5d701d497553b3a7ea21e2303c6072765517e238848a8483083c1205433841e1dbca1942bd8f5a0af2a2ec4350831500e107944505c6500a9cec071042a0ecc9ce545b804e066c03f54598c2e12aa326c20f0c99515e35489c3938628144e6545581361afaa29c06f25d951463a1876910221e5aa27c06b03095086425875f284127b64f688e6a89b20743cb5427821a06440b0463f8c7e509aa25c781097a4c3a27cc07309f117c62f886be8c8711ec039864309714f4e02e93d2a8931e0425bc47b00d212da4f8ca0913e123ae50388eaa85b0aac3a38537285927e62ff86908fe31fc449d897513f1501e3aa8601280d25a65068969080550763c0941ca80b083ca025447909621e2a1cc617287151163b8857d270150e623987792872510e1c79408a88306dca1fc039011d50f623d878109fa12daa1dc6f30e1d127623c849ca8734fe425549518db607aa499c951126550de20482fea86b112c1da840708c91c6638c871528670e3c120542988f2010ca14543186ee180c435542f86e20d9c20c4777841e1ddaa16c7a70f854f6e086816089f31e0423d84f927b550ae16b80e4a7cb11cc1cc93e528124fe69fc8992a853157c24d455d8aba153435f541d8eaa5072a13c63b0d7d181623d877f09f2181215ec2ef057a027414d477580aa1dd2a12c84f0831508e35a870ea84318241bb886aa70f083c02987778eee4e1aa0fc7a90fc9507627787a4a83711c4015848aa8331ea43fd501f8356407aa0bc8290efa1feaa0ac8292605501e23c9406a827190435f541191ea2472a07c29708314dce9b989868bbb00ac2ee540d841e1ddc1cc8240a8171e0423d84f9096d501e0239406a813083c3bc8240a80f141424e540585b208fa43fc473041e1de412084ab0712184c43f540393264fe411f477588e61dd430a84aaa803001400a875f0bfe12729ffd2e1131d4ff6002801127f7180c1bb814ca7f3275449c53f78d6a158a9fac7310ff14fce163855f01894fc639888008c6718cc31786bea7df4d944f3464d85b608fa2eec4710e961774245464b8c961acc326530180ea4c029f6c67b27d7172432453e98bbe122a9f3c75f0bfe4da2944c47925114f761cc93dca7cb1dd430f84aaa7c727ac9f0c07f11cb275447243bd8f1601a425c43bb877610341de53df806e22029acc20d26b14f7610793d4a7b718dc25c53d9801200140bf53d7800a06029bcc20f047e4de403f53d58ede017412044b388f612ca9e9c20f021a063c1c7824102c24f4649b890193ee24021c3c06f096d0e0e1c3840707054f3e36793cd8de21c2a9e5c16b0dea19229e4c13b0db6183a9e3c63509654f062d793c0a78b14043aa87a4830f061c81a819b21fd061e0cc819f2079060e0c3801103054f0e0888146a7831b3c341870aa77f005c05b9290a77b1c34286870ea7771b4c2da870e928727f44a153b983d6044494853b7851a0ba29dac76304654ece2fa86bea763025c060420988161014379820887430e9c1d0841884ab114c22a8254a75f11441da53ad822206029d5c59b01aa1fbc80b53a98b3616ac2d28d8a83df07440f753a7889e11a29d2c0b117fd27b64ba89ec83df1b840f74221841a00b41578220a74704440a653a1812e03929cfc09701c1)) (q (ReplayFast.packedGroup 6 0x22a47ee4489a18e0164244917327ca456a244d0c7091221fc4549160891322a48aa4057a18e015c2448fdf01ee45724e9c6cf0c1921fe02c93e48913015c1ad84bd218e12245cc8fd31faa01743b7882518963f6c4e98fe5114a3f742838fd90e8651e450189e71fc2277c9b2878510fe212ca464c4b89f622947ee4b99a18e0d6c02b8b991e923d0c1ad4b99897a13ec2788b99114a4532244c05705020d6c04284bd218e312c7f18de11bba3eb47e98fd51fb61dbc412947f114a3f742838fd90e8651e44f389df26ca5024255838910e6407c2448fa69fc7431c1ad80570502312c7a18f4981ee45127a1d0c7097a22943b780f722b2456ca41850726ca3d248ab4c4b897a13ec2788c4b17323eb47ee8893113e3f9499b8fe2989741e48a68893113e454c99b915097331dbc452915b22de2e06a42882526dd015e1ad8085097a431c13b8b8100ae3f7c8a79165173245d427d8c4b22ed2e662b894a480af09dc5cc8b8106b6431c02b8277114e451a02bc277097a1dbc02b88a722be3d0c8b0904929053d0e04284fb22c6312e977918080af015c13b84bd09e2141c625916122c615c44e989fd287245b48b483890f0a227c98e916a9897015ca1989391326520c9634b8184ee2e047ef8b99914e3f5a5c0c27706b612f48638b81210a41e483e876f17324204a41936513ce312c6bd907e9897141c4559082973309dc04292ef210d2e0613b835b010a023404584bd218e2e045cc8c4b1e8645d48a7917108e615c402d9483041e52c4a1c898f132a0e2449d8185047e042c088904b0066033c4664f43a18e3d0c8a591490ae2016c3b6938120934d947a4c9e71af53d0e86394b1114e45848af857129061d0ca1c898f26ca0e2497089e7030a51e400b8111103641248b38033058e4d9c29680c49af72084a3c4c4b97322e041ad90cb04ee0214046808b097a431c6bd9161228e15c43b6948328724d941c489e7030a005c9f98c4b22cd35ee2838d7b115645326bdc507010a023404584bd218e52c445591730ae2520ca1c93650712279c0c2801727e645e4625c73f10361e5a5ccc27706b613ec5cc9163097646025ccd0cb1156225425d917c970309dc8638b81114e03c47a14b8181e23d222d3c38903090d6e7dc90c72522169c1ad8b811896019c89d8b99218934ae01794429897098407b907a9733431c2b88b991af605640ab8d2b294e312a5c0cb811f71500e0ac84aaa7f7180424e4b81a95e525c1ad9291218e09dc83090c50ae252aa1add0c727f60d6c7e98067227609a4a26435ba5224fec7d690c70b4e5284a0194952922501c7d393e71fc63f6c3bc827d1fae0e0c0c7835b27a6128c5c05403a89a3f7ca0183bd27ce3f944438fe2a96f10141df54b5807a52ce3aa849aa7f74fec13d94afa95e431aa58c76f0ef245d2a56c4550405169e2d38fb8a93b51e42c6935c8b4f5274a4b85a7252252b48638261295f03dc85f54ad83764314863857120c252ae86094a5217952a62169260a93b3ee4a4b85a72522431c83090c9293a4312a53c453040552961c79438a91f026c06145a7a18e169ca4b90c3097e43122d3c5a71f713316672815f19894fd63bf94468b4f525c2d381b727e9169ea4b948f006e431ca5081bb27ce0e0c9fd8755093a1a14862902f2182433c2b8835b0b4e34529fdd0c7292e4feaa51c34502355286a4b93f5a7ea431aa4fd3ff095552762b886171af5421e842907d112a421aa4dc6f3040952663049288a92f01a49885181a30245b44499164a92b01a450745278a4e028a95ec4512579524e20983bea91f523c86354919fb612fc7ec5291a18e4a4401b948f9f7203c47935489a5aa51e29b7d36f28f14a4603292912912023aa46c8991fc5522ea3c8743006627a4970945ea91306bc86054878eda4e02a42c05905b251f63b7823ea8f31d0c3cb544d9fbe13247ed54039fbe13547ec529180ca4a44a015439a7064fe69fc9408a807431ca01806526223ee49fa90c50ae209ec1349438a80701949489402a88714cc9ae54399f72431485e90bf00b61de416c91e5a3ca4e0aa16c75b0935460644b9180a807432445590caa7f7432c26490c4a7eb432426390c4a30322ac8c053e5a9061de416c91e4a58b4b1443c53b9a5864d7a9d9c45326f31bcc93f52c7915645ca952c6d503d54a460d8808ea4cf1b4438751e5932a24ec11f513b8f1e12e2507c781097121fe030887e941b4a7c9fa4a0b80a64de2504c1d12771281e0e89290940b109c9334a038ede2822500c73f289927fe3c293b293fb1dc4a0149f780c250e24f2d2c72275278e23c947c93c306e49fd49dd901650b24eac05328091c6602e871893a701849f249cf80c2510a4e6c88723c912d610684b48197162c06541df8396077a0fac1cd03e907ee0e681fa843f083410f4223841a088a0f0c1cb03c1078e0e581e283b7072c0ed41dd83960772246c471091907f60e681fc83f307340fc41f7839a07da11dc20f047512ae23984aa847f083c11f423d841e08f24d3c4552549129e23984a693071364a3c48c993062322492c983124924664c18918921b260c48648f7930623da4bac9dd134d242e4ee890a91a725d446948e792ea239a468c9d511a1264e4ea899292072754481409593fa02524d2c9fd1349266e4fe899a91e727f4479477b940a) (q (ReplayFast.packedGroup 6 0x192215ac2b907e20ad2ae1c3272b8556ae33d95aaab8f109c05681e0ab8b481477284c52439507e415941e826b1cac396872f10d604d401055c384860c0a937d26f0f2d57063d5852aab7f170c32c85e6ab471b84ad155bd883e0c34ad855bb8dc256e621d88b8aadb1b84ab655b78ec208caadac6e125250c1e1f1824904fd0c0e183840f060556ce09d8950ab630a3415b55af84860eeaad6c6d50e1d56ae09d860cab53090ca138300ab4f05bc0e255a58daa4a4aad1c43b24c156864608d88ab3f10ec968855908dd5676182959b84be0c22accc6f10cfe1c2aaa0c3372a81565e4b18958ab2b113418055938ba2046a967c44d259d5646217936cab1f10b49b6558d885e22eaac5c42907ce11a24a7c2e9129e160aac4c8b9117653163ac94c50fc9561e42885d2ab0b0ea403892fcab0710a4234558185d22536491894c93631b3c4d8557f87fa0d82abec243060155ee216846883c7251493481e2aaf30cc423655778ec21d7445e5575889a0ca4235557388960f7c23455718cce179aab7c28d06220adaab6c43b1175543e3ea92c12a1d55ae21d81ecaad30adc1b1895d1281559e1fb8362aacb04742f255638a3e14faab0c5c30cae1892aafc6f10e1d55763ac941eaab7180c3485559849e4ebaaabc8d112dd55563eb87cd0e753f662258fd8aaa70f7c2325551865611b2a90c4392a41553e112837caa9b1e0c3d2554b867e0e022b4c6b50ad155263ad849caa8f1b4c45c55458a3e14e2aa1c6d524d6498401f80b5025a0082aa0c4470dda057c43981fd073654fe4b2891eaa7b19fc388553b8ebe126aa9cc6d524c154de2e6811aaa6b24644de5533a5a21b8416388baaa6308941bf552f88560c84a7e552d8b92191aa95c6f10cfe1c32a94c51f0b05549e195952587d611b2a91c5b90e215486369951f8fb622eaa8ed3050b05546e225846aaa331bcc94655178f0a21e2a8ac78b0965544e45d95118f6a14faa87d35b10d55436377815f09464c1c0fe550b8246077aa84c7290f49541e20982ccaa0b1724305550388ca103c16655018d4214faa7fc14524c153f6226846aa9f7197c91454f9889a0c12a7bc5ef0d7d53d636a94a8a9e71acc38654f182b20e6aa77c33712d126c637889b0a9db539c29d54eb8d9e1c32a74d4e703c526c633b870c929f253c4d854e7934a2452a72c78b096d538e29586bea9c323d4483527388960f6493954df84860bfaa6ec6d513e5536e36a9390a92b01cc988536d88960f84234534d8162034418781fb269a41fe479892091f3014c267877900fe4db425545238e9e45b2152c1a927590a7e27e949482bb04440d6803f20fd0256106847311c6238498f89df26ca4d8ca04938109560a9414f8397072a057447c88cd0a460252a6ac06d29a94a060359280a9b31de411f545d90d60cfca2e4fe180da3f82a6bc6031261535617e80e4809b013403f54d38ede014ca3e94d3048125264a482e8a9a70cdc22294d185d2252c47c54cf80de4e82a66c03f01894ffe2cd85a527fd532e0379470a7d3009ca2d937327d1532646c896aa98f1d8c27f89e2906320c43fe54c58e6221aaa61c969127a0ada9ffd36727fe4e0aa46c7632919530641793c4a97f24a411150498e9e4122a5ec6f524fd52ee20c94b9909e0d22a58c04309314fee27693faa95f208ca3c46418c824bb2a55c74522d9529e3b18049093d5286015807ea9331cc4390886aa92304441b9814ca91b012424e54898c6218ac35f412b8256088aa41c4eb13c5510e3a19442a8ff180446751758ed2203c2b79174a8db1d3c8a854658e9e4d9c9b1852d053a2202a2cc7550a02278aa26c0472931278e02189e2a887517c9b3943d8d92170ca19c53f134a25aa962c755258919363b9864ca82701d4994533786b24cda9f2c07326314dbe3a79366a58f1e0496353378e9a088a98ec5250f6523f619f83b8825723f409551478bbe451a977c773047d4b5636988baa58f13d41c352c589de126a4c3c9e7130d4a46a33808ea30320942648796a2fb06c49b051778efa20bc3d25175a8ca4e028b9d36725aa1e5a8b8c063012e3f8a8b6c02d054e4d8a8b5c03306ae088a8b4c05d071e09028b3c637292d45964dc896ca2bb1aac32451598e3e4c3a8abd31f13d21e5a8aac78f27a9454e01a874f22a20d5c4c588d5044545462ef945ea29f13648a3514b8c7a504a8a4c03b059d451e3a7936325b6517a8a2c40f05a1421e98f83c70445421698f8222a10701a4a1e50818a5a16e247ec8fd125941fe301814ca0fb04e4219907b8dbe498283cc0350e8a1e5c4f492e1263e4d9c9b1852d053a4f7a825c9270445412601a945f04461754a364b818ede2e022b6c05328b5159e2b386af0ad9169e4ef8fe32812005c2d34fe58ef2018416d856f23c93f8e3bc806113be50ac11f4fe185fa1e2497f4fdfa91234aa7eec453077117f63b689e913ce4b849b2935d0b1e4e022f8c5fd0be13f6e02f94589fb30f8423242bf857e3e9e3d68fa69faf250c47c4fd3867e0df21adc2970e75015e02b826506b643047e98511115243227e9d0c1114e432a7d6c609093d3e9e04c829a9e931e149624f438a624d726f0d0cb115643026eec6d31169312e1cf818497330174a194489889a11a202bc35b097a015c28884fd04f609f4244914711524532244c4891fae) (ReplayFast.packedGroup 6 0x4b4c0798de31bae377e0298a029b7723540e4847b2c8201d4b29803f1c1203ccb098ddf08f6594c020878f00ea1d0c0798dd71bfa1da440889e913d6522c98f88e50bbe36ec03f92d31bf1377e23d9653008200fc03a960d1baa377c702ce471c0703cc6f64ddfac0a07442ac9615018e0a746ef804f01e64fa47244ddf9bbe451c6f74dd59bf603cc6ea4dfda5a6375ca288de49bf3013c98b8dec9baf1af435b86b10d7658e26ddce031b73049c11148d591aa001407f8d7f81ea4c2246acd7f2c8236e4b0281d103ae03fc46a4db9a71659026bfc1c908f6590403c960503a2075c011802b0052009cb2985fd0eb6157ca14849f019213b41648e312cbe37e22fece2d1bfa1d74164823306e60a1a0e4d64100f258146bf81c90bfa008c0158029004e36e42c38dbb0abe384a6ddc1d103ae03241648e2d1bf21d6ca14849f0c02146a6dcd60503a2075cb3680c90592431c7168df90eb6127cb0f86091c6a38c22fed60503a2075c6dc80ff018633140608dbb053a0b244c585fd218d36ee29694452cd936e6b028005007e375c6dc852d1b764b84a2280ff2cd9375e020803f000a0a746dd931f096a38126ddcdbb03aa074c471898f00fe03cc0c58e170eda12ac30992d3030237540c68dd69b77075c0e9805500a6013c71c4db983a2031a0e4ce4500aa58140e881d72cd658140e881d70392030c46accc5018214b42af8e47053a0b24721935d1c52262c2fec8d5096907263b68dbb014a07240e88043008258847218e290bfa031c14e84b5124e24bc9b28989270212ac9b3851f0dd6163ca2145fd8086390cb10876d2c0a14b42ac93671c8e26142fe936528f2166c9c04d7fac8201e4b028db91c8a393402a8d7f004638ba6bfce4d03a2075c0618cc50182157cb248e470a2e1f746bf4e2f8eda36ec05296050392074402180412c42390c71491751c8e1564063829d096a249c497936513124e0425585790aea510a6dcd6050d7a1adc35886bb01e603fc7178db9264a39a4b348cc49b731db4b0281d1102236e4b36938b018e008c0218041053a38b43a296029b731db402a80a50392074c01594510e8627a44f392e126ca4d9c9c084ab0a5a15e42ba938b288600148d08db89c5f58140e88e631cba15646629659018e008c0208e55053a38bca289323096959b62ac855f1cad59ae011802b0052390c714855f05920322b34c00525a551163a1936693ab1de44ea4e339bbe5114719566789d65892b32ce4b09ba390ab31c7a90f0e20ac3fd5661858e1564063565f8c1238d644f8e349aff203c6bf4cc58ab24e2a614c2e30afa3314614565d906e1d443f256278c12589a095c74d06ba04aab17c75f2c5d596e9439362acb3010c2aa938aacaf105c20581d103ae030c0638041059959562629380aca707540eb821500ea0082b28c0370185593e3b9880f1fbf13547ef564d8d1219fc259564b8e7e1e5ab24ce470ade3912b23c97908c128064a1897c93db27b450056458a5e255a4fbc4cf13ed590e0ca861711f1590672f8e091b9203bc07c8dd900c636f272fce091b9203bc72f4e6b806a1d3cb2085229cbf4b4c6ec4e599cb239ac26184d91cbd396672a8e5b099a3962735ce6b1cc158763ad803d0a065872b07d60f1c25371e05780d31b8d39ae2608e6aac834b6c9b3563fa9561d148ab563d89e2532aa0bc7a9282d581e20b84112c0d58ee1f4827ea6bf20a49af5639a5a64c92b1bd6371cb2135c732563789b6138472b562f89fe58bab03c3012c0d58d670984c51c2d54263a895090fc958ceb1984cf098a3962b19ce5509b6397aaf4c0452bd1370e96982fe9b8312f4a388dc109ca137426896329b83370c2618dc09b8b371426e84e31cad37166e284d51b814c2e20b841103ae074c075930b070d4c5e02780511bde4c5c6eb56339cb2585472a563189fe154cb17c5ff092d58b61d48288ac570184501562980aa12aab13c37b029d58963ad961cac4707540e98637030158863a187451c860124714561f8eb613fcb0ec5530935586e02a9619833e01fab0bc751106a142c3d2560bac160882b0ac4f328e1584e9698dd4ac2320bc2dc560f9c2e130c70e4df1a5a637c2b05c92f11ca013271ccdeb2c1638e2a60c77d298158360eb81d32c170bf407549f593ea26249b34953a63e254a715c3a927b1380e0ea81d3031606640c68e2b1c060ea40bf560980a619329edc051031a4f6a71ed60905ba0b6471e56098d7a1adc35886bb1bc60b6c992560783ae074c075560588161ac445d4a93815e2a4ab01d1570969580654a80af147957fe0ab81f6a6a71b6421a9352abfb02cc0f055fb84860f8c14355f98b161b1405981e129ce578aafbc2470f2157d63d786beabe7085c10a82feabe31b1ca8555efa5a200fcad155ed82ea05ec01047998b621f6436e85c90cf2123c3cc860b24be4d12af5c5c90cf21832af4c37b2b6d579e14a8304abcb11e423e8562abc71b14ab155e18faa1f2c39d526f90c2219c39d47bd8f7a1ee493755df88a61bd40be8206abbb1b946b855db8e561c7c43555d9a5a21b8421d9261007e127c9cc87d51179575e28e85150f024bb2aeac6c72b8d574e22981690405574637a816b0409573e2bf88d91389573637a816b040d572e3ec856a8f331e642568512ab931d7ca26849d017a07c215cc6b90d6a)))) (q (q (ReplayFast.packedGroup 6 0xc6c67a822528f9396e36d8e5aabf3090c0468286abc7163cab155cf8b96182aae5c0b102094c76149931cab93088c9438240ab571bb40fd5585888607ea05fc437017e0b42abfc0d102aa07d2ab8c323107d550e2298418aa670cb41128e2906f954c614987b2a61710cc985550d8d72158aa85cdfb1b31541e193946d107d53fe1858313062e33dc65c822529bf0a3c93854d992ea25127eec33f1fb952d62199260a93f0894144548388620c8c118947d851e0b32a36c7f30fea1ceaa25c4472a194d36224934ca7ff16a49ff516b8dba45aa4b5c4c312d537562648dd4a8871dbcb255415884e57e2a05c0532c315016267961aa7f700b4b0553f38d8655c28a7c035229d45d62649174a3031db48c04b8189aa2e029dfc007277d391e3af8e469c7b0c8c71e425580ea09526efc74d1bbd4fa602a9654860f020418353e18b9256aa9e3c58b2bc54ed637695fea6eb1b74ae5536f887254ca9afc4252a150136012804ca6bb10c4a98456d89ca15b28a8c03322a1312e08b8c4a9193010c9f9433d80b250120e7c1cf1191043e0e7810e8423084419e49c9915a2722424c8ad10914cfe2138faca65b00d49b7532580c25362991c0732c45177626d85dc8c831e1c320531783565612152c06505494c2e36d94fea613011c9fd51f588f64f1a8f5c44f26f122568fa8887112a224c8f549a783a6269a6f9c42d03d9156e3ae855a86df0dbc6f94ded8ebe37b296ac42f25a94ace28494b4a27701d489d51e580924ed28b5c5530a8a4dd445d5147aafe0ac27d6c6cd2bf939a636694612bf9399637986850e19398e9909429059539769c895ef0189396e9309391012e4bd272bc24900c60a0a09fc435027e21a41c04e5584864eba729c6d10b661c22726c41f062e11823dec7bb0f79391e24b86df2b91391636595c69bf71b346fd463b8f1618ec25c4e43886e550a71fce3d0e760d0c94a4e3d848e1fd49664e3ba67e07e271cc1fb20fe041a71bc6ed02ae07e271ac319140938ce95984669c631144a6f4e2f8a3e1b243544e2d82d2114c1da4e298826101c11282cc9c0b10c4a83837e9c07161c0824dff8b4a04126fec7e308dd37ee05781e08ab7010416482328a97152c2ad86be92d700ac3a1876d12d601fc47188e125c24d94a2f86572c5125ae3b6802b0e8619bc331949f28bd09563c792ed0dea09541034401915a22bc46543ff88020ffc4b543f387ea0fcc4b54df98dd6170cae786229be7044ca5c4df180a651f26f7d2e1263e41226f6c0471f5937ae28494489bd300d43a7945e9bcf019408881a9030937963d487870fed377e1ae82229baf1d6cb184dd580c245d24c6c005261d23564c6823e8393072446a8dbc9b8b1d0c26c8a029b770fac13f48d5ac8258146dd88d49b83023c0dd82809b77001401b8e5e9aff01846eb49fd80c227f2662c0350e9e4d8a0e4d6052c82072446ac1d103ae030c3f180c08bfb1404b1241c9839258140028e5f008617f472188d5098a135c26d8e451c8e39243c0961691ab17f46628e45000a0724b0288d51afe391a662c0051cbe00fc2fe8dfb008238a40218e43004658140e480551bc638fc1338ded1c6e3934b0389fd1bc917f60028e5f0082010c01181c92c0a17f46628dc11b7637141338ddf00aa379c6ea81991bd201fc6f188e126ca38ca6eac0051cbe00fc6ea4de781e6379a6f1cdc303324f844974ddf81e637aa6e2c0051cbe074c8d04dbb8f06001472f80432c66585c6dd4dc1839233143c194152c0933166629605039237b4002960701e6378a662c5fd000a397c02181c92c0a08d40298cc52c6637046e296071c7a377c47089df0c9a08fc3bc8e629bbf001472f803f004601fc0798dd5033637ba6e2c8351bbd37060028e5f008617f466296332c0a07243a880791b8a14549af4cc58bfa58140e48dc1198a37146f6c8291bbf1df49814dd78ef247926e2c235000a581c0798deb1bda3f946f94cc5800a397c2858cc49b83001472f8043097a33146ddcdbb098a135c72e4dbb9caa132c72b4cc5906a15642dc45fd800a397c0e496050bfa2354a05803f008633146dd80ff1bfd36ee021963700a601040118dbb11c64b8407f90c728da39926ddd45b01fe3992662c0ff1cad17f60e48005263633142fe81c9000a397c020803f008636ec07f82671b81370e3a7916a9b83395c6ff90c71ca6454c7324dbb800a502a662c1c92c0a235407f8e3a91ab1e043a8883509ea1e922fec0052896072603c96052c82072425e94292cca17f426884dd1b8a39546fc80051b824c2c6f445fd83925904b0284bd2852599472d84d71cce331400285fc8393072470e45fd81e637c20e4d64100f258140e881d7039211ec46a8dbb004600ac01480272ca659b42fe80c91bfa0b248634dbb91aa0724b208dbb1bae377c6e18dd708f6594cb0680431c05377eb2081c911aa36ec6eb847b1bbe594c0218e049bbf59040e488d51b76375cb0281d503ae38149968dfd218e39a47238e3b0e8a377a702d2d31c07390c6f4c0f31bd137f63ad94829baf5814b368005271536ee46a81c92c8258146dd800500de33147024dbb9b7623540e48dd71b8737f46e192d31c05370eb0284170822370a6fed605082e10447238dc39b86598a6ebcdbb0e862354b2080791bae391c6fc8041050537e666296049baf) (q (ReplayFast.packedGroup 6 0xc7c218828f044a0b2c05287b70fb60da4958971b174624544d288c11b2e1b346d24793a6a61e4a3f6c09f2c251e4e3db871d0fb659ac210836925625c6c5d188f512f21fb49ae833f0f251ede38e87b506d24ac4aa8971b1ab21b34057877b2df64d4cb87477baca6245238ed72106d3554438e87db10e21dec38e87b5063e072494b87e30fb621a442b95512e361edc2108ba32ce623d44bc88d306d24a5421e96b108c1234e18f96b121c91dee38e87db2aa21dec438d4ff17d51dee38e87e30fb61ed443488572e3655443db966b0ef51fb61ed87928f6f2e4c6b4970f1ab235cc33786cb2df602bc2d28915122626944dc853f0d4a179a38ec22508625c5c6fe871d0f6e0f041ed87ed2bfa5ab23f6c86710c20894218832d2d8a0b349ca82170526003401b926f0f360a0c9bd883e8f6f1c74434971b2d2657f43bdc8c10ef51e4eb39962108c11dee67a8bb1182a11041ea842128c22e8a38ec86910ae5544b8d822508622e4c5f58d692e1e356466a866f0d965bec0578915122623cc4d28909137256fc2f385eb0d4a17142e38485090e120c38e8d73065a5b14b4982cd272a0f041ed840f000a068c693815302aa5b9c622471d9ade2ba457285a5062a14fc08481050f6e01ec06880cf01aa311446995df132a1c7469384a70f261fb443882390ef55a4e11284312d260cb4b62837d007e4e52b90c431116d5c7e439971d8b8638ee3768e3aae375544b8cc2111ae95c5e147831f05995c3e5c9970f17d55bde22396f6a9c353840d357098d965c225d1c42117461b2c6c85715a73e00149c65713ab460ddcadd571197262fac1bb886920665c3e0928d68ad5b2304b564ba3884236440ef8dfb024a2e8ab86c6e125a20b1c45e570b8d961084b84c12503bd5c1eaa88d74aab3018c03382fe82db05b4aac436d88260db4166555187ca5542a81c7db2a055c1609295beae071cb439987f682f71bd40bd820aae0310c443387e1116d5bfe2068468adfb1f6c41f56fb815e0772b7bc90f24ee5bdab77c6b5016a028a7f4d6ef123d3ebe7f483931f5d5be62e18e3aacbf034cb2f56f7ac0e3582b7ac4c31dad5bce19f83b4ade301f433a81a4addf24240d256ed840e01ac93f56eba1a63ef417190f2add30b6c8a056e7a742080ab72c06502fd4d5e9ab939f05a15b8e01b808eac2f1dfcb0b56e1aa6a56fab6fc7ef1b4d5b764b1890eadb701f46a756d980ca0612702c3cd172508c61188e04adaf26dc48356d5889e11927f9cf651d7603b47f954838fae520ab69c0bb05954a6632c9298ada3054c10556cf82aa0e6ab66c07d0cea069a3e4c11d0f915b2e06986ef1c715b264a18920ad7f107cb5f56c78842107c5e44da5abc636923e4c0a503b51f16a3081da8e2f1f2438b87c4ad0f2f8c2109686ad5b5ab460a56938fb65a4ab62c225065a0b3ab61c59b2d795b062c78da4ad7f0df420c821b05160ac2b5ed6072d77034c9554211ab6a0842500ca012b790e5693b80d1072a1a8c0fd56b9856e1ed43dd846f1b310846108950aad6f50446fd56b5a53e0542b59c0ad1e555ac618d8db6ad5b10846a38d97087e5aa6a308dfa9b5b32dc7228dacaa1723046db54ff91823052704c59b02090846a8583dd0422382460b8cb9086a5a9c05683172097031c714c3271e551a9e0698efc8423542c19f838906965ab47148435027e5a9c60b8cf7197236bc6cc81cb08425aa422080ad051a1b2c734890f122a244c454889d128626e415882b704361d241be811d0bce17ac35385c50b8e00d44b4821120953826191929703921ed4a7f8e08aa17352421f950b086a5a9c60b8cb91b320f2c21083171cd15abe04685b6aa1710fc2188c172a161f6c1e5842111ea25e4a7f8460ad5b58dc714c4312d4e10d419682250fb64e54714813d06f95aae2308e4d08422f22b54c4211b2237ec7228ca2ad4f1f64237550b982e1f6c23784212a15380e0668e02ad4b06cc10356a38886581ab50d3010c9505be0b784af0c955a7e10c9654ad3b1aac2b4569b881a0df21cac1cd24ee251c1ca896885ab059c16a5699977a03445e952aba5562482b4bc8db12895a560738fbcad270cb47145691889207ea1a0c1d506824a52b2cc0df2cb15a3e31c868eab57034422495aaad1b56f4b45c94312295a269ce8284ad0f2f8c6fd8d32ad0b2f4c6fd8ce0ad0708bc9c65681a73e59fe0028880acfb0cb4872567ba4fe025cb095679826605040105677934a578ab3ac0c71a662ffc1e580ad1e5959ce1ea83cb171957e63d183272bf159c62478566acdf006c071566dabda081ab35c313063633d2b34c15903450d6e2098409082e0d6ab32c0850509597e2cd8106acb3037401052a3840e4a8c0c2565586820082ac0d347089256021cac2e5072a07d2b29c9a52bc63582b25c24501be0c0a4bfc8db12fd0d6e95d835b0831592622180d31c7158e6221843f187558de189831718e158ce02093b0ac431104b105631a722498401f8880ac4b1e8c4225623844a0a0a9aad3551e5643ac0788fbcac4310fc663561b81f63caab0ccfc91fa2224c7e34d91981a37ec6c84c5798ae339c0698c2c98af034406a8c56ac27081c93f806b01c949e693c8460ac1b010c24f560ba50e088a4e8c51d13a2144a308c5cb0c21581e06986ef03f557fe18d8317196d57f6218830b0626) (ReplayFast.packedGroup 6 0xd9cb90966a8d2b10d4b89846886cf024c1b38dad06d2219a1b3d7212e5e024c16b8369069635bc70283672bfe1edcac54367ae4235bc702972f012636b422a81d3086a0b5c1b4834b26a65a9c5e497272b16572c78a837306ce0ddc20c88b90d5649fc10382f926a200e473986950f4653fa6b7d7212e5e024c6d6845506d257341088d6f10fa349c6b988731e7d5cfe3bf926eae5f5c84b3583692df2031ab90c3e5012610d4b978dacad8f3524b05c8731b65562e7968f2b04d6097c13c82771e4e3ca479b960b1ce536b6b90966b2df25c846d692d101260da45e483272d8e3caa6cbc5bb1b2e3cca6b9cc8b015a2faa3bdcd731ab21b343dd877b267d36b6b90966b2b165c847028dad01260da4b6383272e264392b9cc0f51d395b1e6ba8317197136b621a8369018e1b7445c83692e42562c70280c72df221a46d68369018e5be4b9096c71182349ab63c8c12e7136b6aff8d73182a36b4b63963928c15ce6b9c8c44ae7b3cdcb94c8a51e695bde226832925b9562e1b495b52e52562c1088c8b188a2fac69380ad07d23cb4b7b889d1e795cee4538f36ae5356d41b480a5018e562c1088c451a4e5be4aff97291ae55bde1b48c8b10d235a4b7b8e44adf310d4b534867ab76219c43084352ada5a9c5a0832703a210d422a92bb0dc25784a3682470f365be418181f127be22041158282ae7335cc1b495ff014a5ca2b60cf73114a3dd29d4c0050291404e8098f8d01da3b8a6cbd3a92d82365ab9bc00f000a0312b9ac01b001a0302b99c43510d25cc636c88bca6bb4d748d0567f852a59fc0715725885255d2aa1c6931ac235bcaa18d4f09464462702ce052e495cbe22a8468ae430f94b90572d88a25cae214967387b211a2b05cdf10e8a00a4b054e05ace63812b94c1791ac15c9e0638bc91e595c96b398d26ae474bf49305721812610a4244558b81261134ac5571b852a02dc2935693887e1182a7fd6932e320c5ca7f55ffabfe322c18c8d72ae332e4c18b8b66a4f70c04181829524f55c46484891eae1f123c978570780e20c0ab7cd6f9028204ccb2c95e70606094c01056f9842e085418055f381c657cab73c06323415b6e1238302ad8b0be49d756bf8b9219e436b848f0c1505e6069859b25565ab20b9c17902e60082b56c4472c0d4cae36b932aa74b0014072409381260da4b5f96c5274a0ccc12f827904ee09acb568695a5a2200c21a836906964d4cb538bc91e523cdc7398f270ede00a43a28223263e27a43cb88a5097a1a5479a56adad7e0da49d28333012610d4b8996a7018d4e96b5f96c506d2024cb569713274a031c5e48f2aa74b5c4c21a86dd2d4e22e4a85971097934e945e480af19455b460039612ad8b0fa404956bf87ca024ab56c3e5021d4e9605693a4ac6f0334b6855cb982e2ecc0928daeaa872e4c3318d6ea9e321cca784fa78ba21afa4a3d277128e07d41728153046a0ed26bec91f196f24240d148f791ee0422125c58f0b3e35f2049c3690496024c219956d0f6a35d467b8cb9042211045d983d51c9a25e449f95bd01623664b53950a980b114c1db4bb1867e550a087d637021e3352572c28d1b490ba62c795ca8497024c21993a718ce0da467b957911a6024cadd88612ada1d64370929326a610cc9d381d119722b9495d82e9067e51747d387ad053607c4007801b0e76092cb7983b710ee4eb2174c871051a2ecc06882b51a92248448f8155079a23cc4a5890905d236dc6d7866f034604740f880a510260412572cbb301a2112c6a48155079a4b447df906700d64e7a559c11d2b4523ae37686592df10e0e48f890903410ad6abf8d4882b73e9c20c40938126305a06dc6dd01b5043e189830f1915036e3ec88bc81270da40498435196e4d4c45b88b90f6a1b745d88cb881270da46388ae519ea0c640568427156a2acc21a8cb706964d4c45b88b919da1ed436086dd1c8a338448789150b4a23cc4a189a51c6a14fc084853d056e0ad4af186a50126013c014848507fa086c1c1837f023a0cfc6638223124e23ac00180db02b6043a572c435196e4d4c45b96a70f6a30145728bb1884e02b4187828d1762555eb4582b6980b32dc21a88b90d8222dc3da96a726a60da46388ce1015a2ec448a89a52bc6339a11ccda5180908de11c82372aad5aae035817eaceb1e0c97f420b8dea082a706c44f2b1532de60b8cb71c1a59aea858d749c1b10d465b836919ee2b94056830f2e325ab46ba84412cea0cfcb6296ab1c1a3cb47df966b12f24ec4229893f007e5afab62cd7507aa2ecab56ccf701aa369ab3ac4272ce639a4b539674ad275b6c5c9566b9e5a3efcb29d39f26bb00149d84cb7a6ba32daac0c6cb2b0157f6298932cab03049433785eaa9ff01f464b537b8dea05f4105535d889e560a94ac4451a9136963f795809b23163c5024cb795ca33dc434842910e232dc6338c1701a20a341878427015a36dc6d786cb1c8a28144878915128e250c1748809056d32deb538cb70662119a65bcc17089621c4146830f084e2ec44878c67072b0e546a44bb1884e39146c84ba398ae38246734ae990e6170c32b815f0c492b961b48cb891a70c541878cb690e3112463347b7982e02b465c436986d2542cb8347938d3e26dc2f3471d8b1e035408243698fb655b4aa8836917d61c743ed94fe86d34d4c3c9871d0f6a))) (q (ReplayFast.packedGroup 6 0x382a77c01700220392389c42b0e254b661e2839aa57f1114a7752698cc659a24afc425039625644af896924d21a749af4403824610940e5886706be1a742014e41a5b24d7a433c4250246219c9af4dfd807e051a0bec17d0126390460b8d1f084a572c6ba84392e7e37f46a48bc9066e5ac495f4dfdab96024c0be8e411aea114421c831f051e542c6fe87db2a860b44b2b8418ad6310e40498d1f084a244c47a895d12f25b7c23087db2d615b7e212971704360d7c1b0812910ae5cc46d756b9ad725cbc68356b987a20f1c69356b3868e0edab54c2cb2dce0a0ab4cc83f04ba0c0ab47c31f04861144966568b89ee023ab43c72f0e6a1fda1a4c737003e0d22b3bc0170012030aaffc0170185572e0be952f1c81550eb8b88b7117608a442796d4a6bb0f141af4e419c8205f40498c1719ee347c633842501a2550c6ba831326ea36649ae80af1bf60cb448a8db711e637faaa1ccf71c82319c0688c170126347c212817d08720cacaa18d99015e37ec48a891311e625746ff8db70fb6563445b951b0db2215c6a494fd1b5e0cdcb6f5543a6ea05f26ffc3151bfd4dd621c8dfca6bb33dc63380d11f7a305c6cc80af2e2a3caa95fcdfb1bfa3662720ccf702fa10e46fe8e4101265a2c60b8d1f1aea5cfc6cc842506265aa2606c127181924464888d72a347084c10a82808b07147c2c78582842304a41085147865610aca8d4fd7889e4afa720c17d0656113c215846a82fb05f465c4d478fb222d25e4c43f1a9125260ab81a28ef759dc48a42b1a4ee5a3a0bec17d182d08e61e195fe82fb252411c817d0562031c3bd935d2d651dee18583270ef6024c68f8bc9087e109c1e18e691b312f2605696871a8e34cc48a87bb134a2f223bdc0ad0ef50ac6b5c86dd02fa2524b4c87d9116a4d7442b80931aea0ac41e08d49087e57fc4bc90f11a3e256c21383372e423f5a158c0931a92347c21f80ad084e0f0c7268e41234625e4158893f12b60a8c8a34d9788f211f4b9a937482fb2524056817d1b2e031c795935d862e35d26cbc17d018e02b411c83271b2d05f60498d1f129208e4b5c817d0dba114412180ad2d325a9c3ec8409116a38c4180935d0fe61fd47958f39062e0aa45758ae71e4e4d14af48d6902523c520bec0ad2cd61b74228824301265a9c3ec8407081222d4718830101be1fcc3fa817d07c6577c97695cb062e550cb12c5b12c49572e795973528ee4ec4819800b268a572a0bec451048639541db817d288d53fe14094ff050d5cfe1e88d749c6b5b0c71a810507f21a6c47688ef135624fc2c18807056d5c9e06993b4ad7308e41939699929259aab42c041046553f61e38d4899eb212c43d4bc99a6634dc5d1c6cd2bc52526469823891b74b640ed48d3885e21c619294fc87fb0944184423999725ae4049823907fa33546168cbf0886339cb03927710e10ac605681cb05610ff61fe8c1690e325dc43843fd8472043c1fe487187a239321fec0931a3e5a2cba08d7485635a644bc8e4d07fa0ac211cc42f04725a9c5e480c711a621c45e948d3885e08e4b5380c717925ae42138871185a5a14198890f24ee546c66396ad19cd21c618783311e5508e6b5c88d310e208e2469c31911a633d2438c0931a3e21c467a96b9015a109c217894907f25c9c15b894511b62e8a4a4cc2d015a2522b6fc12906c5315e42e836292935b0c6734871ad72315c43889492dbe36dab5cccb9182e33dc04996b91a3d25261468fd712915ae6b5c810f2d165cfcba0c28d1fae25e4213937aae7f5ae46ba572f879633f29bdc3d108c13f5e05688f52d321a74ae342b1815a109c0e595c703b61a74158434f88a64dea158c357069e3f5c15843fd88460ff2b45c4411ae9364606a8d909f5b55bcb458facad735ae465c572d9096576c43d56b9889e4b7419896b8adab1b6443556b9ad72305a201c95d08055ae6b968cf7015a024c18796d507d65ae468f56d5885e5b5294ad29519ed5cb6185972f2e5a0fac67b80ad2d7310bc14696b8922f245c0ed572f8126347ab96c42f274d5c9e3da87bb08de3382b5cc4271b6e2ecc09181db122a250cb5c5699884e072c47a893f11d2076c1a8c35105614af612192bcad1f25dc7264c15ad1e38c211ccbbd17a65a64146823918295c861518360ae330c041f1968f882639529c2c3df270932de65b8912a8ef00fca3b5671868a3952affc43f1c99562e198953f87be11b21fec90f122a25a44a183fca9ff00ecadb43fd87fa0d34158490b9216257a9c2c32508d90ebe1e983c71719093e12782fe85db0ebc17f42eb85da509a173c2eb07f20b9a6d6c5b12ce1251e22489469ae71094365812903bd35be01c814696770a2c1684867922625741af436982be1bb41cd953f03f10d9e194938484234b641b141338032002c061409384225c4c1b4843504221b84049836708a20cfc0e88419052a3974a0792bb1caa090cb9683b72b4604ccaf786e1086a56ecb5395e910ce2bac4608b3a90cf0544010877f00ca0a12108c09306ce5cb4108966a8f6f010401f837c84230d9c1ed836901260d9c10884352d4e2f2406393532dee114419f9727064e39541218f2b076e5c6422f8d690cde5a3c79a421181265bdc108836906ce0f746b98ae715d6114419f84352d4e031cb938dc9114e503c44e88911e6e3cf4b9f8f3e86cf) (q (ReplayFast.packedGroup 6 0x26bc38157b7885e22dabdac6c30dca56fca3187029b6f113c6db527d8d9e19dc93e57b3885e5a9abd8c7810965547606c951c9b4b03646d2579daf3a137426891a8ae1b10e4b864ae98dda2ba2125c5a304955ebe19796fcadf71b34b7d55f987c657e24b5c05512d550160149404a77f07449df41fd888e07f294ac3e325295eb621693a69ccb1b3c7324ddf8062377aaf8c4252be119060398640af57105c0e487b508160b42bcbc029218d02560308094826b1c7c09a55898da656222d3c06b0b4d519601a94649cd3109c73442318ea608c2babc6372f2d5d4e3399752a32b4654bab9184af53005c0a457a7884e0782bd2c40507715e8e37486e518c95e862218e36af3f01c49d6569181a25a42bcbc07309715d8e0078005018155feabf97631d0603e477e560d8086126a7f9cff31d0f5e5c74380f91e1553de2af960c983b3074a7b8e8301fe3f1214cc2990f653afe75f84c31d815e768d684c523615e6e8e984c523b15e1ebc28ed12f0e3baabcccebd1d6e130c75c579781de03cc73d5795861e323abc9c313062e31d2bc8c40d080a0dfabc7c01700120312bc6c11502915a0e21882cd2d060b42bc5c6e11179218e04e841886870d0c4314bb183a62ec2b99c7db2e655e2623f87370e5a21ec3225679acf24982bc2d785241a1314911578789863b62bc2c4d109ba47e2bc1c31318d95e063709630aeff1d0cb1541e983d21262bbec75509395dee5f780af1ab55de60ac8873215d5dde36386c50d862fea62ec65b0cce3172bbac44919910db6218836cac37196c3338daa83d310cc0a0804303d13a76b0d8e9caee71b742b1577188665a7c1c0837f042659e2bb7c213042a0a125dbc0af176d012e115804a950b0c5c1898a84aedb00f424d54f7983a03cc07b8ea490c7218c42a45fb8bf653dabb5d0ed2246436c8968fc71702443abb4d21b246a13447715767a1820abc88157658eb6125ab06c75b2c190e16206840507095d8e07980ef1ce55d86b2b8e5e81e33efc87e80f11e595ce6b9c97612ec63cca5d4c67317515d8e0768ea4aec303c407a8e72aebf246c0fc57399f8a3bf407d8e82a5d34ba41414c1d9f7a5ce48754bbb816202b45dd4ba98cb6199c5d44c1b98363072b0dd61b1e6603e4752561b81fa03fc7394e9da1d6586c74e4d678cb6199c6b3575d89725d6e39585d2aeb301ac03696f2acab0c3c66950dfa576595420c42dd85ba0b6486f4c1d983a0c3c613519585ba0b648ca575785c64702b1dc2252c75306e18b831318355d567b282af22b54f4e3b993d29a9b19c43338d4caea7196c5b246218dca18827fdcffb1d8a03b47b95751802200140a741fd8dda057c0fe574f8e6e1c94435574d8886319a7d6c0b30f763eb2acbd59706c55576add955d2ad95d2e1e08468ae931b649a288b8ae8f217410857458cc6055c6be8e36ae873f244468fd0ae2b055c7f45553885a554ab88c13b03e15b4e0f6886a82fb111c0be56cf879a06929f0c6db27c1378e0158de2925301fc4949362ad531b6c9c85671901a3f32b36c06b030153f6a7e96aaabcf20344039020ab07089cb694137817604dc0f4557f9e563a740768fbca74b001c9d2556f800e001407154fd802e004407054c3850209fc04687a486d3111c1b4540f87d611a29f8c6d9117522b6ad1812d115a574a474c6df026e23a294ac1652ce137fe1f295829b6f1bd4b3641a183425c440fa4c0da6de08da59ec0d11c7125a60918c0c92b302949684383870607e2485c41d06c523a605e81ea915f107420f8c7a915b57bcb2c46a3858e0cca1d7d2d12bde397444095e687375cdcb7143958b3e04221a4c1272b7d05f648f896502f90ad61f5957885670a3421188e8846f10b49cb417d866e0f14b67411f8a1a5102055c72b27e1029eb8a966b02fa55b4add843b0dc2024c053832b26ea1f44a8d811f2a4a02aa08fc32b0eb20744226828f25760d2420c884f06de1cec0f882470ab64b3417f877d2d5102ae04992951a92347c19b83af1b6e33dc6338bb31b3203440aa82b51242247c479890912ca37fc1cd80a503e2047444781a2814f56ec42b956d08761b840499741014e1134192846707820fac0558cb91a3e36dc6338d491766108c19b8155023e36bc33781270346242c1b1411f96821f3c0e8843b2576215c3708093268a091c08f828b08320bfc1b794b903e200448d0411f8126347c6a4833718ce111c0e684231766047c0f8811d06c6256493b89690d464d2208fcd4918ce111c18c80a52d86369a055c75903a21f943d48297281e0c141b794b903e2002444040a7ae8255b43da95bb10ae024c94a8d49014e0fac968846d014a0c2c65c8d1f19ee319ca7e8423051a0cdc0e68e0f2985029e6a49295012632e468f8b3d167e36dc67b8c67176653f418c8423051a0cdc0e680d12afe0e5448e8921127a2564474894b2ade0acc1b188ad115e0b9405580a7043a047c11b5741887655cab4bd697056d5cfe4ad8362ae63001c00b814cae5f1bdc35f5721ab4657bc0a6571582fa59ac0add56d2b7610ec0e8844f274e4b44ad1846b07be0dbc192832b02b50d4e49f88e906a60acab5bd6b72c0d57ce00c80132be50d261a496df88721062b58c24307c638b2b34d2650e39572e11482ceaa871d7c4354b3b814a2cea108c425042235caa85c0190026) (ReplayFast.packedGroup 6 0x548c2df57e988f64462578c46d15e15f9e8d984bf23555f961538f96a41b483490184c32469483626484bf24195f8e0aa815914f15e16bc284cf09ca136c8fd57e1898213347694add89462b72beec55925a15f6ebed97dd099e130423c8ea0afbf136476d57ddafb65f7423d847909b6442abeec47b1d455f6e23d84792fb3443c88c84c51d4d5f5e22a927eabcb1b44af247f180c20b6c3f8864cafa311ec23c97d12216132488857d1897e135488d57cf8e5a1c943d256f589ba5bd2aa7c33f0862553a2edc5db12ad5e7622a8206946319cc51854ed815e53b24e1c91313721792494c4dd0e86270a1d1c74912510e761d1839caf331c7c39487e4ac4f0144b13540393be4d94a018240ae531d143cb56278052064c03f47c18e9227c43e0553b835e5b62a79c42d2ae953a6379870ca94343b475380f31f8d5246bce9798a8e314cc7354f418e8e3d02380cfc70e023f12a1ed43d20d61864890543d8c2e185483b50c98c1a54ec3074dd18e9237426f0cde121914a463a29180a2cf00d4a2f45218da614828abc05311a93e8e17b87fc80b7016c2b894869e8300bc7a04f6f8b864594adf4de78712184c6f349c393d2279c4f592e126ca23943b6802b28363dbcb1493e926ce170c375851f0d92270a7cdc055004e066403f4f899b021fbc6c44f818f4e20143e14f6f80a2064c7884f5f80563d0a7adc37b0ab51e363c688789eab0114a484f538e861374a0d4f51910e44fa7a7d3f913e93d3602082c311013d2e02496269e8b1dbc02989e713d6277c9b288e5281212ac0ac8f109e8314dc9b34f1189ba5282785c67f292d332e31b9494978b27d4546c6130b4d253e27d91668f7f1c7c43c457b8ef20cf49438cc48a4310bc45c4401905e10042d997d88803100429097ce880316cc063894f105e20ac41985b5100651cc200857b00c62a345e287bf1f123d6c7c080610e86235416b80e70de63c2c3838cca8f7f1efc785c0c72e511efe39f80c7178a161c38287070f7e3cc4665c0630eda01843cb88d513ce0b5c7f180e7000e45f41038c93880a22ea3dfc0c70f7e3d0413888a71ea12f160318a8d178a324c7aa84c31ea5324e6498ccb1e61374e8be803b0501254e4a9831c99971cfc03184c3199624d498f88a71ede06ec138808f1e8a008c6e8c2a926c5332e3b78063264a0b5c0728007011e45f40dd8f1f22d23dba649cc93098613347be4c939ef213647c24a8da64200f424d8499151a023c3af86cf050206d4a79860e978b3e2426184cd1f022a347cb457b880216d4a3985b3018e253c415857b178a332c01e849b0ebe324c44c8fa2992751cc665803d09361d7c9908c9311323d32665cf3109863cba649d4730552332c7aa9485126a4c7c6628f79114a324a665c4c3099a3cbc649c03d09361d7c7a7803d09321b3c24d875f0e0a2a342f6800f265e22646e986be978b3c2426184cd1e0e3c2cb1788991e2115ee2d980c70b6a161c401857b0e8a1efc3b785770f2e3c344f482a9263e2f123dfc7451eb63d54154876d22ae2f122bdc5b30b6a200c2bd8f5b1e1a3d2c2bb93210e863e022bdc8030e7e15ec7aa8f090aef01642bb457b9dfa1cfc401805b1e5215de16c88d4880316d4a3985b3018e253c41588030f7e096c7af8f311e4e1db423980c70b0e08343a2879713d2279c970931f26ca10045e282a91ba23c3402d9487095615dc2bd8c93006a517ca1e932c9927332c4528f96978b32445e28c93043e4d8c662851f0d9a109401894e90a753d7e4528f310986332c7be803d09361d7c7a7c8991f3537361548f469997332c01e8f2e9997019c047868509323cba546c03d011e1a1424c494f90663caa3dfc0671fc20bf40739519252114862d980c7105e20ac41985b51006332cbe88f671e9e3da429084d109ba13947b08f5f1eca1e1ca3884b30cee001424c45219b9a1f9c2908f610f0e51c4259800f265e5f544528f648a431dbc029944313ce277c120936513d21cfc46a858708e64e0c4fa86eb088a27c439f80d5151a0a344a7851f0a421efabe8cccb0b66031c417882b0b6a161c3f388032fa211cc02a97d72fb61db40798f391e521cfca2188d513ce0c3c9b28c93151a27d2bedc5b3105e5f660638f36afaf134479b57d58e0e5222be9c75f24f95f462d980c70b6a03cc79894cb1df9332e2d980c70b6a4c0479885b31066031c79585b50b6620ac41780c710063cdc268876d00aa11cc2c387e701e65f4479c873f0f2e279c9b294872c522a3418b830f1dfa20cc2da82fd08da332abe8cf3901e613443b6805508e61f9c39f879713ce4d94a439629151a0964be84a8d8dd61e5c4f38a8d19222f14200851f0d9a160c0e589ad11ea268447d96fb0a76170ca4557d1862e0aa41878eff1fc20bf41ef8ccaaf9f16cc0638e72af9b200c29687be91ab1dbc46a42ed88260bb2be5c125196e5c22be4c42b065e11aa572c0d915c95f1e379844f040d5f160aa9349078a35f2be1c02b0e8e517a494c2a91251105620a841107695f0603082db0c9a24ce499831ca6ff018c04749f58ef24dfa4eec537005e27d44ee57bfa3ae13048e757bd8ee2232a8b0c405080e190c89d83b492232444230515fa2be13048b047c78f4e1f1a9d4c6f12a591b5e36b860aa5b700449d4448da5b61232bc8c4292f2211a2bddc1dd2f73))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec23c8a88a4a70494b7d4fad884e3eb2908c449241b4aac0fd51e9917e2d02816c1992059479e363917aa3bb5f4423d8479221a445c2619124a3b7055c83651d1af7235ca8e1c4d11d9d467eb84812529c1466e42b8f46a32b26944ed518d88723d1c3ed93f12e9d2b0621c88ba951358d46de4a4195822a2499f8a40a3171b1c50251898fb255b253ac6e70dd229d28c2c1272f8945ee38189af2be1246e48d8702a2df168c2cc8b0ea2c7048c0d1515f8d8e1b145274b3d88922cf28add2772d2142b6b4d846695bb2b74968505b8dc210ecab68ebfad4e3afa7a3c4390fb622da763c4392a3d365e9ba8d969d7f1f6c72e4dc79ae62c86a9a85e695732ae4bcd8ec6962725e47264b058b1a558a578c6d915d71f6cac64ae38fb651f2570c3e508d92b76006801b2f660314567c7db2ad92afe439909895733afc26884dd23992ac6885861f22292a0e87d8e9f09a2440253cc4c51d510da619b83c710e60da253bc33124e529be30f90ac94930744370929e947b160c4d5890e945b29dc5898ab1269a2a5a4a9c1252f751a9ea908a3c863b1a9c18e87778b6a1c42353c2db1615150e35b870c863b0c745a3447f8da611f423f8776863b1c444a985af0da61ccc3968015001a11f423f801b0d4e4e2c062831d0d7e0c6c18a87f70de62be455c80e30a851a9e00a86a725a607440e98b2d16362a0c6e38a668d4f1b4c00a847d08fe006c35f92d1165a2c6c3798a6701c61a9c541431d8da60c7423d800d08fa11fc00d938b018a030c35f936f2b761bc487490ed16724fd430a90f68d4f02bc3534953af9e0c7616d831d16150c8679c88191e6d0c76190831d168d1dde0e997ee863b11e423d85130da6161c28c8079063a2cb438686e30de62be4541831b2c910c8616d87110b6616d457e83212e7a02bc0588a4924d62a42190c7110b66003400d952101890c7618e9579144a006c00a831d08da1ddc07187330e4a4b543f2832126822a0c0688ab88eef1c4436885af0e1a254c379915a863b0c743bb833112a6456c512c6f3142b1b4c386495385b647ac53782db160e2c040698fc92e0659c23bbc47b08f209dc28c431d88f6007c23c831d0a320fac1ef87772a761bc4bc44777802a006cbe3877701c621f44a98a2d159e29e459097e301a63eaa4f8d43d20dd254e56a887320ee05640af8a148eef11ec23f85df8de2191a18ec3eb063a1cb400a83e507be177ca6e92d525ba156c22692ff0505177e16d8a49144a007c00683e5157e051c0918af12e9e2c14337885d20b50c7600a800d011d0b6e00a800d097a5f6c04782db2fb60c7413d8f4708d90c7618e82db07d622a44f84557889e52f216dc777063a2bac3bb831d05b61b3c3358ae085b71ddc16d870d0de22b7457142dba2c6155c2ef8f470e4a5f6c396827b0eee0c7425e847b08f21e944018835105e09d413488a922be46248cd91db23ba0aa4bfb82db12a5458e2ef8f47063a11ec23c88a92399177e18e847908f6177c45291fa8bbf5f6c25e8015001a177c047515b802a59ba2efc47b063a13642ef915b23b1177e18e84d92fb611ec0da90550bbe5f6c0da8777063a0fac5708af115d719c4575515b91520c722abc31d08f6456c2ab84c109b2134c90e515bafb60c748b184d308f611e48ad516388f611e4885831d08f611e426397db22b709f445497be9e8f09f4bed4777863a5f6c23d877704fa456c2608f46a2b711ec23c9111099a442a8a6c6f31fd71b543864af188f211fc4e94777863a5f6c23d877721f611e426090f893e311e44f884c1099a474a4f8c47b08f2476426c91cc8eef117c3bb89f108f62bc47a3c4d922352bc623d8479221527c623c84c1099a44423bbc47904f61ddc26090e68eef11ec874455788f611e42ab91fb09be47da2abc4cd098e481218ed7db08f25fa418e920d04f609f4bf3855708be1ddc57c49558da64f323bbd7db08f25fa418e920d04f609f42364557a3a212fc8ef431dafd25f6c23c85572fe209d4134827d0eee0c748e8918b23ce458cbfb8061124e277c3268feb23d10c763bb97db2fe209f413a827b0aae5fa4006847900360c74030895522f245bc40f874708be2bc4417917b0c9a1e9cbe08935053a0aac4f88f472f9a03127f5c82f2e0525563bb845f2fd20c74bf88557097a1cb439288910f4a200c417895524a65f0414e82a72fe63e5a4aad7f10e4a1cb425e87a5105e200cbf4831d0eee5f6c13a85570e6e11e415497c124aa461449389df22b50c763bb97db2fe209a413a827b0aae12f43968725002a11e400d918d229a464c15497f7103e117c4958955063a0b5c3d2882f232a03947f55185a42245ecbfb9252a2b750241c4887a8eef5f6cbf8827d04d209ecbf4919f230a01848ad892713be50243bb8389238a5fe444e91c2aff31cb467a515b88f25f6cbf8827b235609d48ad8557237e3314110829d2fe63d92bfbc2a919895fd6154857aafe755b4b9a57ef8de61afabf6c4552b991fc63b887f0afd754842db4557897a003400d85570ab25fac3ed80c49cb31aac9304557afde155c41a912c8aaf11f4bf6855708fe1ed472c97ef0d7e12f42de97db2fe643b413d912cafe73cd400d80150de6038c0778fc6afdb12f4bf697f1a25a5fbebf484790986443abf6c8352fd53966bed847b08f2396413d81c8afd7) (ReplayFast.packedGroup 6 0x10141664db980624b8498f8db922cd42160188797291627a40939084a24f0634524511f8e9e29249b99166a1bf01bc98850ada2563f4407a8eaea10f040493281e0a04b1ba4baf870290b71d2c2388cc50446216c3de4f93808653dc24f875f11793d5e3d5809b0a55003600692809b6f00346db4e5b801a59e2721c00d2ee138fe006969e9b2f003486f4c4b801a5d220b9c00d02e50b5600682d4915b00344564c29801a59621adc00d06b52d1e0068e5a9683003471f4b35801a390a596c00d2aa92c9e006946c963b0034a834b1b801a57b258bc00d2bc11e660068798961f00349374b0b801a4bd2583c00d27112bf6006934482a300340a8473b801a1cea010c00d00412be626b95fc95bb11ccbde4acb8ede014c0148acb04822b741e6807e95bb1d1484388e29597014c3a28029126a24e498f88e504460f4c03f4aa78f4a20ec13f4aa1885242b254bc2c711012a5698787290a552a4603493d493f306cc27f962f13f215442a2863295132a2475184c11d412a2626d84cf2215299e300933094ab00f424c4a498052014403f4a41822206a401c8dee946f00a46f884b505ae4092516c2e300b22352514c2b312f11f063b697288f6f20743a380350552580a396cda319e61fbc6da447f807201940d4808e88f7101493044798b9219dc30541dd824a07721a0c00d05a20b3404b92f6849f0034228828f067e4a5c1a081d72f561edc0109759049d0c7615487c081d7419c74f818d2069007e00493d68037230c6ad40158c3e4462006ca41002a0c74342801f01d6003423c801b166a2c2c23d88c114ce2d1ca908d9701922a9c58d848301663cba00fc01f002903ae0758af888fb26e44d1447b802a569436a86852e9e56e200fc689063900560758a37063a005400d847f003e1c14071872d1659007e369831d08fa11ec00a8a49253e1c3c70b8e1f145a2a2458586830b5e4b4c00f857d1bb1007e00f800d0292006c0618a55163a28a49c58b0e8e5b11f43964a7581624f1a530d5a32ab656ea520c0eb146f54ec5a042dd819a0b722c8c61f21d10b6eb5293a681d703ac5a082db0b211cce225873294330f6499949dda1c645041718fd085bb0b74b754953889e5f22392c44b2f910b6e16d832f001a2b743ed97b32f6e4634215939506ea11b216dc72505b6299a402c3312a350b6e07589dd146e03ac5a082db0b0e1c944ee88052f66457c530870313b223d4ae38a192c0245ec4a98a4126a62a5a530d649168128de5a08673146d23f621397088e670f6447e47258dc22b7421682db0e661c9445d97dd0fc928c66258418945b0054006850d011d2776a928331100b03ac5a08591917e2d1a16dc59105b65ecc5a3472d8e5a447c894857d1f891cb623e911f0ade15c47e6459181d647a216dc0eb168220142c8872d224e1ccc39287e52af203ac5a087330e4a1f944028add16160b6c328915f07d60f94565472d900a11f43da872d107a47744ee472d8f6a11f43968841100a5f3a396c8050e5a1c9419887a493bb2a4457e87bb160d2016399872508f6003423c801b097a30a453a87e5145a145c53090c704b609b40628a95146220149028f8f13ba46d2518c47d1f2646e41558a30900b1cfc006801b018a11ec4028b17154202c47c18f632c563d5a54ac47d08f611e490f9243240e48ec8c7977f236d298651687330e4a29d43f28c2908fa003400d956d01922a54921923b1f22203458b8aa10166298254aca75185228b454a8819168d2a5623e923d152a201c5504a95801a006c15780c51f1d28c623e84792412003400d8a950a6e03147c94a2d94ea30a40758b41145a11e423d851504ea431c39987250fca12f423e800d0036023413d80c522de28c49318b27055e0a9c8db4a2d8e661c9453a87e518521944217956d2f6e563436c94bd091228b28b7c47d08f2480c91b91b3247227747c64b278ce6286253ac7a306622c9a516c0eb1682005400d8a2d089e4e4a516d15f14ea1c0c4ec88f5145a299c7228aa693bb1d1c4ee4c2981d645bc5a04b2788fa210a075c6d301d52b5656a8821101a492256ad2411026496a441c42f2ae51cde26484e31d9903aeaf286f12a3e11fc44183df0e5a1cdc43c847d08f62b548959121228203ac409856f2dee2c9a441d5e50de210bc23f872d0e6e11a4226844b11062b54075c01f002a062439692ff003603ac23e847b20ee44848a08fd11852438aaf2c70f2a3f4b543da8521085e0c7423e872508f61cdc23c8705253e10440e4846904f250c470f8e131bee385cb078e1d0ee22034a4585d52979515e1f09578a23f11f423d91171f8615cc88f4b018de6293e229820688fb547c5a0847d0daa5c0c00d952108761676b538e5c88fb547c5a0859d2e0616ccaf287dd08f211f436897350ac91a9ea2b92988b3b547c5a0800d0036030c52786a70b39293e58d858f16591a9ea8f8b412e061a9c52780ad2a422a52353d51f16825c0c05780b10d4d167618e8f330e0e1c146e4929e8b231644587859d160116462c5859115f949e693c97a0ac931b9c596551faa3e54ea565cb2d14ce28dc56586e722f558d605795638cd2254aa9dc8c315f1547e399872d10025bdcb8154bd87ca5d3aa3ec3e7274d4fc6068830f1f614e2e05781251e294956add86032b452ce6195949e95ab2b544398b389513)) (q (ReplayFast.packedGroup 6 0x36c42b835d086a0dfa1aecac706ba036c42b821d27ae002c00e821300320d2c2b6808d0c0a030406286df0bee1c040f284050a22053424795048e030854005801d043219e40a68511080a0edc31c83b48bef087400e801306ba15b404685f70302086410a94fa8bef087406d8213042a08641da93af08a617da302cf2706b23cb22b6c35d043a08540058013043200640478e2d01c6087410c821501b60d740058013011e38b4380917d0ada114442b821705fe09ec4f2456d8426542c2b695290c0a29a2380c21d042a08641ae800b0026023c71680db04264ebc2fbd50b0ada17dc068860581a62aba2fbc213043a036c10a8219275e542c2b68a7314d115b67df83591f710d7610e821504320d741da93af0896114c50d950b14ad0d761098215043a0a1406d93d700260e241ae8f271e523cb4739874d06b200a41118927125e277c4729409270e3cc479f86050c863cd425e940a86bb087406d8213042a0a1413f800b0032030406286df06ba1e8c0e8843b272a518c95d435d84260854142827f10ae1cbc39387a5106e22d206dc21d27ae0e2406d856d0896114c228835c8a23002c00c80c120f603121aed50b080a002c00c85f706ba27443048a6b097a286c04689fd23460ccc50893410a223cdc06285b1150e144a288c4bd1006284402c8a850a2620cc3808510942308545084a8790061824005801d04264d0402c8a85219644446f789352a5208ea542c72f04261dbc12089df13ce1e5cb9490c293fb12f439a872f042a27f250dc2150426286a535ca57042a002c0098019011e07b453549d1aa1610142fb835d0e4e085400580130e72006443589d114ae023c09c8a6b81823ca47968efd1e6a0b744558f2b04f63cda52bc72f0e4e08540058213003209fc1428333154e20dcb9c956d0181274610a821313a2286e13f82850f460cca4e8c4bd2a161cd4397821513a227f613d87a309fa143c3fc8a1b13fa3ef47e28fcd1fca3f0a4fec2dd21e627f48744a1ba1a63eec07b90d893a30064005801d011a052496880c5080a2742508d0d521b622ac86e47018e8a28b488288ab226114461098de086bb101400580130032180c38080c1018a079c1ae94410a2227468d196a706650d7600c800b06ba0312380c72f0e4e0854005801d04264b440a481b7050a5ce42858aa68bef542c0058219042600641be95a301823c9c7968efd1e2a0d5c1d0456d81b608749eb8727042a002c10b87390432084c00c8389076e0ed40f280c11e4e3ca46e48f2d28ba17542b686030bfe3c547978f190e9e370c493892f13be2624a04945f1e6212f4321456da7ae002c00c81e50182087479688a91e6907960e88217043210ec20c40db843a4f5c00582170026086410980191e7a388488390cf01824e5472180db21ea15b420c81e5208a0d5c5438317157915b610a90e108a61144a8582dd1f9d036e005801927ae3cf40609395018a388421d92bb01b6518a1d0ca6b01a22aa216eca8505b22aaa10ec00b00320e249eb83db07be0f8c10e80c1018a1b7c0e882170026007421d972125760e842298451074a542c16e808f06bb22ec2ac87d90666307216ed50b00160064060843b2b46031436f87350e5e004c00e848f2b7627842fb835d0c92192c15c88010de215b416e855911750b7610a97730a3a1f6413b80a72ed61c0416e8673143515b613c827d263630721aec00b00320304ad185f7003a2784062848f2a161b7c0e8835d13a215b413c827d18392746960972e8adb123c39789d086bb1cbc00985af2bae09f44e8421da5a2085479482131e4e1c9c005801d0e72051c78a8031142e295c1ae821d1e7a2844510886b02520c5c795827904ee3cdc739876f00a6090449a893925c223947a9856d1e5e17fc79a4a57842a3ca41098f27157a0c5c795827904ee3cdc73987450ede014cae4421d842a3ca41098f27043a0d7409181271e7a290c52b83171e5609e413b8f371ce61dbc029819b00fa090479a89350bfe36e47974a17950e285c0918a3aa72b07449ca552981a229ce06a8a72aa3f1ba43778da6aa3b3ee41578fcaaa0f03447df54fb88a60edc397873910f152f621792baa7af4f5c55150f1a916433415390f0a9170abc15590bea8db1f649688a4aa8c7114419953d792b202b453153d5880a0ed29cac44b085a4aea9c9c45106114b6619b92d8a7171634a94538984864cca9b9c0b1015e2f2a9a2d7e11d994cc60078005018528c622786f32dda5f1c8f581d3085e4b5496e8469057a28c2947c15f078e21cc223928ea5ef195cb8f52f5894653ea05fc7e3017d4b4e22a9378947b28f46fd52cd8dd616542518584a53f581c2cc96baa3d311548f45281811e3a7a937c44d064a49d2921c42d0daa536c9219260a4c721742f35249adb200248be5243af8e46348f55241815a555caea5187ab7e461c71b52098ca6170c38194630bcd481633783d52f9525fe4bf8108a3d31bcc9bc800d040d47762218d7d9afa07e2590cb2103bd46e621a88b8a36f54749a34dc78d9604a46e348eb82ae23aa8c3c9b9123d422601480532cb609021c9c393071e461a044d09507224222041c08901060082861c7431522430a8c6c097007e00328bdd27f080a4e428b7c6d30de610ec93094db2bde4de410380970019459e3c288bb0f5205428afc28f259a) (q (ReplayFast.packedGroup 6 0x179a531c0052621297604d8549265d296e19192b894af10ecbc54a4b8d0616d43844a438936127451fc5510a8a28662f686be8d1b1afca4487050d19285e829818d1d891ac62cc86b09423111c55441dd8d9607724f7c4cf2fc1242e39f8f8091071354b7a42ed881a0bb2188c31115c90e4e19783928fff1ba49a641e583ca45ba3fcc44b143111e636784788fa706ac7aa405b8992016a39cc4211bf50d6e207835a8a9f153c7ab47358fa64c72397c4f728e50d4e21183528e4f5bb49514717a9062d0235bc42f2b1118162198e5a8b3b0f34a7843a1879a49a21c9c4392a0507a698581e884631d44118435d8896554a10ec30f1471007602e864d22824f7489c40198f6a55b2009c019003a0e4c00992d10e4e1adc099c43b0dc23afa060c3c3066e242a009c0c10726004c30240c1803a029c009c393003a002c10980190266085c060821d00260d74714821300160064060835d1e4e2a8c18b82a915ae290ca0a8ad8802700741c981330426085c10e800b0032030416b88030e5e0854009852d0fb20e84185859d16523ca479c8599155e1c5c79989ef0b62277c98793251e61167610990f115450e862ce83930e6a0e845214735842604cc10b8393003a230c10e459d801600641098133042e0304714421d801600640608ae714b62a6418b80ad1c51085e21c821c826704cc10b8b2901aa2ada10bc217002600642ce835d01ca3bf22cec2170026084c00c87d901ca3f2c7dc8efd055e2a8a10bc217042610e43ed82d2872700642ce83932f6610bc3708aeb1cb9167600e859d014d0b8e7038dd905c6387a393d56d02651ade30280a68d630c3c06a918a8c0b2d0c4628af48b3b22fc5a14057884a37ea00ec0190da6007421d80572a42167202bca3f00ad15a68e591a5239222240dc91c080af15a402b8af48bef0ddc1f64057803a56ec21d81e529ba292c22684630bee181402b8ab70e6a1cbc3fc950b16864eac5944569803a079421d85690c0a2bd411b844d0d622d0c18a8ab68d631cd439787f92a160854b758ab68bef1c9c39c95a52da515a6968801c874302b40578a8b26ea2b5a02bc72f0e4e002c00980570b5e1e94047976e86bb29c42fb42dd8bda4dda10cc451077d036e184833280af1cd439392d506561f9200ec6b104325484099800b003a084c06d805705ba295c0a3835d07da3cb481a8a17015a5d9c058946c85bb548406d86d30026006420288bb05ba1c3c37980e31106115a16ec2150016004c10985b5107220d4047828280af1ac410c952102661b4c393800b0026007410980190ffe295c2b488b50fb20b7438787112b321bcc344868501c6126c0a793552e722844416883704ee015c5318aad01e229c41ab83a11df90b7610a82170026006441588390602039416e4569843204cc35887ff14ae54843698727042a002c0098739003221ac3428e650e1a1c442b480e30d6e16d424d92bb11662974af982dd94c629c47948f2b05ba3bf252ec0130032038c4018215042620cc41d8a6314e23ca479c8f3b1e4e3bf47978f371e6a0b8c02c874909b2235252bd5210da6002c10b8013003210d46cb88bb0d6e295c41c870e8fff548406d86d30e6a08540098019080a22ec45c96a70a561ffc22a80e314a21c3c508871094a320ac41c830294231c14441c32726a91ffe20880130032039422b949b2ba21bcc7328a0c8d6308641c9c13306620e4a10cca510266086444180130032038cb438a11042e084c06d87ff08720b4c3f186b09423085410b93928d63004c00c80e30d623bf40578a3f15ad1ac6b4382150d6202bc7948f3b05c62ada10cd6870026006452880e30266085410b821914ba0c2c72f83030726115cb6f8a108727085c109842f05960e4a52eca51147e1ce4397887b002600640718af514fe2ca421780d31fa237647de88912576118c7df4a5194a2292e0e98a4a94a32bd451fc8c1168528e654280d125551ffe52e8a3f14721ffc5284aad842a40c4821903f1e2a40ecb2790369527108436681de94e302b454946b1955a034453845438d62150a566c5c31b8d2b1e1ed9388957b19f43884abba1e23ce4557d48b1e4e0aa47954aab8dd24d22186c30d08c12aa60af92f6954f1b746a34a9d861a39a2544c6630e012a1e33797ca94e702b40ed4a698dce1c0a519c8c32c41287e37081ea94232844576831915150d761ae8abb159a0f3c50f439395c228ca044ca6907260224846439387320e4c8c14a69a34e0e4c84a4a3394e6113c53f8a73089a112c22782150026084c00c8ac715462b4455b8a3314d20fac07080d1061e3f547f38fef071e3ec41ab81a91f5128ce539844d1546112c568844f002600740bf8a3302aa2adc009801901c24fc2542c6e92d2129ce00582170026086400c842f03ca10640e48e5f0f6a11bc0644a6b89aa45ca534c215042636ea52bc00b002600640e880c11cbd292e22794bc947720e43884a2188925ada50ec2150026007410c8181180a061250dca892fb1284618b831b153927f60698e0893a3215c1b147018dda055c8ee4511839a1bbc288460580160064a9096a7018917de51d80b1149504ce005801901824dd409942b18562581a2b4c6d31ca616cc3ec85688adb1b24288c51f28650d761ae83c5078628821aeca1d07922af210ec32315c5036e10c8213043a) (ReplayFast.packedGroup 6 0x14bc89540278a6a434401391350a0a52342ff914304e622748844027a652009c89049d584de43da2d3c0fb2255009e29a90d104ea3abc12e90e3208e066c01386512c8623e426790770c26014c03f88e104e6071c2d34535a08e14d4871826321ee282c89594591e7e03e44ea4a0ba08e14d4871826321ee03fc4eac2691d5d14d629a9121258e0d5c8954535803a43dc13d8eaf00621d547128357225620eca2c85011e7e14d44ea84cf226a282c89f8221124e277c99282d70b7a039438280071485282e280932693ab014c03f93fb11c244fc7f180070bf914d60cc8279221113f600e90f704f63abc0148755000a01ac03790772242590c89a8505280e500424e9047228617540c6810d02550d5e00e90f7012a44f413d8eaf04f244241ab84bd099613848909135141e532ca0386370c26450482393d320ed0d5e04a913d003a43dc13d8eaf04f244244ea802900a601fc47188e1263e277c9b2933722860d5c823944d09de44847f193252706025c27e4357812a44f400e90f704f2442413d8eaf0052014c4ea807f11c24d94471931f06ae088c38a8749141644fc16b8837283a44849c1856f0a6927560cf8199226a501c823461ba7423cfa27ec2d70ade3cfc8a093fb282e44fa04ac01d21ee13f479f8097119244fc40d861b1d5e025426f913504ee4f9c4c3c2a722110256031801d21ee010c3b787450f2e27a44f3931f13be45c489084f1011e09dc884935922d2025230dc4fd1e7e007487b8097119244fc40d8745019a388c713802909c6510c8ab89e913ce0b5c98f89df096a088c15682a329a63754a67912089fb13f407d8eae89fb007487b8277221222ac18ed13527ce0a9e4509142843f06a48234095a08e06a483b401d854e445410f8eaf012a448418e8fd12c7a450400e912b1bd644f401e84f100d20c2c10d82351b822b5c26f9134863b007407b912a803b087c757809522421cbc8a082a7222a587489f87a71bd644f4408803d09e201a4185821b046a0a0404781af20ee007418e8934854f13f4153912a89fb261c7e8821f1d5e0254890861b2282532c25e84fd28e244f479f876f104a41e230dc9871fa2087c757809522421dcc40b89d528e23cfc01b9079227a13f430d49d5812a448410f8eaf00d212f426a931922790a9e4c38fd1006a087c757809522424b1c397913d22820a9c25a8927263e277c4f4801d28a241dc26c894f22690a9e14e82a9054e44fc79f855927bd261e04a9121043e3abc034830b043608d402c80ef1e7e00dc07b912b09ee1cbc8a0931b227a37046e291348c9b1cbc8a0456da2564b1c30e421f843e15b489e421f8c9a44543a78053012a44843b784dd0f6e087c50180ff227e0b5c8a09663225519360298095224215b489e876f130e1934a4291411fa2532c275833c930f00a449a89df263e261ca558dd1097a21fe79f9429227d18760798fd08adb025489080f31fa24b1c19ec0ff2255087e3b784dd1be2277c4c34095812a087c19e8eaf0996131489591150a5f516443f433d843e12f404a877900c214bc88a80350e9e12fc260912b226a09f4884833d126a4c7c8b68dd1198a4cdc79f913f053a450c41a85592f324a2a19ec23f067a45a416b8fd120ee018ca33917c8a5f02543aa821f097a00f424e85d50a5e44ac263913522fa09f49f3940720ee44248a19047006204340c7812a8a5f02543aa821f097a0184b0e9459227e3cfc110892713be19348bb9140843f02543bc80610616086c2978eaf043e44ac287856d222a5874a2c913f059e3cfc5578221124e277c326823f22820c544178c988adb02542978eaf043e44ac28784a10ada187413e91088a5f03fc895852f10ff03e479f4535a82e4502297c029012a516488a874f0a5e249c4c280f326c64cb47e8829d0a5a2b42297c77900c2277c326823f22820b5c41787fc812b44f44ea852f1d5e03e404a452fa27a1d144ea962b0ef2388c713821f225621fca55963f124e24bc40e89df26ca262489f9485270627d4b0e86eb222a39ac6f485350a5e4e2c2e194c893ab44f43bc830b043608d425e84d10992130c2668eaf2256445489a887f007a3704a558063124e3f444ef833c90ff44f4185821b046a3cfc04a84bd09a2130c2668eaf222a44d401b85551b824cc4b9b94b10db610dc3009260812b3cfc3a2877900c2388c713887f1d5e00a44c389df13aa37c47e882d7012e039403590772806025403f498780521d1449389e726c60c643cb487f8e8a1de44c3850993be45c4a428fd0843f1de443f8fd1043e44f43a2918115b2279c8b88f3e843f21fc7e880fd1e7e00dc8b88927130a519488a8509285244fc13e87491ba20aa48848031043e411c1ac944d22852b66412963e8c3b18748238dc322a6249c497913526ca26244fa8de90c2617540d886908c3b1de40308a41126a263c1208de713e9186ea24856d00ca45f4047913504fa06a456c91088adb448413e90770e9e388c7139109139e52941c789351e9e4b8498f861b0c3a37a499697f722da163c2b64ad9a2a6411a56bc0690616086c11a8deb09e244f4047874514060a040d7805d20ed2b4644095ef018d2ade4509108955b22ac89a4aa9914a44d2551c277153322ac8844a8b84c643da53fc0fb1bc63cfc8c690468f931ad4359934b0f925c3a538c6cb0252)))) (q (q (ReplayFast.packedGroup 6 0xdcc27f84eb0aaa154c89a91211e7e44fc7ed822120ee1f4c868437380920dc424782c311c2277c6f882d7054e009c0238ae721a20dcc13591e521ee49b4a42814f2ea212a47e843718092009c6f69143113e44d430084ff294e44ac54890d08587014c02484bd00f2009c16190d1005201fc0c5837109fe44d40ca90770e8217d60888047091e15542a88a0726a10b0e153826b21ee03e479f82c30aaa0cf2161c0271bda529c2fa9142854f012425e802722121a3456590f721a21fec3e08f3f058657a415347fb804e23844ef8b99114241dc8a181111bda57a49368f4a8f83009425e80fb28161f023e1d077231a3f423e0d12b09fe44d238dc61b21ee0964346d109155a012427f833c8c370124346914105e6097c88488ab226a13fc89580f51fa203ec30d468d8d1a448438d91351156097c88447419bda1f0238dc0550092009c30084ff225645d407d873f1e7e53dc89f468d809213b45544049804e51348a188a1004e51348a1804921a252342fac6010c6101268848027289a450c3a080470ff60124871825f04ca43dc75780290bea180446795490a5a44fc6e8881d055224ac98f896113d21f0c38d87968beb0994757802904be43dc3fd8027226a17d483b8051032a03e41d1887e8beb08540238111262e06ac03883a9030a008437a868d0bea4c04322468d808e233c9df935080934424013944d228618c400e90f704ee3abc029876f0ff6009c0238e25037218044679549227e0dc402485550a8a154408a81111e7e1a3483b822127f64484a0189268ff7009c71287fb21c6007487b82771d5e139426884e3226a448489581b90c02012446781150a8a154434647fb84ca3abc2688ae28c63227c89a4371a25602548564049808e180453388cf02920dc42aa85512721009e0249109004e229c89e45f9999641da024c04921ee009c89e8aaf009243dc54c904715ca43443fd8eaf00a62b5c003800500863cfc2fc91431bbe249c4ef823f01da0b5c0728fd08bf32b5c0218f3f15ca43442fc87fb1d5e261c8238e250c6203ec893912b13f241da318c027227a1d1447188e5263e27ac318879715db20848954ad78ff63abc4c38aed1e7e2b5c8a1875f0bfe127427f85a695db2b948688027227a1fec7578aed1132450a576c027227a261c3af85ff093e1554573d12b1523025450747fb809209dc87b45f995ca434402490f70bf209dc75745f9897a009c89e8235130e014c26884e3224244ac2fc8007000a010cb0a8f3f0c62249c4ef823f05ae03944ee4631930e411c6ef82212286375c89f45f9930e3894b33913f0c620a741578f3f13c6155438f94b12e6e4b042fc9489097118c6b33913f004e44f48238031046a261c02490f71c4a12d4493892b13be258411f82d70c6245044ee890b152214b438f849a8c6320cc3c387fb09661c843188a4295cb012413590f695af009c55bc89922792abe3b78a9984be438a4c3d135004e218e452913c863b4c048714049804e44f4024898727ce450c18e90d104e22ada0ffc0e503fe218a4f6d13504e22a624c3c02700920c748688271155e44f23e0c89f2285012618e90d1130e3f44013913d1c4a3abc3e08049224227b425e84e309ca5234990912b226a17e42a2948921bd27b68718eaf227a2b5c54889ed0f0e450256bc33d1d5d0126757833d004e44f426887c121c6014c823831d21a2012489f881d288627ac07c8ae480930124013913d2c3e2aa24f6c0530092280c07c873f1e7e44fc2af82c911011f06013913d208e0c7486887c1227e1cfc40e89ed22821da456b912109a201543cb80ff01f227ac8958ae59e7e2394a63945b22692b5e4c38fd10f1e2a4419e49ed8f8244fc013913d063a43444c38fd1208e096488489ed2242532c2768aac93db13443b689ed1f352a4627583869417229c88447c1804e44f418e90d1067a0124b0f913511560964884431d930e3f44013913d208e00c418e8ad7227e1f044f4931f295612d479f829d0086157c44047c19d5e0074871913d141644843e080f910223cfc8a0809729a9282e00e90e3227a1e3c5488a0b0f1e0bf43d4880095af3abc00e90e3227a00c410d830b103a3744497931f11ca27a43e091210f1e2a44b9491270ed241dc8a0962d1fc12a4625e83868f8313443e0431d803a438c89e8ad7263e27a4548913f103a2b94890831d04ca4422572c06d22a92a4600e90e30e8a5874895918122421e3c5484ad7a95612d46e88f3f053a44fc2af93de930f009c89e8ad721a21d144c380f31d5e13c428191212256016c9f79180941745043b488112e510c763b69729099a0c724c3cad721a2009c89e90470062282c00e90e301de3cfc4c38ae3a60244824c3c01d21c650a489f8dd1124e4d9402d912b13c609943af898695af03cc757825b01e63abc3b180cd004e44f487182d9290a24e44c98ae32242016c895850313c62b5a571c027227a0c2c5488787060609c48848ae3155a13c46654ae3a212438c013913d208e41dc1dd818f071e22845b7914327ce0702557ca992269282e0798eae804f282c87b80271fa22abc895945915af03bc79f4aaf804e3f4450580f721ed283e07a8fd09417282c13d8eae8a5f51642974a0b804e3f4429ac07901da3cfca2c90ac8a5f03b479f4027804e018c0368eaf21c613f486889d501fe) (q (ReplayFast.packedGroup 6 0x88ca3c852d0baa0a743dd834b10ba200c06bd13f298a450a04ac7310fc9013600e90f7004e445401a800b227a1d0c13b9109009a263c4ca931f1276088c1e39408809b27d4309800b227a0184a43801d21ee009c88a8aa3226a09dc88480350ede013449a89df25c2279ca22949d28f214b489588030b710136005913d28122e641c49077009306c4924400b80163abc026804921c5002e0059109009a438c04a90d1003a09e487b4095801609cc884400d81f243da005c04d21c6014c01391150056388c713800b21a20254006893512724b844728993281601fc89a818b0332064c8239077022213e4a6b9121228627d49c1874b0dd64d9ca0d851f0d9217643534095801643440139115098a135c06b9120801b01348718053004e4454015800d130a262c9b288e7281601fc89a818b0326073c83b84f9178a4482006c00b21a201348718053004e4454015800d224207fc83b84f900e644d498d85dd2256450c10087150e8e08fc04a913e8403009c88a936722a214c42999047227e3d6c79f41ff801a448400590d1009a438c0298027222a00ac1c791690e3208ec3b9936705ae4504a0b913f0a62035e895826f258e01c630e90f6801b002c868804d21c6014c0139115005638944e79325281241dc16b8389001a2654473940b00e201fc89a90470316011408894d722861d2ca0d85d5029a0dac1bc80d7039f002c86883571fa1035e03581ff29f9003602690e328120e2c99282d7139e002c86889f52706003489f9417228258244ea400d8dd6014c01391150056083c7118e270e8e5f0c9b385c30d92147c006896d11c6235ca058624812b0b5c02690e304de505cb7490f6801b147c37590770426009c88a84711c46389c2e184850d9225b446b862522a2411c0e78045119a024406b800d1fa1002e02690e300a6009c88a802b1c46389c3a780951bc6411c00588e311c24b8498f89df26ca4cb46f48cc504464cdc364834d06aa080489582a3258e4484992940913ea4e0c146838d054f170c375851f12e10a8e8a18753053a009c88a932d0a5a37a49b289df009a438c3a7820f08e2388c7138fd104ba507c89f8f4105461ee479f9737263644843bc932513ea232c17085c312e621220e7c5c7039e38ba12ed0e3228227749774201804e4454996852d009a438c00e90f701f62be479f913f007e2a5c507400b809a438c0298027222a02546f19047078200ac03c940b2c4e01fc89a90770316044427c9121040244ac8568a7f001628746f78613131e27d2100c04d21c6007487b8027222a1d3c41d850b0402088c99b834b22864a2c30195da840324bc4c490812659025602690e3003a43dc0139115097a131426b912122561e0441d928b113a450a026c027222a09a41318eaf21ee013426284d70ada4482026c095208e097486882691d5e099c884826321ee085407c8f3f054e238c98f820100990a9e07996270f850806013911504ba434413190f704d23abc07c8f3f00563744662913f053a1564568861c812b009c88a82691d5e099c884826321ee09748688dc3125e23940798fd100e24484963804c80e313147cd404da2563abc07f8a8a804f01347578027227a01c413490e280e3009c89e804d1d5e012613d827521ee00748684027840243440268eaf0092140c8958507226a12f403891210eda009c15389e726ca3f6c02d90771fa20254871821504c2463487b8ad91e7d0a9e10090d1009a3abc02485032256141c89a807122424a4455190f6840301240268eaf004e08048a186091bda57a41bd926d011a052a100c049009a3abc283863080e301347578deb09e2012489e404d80e244f41619077009a44840399328809b009c038913d054e434413991091c4a011c161907704ba438c0889407226a067c10984cf06b23f44035918d001a3cfc04f8025009a23e4470861313be50241c481890402181ca4685010b4d0d6615390d100e244f41abc0f313a90b0e0138071227a501c89a82a721a209cc88482c3224227dc12e90e28587009c038913d280e0a9c8688273226a4424277944d1146450a153c071227a0a9c89084ef2826438c16184fd26310b0e7e880710a6a44f2153c02700e244f4a039135099e015425080290586438c1539077287a065403f88e311c24c7c9b28fdb094e1dc48a083571fa215c4297912a86af098c17e90f7282e374489f42a78586438c0138071227a501c89a807904ce44241539143289a140489590ad042a098c8c68e8121ed0b0e0138071227a501c89a84cf058600a43aa80471c4a590c3bc907706ae44aca2c85010bfa151479f849d227e181c3a48221055e4fec49390890316277c1c480ed264a3f4416b820129f90d5e014802700e244f4a03835722690b0e014802700e244f4a0391350eaa011c962849b2242140489582c321c60d5eb21907701ea3f4403583568587009c038913d280e44d402392c5224237b48a182a704ce4422153c74d005250141ac94be80e3009c02480711bda450c15384ff0c6101c603882a7a2560a9c87180f51fa201b430d80ff21ed01c602484bd004e13fc2aa8553226a3cfc89f807121a24fec0c581950bea41da038c5510aaa012427f848f054e438c03c8027008e1c6c12c801100e207145038148854f012425e80270ede0a9c16188e311c24c7c9b28371091e) (ReplayFast.packedGroup 6 0x44842798aa8806b0004757800b227a1dbc0139115001a388c71384a112d6146401a89e71e8a24a44ef936520ee4424a42962903662a347e84035801644f43b78027295e4452000c00d001644f403890f7006a438c00e90d1000244ac28689ec8003000489f807121ee00d4871801d21a200ec109800b227a1dbc0139115104a3f7c0ff8b811e7e44847e880970ab60b2403493df276215843024001801644f401a90e30ede01c487b800d004e44543a1881d0f2e15dc4f489e71fa24b840318f411e7e45c404b912109ee44ac7a180012856235201ac00b227a003401a876d224213ec02dd1350016218a01ac07121ee002c89e8823006a00340139115001644f43a1879722e6279c296936501ae44ac2988fdf227e3cfc0e784fb2242016c7e8907927be0b2486841cf804e4454005913d006a1d0c3cb80d722563f7c79f89e925c201c487b9135113e450c10090d120f203dc7e840d7804e4454005913d0e8627a4970945f0baa279c9b2800d0a1a13dc89a9121113e45447ed9143208e41dc0d48a41022224c48684035804e445401a825b21a101c60139115001644f43a181cf227e01c4895881b0a62035c535803504da434206bc00b227a1dbc06b41cf801a002c89e81e704da434412e914104c2438c0e7800b227a1dbc416800d0546450c44f913509f6448402d8fa31fa10a8e41687a9004e445401a800b227a1d644108027222a002c89e874322e63f7c2968f3f058e1f9212ec027222a09b4868800b227a1d0c3b4825d00e244ac7ef8f3f20f23f4451680d680e30034005807122790976005880d2279079e89580718a1a2aa2017c027222a002c89e874305463d3454b8f1121a200fc8429046801b002c89e8a0b058a44841a6831d004e4454005913d0e860bcc0178eaf03ce4b84006913f0f2e279c4ef825d005651142968f530baa4c7c03890d10f6e331411190f7053a0d2c12f85bf21c61adc51b4071858a44840139115001644f40178eaf06aa450c0f392e11ea617541ba826b2bb601c212ec027222a079c970800d227e3d0479f82c522420d3418e82f3001644f40178eaf0056511429687430f2e279c4ef833921ee20cc45391090546097c196832704ba5cdc9d04339858a44841a6831d004e4454005913d03ce4b84006913f1e823cfc0178eaf0056511429687b701e643447e880412fd62202006c35522860d340178eaf06723cfc1ab883900190d5e1aa914306723cfc179800b227a009c88a802f1d5e00ac0f392e1288a4b440578bf486ab002c55b4339801644f41aa90d10672282a1aac027222a002c89e8743058a44841a6802f1d5e00ac0f392e1288a14b47a985d5263e3314111829d06965314aed883900e30e1c038431d80160c7489e434d801644f40139115005e3abc01581e725c25114296931f225614cc7a18f3f227e229c44c910922860ce48688cc5053a22c4459834c863b1dbc18e434da15a58c4063433986ea156a179c00b227a2bb40178eaf03ce4c7c005913d004e445401592e1288a0b8629682c3801644f444c8823103220348a182c321ed0b16005913d004e44540178eaf0056079c97094450a5a3d4c2ea931f0e861db417990f7058a438c4b5913505c251e419c912b113220644069143058744fc8a087590586507a19cc02b27fd0bce005913d0eda009c88a802f1d5e079c9708f530baa25ac89a94af05c31db402a89e713d64d9447296291e22184c0c58690858b002c89e825f14150b0e0139115053a0b1466290d08547014c54c41e783ce43dc4f48935004e44540178eaf001644f44539109041e51e4410880d2256450499c821f801644f416b82f31be2438a107c00b155e44f20f3c9e9004e44540178eaf001644f4a2880f322823f44a6591210eda52ba017c02f21c6002c89e82651415035e13090e2809b0d14ac9402f81ae44fc005913d004e44543a1804d21a209b487b81e7224258ac8a081ff225620ac3b785b90a5a156479f802f104645ca0ffc00b227a1dbc01391150e86460441289e71fbe142479f41e7809a434413690f703fe079c7e841ff804e4454005913d0e862e0402c912b140619320f3c069009a434413690f70076002c89e8027222a1d0ca6591411406514402e89e920ee4b844a7913522a2087c04740d7809a434401d8213001644f43b78027222a1d0c06b879713d2279c97089df1e823cfc136827121ee4424a428b991fa241dc8c6917d208e260c89a40d7809a4344005913d103a09b487b404d801644f400e90f7009a448406b893504ee2a8c8849135173217e206bc04d224201a400e90f7004e445401a800b227a1d0c71292e1263e51146f484b5044614b414e80d713ce277c0ff820f227e5e6425c82a3225634ac79f8037018a031c04d95a303ce2a8ca449134854708d439783871fa2016412e420f801644f401391150e8600d498f8223096a4b846f49445003a1dbc107807908e20a8a0ffc00b227a009c88a8035263e12d43a1822325c237a4a22801d0ede083c03c847103fe44fc151cf430f7a14dc42d85c5067223dc42441ff9006007487b800b227a1dbc01391150e8620b441c91412256593c5168f3f20f23f4206bc34b053a1754296800b227a1dbc013911528f2200c3dd885d01ad073e0139115006a002c89e876f0e86263c4c992e1263e27aca228de9096a))) (q (ReplayFast.packedGroup 6 0x5694564885d0bc655b496889bb0f6a029438a478988f61c6c53288c1168a17e429686f3166e15dc23886912b4a4a34ad195d915922b4c43e81b907a221cc8ea447b8e36299436a85f9166e15dc58486510d0a28d43a183d515021bcc2cf84e9133a2434b7896cd02a6047423d82068e3715dc58486318b3e18c2274c47108e601f427445f98cfe28d433b86510aee11c4239847516122ccc03e859f0d921c6c2748a65133217e4ab6474d8e9a297a3b9c87d00011dc624b97650ebe22d23b6d1650bc91d36517871b16611d2e01e874780d2023a29cc53908fa178a3a1c6ed0aea4cf4bd044e78f2a139a39dca63093117e63da85f88c37559493045778aee16d45a288c10c3515de38886510d061a242bb873b14691d0642e8dc68e77186c599871b88e211dc365812513865c2a2bbc57715020804532471995a61c5e43e81fe8a1b14344e086228e2b26942a046a7aa6a5c22346ca8106d62992326c6d30e1d18764df89b48c3715dc57b8a810bd710bc369844f2f8e1bcc234870d036619f451845bf8d061c322bbc5770b5e161c30e86d3039a11c430d8af7163216fc59583fb25aa15e43da89ad0bd62684532853d014a27ca318c47108ea1ce436694ec8c0b11cc23a86ef0c09186e23984750b0e16fc30d8b2a8c3b110c23984750b7e2cac2bb85870c37034c302d3072c0d17e64d085388beb11cc23a858f0afd17ae23b84750d9a02bca1945e98dda5e84331891f11ae15d22eecb31028a2b122ecc6d125f515de2bb87108b8f1084b5b45bf8dde2caa2bcc47308ea034c2bf45778d1228d433e86510aee26dc59b86ed0aea271c49297a10af2169e2388af70a42215c2a89581023a53d453245798d062cca2bbc67d0aee1bbc3768b1e8aef27043288b370aeb11dc23981570c4515b642b85208ac310a49be42eb85d60c222a8c5e90d3217aa29ac53501aa034462c453599d2034c6174533865a08a43cf82888a6302bcb4880d1062a4aaa297d35f2dba4b62286c47508ee23ea284c4512b5113f63e78214875f10ec37083ae89f30f2c1e683c716f913ce87c9101098643ea277c6d311790e5e01f95ff02910a9e18f8e3082e71bcc0b9820680571de43a7802b223e292447188e125c24c7c4ef9365265a33141119409264a58a49f486c908460a3419b8397054d12d641a92ca8953154cbb244a788765e021d1c6cd14090e360498d0c871700840a3814d016a5aa21bcc437272108ee11d8379169a04a45cd43798246049c5f8423b97b62dfc0928d0a80b30b6402c823a8027004c8c640838026020a1b9c01322cd0dc600991e886d7004c921424f8026093a1a0c01306810d660098db686af004c30243558026312a0b9c01302e50b5600982d4869b004c456433d802630a219cc0132d690c760098b4685f3004c38b42f380262cb2170c013164d0b1e0098b1c858b004c58d42c380262c5a151c0130f3109760098b0e84ab004c585422f80262cd210fc01315f905460098150842b004c39d402180260082109c05d2819083ea1288b884031bccad641ff90e600020f3c8372ad9073e21a886a822f02ccb46933e82271b3c525405b8b661c3a027c5c90cee192201ac4552dbd00be1149716804f1b7445e401d90861ea4422400d8cfa4f32005c22f1c7d0006005913d1416002c89e8027222a000426e8eaf0986448403484d9226a12f40dd82772dc643dc79f827121a20074871878f01de0e1c7e84001801644f4505800b004e0004006912b006a43dc88a8eaf005644f4107804f13d227ac97088e5288a3d7c695852d227e3cfc2d2802f2159013e0058027001a00d487b820f225644546bd913c801b009c88a800d001644f402d91210eda013c97089e928f2044c2d78071900622fc053404f801644f40008eaf004e44547a9802b288a1b24296805b22420154038807f0eda1d0c7118e2702261e5c4f39365009e58a428f85c30dd625b446b9561113206347b7411380023abc005913d006a43dc401880d0586450449389df043e1ff2038c00b227a016c890876d004e000488a8eaf0056238c47292e1263e27aca2282e128f1016e00684f300b5013e3b693e8806b0004757833d006a438c0008eaf004e4454015804f01e63f44036800b227a27a497094450a5a4c7c10a8e2500e23d04bfb8f3f21a2025c8d0804101ca1154614938d018a0be421b8419022e044c06bce59040d01c62c3803521c600047578027222a00ac02780f31fa201b4005913d13d24b84a228f5313ce4d9410a800d0e86388c713913f00e220ac8a0876901ae4484279913522a2411c07c8f3f2342463412a4071a27e161c01a90e300023abc01391150056013c0798fd100da002c89e89e925c251142968f5313ce4d9410a800d0e86388c713807122821da406b912109e644d48a8904701f216ec79f8097234200fc8f480e481af1b249f496290af215d42e180f9286501c63c482fd2831013e005913d1046013c89a800b227a009c88a80011d5e00343a187970eda4484279833c809f002c89e8027222a51448a0803521c600047578071227e22ac88480d7009e01447e8907707523f8206bc00b227a22ac884803521c600047578027222a035c12c90d081af00ac15483a30cde453a038c00b004e000400686510a3a14644158de4806b0004757800d001644f407f912b006a) (q (ReplayFast.packedGroup 6 0x1c5448a454d803211dc3a045418f5622ea23dc12307a64a7200cc47b00322cfa29dc88f000113b6052811d143d127e043929501020082158c3cf08860ac223ec61924010066532847d08e600621f9c555093d07e621d83f31c8e07e450f40bd816e02f401044e98ea61d4452b447d803255ac3398a3488e7199c59943ff8dea172436d81d1040a45eca2a82c487e7011ca26954914ad07e6a7b8a56803311ec59f8a65118622fc00c86db08e22bdc5a295bb2f6652a492a8ded221d0066461801914ca11c423b847515ee2cccadd81390d86215c54085e3039a1ba44da89570dc20744238847325a2568c70d8e151c321804a44854d09da233a09cc6f50aae113c96895a30026081a00ccb3714ca07e42748139003255ac2a0401988f62c5423b8473003226ac4df8b230dd617d431180cd01a603540a98a7b295a2ad200cc6e108e211d44cf89b507e6162400c43f388f611c423b811d02761794597413983f213a409c95a30dca11c423b811d0276150458885e5136e27642bc8702827307e4372847108ee11cc23a85a30d8a568c08e813b02724b44052853b08fa267c4d189a5158626fc4ae83f307fe1884add885711220d8a2c4c47b014a02c40f88437153515e62cc8b0c8a8311ec2a08b2f0d922c522a0c6c30d8a2c4200cc0190a8115d622a833d040513a60fc847b2312029c8c486e509d2230c45f8aee89d34624ab684711be6568c968811d0abe384470a84e9117e2cc2274c47108ee11d4361876c83f328d453281f909ce13a4286c8c315ed13a60ab850c83f3139c0fc8a6509d214360ad8a8089d313a42738a6508e2568c28695bb15be4954304910e8a1b11cc23b86e50c46271c48695a3023a068caf7956d2b7610ec23888c5079e117c2ee91892732385470890e70a1a20e437f910c83f311cc23b86e50c46271c4868925039a1d0c0fc83fb0a1a1b043628575148a2934bd988bf14bd15d60fc843d0aea07da2bbc8bf168915d60698adb295210b408e974b0345154612a8950893f10ec3708f93143e011c6f6849f0eb6295a274ca6508e211dc370843b09ce1b94361861b137626dc4d289d90e0655b43da84e9163246245a28597165513a6238847512b21502273cb3f08f7139c59b85510aea13a43a6847b0aee11cc23a8b0914ca1a342168b2b01a6512c6fc8ad302ae4db451a447d88e211dc23a847c8aa311ec2bb85510caa2c222bac5510aea1bb42bc85890b26055c51a45938e9a15d42bc86ed0b12057cac88ad28b1311ec365874d08e211dc2398623138226dc3e945798cae11ea2bac47b0aee15e453686570ae915e623d8655150215d6274874d08f611cc23a91eb2f8e03340a98df9165513a62bb8b090e9a2cac2c98589168a5ecc58c447b88f62bdc2ba8b3314ca11c427487110d0a28d429093530c0617fc5648123206d13a62bb8b0909ce2cdc36784e9146a1a1432f959129d221f45698a81165621cc0af92f5292a42ba274c4e90aee17e458444e98aee139c0c585870e0a13a44cb89ab0e320e243db8b2b0af22a02274c5771612139c59b86610b0e13a22bac551166637cc36a81d90aee495438687110d1a28d458486e30b0e19842ba87b9138915462738b368a7b112cb954539889659ca23ec6c90a7611f42f244e78e9a17a433f86770ca211c427385a70e1614e45888a2709d226644db87fb0da6148452694a910ae04742a845398e16169c3a685e90cfe19dc32884710a7228ac274899913421f0452c94dd014a14f440dc7b525a91f062388475015e1b3429d45398b4e14e2385c5a709ce17a433b857715f62c0c29cc6c90e9a17a4328847108ee11d496a85210f6a215c29c45a78aee139c2d3870b15f5169e273859f0b2a2c32273c5e90cee139c599405b8de2016a273c5a70ff626f448c89bb1336169c3a685e90cfe19442bb97b326ea139c47e8a8f0f8213a2273c47108e6288c51785a909cd1fee365874d0bd2194423884770fa715b42f145a78f8617a433f865108f615dc5098a470fa613a44cc89b70b4d1f4e2bb87c3148e165452947c38da21bc4acf870e8af31bbc2bc47c1953e16a4547474d88f62bda385c58f15fd18161cc93d08bf311c4239818b0cea01f430245e98de2285223dc5f908f623043e1857708e62d1459b85b30cbe17a489191190966525c3c08ea709c644b22f4c47b11822d142d98b370da215dc38586b50de62a042f48a350d0a1f643e0969c8e1711ec4608b450b66499a286c47708e614322fcc6f108f61b4446087c30ff61d3438585b3164a17e453e474d8de211ec36888c10fa61d323fdc6f108f61b4446087d30ff61d3632886770cfe016c3a647fb88f61b44a7447198e322cda3e9c8c108f646245a2447b88f62c623e1c5771611013e378804e8bf316542fc47c1aee622d43dec04325111ede51a8b2b15a62c24aef8453166e1bac3db47b9933613a23dbc47708e611d433084e9132e26ac4df857f2c6e188a3ccc4b326221c7c002849a8f13126c23c463180e64c3a23dc47b0e2211ec2bb8789229a18c23c4c5870f1118c63188b088f132a0459585f9888617e23a5c6470f160e1a1b8c43724d602d493080bb06e118c63188a648e37126424b800522b11816753910f0e9644622fcc0d30c0911ee238847708ea19442fc8b370e36299423d8b330d921e245408743146a) (ReplayFast.packedGroup 6 0x4a481f4a21918628c43ed956d003628d45f78d0919b235946248425144128d651887db2ada3b1c36c95df146919966a68bef1ada34246a98dc70d3e199251acbef1ada34244568d288ccb1b1c33291d093271f5c390871f065a00bc4c94a2faeee344c68b8d1b17be28bc5c24a31918628aa517c6e72c6928ae45f8d76944f19cc5cb4a1385c2284a511c6671ad928762a08d648b5716642d58d6293db28744f68c40943b034c06a8c2694270c8c1478431059a5a0cb4c4a0f8d5a5432505c4312a65280e2e4864500e64faa4fcc673174927de2208cea93e7364c0928ba48bb70c4c5ea45418d8e072c3738dfb015e147cb7d83f50bb6032a19cc541067127b60688cce93d7103cb09496d88721ab42e788b912da22ea3a5c16b0dea1d2c9e547578eae1e9201ac28f006927761898cee93ab00f4a1649c5938a27542618a7893ab446c26e8ea2938b442c88884d11d41270e0ea8fa6937b2a0c01e84f293773f1c0768f34936b10dc93049ad8fa2268ea4c8a5693371ebc4ccc09f0a5513e64cd84f91331266e27c899a933b0894196927093370f541e88b7a93332e1c1e98cfa932f1ab48ae4995867e0efa4c9c801107d26262d585990b463632289c4ad0f3a144a4c3d5c51106470c8fb40bb816a02ea462c59911890b162e78648817702ec162496f851e0c7c4b749838072287a4b9c14d004202d450f4971802e1744a71496f886e560a472c0b511c925b63f0886a92d71f6c52d49598cce19cc5d648b18d8622c24a7c3452dbd23ee034968a918b168c6c742cb851e0c8c16541758dea115493f820702ea0cf20b7c68102dd22c63628d928f6f1a0401080832b4d1c4e03780208c430e542cb8aeb0db20cbc3ed8563085e546c389840f059a08946098dab1a8a22b468e4563872a158c15a87b6812b1c8c04a4563872a10bcab987b7072a5ecc3708aeb13e6568cadd95ef2b1a1f2cbc784a72dee158cabc971313c25c842c4879b0c41213e29d94a08c4321f431096188f6f0e543db8563085e21c465a8db518ca33cc1888da28f6f0e542b1832b2a5e22c43fe862101ce1cb47fb439d873a4cd417083008ef7091c14145c7802200140a64597917e36d22b1c15b072911d61938e3088e756eca62956c872b213c47d839508e61b4ca9087d9231222d4b5384350b661c4438786b52d3a158cbb1804327ce17fc3af91a1093a3074aed886b0a0a1cc441e8327100111ce42786d311f611cc1cac84f11f654844a783950b2e35c418b847519422f1c61085c71951165e1ca884f11f654844ac8d70872b213c47d9521118a213c37988fb2a42253c3e080c70da6165c1ca8e651e561c3c41c87b6872b54843e086d3072a044c6ca877b0f6a1ede45d841b086a32d46098d1d126236aa3bdcc131b461ce4366877a872b36543e08c130e7224544798395175d165e6ab8c8917d2357c2cb86cd0b1e1edc50245978b2e355c6448be919a6357c3668d90929f213c47d95211ae2253c4ac83171969256623a89588433094410c49599b2a368c6328cb50162163cb5e495781a648324a7d521229a155cad184a7035a526a1cacd95072a361249dd59f0e211f161e781230f8924c61e88e452e8e23d41fb9646925f02b4b6149298b5e123c341851491f723ec6da490d88aa079247dc8c11ae123e69ad9542909f213c6d948f7883252e4add484f918635c239ad6690e710d4695882170ec20a3c0e984552dbe38f442782e10e6a0852159c93f083a110414683510565239605d802091c702c43dd82b691ab1f843e8821491a34f0c81a48cd8fde4e2a465c30b2a49231665a83171ae121fe228957c8b2f165c43f48b199e60c546da48ad866e0f1cba3487f98de0c4c644413788aa0a3c21b813701ae15d419e82d52dde49fa06bc163025a035a431d3312341216e34485d8909310ac1958fd6905b1014b3d481d84021a242dc47fb8f3e0c9c24f95fa826f10dc09b47d387d65eb23b6d5870d7d1d363a6876c8c43188461580d518a90b06b4894112ba90aee15d82c108311f063e080b1015e2f1a3e0cca1015a2ff23dcc3cd21311ede06692d28e17034c38583ef2d8511d62218c6486e31b541b840038006249a00cc4750939000e00c80028edb00644b7474d803223423a1c0af0c011ccea3a81808e3309cc1664715864a0f7ca8d84071ca91c2e3778a3c8d1b19bc5384655851a0c3c15b4623a68e357a1cac07d0729188606880d319c9186ea5888cf25491806068810511da23bc93b89a12a025a422fcc43302e517d622292d88bd30cf4b8d45e39a8221f4b0580008bbb037c18e45a787ca2ce22cbc3172ca9164e0aa90248aef1cccbcf87f88aaf1bcc50a93bb14c1153604695fa82e71b54a6d9261007e114c0b9809726f11436ad1801325a1139e3708aea88ef1bbc3f780d9268e4c149c5417d82fa4d2223ac0090ba50b6e379844f085e28c416d8a1488e716cca1d40bf851e0c7c05f447188724dd424b97650ebe22da1bac75f092d00662bb850d2f662c6400c958d0db211cc1ba40198032139c363847108ea1ed43ed855686eb1434bd997b72b1a215c36c847716660cbcbe4854d08da103c564837524e111ce23984e688ef006427386c708e211dc58c8b33154a178ca9a933e8b1310bc1aa45778aee139a2bcc6d9043e22d2286c50d09cd155e55280b3267e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2c9b986e714b202846594a79853a1b145858b0314f12c3e1e68423066e049c62b4ad193362b442954b0b8dce3592050c6f503a61b64050958d0f9625c2243cb0b090e2d6a586c75b0ebe5eda585c48714f6121c1498b6b01622bec5cb8443062e4a7c5d34b0991862e5a243c487152e121c57d8a64890f121c51884870b461ba414986c5029e2bf4058832716121b84ab695bb25a2129caf795a30f965e3c57f874d043e053257fc32715fd2c2657e80c711623cacae38317160723d4513946a95ff1fd4b6d4afd9186323a243cafb029e4e142d186c5090e2b7a57dd6f7029d1626194844d043e16243fa879b05060c0c180806327be0a542a84af982963c5257bc24305092bd6228937c8b13091c2c44a3781622f0a1c5ca3707152b4614b83009593090ca498e30958f230c6234a979186312253cca9717dd276e3628a7926a622c44ed933f191e5c2c6594a798d8a22c410e89db91ea2764381858b1327230c6b248b191862fba334c6e90cd108769af933f18f9053e10e8ce30d8a087437e814f085e0a4c5bc8ac718ea168c4588bd7027230c4374870313ae49dc4028992916302c42d1842f267e27e448a88f519e226944ec86d90e0622ec35095108dfb22fc67c421d93b6053c37f86f9159204e410e85bb14f108764ed86c50526329c0a7830f159204e421786c1117222c437f86fd0d2e314c10e8b3d014a01e450f83310c06039c7f94ac98d8a1b1c60149f98b4602bc4f9c12514b20774350869f122a244c4d289b90a7e2b442f349db8526276c653814f13f22314146830f0ec2314c09c8c032b8e2a9448988f50f6a26e44ec958d2f6e1c0c36c88570d3e364c4f985e6951f22fc65d49db829e2a3c3ff8af513b62d6c09c8b5093b7053c54787ff15ee04e456489db18b52bde0a78af5151e19cc60489db8b461b9c4ed4af5951e0c3c14686b1154a1ed4ac697b70db2215c5d385a3267e23d44ec89590e061a7c48989b91b4204949f94a8f85262dac14985a3085e19cc3b08c25089e04e45e59373151e2bd46418af70616119c1f28c7d26be22b48f3891519661a844d286d92a252bde38e8cac95eb0d3c06681050616546a547c8ef151e23d43da81dd2b1a1b646594aef917e3002576c8bf1b352b9e0aa83cd1af92b9623b8ba68b43162c2d08da895c722fc60c4adf917e352a56dc8bf1a412b463da8ad095b34cfc059955695af162cbdc46698cd24612050c42f0dea113c0e985c926a61b6445d88b90d7e1f2c295809f01420d3ca5d4ad38f6a5052568c8572f6d2b2e0588bb6959319cc5ad4ac78ce62de2562cbb50cd236c2561c3d322c52ade05780b117812abe5d38b79268e2d6a332cb070cc925b62e4896c91c70c64471468d90ba1a321d1c31707452ab63728aae951b017c5564a8395062a3238cc32d0e3111ee212847a8ac3112c2b044b58ea212d24b5c43912d518861498620854f0a3c1534ab588a22b1a557c6c324112ab63bc940295531974bda42f9864e0be2095c03102552a962139240849f10c41274aa38d8e1c0a45ec4390fb622f254fc441088630c20a7c8c3029e356a3a6c43504ba22e20a7c14f0b27162c6b24487888e19cc2c94485890e12143a64a9d88822d445d28a9d16d52a662419004829f230c0a749db8e06276c4798a7581620c3c38e414f8036359437386c5172e053c3398702829f27644d08a99029e55b43da8a75191d2a6654c801a953722fc66b4a99972e0a4c6b28bef0dce1b14339870313b223d454bd33f191d2a460928d04951f1b1447788f31342276c29f86a10e052a365468cd7063231aa546c315061e3232545d79519b10a66294829895070c6c189831718e51d1e4c18746950303e474f4a7f846601140208a1e930700dc4c14765a55a43ba116c22d0eca00f41414a7d85020a1c01dc03b011d297e0e48a5f2f5519163c0864494e322549274a6da642398c16647dd89d21e92149c14f2a5e4dd414947198fba5892149c14f14da10ac235844f081e11b414986f901ce231453885bb08561f6c38c97ae94f722fc5da4a7981ce29c65228fc494db0cac0a74a65917e31a2531c79f0429264e9a48cc88527264c3be941714c62004149814f085629941664993829e10acaa887fd132602ac5758a6badaa3d1a532c27308d9298e0a7832f0ff922de45d88b70db2576a530c1c92c82297e3da965694b7364c68d805718212966363956294a71aac9fb4a4d8826046c58349338e464b22408c81122510b667fc919d01e63b0a02cc2d9071e24cc02c4a4b8b922934525808e949b00f401c860c94970194034952c94934c045244177a60253941dd404d82ee0132524c7570f020a1a3abc2870eae09fa523cbdf1a2602bc5ef81dd17092916522854181a21502522cc5b01aa30c2520c1931d150d669d28358947b01b4031828686b3113c37a81d3040e0d6404f8632830f061c7458e9f033a3a9a2b5c6ab0d6a15aa51bc1d5262928d699896e2803b210c00e88009443034406a8b568ec31ba448d8a848ccb008447280a28a83034c675414fa6ea28c40a788c30fb63b1c9a9956d0d82006c2d18bef1ada359433386e70e06275c4ec88f5134215020a7ca3108721f6c7a38ec72ada215c36c95db2932230c510821712d6006c02087610186168c10a80170cca212c0a787a3000222345f78d6d1a12) (ReplayFast.packedGroup 6 0x28845ba80d316a511a6364929a822f11a45d99521022d183ea089690822f045c5d984692dee183c5d2481b927e206c15b49f38de647ac36989f295cb113c6ff4a3baada495451d460f960a07cc30794dd174e29140528ae516d62de42c786ef087a0c3c9064b058c1e0dac5ad4ae583e653742168ba7148a02942358b790b1e1bbc18592108c1f4b545b58b7916a21ed4213828d061e2b621d1c6cf0c1d045e5d984692a422ecc234811707462e92557c409052a39721d1c3a3172d2a76ab7937e87472dac20f8aaf01620c5c58280c716a22b945ad8327153a0e8c7b180cd0b6a100457f8ba72c963dac987857d1ec12c16486956d16b61f2c2218b0f1c9a0f2c1e88b8f170a2ad443b8b04961f25dc93b96a3174d2abe5578b6a961721841614aaf872a02c418b8aaf20952b965a884432d6e2e9a557c317016224345ad84430dda2a7490680d3174d2a762c78ba68e6b2b942594557858622ea08bcbb308d22e945bc8b970aae1cd42ab86d316a22a7408b83d10f6a4b8c5c24557955e1bcc36a81d1229a155c82d92d1094e026c3198204955f2dac058956d0f6a56f449e9277155d1cd65238b6316920c4c39a4b058da61d32514c44107860cdc514830c88d311a405348d38d9a1eec059933f29ce2c12234cb03176a11a4a9786d311a61bcc8f589f385b60d661ac870c91a727cc5d24469976a2e9446986d3085e4b5429087590fca1ea43d6846916f22d447d68b6a88d30dac23489f316e62d545cf831116c127ce4f98b5a88d3113423584692c62566a581ca5b1769205e40b913895f710e43f0802e95cb437c3c3494f851e11444a74a7794ee2de2556d7872f0a4d12554cb4b172204a45be47878f0e4c041814a778fde2e9a52dc8c1172d1d0e3668742948f02c40578b4893e72b945bc49db9186355a312c62526bd237e34c88de929305640ab8c388ac3158410e8aec906f111c4398e3a8ac308744a489f3043a006c10e8c53129210ec37088bb029e36540e886f913b6344c9a98d930d1e284469a92730ac20f641948837057a338c068934093b708744a4814f1b2a314c21d836913b527ce0ad801a9293252410e89f3148e006a2d0c5a1121d291e10e814f14ee21f40ff8d3493e7252410e801b043a27ca4fcc7b50ca927ce601842f1a2657c4091891312120e844edc8051a69258e0568c7e9293053c10e8d948beb0f3c20e8460843b230c10e430d883e110418643f5879e458a10ec3f5043a28c21fac94903a60874227842f07ea5eb4606956d2b76568c96895ef0eb222043f282030f5a10641cf836e8b4326fc94c43f5829e08742fa83f50d8a165c5478ae30dca4cfc47a89d90b421c0a1fac14f043a22fc2fa86210dca1b142d1870313ae276447a89b715c64d7c1fa8adb26a636c24a4c21d1462168c0a785970bea5e8c362870313ae49dc0a797a314ca38dc9a4844915be4e1437e4625824632da2fac65d0b2d179669284a31a45164e27c83ed20cd162e0ac8157186d0d264758885230d0bc62c58702843b27cc0a7821d05e2056caee8afd0ce655b43da86c50691162666c8a8b2b610d262d180b10e0627644d093c71ac90bc60a797a313e608741788a97029e35c4339821d069234249a985931ada56ec42b8ab315590d2636283d30b1235b409383492dae25222c4d5bb2ada1f2c362821f0b26055c381902513ae112493b8cd9276a033457f42f1829e5e8cab687cb2b7610ec36286f90ac619742c4935304ba1a3c2d1870313ae49dc19883e5100a1e6c1b3887d148e2bec178830f186116260a7843b2ada158c32e97a30faa56ec36286f90b461c0c4ec89b70b121a3c435884b100a060cbbc8cff069234fa2c4c14f0ac619742d186c52f461c0c4eb896324ee55b43ea8a7f087620142c48afb186a30c42fa8c3e8b1355b43e585892b7508760a789f313f21b9432e89db0bca1b9432e9373085e1b1410e8bdf0b461c0c4eb89d9137e26844db834918221b64402958d17ca1ed4312421d8cba1b94362821d11ea2764462870293f31b146b88cb5182602cc99f8673122a23d42d189f9134a27646d587030db21a84a88958c948f30946598a11190527ce3108ec70db23d1c42b87db2ada27cc5f78d6d024a164c55449f3829e3b1c36c8ba91e8e215c3ed956d2aa21b142d186e50e06276447a8a5b13e6291a57dd3492eea38da2fac15910e617d2562c3d91fa529e61f78dfa8c4b189429f43f58396170cb8481dd024a0fd21a4c85d0691296621d8e3115fe0a5c1aa4a2f882610241c045e586622b821fac5e507ea59124f9c12715511896352815910e618924a4c65d12911b9eaf786e68b17162c6af46e7a746568a2ddc873187d121e0ac8157187d053e050814f003508de9ef8282829f2bec0508aec827322fcae38ca48143168c0508a7b014228c405086f9090e16ec1498139018e2a3c5719373267e24544d2814f0f6a4f1c45f8da8829f56347c886d90f762b144f940a181422bec58440a18142053c243823701621bd422a86c50dce55b43da8993278e26844ec867314d11b9e53c88b124fe03341d1423781420a4c57e40a18526121c0a78329046e115452c9373014210bc233842f0d8a25644f98c0918221b9c38189d912b6546c1f28be5161e28ba4f9c6c5267e27cc47a8da113b229a252cc487029e0ca411b8293195a)) (q (ReplayFast.packedGroup 6 0x24c637791b691ef5e4c54543398d6a0ce2298c5a50a6123a636597048e9728c4b35416b888605aa050c61301411b5e0ea894e806b074c01a45278e4a32fa0f8c34b03e104e61a58138817302e42934561831615821cec451073900ae262802a8d87108449843398d5e0ce22f4c1d512e113fe27f8a428107020c94180208aeb1b0c618454baf662c3424b4525946e2f82155c5252eaa0aac6e64525a2f25f948df434dabb6295a105c3e315ed00ce21d956d0f9e0d52001c033041a000c6e1416b88923362098c1650261058e33d85c90dea05ac32393ed0f16074c9958525043e5afc36b874b0a96082c20280268237035c22a81d32b461b841a6843b025a397414a88f681af23a406b81630bd20b5206bc4550aea081c09680d70d66046a4edc421062e24c24ebc3e32b5d27264398be4935f0d6c3d94995907255b24b1cacb1776307a333c6671a7d25660359706923709141424859815e258a194c00120da187c88b42f190b2246c2b0814f15ca0d2c0f888c326a60bc41948b9685e32ebc1788b5a86530ca4939491badf22162128c251132921be2238b8e90b328c41a5926f03e11fde21395572f4d1f3692f87f68f434adc7a94699a6d659b232ec9af1545188ebc38aad2f0a27bcbef42f9851e26743e682f88b8b132c91145ab831e290214bc2970609165e3ce87a1042914e63708a0d14ad0b06909861f2139036606c8ae883e304e439287d3164e07c416042f1975a28445c742c196b629ec9a997b308520bc429c861317521b9454282c112350bc62d18ba48583184c5d486990d8a20dc5c4425d884e2b6210ed02d1d2d07c659384290a7204e439287d3164e07c4309818302ae039c0688faa83e314f42b093530c261be434781830cba5ecc8378159117e30f209cc6210272028417887250fa607c4ada97b32f463194b48891d11ea0874aea8cb4843b2f1c3ff8bfc83e304e405082f10e4a1f4cbd985ab0ac208743ff8b648273165c050c1390e4a1f4c050935305261b143ff8cb30b46199c3b040a18a5a0284ada82930b8904e60f8862305e21c9409c97b3052656d460186e90582329a09cc29304ba56d409c86c715dd04e657786e92d22247447a81388dff0c3c502425da0fa10a459b846f051a0c3c5528ae283e3188c178872503e25ecc0a741f1829e10a436e8b372b1a22e49a9830f0f6a1f3c12e8b2515c60a34068830f08921ba4b48892112960b9411a93b714f610a44ac88590dfe28e471c80a500f201f41f281f11f120dec3ce828490b31ba4b48927713ae1d842cc88131b51188e17887d30c45171661285c5177d1b0e62d87ef18d1188e62997b314c917163588c5a843b08745ac45ab8ac22e82178c8c30b561b142e287250fa6310c37493531ace188c93b89d705e116ae2e285ab13b517162e285ab0e4a006c14987ff15f9171646187d3189116aeb7c87250fa622fc56388c326a635ac36186670b561d8219dc8590b8a21bc19d89c895371b1c3618c0e8e4b330c54d87d3143a30c439293530cce33c2392d5b50dfa4d4cbd98ce316861ba45eb85a30e06276447a933f18ea1c943108cc9088e057c50890250b46337a5a5c78d2de50c1e196830696871b1c3618bd0906f057c41b4a9b96962a6c5b688bf168633025a5ca9b118632f254dca9b16f21bf45a1d7b30ac12a6e54d96f911862d2a3e9c7d311862d0c6618e0d19b12d0e5a187d30df926be4d795d49537230c54d4b4b96e208746664b438fa62d0cbd9856116f12d0e3e98a1d918633623e9c7d3143a230c56d89531a1129a64398cfe8fa72d0c50e8a6911861f4c6844b49918634225a3d67504fd2d16b198e9c9687287456d8a1d11863424bd9856117092d066e9828694574e949bf4a1d95ca230c7068a2b16821b1c5a182930c42577432d93752e66006c6b685a30e06275c4ec88f5134228725a1cb4115fa1ac46b24b419c1a56d45f74ae595ca2c9e4618435164d2cfe4398d3a96731fbc6b24b27964e15845cb4b37886a4dd4b538a8e966b158453d4b33861e2c92552c7b515492cc643e8001199221cc6794b2f8cb6199c6054b2d996a21cc6414b2b9b2a21cc69a45278522149a594c65b072919c633886671b052c9eb538a3095af2b5c99f4b25851a2a92534cc7d17be1ac468b45998b3229a2591c44324f12c8620394b68237101c08d4b1f801200140c44b1da07a40a40ca8e8a96373b94bb484cd1dad2c66023849a962f1e1410a48678d9a219a58ac005028d2b2619b8ac88fc31f844328a569623103c20983e30769241636c885f1179237e09286cb2dc121062ff8a528d3b1b6445a884110ca217c17045e38f0e4c3a2b3c40727a904c61a281312a6d0dfe2b391e515750d7e09181a306be18920ffc5e310fa07fc6a4435f91be24121a9c6cb067e3f4c1bf811d10ae2c820bed34902fa5f1448e888912b611ea150c43f083e11844bc81cb02460cdc15042b391ea5e9c0ed869d05650a864ad88f503be076c1af83630d3a0abc150835283fb03643f781fd129b25349db4a8987aa2a22564c3cf254217d253fc4511591282e21d86e12aee29fa183c3dd133a0894505813d860e0a4409e4ae995d24cf40fe4b0fabb6511a2c6c58d2a8904f6097813d004111ce37092932ad611ca3a0c5c30cae1d021acd1eb0de25bdc3698358960b1c3c33e85b89443) (q (ReplayFast.packedGroup 6 0x56ecab680b110ae1ed4ade89411372006cab595a306da317a2b0c31308821074ad5927712ee4dea289c1cd0a260e4c54f843b29b6029467c8c3106365b0c6754513839a0e4c289855f918231a2289c43b29b6116406883132ada1a8cb4a4489a38a06e48d341cd839a122496f86df295237cc1a586132f660e4c29095912b3e24ec0ae80e7148a1a2443e95db09662ab4288859b0b2a3622288cda90b523602244c01b039a10ec6ba94db24da02dc82d88f7189233640688d770666039c3fe8b391fed11a60688ae8839b073415a846888df11bc5748d3488df170c2c786c91bb61442234d56d2b7637cc1a5952729890f9e00d8da6839b55b43da81cd159e3594ab592d1014a35b46ad8c8f0b1e147c36484230a7e53642c441cd9aca55ac0e643938036029a1b6c11d08d1073607386eb189233646b68d5b1aee29143fe81cd1672170c364851f119a37d4a6442f180363582149c86505c108de347903c83e30c5c65d414f87a65b3209cc8d52e2d032e40589fc814304540a6403386360c5c5b4401b8df202843a580331186006a019c1392df2158405095b51611006e09c80330036053c05080cb15f9053e7a387db006a0c8c1b6401b9186006a019c8c300661f4c00dc01b0142312200dc0a10df21d2c0a785a3014200cc5a496f90035053e09c96f926a60284019801b0d8a053c57e82931e8e1f6cb80961b10c255b43b08a130e49053e0a781392b6a0bc20a7c0a111625754487927701965a8c4c940cb814222c409c96f9003602c414e80c71b964d4c0654139814200cc5a440a1829e04e421480a114ca51f4178414f8dd204e49a980a100660bc4ada83e715c607c45478b37238e18844c48aed0e4a14c40a741f1814204e401982f12b6a2b8caea890f24ee2a149378724829f2a6c5204139814200cc56d40a1af66053c11b935300665c943e981f107ce56d409c86e50142317462985a3177e19746128225072508de0a78033186a5bdc3e9414faf66053c9a9972503e256d4bbb80330e4a04e44628a40829f5ecc019814f2dee3b1c310865b0e4a1b043b085a31a25053ebd98033029e5bdc39287ff1a25053e63e80338df2053c019874a846b0f3c4c088dd2ace17d20b1c783077500ce0a7823715c616640a7823715c608d42178163166a1b7445c885726ea2a3c211846f14f60c94244951b07822b7c19b8aab0cd20554223891d123e256c484896506c6047450f855f0ab2053c56f8337166a29ec45f8db10b3a5bc401985631b1219e42894237846a053c2178163166a1b7445c885714f657c4489895d064a11eca8d8ade846b053c0b18b35085e1bf411b8ae3046a16660ad8a64846b053c2178163166a08dc5719375151e0c3c146842308de1ed454280d108922474490891f127e256c4a58909056e0b940528235143e0474374814f085e058c59a86dd1172215c9ba8a8f084629ec1e9867306c65f140d1833515be054c22583df0769058e0a781632a4e2a3a0b1c42f259e108c0b192d1014a55b43da842f029e503c37e844f051a0c3c53282b72d922a120b1c163047310bc9674163829e2b8c217814f0dfa08dc5768057121e49dc542816314c908de0a7846f26ea1ed45998a8e82c70fac9d3414f8e06053c584856102c61c0c9ba8afc82c7053c3818163231215845844163829e1c0c45886c70472230c513414f8e06053c57e86211e8e1f6c76388572ada1b644618652829f1c0c4c9870302c6006c058814f0ce20d2c14e956d0f6a282c11b8599278e26a44c086668b331c0c2cc8992846f55b43e5843b064e1b6c1aa8aff048e1e6c11b45998d8a4f1c8ca85988ce3053c381816300361b1411c88b12baa23d44bc89450ccf19c451195f9062e0784333494580361be44c98ad30df70c9c36c869d116a16dc432885f0f460b1a11cc2391161032e36282390df635b406589928473575447a89d90b32264a0b1c703231222c4aea88f513b21b1c0a78327132616641a5829d154e1f642378407080a25144bc890f24ee25d454b8b2902c6199c11c8a2292eb5ab4b518d28928b0f8c1218e55076e53fc0b893f48e075bdc0a746b1982a28f453e414f91861ac4310814f1e8e1f6c76388572ada1b64329cbef0ca635b20f0c3c303c11ac60a78a1d029e2bf4211830f051a1ac48c4956d00361ed436280b1056e25144ba95e313251ac60a78afd11621ac44c9414f829e5ecc2b082b516f1053ebd987032f66291c0ad82b5029e158456b4a47885e20141988561018e0ad40a78b511596072c2128a4700ae243c5b5887d061e0a346e78f6d257e4e6c5c5470395e22bac2738f470d82215c31086e50526254c56c85a30e06015c5978761177d1c0e48788f524ee27645428c5d0e052b6660186531b252b5e5658b5b0b461b143ff97530ec12b2e2b08ba4939327246094ac7851a4afa36dc6db2e212ab680c8fb50c3e4032552c0d31547041483f81f6952301940c04a8b888e290e21296b69483196c3b0452590b2149251cd2bf12ed078620e96928197109c36280b303c224544d28919039628e40658e2e94731b1c56b46538ca62b3251bc4072f4928c642f82c286bf0f4c1af49ef959a2eb24d1caa90bae2a424b8c8731a51080e988949500de080a16ac2d50409175e091812717cd0f763d689a28197175c065424f87ba093a4a7c44308c1) (ReplayFast.packedGroup 6 0x4fa4296858f21fa20ec2dc850b21fe1dd43b9402b898a1d3c02a802911c2249c4c2807f198a088ca2f80b1053a049c796802b20690836262874f00aa00a41f9945f26ce14b410688e1124e01fc0768cc50446062c796829d024e5e3c81a803f209108363bc805504190fce3bc8055130a08364ef9365047e03549f4402b807e13147078e0b1102004c2969067265a00ac546898483cf43048818749041a516479697670442249c0f391070eaa1e94a60877f220a00043d3884715b9079ea2c8f2d044224ac4b087491d3e079c26790ff2c5e4a2c296877d0f8e44120f3d44d1d3e01543bc8221124e277c11f82d726ca1d24844838927f627d4076818b030e03ac3098fbf280217820dcc6d529690056a1e8015000106d64608cba83571f645538a530f7a5a720b7d51f2b0905b60b6816e83531b54053952b0ac505be538889523e2225c92e416d90ae273444a9251114647ca05ec0a70ac605b405e412d8002586444980f31d5102f60da80bd2b464b440db81a9011a194a05ec1b506d6029c2b186e10876568c96884e92ad657bc05e849d2b7655b4aed94990fba05448c481e7106a20a425397372ba24c6409681b90356192a096c01b0912570cb5c853905b2162205ed5a3025a55ac0da84e906d64b4421d86e1014e158c34095bb2ada576ca4c886b02a2173c0b793cb017a4684b2e884e83f3026c06241b586d6029c2b186e10876568c968956b036a07e40dc81ab2b76576ca4c86210e9507e60da956b2b46029c2b195bb2ada1d640fc81b7035216720fcc36b2b7655acaed81b503f24b443a591892e6e4c3c1f989c508dd0fce55c8538836b4b44ad1812d2ad60dac21d86e1014e158c34095bb2ada576ca4c94f702a205bc05e84a708e60fcc0da851d1072213a32bc01b18cd0fce0538563011a4b44af795a3025a1edc04d86812ad61b840e881c52296146c1f985188ca755b4add843b0dc20dac053856328524f84aed94990fba18860a891890c965cdc98745a38aaa52c22ced5db10d6212c25b864a821f006c0874599803622ba2c4ceb52332135c8ce4561803635d2244c7b5014a5a042b084890ad3006c1e88d1e8ac3122400d8cf71972157e500830c8a73006c6c34489803635a466a8c451a9e3564068859f15310b6616c80f701fe3a12237c01b1a9e0f446864469aa6208521b5c0a70ac604dc0b6c67f0de23faa09bc6e101af006c09b40a7ab6a022405380d70c2605b443e8a690001035e04480d7085a4b3a0f6c89924a104ee344877681af029c36a861308d2035c09d868525f256cc73287110e1a1acc30693c90aaa1d7c02197372f1e126c0c48503037d035e04480d7064e029c06b846901122434ad192d12b7655b48c49521023a02941b588570f6a129c371861310fa122420e81ed18c230fc6128c5b18a6170c43980c1062e1b2428f88dd1c9e394435441ed83da34ec69f80d308dd12266248d29045f35b46b280d315d1035e23480a70112035c96895bb2ada576c2ad95a3025a56ec968822f08e624ec05e868927fa4a2c0db891a845f56ecab687592b4604b4af7822f063e020412294c305060f044f081ab0fba1c4427a8077019a1224aa085138abe3122244cd4b118234a2234c089014e05b622886d503a210ecab595a32bde56ecab6812d0eb221ac1a39335051e0a54557802112764ff40b641ed866e0f1cacb928e8237214c3fa887881af035c28940a78112046c00d843b0c26029c0f692d10dee0dae37081d12b7655b4aed854f0b390d361219718826f3b1c053411b826e046a0b3c93f11c50226044834d2b4a330c1a681670112563cad2836b1be630d468d846919fd059e29c85610626059c309834d2a32022443e95a52b4655ac2d183331a3633fc32b8873079612220b3c53906260d3411785610de649ac05a816700224be493686132a32022443e86d52b4a07442d189ad269e14ac35f85d3109a5c3467f8d211a2e21cc3f791ca8a730d3404485388ac30d34ad280890a721584968956d014a1ed461a95ab123a24fcade8c7c8ac30d34ad28089186a0c4c06880e726de3ef229cd5a51a110d3604495b505ab006c68f40938036024a0e6d49b040e1014b1840958daa1bcc952882d24c102260e6856106d602241a585a319b2230467c40898ac2166418981cd2a32184c43e836b0de60d2cad1956b25a257bc2d1812d012a49b442d80bd016e1ff419981f902ce0b54036806f00c60d340448538869b4b44ad1812d017a57bc37980b705aa018c036926d1416216cab581b905064e3c3ee8559069914e6309887d069615a469795db2516524204ac1cd2b4604b41a585a325a255ac21d86d50de6184c0e88589094e3974a4d809b0d7e14e404a85d28ad3352c69d83d10fde15a22d1c6d50de60744ab592d12bde548410095bb2a1e55b22ced35b058516662b081cd2a32184c43e836b12e200022c4d5a3025a4b44ab586d50c261bcc1a581d1135a02d429586bf0ba62134add4561839a0e4c1a586130dc210ecab591891d8e56ecb1894992bb6574c0a8820f0001144e40e914c88af0c3c642436d8036034c0688ce6841f006cb6341cd839a083c15fc01b19ed083e1b681cd8daa073422c834b03a210ecab592d12b7655b415f875910d6083c22b80e707a229141f18fbe86db144c0e6801b0ac22b3c8c48c2318a2)))) (q (q (ReplayFast.packedGroup 6 0x568c19b83c50f6a215c08e95688b270e4c2c996f715a605544044ad39012111c56981f52d5a03442f04ad3879a248448f88f311b22424b7883e72f661bbc069859d057e14e42c18a750f461f9cbd785888b2720240aa81f30726024c2b4818b0b260fb49ec82d511a219c482d95a3001e4bf2468c18b03b2048c4684acb813e17c2159c1cb083a0aca563c0af09190ace05682b29573048c056903328ee3caa529c4132d89290604980570dd1289e19192f293e7024c52947878f0e12da243c487273517164f98a270b8a290476c4ab78512553413f428184660a02556d30d261d252640a90b285770aec4a48d309557052c2f894ea8f7f1c8c3df4a9fa4ee25dc4a74667816202b433348e1853a23823c4c7890336064473847899e260654737447988f21e224d1c66f1b05175e4d185d717b111e623c804724f92646690812313212a6e40c880d1df12a667c292250a6e47e21bec3e506f92a5e18d831319f12a3e18a831b19a12a36b719148805700ac87d4a638f36298a542c7070c652a06a34870c8a4b0f342924a7b8ac2110415f45278a4e0c4c3744a73824a1bda538c80b0bb21a3c6e58ac694d356d405e491188420afc16a87c7062611044884a658ce21ce42ce4a538dd219cc40588ad0fad1f7e529883089fb1f7c27e4a538e7220a2523c3db2a9d290651384c91dd5289e4f985c509be131c76d45c589c613842e249f396365da427284cf243913ee27d949693b327646bb4987a0ea44c40cb91049107185430b90b68e6f27cc4c388830e6d28768398a1d1d55288e99188cc943b06348204a1382ae35c2505d4892eb90aee4a48155189d002e00582ba94032c74500818d033641ba500cea703223a4a277c75f09dd27d667187ef1b1d0066395801893e7261c4f984d7097e3b6a4f9ced3099647ea4f0c8a30bb211243b049d996723362013d54909324a2401349cd8d5e508a4d9c3d32e8917ae379864d0bd616e230ec61d25311f1621087c49327049454449919a42049c607498fab3e16e24c5c53d1a41262636991b8930b1fbc69d498192e235c24bac8c11aa525a621092048e0319643804965857a10622dfc6cf0b7d1c061e781270e0123ae22692dc91b7112447541e3884e078c15b48c58246236c462494d821249940ed494186620e4c473c32511ce27cc61848e786160c944738941129a07cc5228ceb19c6166c05881052d86059e47783f907de059a4a6c32525aa10bc4a088e7061625345eb94dd0ab255cc32686f11661253696a87b5084e02b467596c3128b27f41fc969692830cac1928c7492772adc0568bce92373aac79c80ed1f95239e198832519f1238e22480d1129a56aa10ec0eb1d260664814419d91c608740cf819d1d11238e74a9097033640aa3e6d3030f9923869b980ad180523760ab8159187923366fb8dbd031a3802464c9530725231e8818eab03324102462c33702464d72461c89100011fee18a8b3c8ad31584049856882d31144121832702d25ac460a8b11068e0374abe87fb05c10fee1ea83d301261ba2128c45110ee094206cc4351172215c4618d7705b6036408b95911b6236d46348a111a9503666d88da905b603640e586cb024a31a43778d9b1b6a147c1a483fb1edd036616d8c69183236d434a844d089633e406c8d4a91871bc4582401b803625a208bc01b022d07fe00d81fe871b006c1c648bf80365d32458c01b179122be00d8e049147006cb1c489780362d9a44ac01b18e1224e00d8c2c90b7006c5bb484f8036362a426c01b118d211e00d8cc69063006c5f1482d803633f2414c01b1a65207600d8d2c9017006c6934809803635223ffc01b17551f7600d8d3c8faf006c6b447d3803633b23e3c01b1b5d1ef600d8bbc8f6f006c6284777803630ea3bac01b18651d8600d8c448e97006c5c9474980363562392c01b1a9d1c0e00d8c7a8dfb006c68846f980362e0a37bc01b1a311ba600d8d068dcb006c5c646df80362eca36ec01b169d1b6e00d8c808d8f006c61146c5803632aa354c01b19451a3e00d8c8a8cf3006c657467380362faa338c01b182d19a600d8bf28ccf006c5ff465d80362f7232dc01b1b39194e00d8d368c43006c67045fd80362f4a2f0c01b19cd176600d8cd48b5b006c68a459d803636622c4c01b1971147600d8c9689d31bc433f8a148973109c5394489a6d6051a239c51b0a2e1a0ca53446f8fae572a218d06f0d323f1a1f9c6d5252602f21adc67d0de2176217bc2e106b60c12156c66f15cd08fe21094612e1504f61128431254e04f47e9420da1ca2a0479641e7880a451204bc069097101fe9cf8c1c80ab039c9aa402b9d3e430486a827f050a00ac87c805500fe079c7df407fa1823a7c04b807f21f9025e00d80cd061600a47078e0b09964e0c6bf9439131e264407d8445263e26cc7968043012e2324881874926c6088c14e828d055a0cdc44094d10a5a20242d640559d3e430486a827f050a00ac87c81e71f7e015403f82f721fa15bc88241e781ea03b487e94591e5901fe41d8501264e079a02ace9f274a015479680fb21fa20ec28085fd03cd0156a2c90fd0ade20c4882402b8ef2015401484c5041a3efc015932d130a262c4ef936511ce08fca0489f500fe0b5c1c4861303162a34a77944f20cd00ae1068fbf0056277c9b29409071213144fa86130ef2) (q (ReplayFast.packedGroup 6 0x1be409487fe8037006c539865c841f031c360811702963c54414801b041d0d6637981d30da65f1c16d8a2525aa0d643878a850a8e17aa14bc52b0f5e0a5a1c6c49b2fa612621b6c43f1a5d0d9643e80011b0a21cc697422184420abc495896112150d36228834c85ef2bfc17b4351947a0d02197c39308560cbc7ec830587260a864018052847b10a456241cb8712200c16b84bd0f46090c79b8f290ede08f44ef89e72e5251e479391e51e5d015e36a92a524c25b8c031820880a70e4c02b8053022e5be408b97b30e96072c18b9375112d072e08b81cb23121b720e5c1172f661d2c37286f90786072c1f690e51c1e096444b8a29064e216a12cd375022d03c607886e908421972078c41d084a19ca029c39301e2014c0144227857e0acc2c44053ad4e1014ae681fe80530e4c07897b3012602f43ec8029064e014cab78aa726ea4ec4adb8abb0b11014e0298aa683f709a41814053864e2bfcbd985690fb25a9c2028409060a0bfc3f9857900a609a44178c1c80a70c9c17f8245108a16c4556853900a60994abf85a31389014e27989bd251100a6078937501e20e4cbd9810f01ce04b47de80570ad23efc13c826b04ee097c7e48fb91d063eec3b780530052138c7e283932f661f642c396a7083615a408780e713c2089c32b951f06da48340fd8fbd24ee09ac4bb951d08c21a3a113c56901ce3efc096c36d0cad03c61c982a1072603c404982b5025a089c193896b105220b4107825911460c5c36386a90d8a290c5e542598ec21d241788a8b0ce504b61c982b5025a089e04982d5044e1582096c393018e0cb43ed8439266203c48d083512e2e2bec0ff825904e209cc1818c1d05c216dc7a3884b0d020004a50812d0ec90d4615a8351018e4cc48d0832d0ad23efc87280f701e643f4b578e9e86a30d44196896b01ce4d54b57957e86a30ad42b4817485430ad4534402980524f8cb94428b87323eca0bac0c70d823cb2078c39301e2053c1a580bd0ac2089c4048175062e19c42c488ad0fb61bec3e34227901205d40f3c313057d05d60f0897911ea2992078c42f06623f5a060c1e705fd015e02b80f101821b8406b8561029e0f3c049818b07260fb48c484a71f7d053e04982d4818305d402b85930726024c06082d50726089c0a788310db602b445887c4829f19c41c9822703c225ec484897911ea10fc1e782a10f8a048c11f8739014a19e435487d91b5a053c1c642278316024c405868f0ce61ba421181cb157202b409181db121e244c193895d14e211ec0638857154d0306060832d06a1030604982d501260f3c1138323146617d44bc88f512b63d1c763937510ae1b643ef801b0181089e0c592a882eb015c2c9839306160d9416f835106260a2c113877702ea211a145c0930eea149c0bac175042d089e21f87db08720a2c10d83c90f7a17f40bac22702ea07fa145c337087e1f6c21c8217059a0a2c2fe43518fb610e4049880b0ec219cc37483c5066e0d442ec84450792086c166828b8516257c8cd847a87930cdc1e2842508062cec462435186a2085c3a4821b10cd0d9609b82df8ac20a4618b8588841f1ba418b870281e3015c2c9839301e21f6cab6818b012622bc1f6832d21ca03cc0778e9f1e5a00dc0ff820f0eea05d4293420f831607fc04983ed115e03cc74f80ef1e5a00dc06686570dea05d410283ff11a20c4c2fe40f180ae164c0c5839306ca0c2c1078093115e0fb414880f1029640d400d83c88523062c457809307da382c707830b071a01f474f832704c24354148868f0e061b6c44a8a330b32118416f8a388523062c457809307da383c28e880b0ce61ba42ec8445066e109c09182908a3b062c457809307da382c70782d51466147441880ad0f89147651482a10bf90e363348725071a2074150851c81e30e4c0788e9f01da03d479690fd0b62031a078c393097a175406687a304da098488090c121aa1d143b78797145a27a488292e1106637a407890f9091e031a1e4c6e90cba1bdc458823e841f0d9418595bb10ae0f240668093041d0ffe17880d50bb1083e2b495a303160fb41ff8395041e21f499d866323d90ffeaf786f507fe1b9c10243c98d8e1d843bb88a3083e568c049811d15921dd21b2c18b06ca1b1c3b0877707920c5c04992a886cb0d940ff482d90160c5c36d4365819a062c1b2810f012615a49544829818e3cac360d3730cce1aa21b2c6f52fad0a460e580ad051a245a02bc0930726164c42c84e71e8e2bac42b86c100ae23243de87750423390423d405787262164273832f08da0f0457586c115e23d1c42b97b314be5bdc3ed859308b21ddc414882d10621f74423844f00ae02bc091842504222454489833511e626944ae96df06ca0a4410d82cf0186194c011871d2bc6374442689cb1259224e363815b1795216642c85931126056c338489387265eccb7b889290b30e4cbd981d9018e062c5698829105a1b6c42c80570d9a048c2128915122623cc4d2895d0ca6578c53a87b51282211cbdb846d0df6215c1e0814b06ca0aa478b4ad383b20e4cbd98ad30e061aa402b93730d9a245448989a512ba11ec42b97b70f6a578c3624ad385aa109c1c997b303b2199c063842f03160cdc1e2812303b6244c4ae836310ae22e436c8af891271b1c3de87750eee1edc449828d061e02c4211956d2b76) (ReplayFast.packedGroup 6 0xe3e9368116851714bc1458fb7071e4002145c391051514be7d78fec842319b4038417d8246111c0aa82110d2e05f2108c3d304221894444852e8deb09f47df928b113a3f3a0e7c8bb039e22d2372d58d07291b7644190a90c3e494200ac01513e11b6e9199227214a192c30c852107291b1e08b868501d11b1685192230c3248c22edc5db17d90bd617a86c5100e579c77880ed1f391b16779902301da3e7a17aca9b101a206481380ed1f4107f628c824b0b5e37b20afc6f1150101f603e807080b71b1408b815b0daa2d6c0af858705ea2ed4a79805b14422e9c38885630b2a01c434181fc85eb057c2cd8ba683fb2ba45d6415f8d8a0e240ad8b5b10de045c9368b6b0daa10b4a7a81d125aa14848c4959f2abe0dbc5da8ba70ac6060c18c80d302be07f48478fb516f20bd44b246c5ae822e3a361d2cd00e119d69b986748d5324ec9b98c6c80eb1e3c03a86f125d91a7e0198b948d1b0b243f242d985b2439233cc749062e1aa233ac8e1194d19a618b97828cbb00f4277421d80ca5b649d98180832f071c0c38116832306440cb821c878b005c0a341bf837e0f122ebc8c119b117163ca8070847717142eb823a8bd7576c987419d8bd62fba0c8c19d142e06440ca8e8c8c53217cae746278aea055c39646239182284c62445eb824a35b20cbc18f032e064c74745d7904a20422e2d0ef102e4492277d42d09de126a2d5c6d3012505ceab681728b43168441189488b43424c40690908b271d6c9b442ffa5d6514c17f44a3894601c22b6c4511c6515ae3318ac282f711549868aad0e6a0e1c0bd451d8316175a28dc981062e2cb228bc7f50f3657da279d35f024653821bfc6f324cd092e28d85c500e105a61f1816880774b44193880300a6114c04995df0b12092c3ec837f0b622aec03882030d2647942b58a1b134e00ea125c6c10b3a072c2db824b1e65120e28b873700e1108e311807086cb120c03843638c521a7c3134337813e1c4a186c67500e1076e2d0970880e3076c0388d52847743ac40790f282e74b8c0a5407188460d64211836500e254849ba81730b724f3a038c07117ee0cdc626842325aa1ed411d8c9b084e02b4ae386550d2e456c49e423b88460d8c19b830d00e22fdc279823b097215b49ba8c951ae631e2279c4f306c601c45fb851d0ada048c687456d866e01c45fb96fb0972336ca978c908a73048c4d9451d82e6108c96a87b50de24f3c2a3932b11ce0722279c30d17390d8e1b18365866e0c340388bf706ca360c09288fd2df6326c9ba8d7886cb01c45fb811717364dd47228b5e86c714f428e8364866f108c19b835918990cde211852110ae244c4dc890f24ee0c340388bf7066e4d4c5ce8d831346049436585e70d3e4d241b14337866e343a23dc31505b50d8e29e8d2e866f05cc21186f100e22fdc212891312ba0c3429c8d2f066e0f1c45684f30ada11ec1b18b9b023a19dc9e785c922d64bc22b6c56d084513ce697830d00e213cc5fb4539abbe313428e8423061a244c4dc890f24ee01c45fb8d83173a1a3434f842f2d22239ca8d451d9362108a279c1170ada11ea222c0af1745108e1c984039006014c1ffd58b07250fd6b3b8dfc861b0fd415a839281132504a92407180e25d04044407180e20c343e18364869f567c326430d87260224bd980708113076c038897523123542038c1db1aa60c34038842d2aea0d3c36a899514761c44aaf856301121a421a7c15b189a10b4186846b089634bc21e94f5023a1b540b98d812a5626c4377811713462b9a038c0711b110c360ed872507260cc40ed8725085a01c4a8d805280e301c440186d502e616e4aaf41db91820c340ed853902e633746c48441062616cc1a78bf72a42255464d96f90cfe02b468787c517390d3e18691891b110c3622c8539069e2fdc1f9811707aa076c66e8d7907fe326c20f80b1061a25f44a1836d93f255b21a7cd790a720d3ca908d88869f1ce448a88f3015e076c66e97930e3a36020edc34f1af2076c221840306da161c6c0831701625af21b6c5390da6557c0b9434f8a721b4c0b988c100b636220edc53902e6313422a95cd173a100c18b86d3121a2fdc4608d8907aa076c687843511761ed412e96f91af1097673483f904b9076e056831702e6107c29c81230f8a1b0c0ed836d1b0624541a793cf11e6380a201d5a10a72548464d43ff8a725484ad041ed87fe226c44281ec87ff0ffc92e888f249d0ffe44688a524ad0fd6ac884e906c90e86316869085b716943a1423b823a53d411d41739b0a0ffc5ce817317ee0b6c6a9840308420e8454981db1af24dd40568c9a8743111468784030a72108c6268663122624241fa83a102a62c046974445880614e43698421086a4d4c45c8d8310ae1b2cb7097088807048c092840288472a244c981230807360c9a98d0e85b705cc5fb8d8507fe2e7433185390806343c091842507a60b6c62681572e8a2b0c1fb890712b6274429044038a7a0d921ffc40307fd0b6e16d8538880756441b243ff82e62fdc29c8d5308420d94a8c8c4d088625d46c495211b02326cb5b96a3062e35e493b96f912ee4dec687417386ca05ccba08d5282e714e46c2843b02e631341ff80a717390ffe5598a88879f4dcc5fd80ad193d0f263c48f1a878b280408b40eb81d616ac10e43c38d6a1c32094c01b0dba))) (q (ReplayFast.packedGroup 6 0x16cc06380e72afd01fe74e96531839017eb1d824f027a0c1c124883500fd0166001830b00be0fa402c808115060894a4f8231156d017e185800300621a141f9867f072a017c412808187c6090cafd87570efe1df4284405f81020c6c02f40819a42176c3a089dd1ad5017e18a8a8f197a1d0428d4059806219fc41240318726200c00180310ad2016402ec3e300a5016618585331d3e083407f80f321fa3efc4f190f9098a137487d92c7220101367508ea909863a8a018c003009a0e4c049810f061615a40188052809b0c6418d868e80630f8c12195fb041a09fc3cf9684804f55bcabf4003800600c42b48026806315a433d8613037606c40db818b20ce40d4014810d0712013402c88770c6a21d487d839300be0b0c0b0910311fe240c98f89392812435412d90c10062374202cc08701020c2c4eb83bb021e0e4c12d84390fb62c1c1664029812602f40ff89f3063600a2013c1bb036e40d40d89067021a000c049818b072a009c34585d5077a43ec02c910104ea430409593f5220d016626190f927ce441c09590c126424ac48f240278002187ca4b8003037615a487d4003810e02040dd81b1036e0c2c342867f07e60e5419780270e0e1c1405c834d14c2016400180ef1f8651bc14f97428007033c134829f04ea435c81c906b21f63cc4862805d021a030c0488002819f033cb9d8f2c819f030cb3b809b0eda0004067975d0d7d033e44890fa80b30c2c53084c30a6a03bc02c8f3720e2030cb3b861f01361db4000405981de09a413a80591e3a418c83080c7053a15ea02cc4a50c3e000425a805922064354bfa90c080b303bc02c80cf20825fd481840cf821a033a02cd0cd1e4e42f422f881f018e0a7402c40cf8006370c04880cf124e59444ef93251e5114d62618fab1f4a3efc7e4826904ea3eec7dc89cf250e370a1a6c0b9065e009c33f83950d0a06ec0d8865103fe16cc785834d098614d47d58fc90c3e1bd43bf80008a6b128c18585e50636316429a8d9f1422305469c45e5894627b46ae8c41182a170c41b85e4869b16cc18590fb1f86117c1a689ec8173020419780270e0a1c1c33f839507e61a1404381bb036202e478588490946442c7e1855501de3cc2424c707109203bc4268fc090931c1c424884da7ce587c45a48498b6643e4797845f0ab2358c40f911281730c2c5308a551f8241a40778f2f018659dc04d86bf1416561c5584027865e0c2c9aa83f30d0a02e4013423b8b2a128c88b40b98da6548438781ab018d009e185832f0cfe0fcc34281b1036e01e40ff88491506009c05c8439104a1ff452395472bb64a2c11d85db1b3631a43818da8804f2a0c185935507e6021c04080212ca2009ca4682c9141e528c4234027861610e43f18027059a283c5264849861619fc0dd81b1069b3054412432f865e07fc0d8867f01ce0c2c412834d1e92275a197c1ff036206ec33f80e70616207408dc34d13ae046c72a41ff83fe0cbca8c8849109a1a2433f80492f8e211a408c4a31022357242cc859099a130490c4859a4a2130c9094849909a212419795190de607fc33f96a5089e211a426ca25065d2126197830b08da2124a8c81ff108d212633f92d6908f21f4598800106262602418cea701f23cd219bc6cf0b9254b419b86be8a372fb418a8bcc865f07fc28d82bf06260cbc2b0451b83fe232c08741ff83fe146c1c9482d9d461854753451b88aa573428d88492a3207fc412c39510fa00044c0831b104721cc6a5451b8616549422a95cd2a32146a0ffc1ff08aa5734a8c82b5103b548428dc87d0a3600020ffd7ed02d207fa40bc8172222131488d481789a21374885481186ca35522a4c5490a5512ae9fc84aa901f099c0cb480d8de24caa25ec9df13ce12f2405c0e701ca01acbe34809a2760eea3ffc00509391f7e4608d5a8f87329c3dec59d118254846cd4193a20a3ab40c990748f5f3bd491f84cb245d1bde501930e8db71bdc36d47978b6a2af2399c01f2ec61cca3cac42702030344080908711da1a5c8ad478f883e2c8a26dd3f909b51dde2d7934a8edf212c58b476588564db23adc7110b7e140c35989d28def1bdc53792568e9b525c43e80148e6f1cdc88d912d098244423a5c4a322311cde39b84cd09b2442a39bd1190986443a392c6ad132e53942ef4713a25a18648384703815e034c2c7810311da23bc93b88f50df729e4b0346f9807a126436790c88d5f1324261920a87871abc1e146f78c2e185485d46dda35a46c426091bc8d8f46ac26691a885830b048fc44bd897a1e5a255c4bd0955136e25e938080e3136c03844dd89ba01c226cc4d900e1167e2cf80708b2b1654038466b8cd601c22d4c5a900e1135e26b807089ab135403844e189c201c2330c66100e1197e32f807089a3134403844cf899e01c2266c4cd00e1132e26580708993132403844c7898e01c2262c4c500e1130e26180708983130403844bf897e01c2252c4a500e11396272807089c7138c03844df89be01c220ec6ef154908d620e82348d8b1b7436242ffa61a0bfa17bc32705ed1af639c8a408d430c3c471413d87d204f2336c28f155d147628e8aa88a0b1414363437d88520df219cc6bd067118a636c862888df0cb423745ab8b561d32312c989012516161938a588b03027c568452f80222c52269c4d300e10e462c286a10b01) (q (ReplayFast.packedGroup 6 0x492a168c4fb00690b36395871f2f32073a165c8231b690ace2688ea4850f128c6b2424f8e42124c295405f80be3a92118c125024e2ee210dcea7099a3a8a08dcea902363a9a01ac0350436444425f911a84371354264910a83cb43ec87c84c32201053e484856a8227048c0a740df894619841b140dd80fa069206ad1e1239e130c8eb4035a22e44342619124801703541588b5b174e037401a8229172e002c22986df03ca2d44066811711824dd45da8b6b0b660c5c0568a05020a1a6c34b86cb11da2eb44d593cf0afe128c5d740dd84522e5c14382b116b6002c22986df03ca2d4437980dd022d00d61588b5b0016114c36f81e516a21bcc08b8035174e166c5da80ddadf21e5c7298aa702262e145d7865110ae27ba01ac595174d002e36f811700162ed42d982b106fe2d6a005c2b116b608c436f800b121a2d42005c229172e108418d8b8f087e002c1e58460801708a45cb842101aa0ac45ad8231174e166c18d80df01ba11545c780cd03a6045c4bc897d12b623cc08280a5015a2dac01a828f0fc64ac421c833505a20b4c42b821b00160f2c127423184620acc5da42318dbe045c2d982cb01aa08a4a9096f9231208c45b58ba7274a0fb45a880ad0b2a4ec47b842cb84522e5c36f82b116b61bcc08b82cb2a425be48c48b6b02262e145a889db17590b2e5da86df022e16bc5d38a770ffa166c89440d58dbe0ac45ad86f3022e1b4438785b3176a0ac45ad86df25a62de44018ba714ee1ff406a8fcc85630ac412c8b6a856708a452d42b1974e08a45cb84432d4649dc4bb8e4d04620a1e4608bb4846308a45cb81172df20f445c24229822e2e9c12c8b6b04522d6cbd982311769097e30795c6849f0d845c242318dbe016c5a88427015a0c64b6189fd07f2206c477422986b21b7a10bc2a7051e1f8c21c86d70681083e75d84c5235507fe26784c11d6d079e36e86c7098613648d741cb880a50da098d0231042405a01dc01b0b6d00be0a7801b005e04c4057803b0b1e43ac7998175865a031a01dc01b005e04c401d81170d7a23d44bc82f103c2194c1f1856902e900ee04980af031600ea098c093015e024408b814f0077048c098903b07ea3cca017c7490452024c37e884f0e92072c08b802f053a199c15880c70f8a1edc01d8a7a82eb59f40ba41cb8ad21d2404982a12bf2188422086fd084211844bc82b3005d04c62c783e6805f1f0c3a4401b803616d42d888030f4600bc1078131018e1b0402985690712072c08b88291e6e05d4419883904ee097c79d8f391ce63ca43b4873f00f612f412041cb8b6a200c2d8802f041e04c4029856907c605d2098c5b50b6200bc10785610ad255b43da8131057e16242af80b10b3904c6401805308a20c9cab6882b075d00c61798468805f07fc21c85b5005e04c401881cb0156024c5358ec683971c7c390880082630cb4b47828f054e20ac36b80df068100be19685b114be1e8c00d85b5006220ac098828f054e00bc1ce86d706a104c6073812d1f7900c619687a32df9006e185801b0f4620fc3ed85b50b121e8c0ff801b0b6216d41858031042e19e40878093016221fcae1967f039500c6185883f0f6a0244098810f0486570c049803b27be00c2098c30f0122045c1858231029e079c2f08621024604c425c423187be090c2b642298f7a19e210bc30b2a7d006e00d820f8b6a100a0f3c15b03e617f41878892803720ac2d885b50122045c0ff81e70fea1fcc1fd80930122045c1858a612ada15e40a5801b041e40d41478217087208a41ce41e78b6a079c2da856083ff16d415040338d3e00cc18c8b5c835b11441479558827b37ec098d4e7088904ae03e8ea481f34b1c417830281e703e4079812b00e204c49638f06825703e47438f7d258e04aa098c0f900e2133c7bc412b898a3e1208dc4d91d4104361658405144d0306528828f0181033e32f83948187030c803900f0986406a061c0c32006136480840c38982133480440b99d46130475040a7814e3e547c384c11efd029e0538f7d09863e12053c4cd09b23de2048c8cb00530e4c401805300520f8c0ff8003250a0c2c087839301220c4c21c87db0ad24d5c87f8fbf01e63a7c046866b1d8e1b643e9409190061d842ec80d100a610e43ed928507c615a49ab8fbe80530e4c18280290ad2024c05e8003061604c494283e3012205d4b538aa70812217c43282e110fd00a62b481ff0126029c01487610fae1ba4ba38d7307ee243c93b960705e100a60148393062e000c1859285252a1624048c28f01220a9a053c093017a000c185867306360c5c1c98bcb051e014c71892850dae024621c87db0681000e00186890d02016433880030d12024c16a80030d121a1c340805911960e540ff809107261d0463095f906d21f72048c0930a4e024418985fd0e821f4a048c6730e821f5a02cc0a70ac5000e46580028063156c141400380060164018867f103901fe133807e810f026c2a4407f84e6457a02fd12509ba4432001c0310cfe1a14001830b07c6017c143828922765234026c8170099017e02c803107e6000c0ff830b00be021c03f80312a420162043c79f07c6090c13f80872a4208ca043c041004d017e3cd83e30cfe0fcc0ff830b00be021c08d8ab5048606b4a23827f145e21fc718882f1689021e185807e81032c2c312407f80fe) (ReplayFast.packedGroup 6 0x55c32b402f8ce20e4c09482a3005d014e03e92808053024c01485690726200c029832d00ba4392029c0b5016e1d8405e8671005215a41c988030d1e02b402983e321ca3cb419396532a0e176205bc393100602da06bc4e5236102d605e80f10ce200a42b48393016a11844bc830507c64394193832d044d02de0b48052816b22fc0b488b081330c9c1218b410d61016eaba801c809f02d4ab686e1085a22e4ad192d12bd2035c19883930352013c1a787cf0ab202dc37887110c065d0404c846300b60d5c2d58861049a1a442cb966480b7568c06b8331072606a4370842d117255b4968804f0ab21c4430185c7016a02dcba08099089a25040ad80e708c610f41a786f103061944371805b023a57bc09a887d25fe04c42ba816f15ce352a098c7fd01ce03665228fcc8133568c370842d11720dbc30181d10d2a10644388290809f10b4ab980d706620e4c0d495a325a202d4bc786e1085a397404c956d2f325574b9b84a700b60c2c05288b902b611640e8836f02fe33d420c843d089a118c97f8941009e5c840ae80d902de064c13d811f148a04c20b7c575051626120aec393142a1c444c386e30b0e15d4068920c809f013c301856302674bb400a40d7885a11ac225830525a255b42a7815b085a11ac22680e7089610f423697130dc222e4ad187590352016c06b86032e6204cc0ae40d78352056c216846b089a112c05a86e11172568caf492d1142a1c44378959f0ac6060cb9b887d02de4c4400a40b5aada1b8421688b90eb2056c06b84e70fc61f44a6e94f506d6045ca97936f0a6602d423692dd2e2610f4225880b0a9e057450a95230e221bc42b1818302df21f400a84f709ea4ba20aec7fd078204740e886510c060574a18972d26b61b8c38286f10ac6307413e816f0c4e35f42ba416f82de2b5446e90b882df0b2c24385a0821f462421d880300a64b4437081d1094e397404c810f058655b2087c0930ad2043c2b0812d0cae05bc2cc8a9e85871f54228933505860b841fe43dd8b2a255a1b3c07d1c710c4e9608632858b10e4aa388bb11aa212c16242df87c60fec0b142d587565a820b1c17702c61e920ded407037908de27084c709a63b320bbc3fb259502461f184e9012208dc1c9409189d205c433d81772602192ca96887510ee1aac04882d5085e15a40e2826121c905de27481710ace0eec43a88770cf605dca9686ab05ab22ec161839282ef05c433d817703890a86376929883eb034c0d08c09195a161c01d80791b1e1b34bd3891511e6042418b8d6483434dcc64e80ad17f100ee198803b03ea03342a081a1054220ac96a42a1a9f20c0c204826506cd06860d0803b0b660a8406381f5019a0cc4abf42a183ea54bc2a041f5866207d4a9f82d483eb006c01d85b3056a045c03e844702aa07d448f890905410b560d0801b007616cc15a811700fa2f9469a87031a75068600d803b0b660ad408b807d066207cc21694dd29ea53cc236846b023a039c1e0843d0896150474181a12dc605540ab83e50b8e26c46a242bf831a3c9201dd7b300750a860aa830d2d9d0a763698556853701f459e425b8dde05547f49348821b0c0c12d810c852741ac83884c320d108d603084da80ff0c7c03f41698726562c0b4420383160a7455c4169846a0e4c2b485610526162416f81690f6a1f642ce80b104ba157c33882bf087617742c2416985260b7c2c4816901260b540c583932ada19c455c832704050a4e14983930fb6080c5678670840705a42b0809305aa29ec15f83130bea25e447a818b072608d422981d90f8a299405295df1b5a0e541f3830d04050a4e1c982350db222f448282932d1d080e10186930e9505a611a86d901ae0e4c9a98569001615842c482df053619c40b48a7b044e2c4a14dd30b0179089e11382d485230f7414d4235846a0e4a11bd457025108d61ff812981260b542b085370dbe1f1c1508537012604a409382350296577c1ca8659046d08d63e3812723121b8421d80d7117255b442b87b5052208d44d485890b3a1b2405895e307cd14de1828561012602f429b8569122219c229bc1690253024c29b80f10ce215a409480910ac222fc230897712f249dc47a85492d4616b46b9865a8a9331846b98774825303c433881290ac2195c2a481df0d961f1a2a4c90f24ee5a8c1f34537817a14d6ad1973120b50fa68d58799235d0dfe1bf83e8839b1b5437981cc8a671d74346452786ee5312089c1130ce1146e99896770301115e33484568a1309ec1348300897b1b449b844b587f61e92252c5a90b3e366a157c537055e329a145c0d105150ebe1d7910c892746748e791d704f6131476140b9817201c4267910a88d306c4220c01f22f910fe21f92031d9e133c8fb443f887e01c4262921a887f3b5c2608ee287d30fa490343fb8f3e1d4c3a88ddd07250fde6ee85bc841f083c8d743f38c7e54521f4d21f098a3b9a1d7cea5098a445a1cecea10996442a1bfc37f097e132c76a437fa3fa135c76e43619632181c127c71f049e003c987435f9d4213547544351a20209dc754434d89ae44421a0c1570dda198c29c812307a615ac1af83f7120e2214b9f433587aa1e3a197c8c118910c3e42b862483db1efc0f64307877a2022178ceab2226131488e42d385a63bb476a84d91de10b4e169920f09ca4852169c4dd00e2))))) (q (q (q (ReplayFast.packedGroup 6 0xfa475d8dbf099a3ae42d8d30f0f3201cc110863f27d50fa60ae84e509a239241f491af044218fc37b45af81e222ea2d6c7d910822a9a2d0cda31812345c1a0800a8b3b288c08b45998b9a1a422cbc0072b8116162c2859709aa12fc9174597a3fe132490b458b9e3e3c8c25f8f208aa3287c56585508b1317a40038a068b0b48fc35792208917074c135820700de437c22a848b291115ee8de8ebb09a246ba2b6ceef24a213449144569803e4d82038c071023511f600f81be85830b0423e86150c2e427a23ec47d213501c689680712221086e10d84e509a24462155c2ab059e329a21fc22102ba292a11bc43f046e10fc2b48ed1097e3b622b5c83b017d15a621f84cb09ae47e22b0c22102de156a2afcfc11f8e13647e4455b81c204a210ac21505c226ba1eec6ef07b907c60f8855991820c6464741f183e2155e64680ad17d9153e2a788a92d81153e7ca88a71ee515262cd8d9a8a8735941e88d168a8303840eb92b48a6f11144cf89a924ee246437d4533844212d40bb86448a5308842f942c5a89a1462011c2c50045148ea9e8022853b0a7401144bd897a008a0e6c1cd0045148697280228a333774011450d8eb6008a282cf0b004513c63928022835306a401144ef8db6008a274c5df0045139e3bb802289b71be401144c5901a008a257c80b004501d603a8022894f1414011435b86b6008a10ec21d0045123632e802287470e8c0114489aa8e008a1e1c3c3004511e62a1802282bf057c011438d871a008a239c4790045118e555802280af015c011435986b2008a21ed55f004510de2748022885b17e40114423939a008a20cc5bf00451036a958022837306e4011413b8276008a04ac0950045100e30d80228803193401143ff921a008a1fecfeb00450806100802287cf28540114393957a008a006c00d00450e3ea74802287174b4c0114371a29a008a1b7c40100450daea7a8022869f5f1c01143378a42008a18ed7d500450c168f5802285ff399401142fba876008a164d64d00450b0e96a8022854753740114291a6f2008a145d523004509ce35b802284e35464011426ba936008a126d3cf004509269e08022841308240114247a77a008a113d2e7004508863788022841f1c1401141ff8cee008a0fec6850045064e341802282df19fc01141698cfa008a0aec6cf004504e63448022826f1bcc01141358b66008a098c5af004504b6387802282531c3401141138e12008a087c707004503ee36a802281e31b4c01140e18da2008a05fc711004502f601186d10efa1f3205cc71f093902d64d8802281431afc2f880a080a7014c042d5210045014e0118053048a0c7c121896f2a5e0dac21b828f06e2074427c83ed010a02d405e86b908320bec33285d1017102f601183712a5e0c7c05a80530486091c122896f086e1b5405e8cf5117102f6011836b07da13e421b86d52e46008c05c86f10c92193c33e808f149102161b58053048a25bc21b828f081a0e2c04240b9817a0e5205bc07d1d3d02d61b5838e8127130c8504085804610dca9c40538046014c1b583710172038404980852dca0444ad140938046260c1b586770cfa024c0474085804602fc070836b010a1d1c4b685de810b008c4c18085016e4ea427884ad016902de01186f106d61b5405b40e180460daca9783ed09f202fc08b952106e20e5418f80bd90fa060c05e9099234e162c18d88dc817b060c4c082cb090e0c6c84640b980460dac029952f07da10dc36a831f04fe4e44164956c816b008c1b586d50de212bc05a80b7935a17a44b940b580461bc436a81d10fc2172431495eb0d7e0854294825481270044b9040538dae0dac153850d2e42008c36b896f054e5a3c05f831f086e54840e8828f08a24cd402982ff1e920eec05a831d0046548421b86d500c6395c049939124c216e4164868303fa295a05ac2730efa04e2049c023090611cc277408b8a32108a02ec9290045014e01186f10cee0cda017c20f005e07fc8d4404581723a9c88c84c5221d00be10781ff00e23ae2011c3930806008c05b8393026e043a014c28905060fb412182492741008e01480b701261b7c1c9867101e2044c01783ed00460114029805d011651dc153832d183a006c03e812d1d05022eb9c957f0b0e006c185827904d620e4419807d129a3aa474d891b1d5a02bc110405d8052024c01183930dbe02dc089802f09120112029c0290126008c1c986df016e044c0178045028e4dac1c980290dbe02dc089802f0126008c022852f287e006c13b935528ee1c641fa4045808a01f4745827d04ee4dfc047903f20663e9403480ef01ee40e478a903b098628d42aa9036808b006c81d80451d16021413b903301fa03dc78a91a11f49011607a80fb01fe3e9478a9033065a4ec2011c0290dbe044c33880b7072604a42ea8007000a0114011801b011640ec74580f501fe3e94029903280470e4c09485d500521b7c05b8671005e01140118005022601f4745827104fa09dcb71803d205e40fc8198f15206e1d145638522808b008c01f8039008e011402e801b00fa39cc7508e9b015e02b43a7848d1989017601c803f000a001cb9c8e9d00a70c9c070402f80521b7c0898569072640d4017803f00723cb474f807d01f6006c87e402f8052024c05b85690dbe044c81a852f2786419c029802f072a) (q (ReplayFast.packedGroup 6 0x400184c4833f04e400e804d02c220ec0cf800321cd067e09c801d02c204d40b78395009a20ec0fe85cd0946067a0b0c161075d067e00190e8803b06c400e823b02de13ec0fe81350a0e06ecabc839500b204e4042819f0a321484aed94470cea0ed20cfc1352af220d441c81e5114e444488d819f10210ee67978f3109863cda1dac00108163cc21b7c87d0f0a21e442983b4868f04d44b1836e847705bc00e813500b206ae04280c6803b05bc09c81fd01e204b427d81ab0ee20074040879b00690076078813903fa04b40d5877102de13ec00e827b00690076078813903fa04b40d5877102de13ec0dd9579036208ec00e8347108a210c26b88b306e50d1e9fa82690ace122200ec0f1077628dc45d88b90faa576c435834707721144134801c847705bc1ca813910fa08ec00044d781aa22742c244d5827205bc30397b100bd08ee11d8b3e869b06ac09640818102148202ac0f1069a10bc198957500a90d7e07d843c85bb0acc6d485a51b1e0ace2c7854884470b2c00041d78446132c271911a80bf017c16e835e83ab445c1599124818b26d40628a1e8043075c0e881d50b3a4b6c01044c58b22419225ece1d1c26130c26e8e1709f636f224bc27b04d22a74181448191ba350c0aa8c6288e704dc527440d9d82187c765440b8c3e128c2e6906887e7414482684bf209d0e762ca859f1b1d010e0218047143d0e668359071099241b214fc069053e44ec53e438d88da09842b39572870f128c03e8ea286ff01b4071436186c255bc24c4361aade4684071954909790d36bd98aeb018d0bc62b18c1285bb017c271834c85a747d402641f982ba07444a889b50d7e010c0fc424f8662210a111cea909923a8a109c4a30341042e10785ed0bfe05748b585191172587c20580072b821afa06ac10b01a905861ce84bf09ae3a8a085c10b097e13548ec410ba3a613248e640f596421222012c0e10259006607a802500320dfc0b080e901c25df4021810a82c3006475581610996133c91b802506fe17fc28c4161804a4472085d69d025903d600c802501ea3b7477384c91de103d607a84e3099648aa07ad23b09a2487a00cc0251d56006488e84d1226d006601282f11d56009400c911d099e44ba00cc7552c0a083c08780f5031605bc0fe84a7026a151425a80190d7d03d6a03820f0eaa581427f8009000a03d425380e9143a231c2ec81ff030a09e4133801f074a0a442c093a481eb043c10787552c0a04d451f85b7096903b6087820f0d7e176416e8723092d00b6b178518804b0094240802d05a603b477891f5111a44fa076c4dd226d00b6bd882210f020e1c98c9605123602d40168129081a18ac0968051896a00b4002800f0d7e04d429587b125824cc44da899d0b8d00b607d80e126610096085802d01da093c0289301232e58140b08607199647d4858913f0732084c49a8937263e240407a8613044218ac0ff93db0aba523482e8f9d22fe4c24012873d0e3e088c987834b0b8d03d60b096050bea48ec86f80f520410586980919701c2581492584e1247615140b0913f06c25254372861921610d86b02861304421afc31e90b10732084c49b890127b6222482e944d24b1014612780510215093e01692150f02042c2ee802d242a1e041c3900b01da03d4903410bac0a444c05cc799044202e41c68007000a4c3c54a871f092e17cc23940ed805a3b5477887550f0201444c6849a80a303843aa96052f624c641108005093a07fc2628545022500b6b0280511daa00b477684df1dce03b477d944d1d22093c070854502c24c0489f8eb30216184c11086bf0c7a181474c424f8ebe0dd424d8007000a1e6454a852882c303842a283f282171b94a4a86191d3103b6016889f1dd900b60768637005a51fc50e85f8805b03b40ff948d1d621d1431b8e990c6a44fc31582212c0a157473f9301005a3acc1098935263e088c1a588871df650042f540ed8bfa17fc3078efa80a3444c03e805081730d84467405189c61394028923701721e6486f8555203a03b47cb40b989ca138c02892372c0a088405c815d0b921afc2a2824f0936001c0028a9481731c6c98091930b463e5c11086132c0a03842a286bf0c7e18f489f90ab0732084c49b890127b603b482c901d008e02e41c3405189c658142fc85f50c0e185c30981ff0c6a18dca46913f214e431cbcb930100a21d148c78399042624d449b931f1202088c9ed81610696415c0858a668c2f58142fc85f50bfa17fc922860fa3ea3d422fed3110bfa12ca303c16f03fa0b2498885fd8e3e1ffa2fcc11703fa05bc39d45f5821e083c2a285d90d7e18ac2f4d31109660044bad45078a0e29522f2c8592451165e2cb961e8bc303c437245df8bbe3b842668ef68bbf133c27292308bbb04d425a40ab8156545a2edc5c92f1915ee7c68f7d097e3e12260cf8309823dea06bc0d70af517660ae820f143104660d8862f0232087225bd301096e0a0a2e6cd8f06ca36822dfc0f102a116d62da903e8b7b3f0c2618fc8833f117c8774195833e133c0cd819509ca476482a93172145035e2de84cf01ad16f675c84cd1d7916de39581ce8b6b40e426190368237083c0878007000a14ac72f86be80e3046c03884dd09ca443a2d9c781096916c635d85ef14190fa60ae83e91c963af48de84cf0b6246c21f4c15d0902) (ReplayFast.packedGroup 6 0x10e013802d003601a401d802d004e010c049801d026a256405380e326d65aac04e845106020ea40cb40a7808600ec01680270126256409a801b0606178c407808a8127006c41787f50c62022a021c02d026a06fa01bc02d026a00dc0df801d006e55bc0028027005a00ec09a81170036061c715804300d320ec03840438036178c181882f011500deab78005000e00ec09a801d041e043c021803727b218bc228804b052e1afc0e88e5f14be031a025c327007500de01b956f005a00ec00e8135022e03ac025832714fd012eab78005004e00b401d8135003600741f68327037208ac02585e3018e013441a94de808700dcab78027005a00ec00e8135022e006c348801f01d60c9c57f8a7f07da4c2c11583430096031c17994de806f55bc003802d0076007409a8117006e083c0878043003e1efc43e88cd08a20c9c17b829710a21afa021c10f041e007409a81170c5a18e407588cd0d7e14ac99787310e521ec443d845107560c2201bd56f004e00b401d801d026a045c00d8037008606449ec83b30c86022cb08883b0605010eab78005004e00b401d801d00860eb49ec4043826a006c0eb86b90c76173c0459611106a20ec15a830305aa24ca01bc02d003a04d423e4027804e00dc021822107f9010e013803707fa00b4013839500d2006c00e8135022e198401b80432966126c38f803b08061ad4193883107d101a600d801d026a045c330803b03d2014c01b804311020c9ca504037826a006c201820f28fe17b40fc4027805a04d400d80270f6a20e4a1684a90392001c01b95c10bb100de02380050012007409a8117003606fc0c3801f02fe0eb423c80b902bd009e00d8135005a00ec193803728b2009ca59403780760c9c00d802d003a04d499081170ef60a2414184b704860914bb080692c5e51fc1f6883f070a0bf401b4069843644b40ca8ea8806f00ec193801d005a04d41f682f9018e55fa016c13500d200dc049882b005a024c4158069006e043c00e801b007604d406180a726620e6c336899d00a5029e03480930076007400d8327153a030c12281cb0f0e04d406081ef014d030e049882b00d200dc087803b003a006c54e83270f0e04d4047943f2dc62a340f580a7868e07d4154409380d200dc087803b003a006c54e83270f0e04d408b83032b8620fc13280672c3a50fcb7181eb021a079429283b880d3007400d803b026a584424b40378076007400d8a9d064e1e1c09a8037007a0afc24d808f072a1d7c3df806509de000444386c4806f00ec00e801b153a0c9c3c38135022e030c0f38069072a198401b808f00ca024c0d6839b014d024e43e84c10d8a0b042438092806f006c00e803b064e2a743c381e7018600dc05340698076007400d8327153a1e1c0f380c300d25b8c053c0ef014d01a600d83270f0e09140328303039613c41b9864a807701a401d8275010a306a034c069009e00ec6248a45026a006c00e811700fa161c083806911e2242418683d51566069a01dc01b003a04d408b807d00d2161c01d816b148a021447b96cb020e35946c78ceb195a23bc058841f127e0db213ac03b05fd01a652280e7003a04d408b801b04ea01f46ec8e83017223eca4b80692106001c2af8a9506390afe52a82af83fe10fa13ac2af014a09d400e8135022e006c2c3807d057e00f424d846f12c606841a6803b02d65b2a157c0e7003a04d408b801b00fa3bf451a8e8284eb039c00d82bf04ea0aa62de8fc084eb007400d8135146a039c401827b2c2220d4134827504fa0b3c157834d1e1e3c347808eff1e0a0aa422f97c11e110d3609a896326e61aa401d8456855f0b3c09a8f031fe23fd415790be835704d40d542ff826a161c042804f18a629146188bbf184a1b3437f42bf8036007409a811700fa039c74142ab82d6055c1c1421f9aca323c5f78d7711a6356a064c03f078a0322109d4f7032650a20f6c193017d075603a92ed00e60efa09dd42f029503ce3c483c9057e39ea017c731043e21542038354803b04ec00e802e81af439c87784c321d100be1a6843701ae20d42f0834d01ae04d401794b3000e03a417f800501c6516495985870cbe0752017c65f086e0d3406b97b1107620bc41a8059026a200c017827504d2021406382ab26e62a647b28f971f323d643d384a30fe100be32f8437069a035cbd8883b00b204d40178085018e03cc76c82131cf5035e21b834d01ae04d43cc949700e1035e39b834d026a10dc06b803d09361d7c0f644c190b2179490084d92461035e06b820b826e0f9a06bc43704160e5419888cb01ad082e1a6808b0cbe082c2519223026a10dc260888d098d082e1a6813501164c8421b84c1098e2cfc10583e301ce29147fe44c78bbe15b2260d3210f7e21f458c820b07c65a240e144bf897e13047c184cf1cf1130627084c71ced12fe7c68f85099639ea205c57b0982131c2698f78876b0ebc87490eb0f7e12fc9b490e6875f131400043758f5e0dd426884c91dd10dd676f84e324410d3600e80be856b0b8410a87830ad60c0a0ebc2210c8e51ec32441d5a02620ec7f9419f83ae075200ec01d027207f40b7819f0592181c98897b10bd21354394800f097a083c087813529c5067e0cf813903fa0ad408781350ee10ad609c81fd056a5d941ba8518856b04e40fe80e10699067e15a819e8477))) (q (ReplayFast.packedGroup 6 0x10f4348403b87aa0f4c6814037800e1002018c00701e210f2016cc091b421d0468b4029800e02fa00dc16900f9005e59f8772802716e4003c01b003a04d408b807d002e001c1b8802d003a006c00b80070042056c07d8135002602544da81eb03720c9c3368881008200a4b08887f006d004e00e801b002e001c010815b002605040a186912bbe00da009c02d003a006c00b80070042056c07d813703a604d4009848b2f3a081c0e694ef081e114c1bc88e500da00c41f6814d09f207fc74a839510fa1032018c017065a007400d8021133a20d4b11401381f601ac0098551141100b600e801b002e001c010815b01f604dc1c5826b22f60a4404a8453007e00b40188691028a00de1f684f91d3d00c607d81d301760c4a016c371002d008602b803908fe4dfc1354007803600740038839005a0c9c5158021002e043c10488ba805b001c193802d021e006c0038839002e04dc0e9801d00621a4445d8519080a08243f685fa806300b400380172bbe07fc0878331107220ec00e8135022e006c28c852102e61dc4aed83ed009a5d5c075402d8036007409a8117061a04d40168675065a001a016c007026a05d473d4027826e4dfc047820500220872003c0070043082c00b4007802e04dc0e981350036043c00386bf0042081408c8ccb01da009c00d804c8043043c00b801b03a6001c00e802d006220ac0108a2b274a587c01b9489009900de0188007005a006c4158021274a587c00e8a2b21be0132010c017003a006c087813703a61afc01080932c965e7403f8633030a090c43f8099075a10243c8829c8063043c00b81370036074c00386bf005a00740108093107e00c4bce82c7067a0bf431985b1045900c600d8007005a20fca65801d021e005c09b81d30d7e04d451593a5006217b4026403189320132016c01b021e005c09b81d30d7e04d4013d611106a007401081370f360fec0138a630f660a644f540218b9e0082013c13703a60074bce82150c6600862e58690800f005c09a801b003a001c04f8999133657043d8883f004228ac22a8508804304d4003899b013e570441f8017021e008409b801d0356009c6499612804f26643d8809f2b82266c22a858110fe099c29084f90419001e08780170412001c41a88ba800f006c00b8137040a332c09a8027107e165cae0804d000e45f2013c017003604dc1028ccb07161ae408781d3026a0074afa8a5d265e200408d800f0e3e023c24d804c8043005c227846b081204dcb768135060a0d3c236801d00360084b0893e504ce56540728a2b274a027ca598045002e113c1a7813703a6007408786332b161c9a010c017089e11ac2049275026a254c182834f08da074c00d801d0042043c6658027009a28acac58265009216043194027802e0c141a781d3026a006c0768597133620fa010c0c7026e074c08b812907861ab40ae8463004e00841e7821110623aea013ca2b09b605ec39b40219cfa39ec26684d91cee02e473a401780765bdc00b8021004e00b400d80448043005c013802d0076006c038801b260220ec07c4017806e008400e8031021e083c00b802d007604d400d8691072e270c0a4956f0085008600e80310042005c013802d026a006c9898037072e012c0268a95000e5ea2021c3272afd00de00b8027005a00ec00d8603006e013441a851880630084087820f002e00b401d801d026a045c00d81d10cda00c40a282550be20c9c04f8e3107da13e405b40318042043c00b803b25a200fc01892c101360d5c0294031802e4b4401f8021003a006c348803103a2043c107803b0d7e02843168517010100c60e8810f041e04d400d801d261e0c743948a95010e1622010c10f002e00b401d813500360074008800500624c040378a51006e1a442e38149140e008418e862b096229740214037816a0c9c39a4031802e009c016803b026a006c01b803126620134025c83b2afd00c6007810f026a00c435c932f0a56570439887210e52010c0298e5d080a0bda021c1d1000a0044007810f041e04d400d801d028a10cc5038e5d00a255c2018c1d1000a0044007810f041e04d400d801d0d7e17c40508691140e18cc2e794cd00ee520c12982e1006100de013802d003600dc417804c806f0014008810f041e005c01d81350036007401b804303a21afc2f880a10d22281c31685cf1102520c28b80308087083c00b8027005a04d400d801d25b601342f8883b14c100de007837f041e005c01d8135003600dc22883270b0100de29587290e62570435c92af003a21ec32786910c06146200bc02d0076007409a81170086083c08780a7002e03ac46686bf006e003c997852b2b821ec4025887f0a420fb201bc043041e029c087802d003a04d408b8017119a1afc98980eb00d2012cabf4017814e005c021810f041e00dc013802d007604d400d8ccb00960134b08883512b25d8435f9313291e55fa053c03b0d72010c35d801d003600b401380c10d220c7431685cf009a20d428b80a681831ae4087801b0b960c9c03f804d106a1e6c053c3fb0429024e2e8859880ff1aec35c94890e6901a600b8037004e00b401d813500364e3406383230bc60134b08883500fd005e021810f041e00dc016803b003a04d408b81d1136a03140f5866d0372003c00b809b11021afc03480eb08ea0fb2034c62f0301) (q (ReplayFast.packedGroup 6 0x3a42ff809501370cdc1ca4099813216540144099800e44942508098812702540494099800e092c00e8691090617fc44c8374812b128c0144093af660e52046c30308a20c042098295255e0862044c1310049021e003824e810754548fa82210225020618680dc80ff145411b406fa5b650fa036cc8711a63572001c08d000600b400e84a50ac20e5432f803f21d900ee3ac876e80070234001803f21da158401680ce8007000c037803f007601b2001c1af000501be016801d00fe0e542b0806f21d6143c2dc407f807e43b4046865e80df161c291406da36646d4455919c807f00fc03640519996067a01fc03f041e04e400e84b50e5603c41fd81fd039e1ed403f93770f064ee401685b926ea150402881d30822105c0e492af01b500fe09c801d096a1e0c1fd8177277203c403f81b3007e07f40b7802d00de04b4a4684712efa04dc55b8333000a2c7c1b0845105d501be00e8139007e01ba03fc01d027201b40bb800105be05bc01682cb11822602036c03f027207f40b7801d00da043c03f8081010616e425985e90e561c7c02881ce810736f470e84dd1c25020609c860680ff01b401f8139009a04e40fe84a9041e043c00e85b922d60fdc29085450d7623e2036c139007e07f40b7819f0bfa017a01fc1b10007000c01f81372f3900fe046803f000610dc03f806d0102083c0fe887d093e4a54ac38540810301b421b803f292e10dc00e817710fa1cdc1f1961d058a0702036c437292e020413d802d00da0e52040c437292e00b41ca8015007e007404093e72c3a0fda040c1bb086e525c46181e480ff00ec01f406d80da005201fc02d086e0e5400e80bf03fa04e401f8507094a020403f81770651020627d80be80ff02fc09c8034807f02fc0fe8437000600fc07080bf09f604e4211801d0aca5b9c01a80bd04f607ea036c02d04760e52001c437011a01b41f1830700da007404682df00060f8c0e08737289a2792036c003005a0e54046874c80070234282808d00da020408781b703fa00b400e807f10fa1efc9b4800301ae0ccc21c8a47161e22e203fc08d010206ec0fe802d072a00740008003098a0ccc1308471077601fc0f24081805a0e5400e817704f60b7c03bc847075d01b60fe802d072a023400e84fb00da00d413d82df108e0ed2036c1fd007f4f9c2c98518805b007421b802d02720fac236803f00da01bc13d82d080db00fc1f5846d005a04e421b8077036209ec03681e5071a01fe43e88c280db0fac236802d00ee04e421b913b0e5e025c13690df00d901de016820f021e00fc1f5813903fa10dc00e8077009a44ec86f85b9097a332c8fa9481059217a41dd80010e521afc02882cb010e0bd203bc02d07d611b411c8139003a12d49dc826f04c601b41ac80e680db00b421b80892a4e1cac08783eb008a07f400e82e3066e0b0c16695db00a20df409785d2807f00b40fe8139007e12a4161403f805a07f401f8b0d26d100fe01f802d0272181c1f58076807f062c01681fd027201b4070812d026e181c1f5846d086e00740d8819f02ee5df4131803f163d01de0de819e80df05842d9805e80db129c28385f9033d01ae91e91e31142491a034c5bb18c9016e8f7889124b5015e2dc8051841e151c35f402d817e00b4a9284370586587413d808d292e1cda022c4072dfd00ee00e85b8805b0fac23683eb007610dc01681c5292a022c0e38047008a51341928285273a05b2022c763291a4d4c1958232805b0d641e1803b008a092c098808b086e016401683e10eca4db40e381c5018e102402381650106028c19280e6808b0fac022404b813a0bbc2574045886e4bac0e381c5022201cc25d803f06b2062201fc44b076e101c9b6403b805a0f84236803b005a0f84225936d080e098c1db402daa4a00ec1928437003a1ff4016853b226100eeac8843710f900b643e80010e5a21cc16589851991005e00b9591001600b402540178c26005a016c03b0b0e1bb40f9804f181200b46d086130316198c0ab803f20de060c29e8d17084a168201fc0291b52064c03e87fb19d62504475403b83e600b46d08613005202fc0fe81930016144403e91db08823a92016c03b1a761754027853d005900ee30983890e2d00a601d833100522b8468b4029869600fc01d8331000e00a43d18337085e576c02d4029803a002c01f803b0052001c348835f181201148fa8ccb26020d3c62d817d1a762c844024045808a00fc00e834b0076001c014869106be052c6048da10016049c1e983f307be34ec0be804b86b2316a022c03b0a9600fe01d8007049a057417d8c5b1b4600fc68b83692b1634ea01fc01d0076001c126800b02ba0bec62d8da302ae0cc4939926f10fa2cfc0c180e7148a3eda01dcd650076001c01f8201181200740058007010a5be43ec8cad1a2e02b418b89db0f8a36844fb83270d3900fe00e800b00760384014800718b600fc604812d087a368c4c985ad1b4100fe8c4803b8076001c100801d022e00a4042803f02d235946568c5b0ac60c5c19a403f810a001c100801d022e01f46b28d8f073a32b462d83d50162107c18b897f129d00ee00e81170052194401f819300fa4d4c01d8c091b1e345c021c6cd09e500fe00e81170052021401f81691aca363c6048cad1b460f5418b802d04ba01063da8520807f03c40148007003a) (ReplayFast.packedGroup 6 0x2504068937500fa16a43fd86970dfe32b2043c44b078210bc233830b005a08a4abd8087013601f40489147128219d43ca8ca6812316a418582c30f6a024204dc30b05861ed41c985871b1e02463a18940810f112c1e0842f08ce0b0c3da8537228e2504042c311194d01ce01d80390006088402480a3001603c408981a9012209c40988bef0a261f7c6b2821f008f14dc3da8ac0807700e400183c11aee00b411495df08960f4c634957b1a4230648a39273067e32ec1858941051a02b421380d10202251c0cc890f097100e600182210782116422f83cb07aa23041e8800b003a00fc0d48d4b1a423064078809102e209c419f8521022604c472a85130f6a161c6cd874319f1000e01d800300720f2c4608d4a807300e401d80470146000c0788d711a520f1c1c78d090a264d4c117404780720122001c0390092011c01d8bb5035209c401c8513072a028c4548891078230646bb845f08ba116c1e88d21067e04fc31284351b62170cb8e835302a60dec1128e5503860ccc0014047807223046b8803b008e002c13885130dda06a45f780a31152227444888a7078201cc1a58acd1ada000404285d713fe0c542988d5b26ea0ccc59c91c0810b06a44608bef010a493c42f80872a2e0c7c9268c8f1026201c0569235249659842a74087848653fc2a68439051e5a3c9ba82a714da532c39b4085a7ea44ca039c039118235c401d8047001609c428986ed03522fbc05183891152229c1e08d0907ae0cfc09f862512ce35b443089df0d9601cc55a85d70a62097c6ad9375191d01cea2393f50f1a1e2c8c89409244500e601d889d11220f04016800b079a0f4c039844b2af6262c1ac802d0016021401c8bdf177e49cc9a9894111b6304201cd147010e31f461293530dda055c01c8cb2810f109c02b842f2a360c2c4a0809b26a6021c61a409b98c2021e05686a10dda055c06888131545021668e82f105864d4c939914712821ed46d5830b196a01fe365828d015a1fda039c02d0016351467f926f06b24d4c6648c3f11b634fa02bc6a711d1013603993ac8077229c44e88a911860134161833700764fd4043404d803a0f0402b811707aa0f4c03f87a3010a064c04f94470f16001c42595171086013445987bf10d621f4014809d243a398491685730136404204ec029000e212ca8b8843009a22cc3df886b10fa027491e8e670afa026c80a409d805215c42b7809c813f56ec312814b0a3a417a04ec7bf10fa001c425804d2a2e21ac4598843204639b404dc2bd17622bd40734085800e48d492780291096511ca8b878b249a15bc911407f81e2001c03f808501060e7490d408580fe21f404280f1000e007434893531a0231dc04d95bb0a3212245ec87cb22c202cc9178f8b14c6084c0648610813717fca2393f50f1600d202bc7d9154e013642580072a2e4fd441e404987a60f341ea8891114e34a468480470a42189445980f1044204b409480010c5a21dc19c96171c3a1afa023c047138e24944e089b707aa0f3469483d31a1222740248c491ae25c9c6b240499ae210b45f788e926a635b2023c3d51ae20f3469483d31a1222a444e8891114e0f040238d770c4a21849a98d6d009a10b40248bef02a600e43758d64809b0cbc31182a08093114c5a58fdc808f35c469480470092055c2398c48809335c41b1807f0f4642a485b90b50326212ca238d6d0f1a1d9c94c908b0dd608d2023c0071ae2054c1b1807f03da35b494c86eb005100e630e88e8806700841ca8011007212a40058033007a011c00f8a00807300841ca8011051612542a9800b0067198488c912d225e128c10d881918b2023c0ab806520dd0086008803f0d22042c01f8691072a00442ff80210146144c2ca925526a612242d4841b180e0d046904021872a028c289815700fa0e642348ea4802300440498057006a1cdc01f8009000e01342348033013a0a4a008c011012600d439b8009041e114cb76803f000e16e49ba804d00425b8c0f883b88023024c01a8737007e002400380110126015c01a8737007e00240038049030600e41494049812600d439b820f00120124bce884680931cdc024804c81271cdc004830b08da0f7c01f805706b2060c049829280af00d439b810f007e1a44004830b000e0e5404d86e525ba17bc208805680771ea401d403982ae056461b831b090100ce003801184b200ca004c73701ae00d401f869100120cac026827704da027c08f860300720044bc881d11add027e01a804d04ee079401f800b064a083c2da818f013e0a4a050c603066d027e024917d08d2114cb684039841e00fc08f80390c0617c4bc892c1054614ba004c04d006a0e54107803f0d22035c003858700f209dc0f2809f004e00240508153043a03349a9810711da26fc05185431122037a051c03f160502860f2820708a64d4c27c409f806a09dc0f2803f0d2211a492a8293013e0ac45ad409f807e063c2da93530a5e047a04ec1570a250266460977a812700fc43e84870001010e6cd80431a4101fe003801d094201fc0498117012a158c1ca8a350662021421783590f821234a8d840b10fa060c348858b013e0aec3cd859f000222347c7407f812602642508007003a027403f86910f36025404fc15d0dca28c404d409d813a02643aa960d0942001c25f80950ac602143e0409d8132)))) (q (q (ReplayFast.packedGroup 6 0x4a641c08d5b1ada0a9402e40438056007c005800507aa00d4010402b805e002c110839502ae001409b8042803f00bc0058221072a055c00281370056007c021c18310fa010c1ea9066808734a44b887b88057002c002813701ce1ff4522802b13b23f32015c3d50041007e001802f001608841ca81570d6a00ac00f886d1e925a3c0218d77191e35942cd831901a6107401d9343014a02c403e85c31ab6139c6b6404388865e8493b89771c9a06d2015c00b0442198c1ca401f88a200141108137048656bc55a9427076e007c34c8309068a0a9c9618641152208cc015402f800a08841ca81371892002c1ea8021005e144c01ac451044204dc0038327001e090c3fa80330f7e0dbca23801f0d320a9c0e582d90ad20a943d1954b050100ce121832708a2088409b95af076e1a64176402f801604dc110818310fa30fc0ac8abe804304dc0738a451f7d003e1108137064e570c43f869914a500160028137004231840078221072a2efc624800b0e82108461a830f00ad0086007800504420e54005802118222fbc3808a1117be0f6c5f2402184420e540518d6d1b42110c210853911825adc68d8db12df2364a00ac3770c49003e002800f2e2614d2007c00f041e55b40028221072a04dcb8995bb2b464b441f686e72e42576c2e3936b2606511c97692bd0d460054541926d05ba0ca200ac221075e0e52007c43b0d56568c0028221072a5c4cadd86e72bb652642e38151026500160108033000a1aac359800f04ca088409b800709ee04c4281850d022e182c017811d054a09dc03c83c104420e5409b86e3002a02441d3851324f60aaa019c005044204dc13e949700da008605f800f800a088409b820f032613ec13b827d153a008401a884528524d52002c221072a1aac002820f0326003c041819f02ee02540148595222d003e019800f000a083c0218193033e058413385ff01e9010e0c9820f044201d4bd88b21091217fc02f4033a6a60fb2002c00f044204dc0218051017e001c045803300ea12cc9889353000a0fb40389667164222da045c0bf000e0144021800f0baa08841ca81370262045c000851326a6055c1f680150e263a4c1c4807509d61dac03d906320d21e841204051817e088435586b300a254543c584eb288e182a028c221000e3d2443e83a70086003c09b808b006604c424881bf28424d4cadd8489028e0fd4204843926d655fcace83328087003c11086ab0d6602fc003804d00864fd43bf93c50c15013600384f50b65010e1108015072900be35586b30c1617dc306400f844204dc00f86990086060c1d6804d00a21aac3598097000e16e4280860b0c1a0ddc9d693c3001e1e74017956d0876235472e4097844204dc34c8043017e014610782791839013609b822103060e941cf83ad00860144026820f044204dc34c937524aa1cccb9c405184421e040ea404d808604dc110818307521a6402e8221072a04dc05f8007277209e4181800b0cc229147e34043844204dc0218051009a123ca4a824b00db001c0194051841e064c0284043844204dc00f8043041e064c6658035093650b438f87210af1010e02681370442060c1d6801f00da1d7c304849b0086045c11081370d320e54ad1851b000220b44dd8615033640e2036c221026e007c35983a326a656ec9e1404d844204dc35586b30c1a0134045404389d602fa00dc03f0251006600c801b018e19d46c9819300fa025a00dc0190086000c32887df06b2329c6018c53084e028c8cf801b1b29006602188c10f6a031c9b985a50032175436480b917960c645f7937306b209cc5df860124de2f5a00cc043118200640c9806d04e630446598fad24de33c2036c06d17cd00669b98043018e01f400c80971965010e00197990f6a031c3288d9b26e602f4252807d0182025c6588c0f084e4cfc02189150b5623cc4a187a90f5a0424081865506160c5c0668cef29f235aa04bd509094a5e640ff80c31cf2275404b8034818707fc0858e7309f60ee2060c5d506ca5d9479740bd9b361ed460c819326e602f4658933f122a26942228d9e817b1b340b48651024a077448989b90176170c6da40bba4c6179c1878d208173077448989b9122a2694366853f0d4a19440c581250bce215c3128af8803301f49b9852d018e200c3dd83190032542400185c5017100667b4801904f60c8205ccf671cfa09dc7ba40b7807e1a42059c5950255029e2e481ff031601f418685c5055e14cc775407382d201ca051c6ed02ae198c09286cb06920fbc02b97cb1116076a04fc87d044502762ed84e881371de425540918f0a511a043c545021e083c01f8a3f07421afa03fc02d001501ce4c78200809336c46bb970b183100eeb8a93b4807336a44608d64806332ec18b8d768007000c0188039007601246bb8d4b005a0f3411440498076000c11080730092028c1f34073805a08a41e683d319fe0d64161804f26a649bc61f87b517ca34fc66481250d960c540398c8326ea0b6c69a4073851a02b40f1403b80060f04039802d0452577c22583d32af600ec5df8c350586451c93993530f6a3094185894100fe318201dc073007600b411483c1089655ec1e9808717be49cc8a3894117960c446044087800601cc01d802d04520f04225842f08ce0c2c043835b00fa16a404896cb08922502048c02d0452) (q (ReplayFast.packedGroup 6 0x254007802d000e034c2cd800b066e10bc0298c0326ea2f2c18c831117ae01cc49088f3020e01f44a0926f026201641ad951b2e5a27248dd4073801e001c0298c0326ea2f2c1888bd701a61bbcb5681f717ca054c38a4053800e166c06986ef08ee2f5ca978bcb26e60c6490681670209003e02988c117de06a40e880fb1182001c2cd80d30dde07ccab695bb0eb2003c005807b0fbe11dc66c807308a2031464780310e621eac3d680b1013e517455185c90c45003e007807b81f6567c041400f835223040018007022e34a4b568155001e247c4848080801f03740d481172ada1ed400396ad123e242449088d9123a268449181551182000c06986ef15e61f7c6b6938b0cde1b2419d800f0fd21fac0d2858d2bc6048403d80a90909014e0668003000e034c37784432d46248493b88f3129623644bb8e4d00a6030c04a81a901d2025c9ba807301ea022406580e306ce147c38e84610afe02941f88a1f05ca0474544803880a702540018443000e5a8c93b89771c9a06a407480972ada56ec3f187b50112043c06488690172014c07181e0821f001cb51891d13421bbc364800f09da578a003c0071812013c014410d9ada230406441098fbe0222003c007005200b408481d926a602d465684270b41001e014802d02120b0c19b8da1000e01fc08680ad19590436001812503ba19bc489810d12120d6c075c07d034d001e00181d90342045c00381d9018e04943378f1b01d63dca086c02900fe028c6d140318ab200c2085cd6d01460e52084c01700421ed49ba80291b1e54bc23d8cea820704c4041406180c20dc200cc319084e02b44a2801e800f001c00c40bb800e02ea018c0070061029e00380a68203001c10f4049800e012207fc0070a2503f600385b281f3001c2ab40f7800e4ee207ac0070565008e00382dc800b001401140ef800e058a076c00709690146003805081d7001c29340e9800e2ed2072c0071321038e0038a9681bf001451f40dd800a106206dc0070ae9036600283e681af001c35140d5800a17ca068c00704e5033e0028246819b001c6bb40cb800e33e2064c0071b61031600387e48187001c6a540c1800e35aa05fc00718d102f60038c468173001c690409f800a1afa04dc0071919025e0038cba812b001c60c4091800e0cca045c0070ff902260038d9a810700140964065800a04a2031c00500c60194102407383a201ca036c00500d901d609297cb03460fbc48387931af901ce94b805280e3001c0bb406da1be52541024061800e01ca02fc0050ab50096002802480370014070801a80bb00140444059800a092202ac49301a9014607882cc808f0c7c10b4043805a15da01cc061013500a60148038806f06a4373403583525c82019c02918b100ae0168d5a804303c4560401d807e0e3a007c4470559001e01b80058442001403f8137001e005c003820f003a0084634809f0a7a348401a804f183100860078007041e0074002802d044204dc198958b03061dcc243906d20ca03dc07f80fd1f563a4cb738f1c803b001411081370ac601546da4007801e005c0028221026e1aac00386e505e236d463297b300a1001e05f800f002e001403f8137000e31a40ab80d30cc600140168221026e10c200bc0291b51003e1108005001e005c6d1400f800a10bc00e80050442003c0108772803b001400e80d30085007600788030442001401582d70ee600cc4a08005100600ac226801c805704dc07387fd0aea0362007c00500fe00ac007804700ba5c9c49088f3000a00ac02c800f0856011c02e807f2e4e248446c86e300be4dd4002822100422caa02fc0d30a6e02bc065858280bb088435586e526ea01463da85371b29011e002800f085601640278005044200844e4400f80b200ac069886d0b360884002807f0dc61ad402382f12e4e055c49088f300a20c641888aa32cbe0ba40528079009e01f460189c917ae089c00783df0486479413f4051800a08845e5835d1659011e015886d0442001403f8047063232d45968035001e31f2023c1d900b200ac436859b0442001403f8051001e011c01a8203196901462cd8221000a014403f40598056034c0028043864a010a028cb2d015a05e420e81571a89011e110800500fe31f468e80ad02ae1072021c803000a04dc07387fd1f9a1fbc4a04035ae4e055c0a7891e805721b4110800500fe04dc632866310e630fc0078c3507a600cc015830b009e2efc09184250e82318401a832b184900d62cd800500fe04dc46980ad18a6253403e819302620f7c8ef4033885e0012015c137044231944398c3f000a0086225801d87be119c002400f800a112c0168221026e15dc21483d90ff23f4c12b8464800b04dc002801d0a26001400e80390442001402c86e301a6003c2cd802117de00ac017cc8f063202b42138e3480570884002805900422fbc3559375008e356a010c8c1001f08840028059007e00746bb8c1908861084b5196b7123a366c47a9375006232ec0568e4507ba003c6d8401f863224ba007c1310f9100160028221026e007c015802101ce1a6400784510066090c1b74021800a00bc0018020805f007c014800b005e08841ca80432e4e247c46b892111b2034c0158157000a04dc3718327006a003c0198243182a072c1e987e70fe6190443687bf0ede0ec468485830d86) (ReplayFast.packedGroup 6 0x4dac8098ff3009a0022006c00100063fea004c00707ca0cac4b1854e8003004400680050316003c195827704c20004225800926660eecb598569055e005caed82c309fa034200bc33700090026000818b001e09b4002804f00120abc43b806f047a0cdca4c842f0b7d00260038005000200340c5800f064a09ec130827706160c342b480ab0f7e0ef420a8009007a5db424e80db002e00649f380d50a8a48e200cc007001a005c002800f064a036c13b82610002105413d830d00d6037c8984017800e16a42ca80328003001c002800f001a0c9413d8277002e000406d808b111a016a00bc005001a062c0078013009e0abc037826d04ee0cdcb96804506f9003e0c5800d001e0abc009818b001a003c1578569000a0f7c14f9435031600140338269011e00f404940138ee6001c034400f800a013c003800d18c2062c037800f000e1b2c186800d00f20014001919f09e630d421383e515420894612400f800e2efa006c359000b003c006800502ba004c041400d81ba0016003800d000a03fcadd956d01e20ffc030820106e24b440dc9713016e035c1bd80cf0a160a22002c007000a005c5df800f03a203c40c592d12b4600d4b98978f022a26b4295809e802f00341ff8037006a53bc135400d800a00345f7400f80f6003c0028bee801f001403d800d91820252002c017001a003c1ca80051182006400d80591ada1d0402b830f1a11006e00288c103b2040200cc01726ea008408487b5027a00a200bc00f072a106c2128421084e16bc2448d09191e215c43487e31ada042446f9252801b003c1ca80050b8a01f40068ea901fa0e1c014400d800a062c00b801926ea003200cc00f072a03f413d827d0032439487483d5050d00660c5800f000a0e5400b801900e20c6c18a8063000225c4018804719b100661fd827d04f601c407b80fd072a15a424b80ef00ed005e0ec8a35002e09ec13e81d9002e03dc00180991eee20547ae40178b8a007a007c01700fa00142d4800f0032004c7524019800a005c05385c50b52003c0ec818b146a01bc00c81250036007e04c8f368037062c0078017057e001405385a901fa09f46b6801307aa0c6c02a4019802640ea00bc16901b1004607880ce801f0d6c9ba8005061a01f405388c1021a323c2138003233d003603e80050b8a000c006835121dd00362ac8005819a0034078800f07aa005c05c80c90d9625a4b85866f0e822174279815312260e5403e8909137205a40088004802f003400793750c4a1484044885710c21b3439c88d5122624244dc80c900230f544b4866f024a179c4748153002217041ca8169095a13a2006c00701e2003c0ec818b0006005c05e80c101f2026c0e986cb0cde04940ee8427233e244c543807900fa26e40a980bb0b82170c04f839502d20ae4274835b001a12b402680c70672153c0798405081204ea00bc003001e076421080c9009200c404b823f122a02b44ed83f9128602e402082b680230c34075400f81ba07640c5830d00fa00440448013015e00640ff800f002d0046066801b016a074c03e830d07aa062c1ca806d003e004424a80271d4e037c0cf401f802e128c751827d21f5006e00380be80330e747c68a351dc5003e1ca84a30b2a02cca4b9116800f001c00781d903e6007c01281310056218cab7936b0032022429b87b5015e006c0c580dd02923c5429080e48057003c0038019003e009409880890a6e1ed405781d901a63bf401080c6804b001c069802b1f8a0094011402b804a07cc0038019001e076407a808910c602bc799401f8032006c007800700fa1c0c04480e10106006c0c581f3000e007c54e8019001e01f4381808901c201946de802b1d522234000808705a500ae00d818b03e6001c00f8a9d000601f474f801901ce0c3412d80f700e203b41338279011a030a00fc01b00fa001c0698e83001e006c03e800700321c0c04480e10106000c00c800f000e006c03e87030112038406980651bb23efc029827d111a0004a37808705510066001801b001e001c3778019088e4d240aa801f123e2424040802b26ea0242015c00f0036000c00c8155000e1bbc9a4891f12120204069817d005a07cc01780391a2600ac1f280e713ea022c7ff402f81e2003c00d88c100ca03740b4810a803300b40178019021200e6016800f000e0b0c0398ca6803300bc01c80f10006006c007800701a6021416183370f6a1f3c42b801919060244186807d007632d40538cb30d9601d4279815318fa09442d540918036003c1ad8059196a028c65940858006003c00d88c10316076400380d303e6019404186510262171403e803b072a029c029936b2ade2a740a4819d1d15014e00d807d000e034c7df8fc904fa3a0a01cc0f1000e034c0f980e70072014c04288f701223ef2042c00f000e0b0c63a80738f6a0062029c0070b36006c377831502060a6a01cc02d000e0214671402f801e006c01680070b36034c377937500421ed40158ce308921fbc18a93470ff624c414d8da5123a248434d86a507e223d44a588d913f6077c1738391104e066c0c68039111a38ea015d3752a5e042200dc02b1182003c003802b08861084b5b8089003603a2015c02b00fe0332015c0070b3601fc00780d30dde002c016802b26ea00ba016c00f000e02bc29b8807103e1c2a007c00f009e))) (q (ReplayFast.packedGroup 3 0x192006c04f00090026002804f0012003406e8009001e00141ec818b25b6407c1a78012801f002400680dd002e0dec0028429274e00240c592db001e00440288013288e010a008c00900ba0032007c00524de00042d3914706562d1a006c00d26a602da004c007000a10a400b8377274e002403e800124de000c06d808b1d91003603e830d0002001400183e51d89002606e80050852062c96d8009001a4e9c29e92fc801b062c96d800508520f6497e81d3060a113c9cb804b02750026003835b03160e5c0b48005069e318433780092ade00540064009800e00141a78c610cde0d6c0c5839702d200040a4809d0046) (q (ReplayFast.packedGroup 2 0x6002835901b20034008800701b200340048001000a01f474580031d3e0f94007801303fe3182008c16900250036006815d00020014032819300fa0f7c0018e9e801b00141ac8003000a00341ef800718c2003c0049034801f001c002800906d608c2006c53d00090026004818b001a052c0ae80050142) (ReplayFast.packedGroup 1 0x60004078801c800300140008116800b000402f803f0015000e00380ff00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38049 : (runProg 6 (evenMask 217) (s38049,get4 s38049 0) p38049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h80 h84 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z2839 u103 103) u127 127),Z7126,(R u1 Z3 1)⟩,⟨Z768,Z3841,Z7739,Z768⟩,⟨(R u29 Z1479 29),Z5161,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2177,(R (R Z6234 u16 16) u80 80),Z2177,Z2177⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z3050 u124 124) u127 127),Z7311,(R u84 Z175 84)⟩,⟨(R u84 Z1037 84),(R (R Z4251 u63 63) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨Z2277,Z6729,Z2277,Z2277⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3427,(R (R Z7438 u16 16) u80 80),(R (R u8 Z374 8) u16 16)⟩,⟨Z1196,(R Z4560 u103 103),Z1196,Z1196⟩,⟨Z1856,Z5599,Z1856,Z1856⟩,⟨(R u64 Z2452 64),Z6888,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z560,Z3619,Z7555,Z560⟩,⟨Z1356,(R Z4983 u103 103),Z1356,Z1356⟩,⟨Z2000,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2000,Z2000⟩,⟨(R u113 Z2604 113),Z6996,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z2857 64),Z7158,(R u65 Z34 65)⟩,⟨(R Z906 u20 20),Z4078,Z7773,(R Z906 u20 20)⟩,⟨(R u29 Z1503 29),Z5216,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2210,(R (R Z6338 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨(R u65 Z239 65),(R u60 Z3067 60),Z7363,(R u65 Z239 65)⟩,⟨Z1101,Z4356,Z1101,Z1101⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨(R u45 Z2303 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z463,Z3464,(R (R Z7459 u16 16) u80 80),Z463⟩,⟨Z1229,(R Z4628 u103 103),Z1229,Z1229⟩,⟨(R u45 Z1885 45),(R (R Z5649 u63 63) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2507 113),Z6923,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3672,Z7637,(R Z586 u16 16)⟩,⟨Z1390,Z5023,Z1390,Z1390⟩,⟨Z2044,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2044,Z2044⟩,⟨(R u84 Z2670 84),Z7027,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2890 u128 128),(R (R Z7197 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z4140,Z7806,(R Z960 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5260 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2233,Z6451,Z2233,Z2233⟩⟩,⟨⟨(R Z294 u72 72),(R u64 (R u60 Z3282 60) 64),(R (R Z7400 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1132,Z4436,Z1132,Z1132⟩,⟨Z1820,Z5517,Z1820,Z1820⟩,⟨Z2329,Z6830,Z2329,Z2329⟩⟩,⟨⟨Z502,Z3530,(R (R Z7484 u16 16) u80 80),Z502⟩,⟨(R u93 Z1286 93),(R (R Z4708 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,Z5693,Z1949,Z1949⟩,⟨(R u49 Z2524 49),Z6946,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3718,Z7669,(R Z614 u80 80)⟩,⟨Z1413,Z5088,Z1413,Z1413⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R Z2756 u62 62),(R (R Z7072 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 Z2979 126),(R (R Z7293 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z1021 84),Z4176,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1627 u16 16),(R (R Z5297 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2251,Z6578,Z2251,Z2251⟩⟩,⟨⟨(R Z347 u72 72),Z3351,(R (R Z7420 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1165,Z4528,Z1165,Z1165⟩,⟨Z1836,Z5554,Z1836,Z1836⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6854,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z536,Z3570,Z7513,Z536⟩,⟨Z1329,Z4957,Z1329,Z1329⟩,⟨Z1970,(R Z5727 u103 103),Z1970,Z1970⟩,⟨(R u113 Z2557 113),Z6973,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z695 u16 16),Z3773,Z7706,(R Z695 u16 16)⟩,⟨Z1445,Z5129,Z1445,Z1445⟩,⟨Z2154,Z6115,Z2154,Z2154⟩,⟨(R u126 Z2778 126),Z7091,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2843,Z7131,(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z3868,Z7744,(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2182,(R (R Z6302 u16 16) u80 80),Z2182,Z2182⟩⟩,⟨⟨Z182,(R u60 Z3055 60),Z7320,Z182⟩,⟨(R u84 Z1041 84),Z4320,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨Z2286,Z6748,Z2286,Z2286⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3434,(R (R Z7442 u16 16) u80 80),(R (R u8 Z379 8) u16 16)⟩,⟨Z1200,(R (R Z4587 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1860,(R (R Z5607 u63 63) u127 127),Z1860,Z1860⟩,⟨(R Z2482 u128 128),Z6892,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z564,Z3639,Z7579,Z564⟩,⟨Z1360,Z4993,Z1360,Z1360⟩,⟨Z2031,(R (R Z5785 u63 63) u127 127),Z2031,Z2031⟩,⟨(R u113 Z2614 113),Z7004,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2867,(R (R Z7173 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z922 84),(R Z4092 u103 103),Z7780,(R u84 Z922 84)⟩,⟨(R u93 Z1527 93),(R Z5227 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2214,Z6354,Z2214,Z2214⟩⟩,⟨⟨(R u8 Z251 8),(R u64 (R u60 Z3071 60) 64),Z7377,(R u8 Z251 8)⟩,⟨Z1108,Z4370,Z1108,Z1108⟩,⟨Z1788,(R Z5482 u103 103),Z1788,Z1788⟩,⟨(R u45 Z2312 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z478,Z3489,(R (R Z7464 u16 16) u80 80),Z478⟩,⟨Z1236,(R (R (R Z4646 u63 63) u103 103) u127 127),Z1236,Z1236⟩,⟨(R u109 Z1917 109),(R (R Z5662 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2511 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z593,Z3679,Z7643,Z593⟩,⟨Z1394,Z5036,Z1394,Z1394⟩,⟨(R u8 Z2049 8),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u113 Z2708 113),Z7041,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2916,Z7204,(R u65 Z71 65)⟩,⟨(R u84 Z970 84),Z4152,Z7813,(R u84 Z970 84)⟩,⟨(R u29 Z1567 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2238,Z6466,Z2238,Z2238⟩⟩,⟨⟨Z298,Z3317,(R (R Z7404 u16 16) u80 80),Z298⟩,⟨Z1140,(R (R Z4467 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1824,(R (R Z5531 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u45 Z2334 45),Z6835,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z507,Z3538,Z7491,Z507⟩,⟨Z1304,Z4906,Z1304,Z1304⟩,⟨Z1954,(R (R Z5701 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u49 Z2529 49),Z6953,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z618,Z3733,Z7682,Z618⟩,⟨Z1419,Z5097,Z1419,Z1419⟩,⟨(R u109 Z2110 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2760 u62 62),(R (R Z7076 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z2991 126),(R (R Z7297 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z1025 84),Z4198,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5309 u63 63) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2255,Z6614,Z2255,Z2255⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3366,(R (R Z7425 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1172,Z4535,Z1172,Z1172⟩,⟨Z1840,(R Z5562 u103 103),Z1840,Z1840⟩,⟨(R u45 Z2386 45),Z6860,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z544,Z3589,Z7518,Z544⟩,⟨Z1337,Z4962,Z1337,Z1337⟩,⟨Z1974,Z5733,Z1974,Z1974⟩,⟨(R u49 Z2576 49),Z6977,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z718 u80 80),Z3794,Z7714,(R Z718 u80 80)⟩,⟨(R u84 Z1453 84),Z5142,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2160,Z6130,Z2160,Z2160⟩,⟨Z2790,Z7096,Z2790,Z2790⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2847,Z7139,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4050,Z7750,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1491 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2187,(R (R Z6309 u16 16) u80 80),Z2187,Z2187⟩⟩,⟨⟨Z194,(R u64 (R u60 Z3059 60) 64),Z7337,Z194⟩,⟨(R u93 Z1076 93),Z4332,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1753,Z5464,Z1753,Z1753⟩,⟨(R Z2292 u124 124),Z6759,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3452,(R (R Z7447 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1205,Z4595,Z1205,Z1205⟩,⟨Z1864,Z5620,Z1864,Z1864⟩,⟨(R (R Z2486 u80 80) u128 128),Z6898,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z569,Z3645,Z7612,Z569⟩,⟨Z1369,Z5005,Z1369,Z1369⟩,⟨Z2035,Z5797,Z2035,Z2035⟩,⟨Z2626,Z7011,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2873,(R (R Z7189 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z927,Z4108,Z7785,Z927⟩,⟨(R u93 Z1531 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2220,Z6374,Z2220,Z2220⟩⟩,⟨⟨(R u8 Z263 8),(R u126 Z3201 126),Z7383,(R u8 Z263 8)⟩,⟨Z1116,Z4396,Z1116,Z1116⟩,⟨Z1811,Z5490,Z1811,Z1811⟩,⟨(R u109 Z2317 109),Z6801,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z489,Z3496,(R (R Z7470 u16 16) u80 80),Z489⟩,⟨(R u84 Z1245 84),Z4659,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1936,Z5674,Z1936,Z1936⟩,⟨(R u113 Z2515 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z600,Z3688,Z7654,Z600⟩,⟨Z1402,Z5047,Z1402,Z1402⟩,⟨Z2068,(R (R Z5849 u63 63) u127 127),Z2068,Z2068⟩,⟨(R u113 Z2726 113),Z7056,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u113 Z2933 113),Z7240,(R u1 Z90 1)⟩,⟨Z980,(R Z4158 u103 103),Z7821,Z980⟩,⟨(R u93 Z1590 93),Z5280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2242,Z6487,Z2242,Z2242⟩⟩,⟨⟨(R u8 Z308 8),Z3325,(R (R Z7409 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1145,(R (R Z4510 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1828,Z5535,Z1828,Z1828⟩,⟨(R u109 Z2357 109),Z6841,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z511,Z3545,Z7498,Z511⟩,⟨Z1315,(R (R Z4920 u63 63) u127 127),Z1315,Z1315⟩,⟨Z1961,Z5713,Z1961,Z1961⟩,⟨(R u113 Z2549 113),Z6960,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3739,Z7690,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1426 60),Z5108,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2122 109),Z6081,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2769 126),(R (R Z7080 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u60 Z3008 60),(R (R Z7301 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z1029 84),Z4218,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2259 60),Z6715,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u8 Z357 8),Z3394,(R (R Z7429 u16 16) u80 80),(R u8 Z357 8)⟩,⟨Z1180,Z4540,Z1180,Z1180⟩,⟨Z1848,(R (R Z5571 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u109 Z2409 109),Z6869,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z548,Z3595,Z7525,Z548⟩,⟨Z1345,Z4968,Z1345,Z1345⟩,⟨Z1984,(R (R Z5742 u63 63) u127 127),Z1984,Z1984⟩,⟨(R u49 Z2587 49),Z6984,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z722,Z3811,Z7720,Z722⟩,⟨(R u29 Z1470 29),Z5150,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2166,Z6146,Z2166,Z2166⟩,⟨Z2810,Z7108,Z2810,Z2810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z2851 64),Z7150,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4064,Z7757,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5189 u63 63) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2199,(R (R Z6315 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨(R u65 Z226 65),(R u64 (R u60 Z3063 60) 64),Z7351,(R u65 Z226 65)⟩,⟨(R u93 Z1088 93),Z4350,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1760,Z5469,Z1760,Z1760⟩,⟨(R u45 Z2298 45),Z6774,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3458,(R (R Z7454 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u8 Z1217 8),(R (R Z4619 u63 63) u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1868,Z5633,Z1868,Z1868⟩,⟨(R u49 Z2494 49),Z6907,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z579,Z3653,Z7633,Z579⟩,⟨Z1380,(R Z5013 u103 103),Z1380,Z1380⟩,⟨(R u8 Z2039 8),(R (R Z5810 u63 63) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2660,Z7018,Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2882,(R (R Z7193 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z954,Z4122,Z7799,Z954⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5249,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2225,Z6414,Z2225,Z2225⟩⟩,⟨⟨Z283,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7393,Z283⟩,⟨Z1121,(R (R Z4420 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1815,(R (R Z5502 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u109 Z2322 109),Z6820,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z497,Z3505,(R (R Z7475 u16 16) u80 80),Z497⟩,⟨(R u29 Z1261 29),(R (R Z4692 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1945,(R Z5683 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2519 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z607,Z3710,Z7663,Z607⟩,⟨Z1409,Z5060,Z1409,Z1409⟩,⟨(R (R Z2079 u72 72) u103 103),Z5883,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2744,(R (R Z7068 u16 16) u80 80),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u60 Z2949 60),Z7273,(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),Z4163,Z7834,(R u84 Z1017 84)⟩,⟨Z1606,(R Z5288 u103 103),Z1606,Z1606⟩,⟨Z2246,Z6542,Z2246,Z2246⟩⟩,⟨⟨Z320,Z3335,(R (R Z7415 u16 16) u80 80),Z320⟩,⟨Z1154,(R Z4522 u103 103),Z1154,Z1154⟩,⟨Z1832,(R (R Z5541 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6849,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z522,Z3563,Z7503,Z522⟩,⟨Z1322,Z4931,Z1322,Z1322⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨(R u113 Z2553 113),Z6964,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z671,Z3759,Z7699,Z671⟩,⟨Z1440,Z5116,Z1440,Z1440⟩,⟨Z2144,(R (R Z6110 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u126 Z2774 126),Z7085,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3046 u124 124) u127 127),Z7307,Z141⟩,⟨(R u84 Z1033 84),Z4232,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5433,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2270,Z6723,Z2270,Z2270⟩⟩,⟨⟨(R u8 Z365 8),Z3401,(R (R Z7434 u16 16) u80 80),(R u8 Z365 8)⟩,⟨Z1186,(R (R Z4552 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1852,(R (R Z5583 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2435,Z6874,Z2435,Z2435⟩⟩,⟨⟨Z555,Z3615,Z7547,Z555⟩,⟨Z1350,(R (R Z4978 u63 63) u127 127),Z1350,Z1350⟩,⟨Z1994,(R (R Z5760 u63 63) u127 127),Z1994,Z1994⟩,⟨(R u49 Z2591 49),Z6992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z747 u16 16),Z3825,Z7734,(R Z747 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5157 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2173,Z6178,Z2173,Z2173⟩,⟨(R Z2835 u127 127),Z7120,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z2840,Z7128,(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z3854,Z7741,(R Z771 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2178,Z6238,Z2178,Z2178⟩⟩,⟨⟨Z176,(R Z3051 u127 127),Z7313,Z176⟩,⟨(R u84 Z1038 84),(R (R Z4252 u63 63) u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1723,(R (R Z5453 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2279,(R (R Z6733 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3428,(R (R Z7439 u16 16) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨Z1197,Z4563,Z1197,Z1197⟩,⟨Z1857,(R Z5600 u103 103),Z1857,Z1857⟩,⟨(R Z2457 u16 16),Z6889,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z561,Z3620,Z7567,Z561⟩,⟨Z1357,Z4986,Z1357,Z1357⟩,⟨Z2001,(R (R Z5773 u63 63) u127 127),Z2001,Z2001⟩,⟨(R u113 Z2605 113),Z7001,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z2858 64),Z7159,Z35⟩,⟨(R Z907 u20 20),Z4083,Z7776,(R Z907 u20 20)⟩,⟨(R u29 Z1505 29),Z5217,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2211,(R (R Z6341 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z244,(R u60 Z3068 60),Z7364,Z244⟩,⟨Z1102,(R (R Z4366 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1770,Z5476,Z1770,Z1770⟩,⟨(R u45 Z2304 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z471,Z3465,(R (R Z7461 u16 16) u80 80),Z471⟩,⟨Z1231,(R Z4631 u103 103),Z1231,Z1231⟩,⟨(R u45 Z1886 45),Z5653,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2508 113),Z6924,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3674,Z7638,(R Z588 u16 16)⟩,⟨Z1391,Z5024,Z1391,Z1391⟩,⟨(R u8 Z2045 8),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u84 Z2673 84),Z7028,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2891 u128 128),(R (R Z7198 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z967 84),Z4146,Z7808,(R u84 Z967 84)⟩,⟨(R u29 Z1556 29),Z5262,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2235,Z6454,Z2235,Z2235⟩⟩,⟨⟨(R Z295 u72 72),(R u64 (R u60 Z3283 60) 64),(R (R Z7401 u16 16) u80 80),(R Z295 u72 72)⟩,⟨Z1133,Z4443,Z1133,Z1133⟩,⟨Z1821,(R (R Z5520 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u45 Z2330 45),Z6831,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z503,Z3531,(R (R Z7486 u16 16) u80 80),Z503⟩,⟨(R u93 Z1287 93),(R (R Z4718 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,Z5694,Z1950,Z1950⟩,⟨(R u49 Z2525 49),Z6948,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z615,Z3719,Z7670,Z615⟩,⟨Z1414,Z5090,Z1414,Z1414⟩,⟨(R u45 Z2084 45),Z5994,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2757,(R (R Z7073 u16 16) u80 80),Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2982,(R (R Z7294 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z1022 84),(R (R Z4186 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1637,Z5299,Z1637,Z1637⟩,⟨(R u60 Z2252 60),Z6586,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3352,(R (R Z7421 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1167,Z4532,Z1167,Z1167⟩,⟨Z1837,(R (R Z5558 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2382,Z6856,Z2382,Z2382⟩⟩,⟨⟨Z539,Z3572,Z7515,Z539⟩,⟨Z1330,(R Z4958 u103 103),Z1330,Z1330⟩,⟨Z1971,(R Z5728 u103 103),Z1971,Z1971⟩,⟨(R u113 Z2558 113),Z6974,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z696,Z3774,Z7708,Z696⟩,⟨(R u84 Z1447 84),Z5133,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2157,Z6118,Z2157,Z2157⟩,⟨(R u126 Z2780 126),Z7092,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2844,Z7132,(R u65 Z22 65)⟩,⟨Z776,Z3875,Z7745,Z776⟩,⟨(R u93 Z1487 93),Z5172,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2183,(R (R Z6305 u16 16) u80 80),Z2183,Z2183⟩⟩,⟨⟨(R u84 Z183 84),(R u60 Z3056 60),Z7326,(R u84 Z183 84)⟩,⟨Z1042,Z4326,Z1042,Z1042⟩,⟨Z1736,Z5459,Z1736,Z1736⟩,⟨(R Z2289 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z406,Z3437,(R (R Z7444 u16 16) u80 80),Z406⟩,⟨Z1201,(R (R Z4588 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1861,Z5610,Z1861,Z1861⟩,⟨(R Z2483 u80 80),Z6894,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z565,Z3641,Z7581,Z565⟩,⟨Z1362,Z4996,Z1362,Z1362⟩,⟨Z2032,(R Z5791 u103 103),Z2032,Z2032⟩,⟨(R u113 Z2615 113),Z7006,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2869,Z7177,(R u1 Z39 1)⟩,⟨(R u84 Z923 84),Z4095,Z7782,(R u84 Z923 84)⟩,⟨(R u93 Z1528 93),Z5229,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2217,Z6358,Z2217,Z2217⟩⟩,⟨⟨(R u8 Z259 8),(R u60 Z3072 60),Z7378,(R u8 Z259 8)⟩,⟨Z1111,Z4378,Z1111,Z1111⟩,⟨Z1789,(R Z5483 u103 103),Z1789,Z1789⟩,⟨(R u109 Z2313 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z483,Z3491,(R (R Z7466 u16 16) u80 80),Z483⟩,⟨(R u84 Z1238 84),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1920 u103 103),(R Z5664 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2512 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z594,Z3680,Z7645,Z594⟩,⟨Z1395,Z5037,Z1395,Z1395⟩,⟨(R u8 Z2050 8),(R (R Z5842 u63 63) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u113 Z2713 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨Z87,(R u113 Z2921 113),Z7209,Z87⟩,⟨(R u84 Z971 84),Z4154,Z7818,(R u84 Z971 84)⟩,⟨(R u93 Z1580 93),(R Z5269 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2239,Z6470,Z2239,Z2239⟩⟩,⟨⟨(R Z299 u72 72),Z3318,(R (R Z7405 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1142,(R (R Z4468 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1825,Z5532,Z1825,Z1825⟩,⟨(R u45 Z2336 45),Z6837,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z508,Z3540,Z7492,Z508⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨Z1956,(R (R Z5704 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u49 Z2530 49),Z6954,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3735,Z7683,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1420 60),(R (R Z5101 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2115 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2762 126),(R (R Z7077 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2996 u124 124),(R (R Z7298 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z1026 84),Z4202,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5420,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u60 Z2256 60),Z6630,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R Z352 u103 103),Z3382,(R (R Z7426 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1173,Z4536,Z1173,Z1173⟩,⟨Z1845,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1845,Z1845⟩,⟨(R u45 Z2393 45),Z6863,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z545,Z3591,Z7519,Z545⟩,⟨Z1341,(R (R Z4965 u63 63) u127 127),Z1341,Z1341⟩,⟨Z1975,Z5734,Z1975,Z1975⟩,⟨(R u49 Z2577 49),Z6978,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z719 u80 80),Z3799,Z7715,(R Z719 u80 80)⟩,⟨(R u84 Z1456 84),Z5143,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2162,Z6134,Z2162,Z2162⟩,⟨Z2793,Z7100,Z2793,Z2793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z2848 64),Z7145,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4051,Z7752,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2189,(R (R Z6310 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨(R u1 Z207 1),(R u60 Z3060 60),Z7339,(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),Z4334,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,(R Z5465 u103 103),Z1755,Z1755⟩,⟨(R Z2293 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3454,(R (R Z7448 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R u8 Z1209 8),Z4596,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1865,(R (R Z5624 u63 63) u127 127),Z1865,Z1865⟩,⟨(R (R Z2487 u80 80) u128 128),Z6901,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z573,Z3649,Z7613,Z573⟩,⟨Z1370,Z5007,Z1370,Z1370⟩,⟨Z2036,(R (R Z5801 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u60 Z2633 60),Z7012,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2876,(R (R Z7190 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z934,(R (R Z4118 u63 63) u127 127),Z7794,Z934⟩,⟨(R u93 Z1532 93),Z5242,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2222,Z6386,Z2222,Z2222⟩⟩,⟨⟨Z267,(R u126 Z3202 126),Z7384,Z267⟩,⟨Z1117,Z4401,Z1117,Z1117⟩,⟨(R Z1812 u103 103),(R (R Z5493 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2318 109),Z6813,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z491,Z3498,(R (R Z7471 u16 16) u80 80),Z491⟩,⟨(R Z1251 u72 72),(R (R Z4671 u63 63) u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨(R u113 Z2516 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z601,Z3691,Z7660,Z601⟩,⟨Z1406,(R (R Z5050 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2070,(R (R Z5856 u63 63) u127 127),Z2070,Z2070⟩,⟨(R Z2731 u125 125),Z7057,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2934 113),Z7241,(R u1 Z91 1)⟩,⟨Z981,(R Z4159 u103 103),Z7823,Z981⟩,⟨(R u93 Z1591 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2243,Z6502,Z2243,Z2243⟩⟩,⟨⟨(R u8 Z309 8),Z3327,(R (R Z7411 u16 16) u80 80),(R u8 Z309 8)⟩,⟨Z1146,(R (R Z4511 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1829,Z5536,Z1829,Z1829⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6842,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z512,Z3546,Z7499,Z512⟩,⟨Z1316,Z4923,Z1316,Z1316⟩,⟨Z1962,(R (R Z5716 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u113 Z2550 113),Z6961,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3741,Z7691,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1429 60),Z5110,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2133,Z6090,Z2133,Z2133⟩,⟨Z2770,Z7082,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u60 Z3009 60),(R (R Z7302 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z1030 84),(R Z4222 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2261 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3395,(R (R Z7430 u16 16) u80 80),(R u8 Z359 8)⟩,⟨Z1181,(R (R Z4549 u63 63) u127 127),Z1181,Z1181⟩,⟨Z1849,(R (R Z5576 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u109 Z2412 109),Z6870,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z550,Z3596,Z7532,Z550⟩,⟨Z1347,Z4970,Z1347,Z1347⟩,⟨Z1987,Z5743,Z1987,Z1987⟩,⟨(R u49 Z2588 49),Z6985,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z724,Z3813,Z7721,Z724⟩,⟨(R u29 Z1471 29),Z5152,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2170,Z6154,Z2170,Z2170⟩,⟨Z2817,Z7111,Z2817,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z2852,Z7152,(R u65 Z30 65)⟩,⟨Z883,Z4066,Z7769,Z883⟩,⟨Z1500,Z5208,Z1500,Z1500⟩,⟨Z2204,(R (R Z6323 u16 16) u80 80),Z2204,Z2204⟩⟩,⟨⟨(R u65 Z227 65),(R u64 (R u60 Z3064 60) 64),Z7353,(R u65 Z227 65)⟩,⟨Z1091,Z4351,Z1091,Z1091⟩,⟨Z1761,(R (R Z5472 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u45 Z2299 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z455,Z3460,(R (R Z7455 u16 16) u80 80),Z455⟩,⟨(R u8 Z1221 8),(R (R Z4620 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1869,(R (R Z5637 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u49 Z2495 49),Z6910,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z580,Z3656,Z7634,Z580⟩,⟨Z1383,Z5014,Z1383,Z1383⟩,⟨(R u8 Z2040 8),(R (R Z5813 u63 63) u127 127),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u84 Z2661 84),Z7019,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2885,(R (R Z7194 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),Z4130,Z7803,(R Z957 u20 20)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5253,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2229,Z6418,Z2229,Z2229⟩⟩,⟨⟨Z290,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7395,Z290⟩,⟨Z1122,Z4422,Z1122,Z1122⟩,⟨(R Z1817 u103 103),(R (R Z5505 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2324 109),Z6822,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z498,Z3506,(R (R Z7476 u16 16) u80 80),Z498⟩,⟨(R u29 Z1267 29),Z4696,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1946,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2521 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z611,Z3712,Z7665,Z611⟩,⟨Z1410,Z5064,Z1410,Z1410⟩,⟨(R (R Z2080 u72 72) u103 103),Z5907,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2750,(R (R Z7069 u16 16) u80 80),Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2956,Z7275,(R u1 Z101 1)⟩,⟨(R u84 Z1018 84),Z4170,Z7838,(R u84 Z1018 84)⟩,⟨(R u64 Z1613 64),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u60 Z2248 60),Z6546,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z326,Z3337,(R (R Z7416 u16 16) u80 80),Z326⟩,⟨Z1155,(R Z4523 u103 103),Z1155,Z1155⟩,⟨Z1833,Z5542,Z1833,Z1833⟩,⟨(R u109 Z2362 109),Z6850,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z524,Z3564,Z7505,Z524⟩,⟨Z1323,(R (R Z4936 u63 63) u127 127),Z1323,Z1323⟩,⟨Z1967,(R (R Z5724 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u113 Z2554 113),Z6966,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z692 u16 16),Z3761,Z7700,(R Z692 u16 16)⟩,⟨(R u84 Z1441 84),Z5117,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2145,(R (R Z6111 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u126 Z2775 126),Z7086,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z3047 u124 124) u127 127),Z7308,(R u8 Z146 8)⟩,⟨(R u84 Z1034 84),Z4235,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2272,Z6724,Z2272,Z2272⟩⟩,⟨⟨(R u8 Z366 8),Z3410,(R (R Z7435 u16 16) u80 80),(R u8 Z366 8)⟩,⟨Z1191,Z4555,Z1191,Z1191⟩,⟨Z1853,Z5587,Z1853,Z1853⟩,⟨(R u64 Z2441 64),Z6875,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z556,Z3616,Z7548,Z556⟩,⟨Z1353,Z4979,Z1353,Z1353⟩,⟨Z1995,(R Z5762 u103 103),Z1995,Z1995⟩,⟨Z2600,Z6993,Z2600,Z2600⟩⟩,⟨⟨(R Z748 u16 16),Z3829,Z7735,(R Z748 u16 16)⟩,⟨(R u29 Z1476 29),Z5158,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2174,Z6186,Z2174,Z2174⟩,⟨(R Z2836 u103 103),Z7121,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2841,Z7129,(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z3861,Z7742,(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5167 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2179,(R (R Z6294 u16 16) u80 80),Z2179,Z2179⟩⟩,⟨⟨(R u84 Z177 84),(R u64 (R u60 Z3053 60) 64),Z7314,(R u84 Z177 84)⟩,⟨(R u84 Z1039 84),Z4314,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1729,Z5455,Z1729,Z1729⟩,⟨Z2281,Z6737,Z2281,Z2281⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3432,(R (R Z7440 u16 16) u80 80),(R (R u8 Z377 8) u16 16)⟩,⟨Z1198,Z4564,Z1198,Z1198⟩,⟨Z1858,Z5601,Z1858,Z1858⟩,⟨Z2466,Z6890,Z2466,Z2466⟩⟩,⟨⟨Z562,Z3632,Z7571,Z562⟩,⟨Z1358,(R (R Z4990 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2002,(R (R Z5778 u63 63) u127 127),Z2002,Z2002⟩,⟨(R u113 Z2612 113),Z7002,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2859,Z7161,(R u1 Z36 1)⟩,⟨(R u84 Z920 84),Z4084,Z7777,(R u84 Z920 84)⟩,⟨(R u29 Z1506 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2212,(R (R Z6342 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z247,(R u64 (R u60 Z3069 60) 64),Z7367,Z247⟩,⟨Z1106,(R (R Z4367 u63 63) u127 127),Z1106,Z1106⟩,⟨Z1774,Z5477,Z1774,Z1774⟩,⟨(R u45 Z2306 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z472,Z3467,(R (R Z7462 u16 16) u80 80),Z472⟩,⟨(R u84 Z1232 84),(R Z4635 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z1905 109),(R Z5655 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2509 113),Z6925,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3675,Z7639,(R Z590 u16 16)⟩,⟨Z1392,(R (R Z5028 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u8 Z2046 8),(R Z5828 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2675 u124 124),(R (R Z7038 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2892 u128 128),(R (R Z7199 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z968 84),Z4147,Z7809,(R u84 Z968 84)⟩,⟨(R u29 Z1564 29),Z5263,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2236,Z6458,Z2236,Z2236⟩⟩,⟨⟨(R Z296 u72 72),(R u64 Z3284 64),(R (R Z7402 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1134,Z4455,Z1134,Z1134⟩,⟨Z1822,(R Z5524 u103 103),Z1822,Z1822⟩,⟨(R u45 Z2331 45),Z6832,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z504,Z3533,Z7489,Z504⟩,⟨(R u93 Z1292 93),(R (R Z4719 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,(R (R Z5697 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u49 Z2526 49),Z6949,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3721,Z7671,(R Z616 u80 80)⟩,⟨Z1416,Z5092,Z1416,Z1416⟩,⟨(R u45 Z2089 45),Z5998,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2758 u62 62),(R (R Z7074 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 Z2989 126),(R (R Z7295 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u84 Z1023 84),(R (R Z4187 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1653 u80 80),(R (R Z5302 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2253,Z6602,Z2253,Z2253⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3357,(R (R Z7423 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1169,Z4533,Z1169,Z1169⟩,⟨Z1838,(R Z5560 u103 103),Z1838,Z1838⟩,⟨(R u45 Z2383 45),Z6857,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z541,Z3575,Z7516,Z541⟩,⟨Z1333,Z4960,Z1333,Z1333⟩,⟨Z1972,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1972,Z1972⟩,⟨Z2574,Z6975,Z2574,Z2574⟩⟩,⟨⟨Z714,Z3787,Z7712,Z714⟩,⟨(R u84 Z1450 84),(R (R Z5137 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2158,Z6122,Z2158,Z2158⟩,⟨Z2783,Z7093,Z2783,Z2783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z2845 64),Z7137,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3881,Z7748,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5173,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2184,(R (R Z6306 u16 16) u80 80),Z2184,Z2184⟩⟩,⟨⟨(R u84 Z187 84),(R u64 (R u60 Z3057 60) 64),Z7332,(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),Z4329,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z5460,Z1737,Z1737⟩,⟨Z2290,Z6753,Z2290,Z2290⟩⟩,⟨⟨(R u1 Z408 1),Z3439,(R (R Z7445 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1203,(R Z4591 u103 103),Z1203,Z1203⟩,⟨Z1862,Z5612,Z1862,Z1862⟩,⟨(R (R Z2484 u80 80) u128 128),Z6896,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z567,Z3642,Z7590,Z567⟩,⟨Z1365,Z4997,Z1365,Z1365⟩,⟨Z2033,(R Z5792 u103 103),Z2033,Z2033⟩,⟨(R u113 Z2616 113),Z7009,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2870,Z7181,(R u1 Z41 1)⟩,⟨(R u84 Z925 84),Z4100,Z7783,(R u84 Z925 84)⟩,⟨(R u93 Z1529 93),Z5230,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2218,Z6362,Z2218,Z2218⟩⟩,⟨⟨(R u8 Z261 8),(R u45 (R u29 Z3124 29) 45),Z7380,(R u8 Z261 8)⟩,⟨Z1113,Z4386,Z1113,Z1113⟩,⟨Z1799,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1799,Z1799⟩,⟨(R u109 Z2314 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z486,Z3493,(R (R Z7468 u16 16) u80 80),Z486⟩,⟨(R u84 Z1240 84),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨(R u113 Z2513 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z595,Z3682,Z7646,Z595⟩,⟨Z1396,(R (R Z5041 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2051,Z5843,Z2051,Z2051⟩,⟨(R u113 Z2714 113),Z7054,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z88,(R u113 Z2927 113),Z7238,Z88⟩,⟨(R u84 Z972 84),Z4155,Z7819,(R u84 Z972 84)⟩,⟨(R u93 Z1581 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2240,Z6478,Z2240,Z2240⟩⟩,⟨⟨Z300,Z3319,(R (R Z7406 u16 16) u80 80),Z300⟩,⟨Z1143,Z4470,Z1143,Z1143⟩,⟨Z1826,Z5533,Z1826,Z1826⟩,⟨(R u45 Z2338 45),Z6839,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z509,Z3542,Z7494,Z509⟩,⟨Z1309,Z4911,Z1309,Z1309⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨(R u49 Z2531 49),Z6956,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3737,Z7688,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1423 60),Z5104,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2116 109),Z6054,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2764,(R (R Z7078 u16 16) u80 80),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2999,(R (R Z7299 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z1027 84),Z4215,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5422,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2257,Z6658,Z2257,Z2257⟩⟩,⟨⟨(R u8 Z354 8),Z3392,(R (R Z7427 u16 16) u80 80),(R u8 Z354 8)⟩,⟨Z1175,Z4538,Z1175,Z1175⟩,⟨Z1846,Z5567,Z1846,Z1846⟩,⟨(R u45 Z2395 45),Z6864,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z546,Z3593,Z7520,Z546⟩,⟨Z1342,Z4966,Z1342,Z1342⟩,⟨Z1976,(R (R Z5737 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u49 Z2578 49),Z6980,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z720 u80 80),Z3800,Z7716,(R Z720 u80 80)⟩,⟨(R Z1462 u124 124),Z5144,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2164,Z6138,Z2164,Z2164⟩,⟨Z2794,Z7105,Z2794,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z2849 64),Z7146,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4056,Z7754,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5183,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2197,(R (R Z6311 u16 16) u80 80),Z2197,Z2197⟩⟩,⟨⟨Z218,(R u60 Z3061 60),Z7341,Z218⟩,⟨(R u93 Z1082 93),Z4336,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨(R Z2294 u124 124),Z6768,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3455,(R (R Z7451 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u8 Z1211 8),Z4603,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1866,(R Z5627 u103 103),Z1866,Z1866⟩,⟨(R u49 Z2490 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z574,Z3651,Z7614,Z574⟩,⟨Z1374,Z5008,Z1374,Z1374⟩,⟨(R u8 Z2037 8),(R (R Z5806 u63 63) u127 127),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u60 Z2645 60),Z7016,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2878,(R (R Z7191 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z936,(R (R Z4119 u63 63) u127 127),Z7797,Z936⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5246 u63 63) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2223,Z6390,Z2223,Z2223⟩⟩,⟨⟨Z281,(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7385,Z281⟩,⟨Z1118,Z4403,Z1118,Z1118⟩,⟨(R Z1813 u103 103),(R (R Z5498 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2319 109),Z6818,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z492,Z3500,(R (R Z7472 u16 16) u80 80),Z492⟩,⟨Z1254,(R (R Z4672 u63 63) u127 127),Z1254,Z1254⟩,⟨Z1942,(R (R Z5679 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u113 Z2517 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z605,Z3707,Z7661,Z605⟩,⟨Z1407,(R (R Z5053 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2073,(R (R Z5859 u63 63) u127 127),Z2073,Z2073⟩,⟨Z2734,Z7060,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2942 u125 125),Z7259,(R u1 Z92 1)⟩,⟨Z988,(R Z4160 u103 103),Z7828,Z988⟩,⟨(R u93 Z1593 93),(R Z5286 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2244,Z6534,Z2244,Z2244⟩⟩,⟨⟨(R u8 Z310 8),Z3328,(R (R Z7412 u16 16) u80 80),(R u8 Z310 8)⟩,⟨Z1147,(R (R Z4512 u63 63) u127 127),Z1147,Z1147⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨(R u109 Z2359 109),Z6843,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z518,Z3547,Z7501,Z518⟩,⟨Z1318,Z4928,Z1318,Z1318⟩,⟨Z1963,(R Z5717 u103 103),Z1963,Z1963⟩,⟨(R u113 Z2551 113),Z6962,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3756,Z7695,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1432 60),Z5111,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨(R u126 Z2771 126),Z7083,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3041,(R (R Z7303 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z1031 84),(R Z4224 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5430 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2262 60),Z6721,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u8 Z360 8),Z3397,(R (R Z7431 u16 16) u80 80),(R u8 Z360 8)⟩,⟨Z1182,(R (R Z4550 u63 63) u127 127),Z1182,Z1182⟩,⟨Z1850,Z5577,Z1850,Z1850⟩,⟨(R u109 Z2421 109),Z6871,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z551,Z3613,Z7533,Z551⟩,⟨Z1348,(R Z4971 u103 103),Z1348,Z1348⟩,⟨Z1989,(R (R Z5746 u63 63) u127 127),Z1989,Z1989⟩,⟨(R u49 Z2589 49),Z6986,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z745 u16 16),Z3816,Z7730,(R Z745 u16 16)⟩,⟨(R u29 Z1472 29),Z5153,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2171,Z6155,Z2171,Z2171⟩,⟨Z2820,Z7113,Z2820,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2853,Z7153,(R u65 Z31 65)⟩,⟨Z901,Z4070,Z7770,Z901⟩,⟨(R u29 Z1501 29),Z5211,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2207,(R (R Z6326 u16 16) u80 80),Z2207,Z2207⟩⟩,⟨⟨(R u65 Z232 65),(R u64 (R u60 Z3065 60) 64),Z7355,(R u65 Z232 65)⟩,⟨Z1095,Z4354,Z1095,Z1095⟩,⟨Z1762,(R Z5473 u103 103),Z1762,Z1762⟩,⟨(R u45 Z2300 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z459,Z3462,(R (R Z7456 u16 16) u80 80),Z459⟩,⟨(R Z1223 u20 20),(R Z4624 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1870,(R (R Z5642 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u49 Z2505 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z581,Z3660,Z7635,Z581⟩,⟨Z1388,(R (R Z5020 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2041,(R Z5818 u103 103),Z2041,Z2041⟩,⟨(R u84 Z2664 84),Z7022,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2887 u128 128),(R (R Z7195 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),Z4132,Z7804,(R Z958 u20 20)⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨Z2230,Z6434,Z2230,Z2230⟩⟩,⟨⟨Z291,(R u126 (R Z3209 u125 125) 126),(R (R Z7398 u16 16) u80 80),Z291⟩,⟨Z1125,Z4426,Z1125,Z1125⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R u109 Z2326 109),Z6823,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z499,Z3527,(R (R Z7477 u16 16) u80 80),Z499⟩,⟨Z1278,(R (R Z4705 u63 63) u127 127),Z1278,Z1278⟩,⟨Z1947,Z5688,Z1947,Z1947⟩,⟨Z2522,(R (R Z6943 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z612 u80 80),Z3715,Z7667,(R Z612 u80 80)⟩,⟨Z1411,Z5068,Z1411,Z1411⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5970 u16 16) u80 80),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2753,(R (R Z7070 u16 16) u80 80),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 Z2962 60),Z7278,(R u1 Z102 1)⟩,⟨(R u84 Z1019 84),Z4174,Z7840,(R u84 Z1019 84)⟩,⟨(R u64 Z1619 64),Z5292,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2249,Z6570,Z2249,Z2249⟩⟩,⟨⟨Z340,Z3339,(R (R Z7417 u16 16) u80 80),Z340⟩,⟨Z1158,(R Z4524 u103 103),Z1158,Z1158⟩,⟨Z1834,(R (R Z5550 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6851,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z528,Z3566,Z7506,Z528⟩,⟨Z1327,Z4955,Z1327,Z1327⟩,⟨Z1968,(R Z5725 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2555 113),Z6971,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z693 u16 16),Z3763,Z7701,(R Z693 u16 16)⟩,⟨Z1442,Z5122,Z1442,Z1442⟩,⟨Z2150,Z6113,Z2150,Z2150⟩,⟨Z2776,Z7088,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z3048 u124 124) u127 127),Z7309,(R u8 Z159 8)⟩,⟨(R u84 Z1035 84),Z4239,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5442 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2273,Z6725,Z2273,Z2273⟩⟩,⟨⟨(R u8 Z369 8),Z3417,(R (R Z7436 u16 16) u80 80),(R u8 Z369 8)⟩,⟨Z1193,Z4556,Z1193,Z1193⟩,⟨Z1854,Z5593,Z1854,Z1854⟩,⟨(R u64 Z2447 64),(R (R Z6886 u16 16) u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z557,Z3617,Z7550,Z557⟩,⟨Z1354,Z4980,Z1354,Z1354⟩,⟨Z1996,(R Z5763 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2602 113),Z6994,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z750,Z3830,Z7736,Z750⟩,⟨(R u29 Z1477 29),Z5159,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2175,Z6194,Z2175,Z2175⟩,⟨(R (R Z2837 u103 103) u127 127),Z7122,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z2842 64),Z7130,(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z3866,Z7743,(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5168 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2180,(R (R Z6298 u16 16) u80 80),Z2180,Z2180⟩⟩,⟨⟨(R u84 Z181 84),(R u60 Z3054 60),Z7318,(R u84 Z181 84)⟩,⟨(R u84 Z1040 84),Z4318,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1730,Z5457,Z1730,Z1730⟩,⟨Z2283,Z6741,Z2283,Z2283⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3433,(R (R Z7441 u16 16) u80 80),(R (R u8 Z378 8) u16 16)⟩,⟨Z1199,Z4576,Z1199,Z1199⟩,⟨Z1859,Z5603,Z1859,Z1859⟩,⟨Z2472,Z6891,Z2472,Z2472⟩⟩,⟨⟨Z563,Z3633,Z7576,Z563⟩,⟨Z1359,Z4991,Z1359,Z1359⟩,⟨Z2030,(R (R Z5782 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u113 Z2613 113),Z7003,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2863,Z7163,(R u1 Z37 1)⟩,⟨(R u84 Z921 84),Z4087,Z7779,(R u84 Z921 84)⟩,⟨(R u29 Z1508 29),Z5224,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2213,(R (R Z6343 u16 16) u80 80),Z2213,Z2213⟩⟩,⟨⟨(R u8 Z250 8),(R u64 (R u60 Z3070 60) 64),Z7372,(R u8 Z250 8)⟩,⟨Z1107,(R (R Z4368 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1787,(R (R Z5480 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u45 Z2307 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z475,Z3488,(R (R Z7463 u16 16) u80 80),Z475⟩,⟨(R u84 Z1234 84),(R Z4636 u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2510 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3677,Z7641,(R Z591 u16 16)⟩,⟨Z1393,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1393,Z1393⟩,⟨(R u8 Z2048 8),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u49 Z2682 49),Z7039,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u49 Z2895 49),(R (R Z7200 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z969 84),Z4151,Z7812,(R u84 Z969 84)⟩,⟨(R u29 Z1565 29),Z5264,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2237,Z6462,Z2237,Z2237⟩⟩,⟨⟨(R Z297 u72 72),(R u64 (R (R Z3288 u62 62) u63 63) 64),(R (R Z7403 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1137,(R (R Z4466 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1823,Z5527,Z1823,Z1823⟩,⟨(R u45 Z2333 45),Z6833,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z506,Z3536,Z7490,Z506⟩,⟨(R u93 Z1293 93),(R (R Z4720 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1953,Z5698,Z1953,Z1953⟩,⟨(R u49 Z2528 49),Z6952,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3724,Z7676,(R Z617 u80 80)⟩,⟨(R u60 Z1417 60),Z5096,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2090 45),Z6030,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2759 u62 62),(R (R Z7075 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 Z2990 126),(R (R Z7296 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z1024 84),(R (R Z4188 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1654 u128 128),(R (R Z5306 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u60 Z2254 60),Z6606,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3359,(R (R Z7424 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1171,Z4534,Z1171,Z1171⟩,⟨Z1839,(R Z5561 u103 103),Z1839,Z1839⟩,⟨(R u45 Z2384 45),Z6858,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z543,Z3581,Z7517,Z543⟩,⟨Z1336,Z4961,Z1336,Z1336⟩,⟨Z1973,Z5732,Z1973,Z1973⟩,⟨Z2575,Z6976,Z2575,Z2575⟩⟩,⟨⟨Z715,Z3793,Z7713,Z715⟩,⟨Z1451,Z5141,Z1451,Z1451⟩,⟨Z2159,Z6126,Z2159,Z2159⟩,⟨Z2787,Z7095,Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2846,Z7138,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3890,Z7749,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z5174,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2185,(R (R Z6307 u16 16) u80 80),Z2185,Z2185⟩⟩,⟨⟨(R Z189 u72 72),(R u64 (R u60 Z3058 60) 64),Z7335,(R Z189 u72 72)⟩,⟨(R u93 Z1070 93),Z4331,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,(R (R Z5463 u63 63) u127 127),Z1749,Z1749⟩,⟨(R Z2291 u124 124),Z6757,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z429,Z3451,(R (R Z7446 u16 16) u80 80),Z429⟩,⟨(R u8 Z1204 8),(R Z4592 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1863,(R (R Z5616 u63 63) u127 127),Z1863,Z1863⟩,⟨(R (R Z2485 u80 80) u128 128),Z6897,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z568,Z3644,Z7607,Z568⟩,⟨Z1368,(R (R Z5001 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u8 Z2034 8),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2617 113),Z7010,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2872,(R (R Z7188 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z926,Z4107,Z7784,Z926⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5231,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2219,Z6366,Z2219,Z2219⟩⟩,⟨⟨(R u8 Z262 8),(R u45 (R u29 Z3125 29) 45),Z7381,(R u8 Z262 8)⟩,⟨Z1114,(R Z4390 u103 103),Z1114,Z1114⟩,⟨Z1800,Z5489,Z1800,Z1800⟩,⟨(R u109 Z2315 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z488,Z3495,(R (R Z7469 u16 16) u80 80),Z488⟩,⟨Z1242,Z4655,Z1242,Z1242⟩,⟨Z1931,(R (R Z5671 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u113 Z2514 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z599,Z3684,Z7653,Z599⟩,⟨Z1400,(R (R Z5046 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2067,(R (R Z5846 u63 63) u127 127),Z2067,Z2067⟩,⟨(R u113 Z2719 113),Z7055,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u113 Z2928 113),Z7239,(R u1 Z89 1)⟩,⟨Z979,Z4156,Z7820,Z979⟩,⟨(R u93 Z1582 93),Z5279,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2241,Z6485,Z2241,Z2241⟩⟩,⟨⟨(R u8 Z303 8),Z3320,(R (R Z7408 u16 16) u80 80),(R u8 Z303 8)⟩,⟨Z1144,Z4492,Z1144,Z1144⟩,⟨Z1827,(R Z5534 u103 103),Z1827,Z1827⟩,⟨(R u109 Z2356 109),Z6840,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z510,Z3543,Z7495,Z510⟩,⟨Z1310,Z4916,Z1310,Z1310⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨(R u49 Z2532 49),Z6959,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3738,Z7689,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1425,Z5106,Z1425,Z1425⟩,⟨(R u109 Z2121 109),Z6055,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2768 126),(R (R Z7079 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 Z3003 60),(R (R Z7300 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1028 84),Z4216,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5425,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u60 Z2258 60),Z6714,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u8 Z356 8),Z3393,(R (R Z7428 u16 16) u80 80),(R u8 Z356 8)⟩,⟨Z1177,Z4539,Z1177,Z1177⟩,⟨Z1847,Z5568,Z1847,Z1847⟩,⟨(R u45 Z2397 45),Z6867,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z547,Z3594,Z7524,Z547⟩,⟨Z1343,Z4967,Z1343,Z1343⟩,⟨Z1983,Z5738,Z1983,Z1983⟩,⟨(R u49 Z2579 49),Z6982,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z721 u80 80),Z3810,Z7719,(R Z721 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2165,Z6142,Z2165,Z2165⟩,⟨Z2797,Z7107,Z2797,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2850,Z7148,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4062,Z7756,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2198,(R (R Z6314 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨(R u65 Z221 65),(R u60 Z3062 60),Z7346,(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z4344,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1759,Z5468,Z1759,Z1759⟩,⟨(R u45 Z2297 45),Z6772,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3456,(R (R Z7453 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R u8 Z1215 8),Z4608,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1867,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1867,Z1867⟩,⟨(R u49 Z2491 49),Z6905,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z575,Z3652,Z7618,Z575⟩,⟨Z1377,(R (R Z5011 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2038,Z5807,Z2038,Z2038⟩,⟨(R Z2651 u20 20),Z7017,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2879,(R (R Z7192 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z953,(R (R Z4120 u63 63) u127 127),Z7798,Z953⟩,⟨(R u93 Z1534 93),Z5247,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2224,Z6402,Z2224,Z2224⟩⟩,⟨⟨Z282,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7386,Z282⟩,⟨Z1119,(R (R Z4418 u63 63) u127 127),Z1119,Z1119⟩,⟨(R Z1814 u103 103),Z5499,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2321 109),Z6819,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z496,Z3503,(R (R Z7474 u16 16) u80 80),Z496⟩,⟨(R u29 Z1255 29),(R (R Z4691 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R Z5682 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2518 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z606,Z3708,Z7662,Z606⟩,⟨Z1408,Z5058,Z1408,Z1408⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5865 u63 63) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2737,Z7066,Z2737,Z2737⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2946,Z7267,(R u1 Z99 1)⟩,⟨(R u84 Z1016 84),Z4162,Z7830,(R u84 Z1016 84)⟩,⟨(R Z1604 u127 127),(R Z5287 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u60 Z2245 60),Z6538,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z316,Z3333,(R (R Z7414 u16 16) u80 80),Z316⟩,⟨Z1148,Z4518,Z1148,Z1148⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨(R u109 Z2360 109),Z6848,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z519,Z3553,Z7502,Z519⟩,⟨Z1321,(R Z4929 u103 103),Z1321,Z1321⟩,⟨Z1964,Z5719,Z1964,Z1964⟩,⟨(R u113 Z2552 113),Z6963,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3758,Z7697,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1434 u20 20),(R (R Z5114 u63 63) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2138,Z6106,Z2138,Z2138⟩,⟨Z2773,Z7084,Z2773,Z2773⟩⟩⟩,⟨⟨⟨Z139,Z3045,(R (R Z7305 u16 16) u80 80),Z139⟩,⟨(R u84 Z1032 84),Z4228,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2269,Z6722,Z2269,Z2269⟩⟩,⟨⟨(R u8 Z363 8),Z3399,(R (R Z7432 u16 16) u80 80),(R u8 Z363 8)⟩,⟨Z1184,(R (R Z4551 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1851,(R (R Z5580 u63 63) u127 127),Z1851,Z1851⟩,⟨(R (R Z2433 u103 103) u127 127),Z6872,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z554,Z3614,Z7546,Z554⟩,⟨Z1349,Z4974,Z1349,Z1349⟩,⟨Z1990,(R (R Z5749 u63 63) u127 127),Z1990,Z1990⟩,⟨(R u49 Z2590 49),Z6988,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z746 u16 16),Z3823,Z7733,(R Z746 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5156 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2172,(R (R Z6174 u16 16) u80 80),Z2172,Z2172⟩,⟨(R (R Z2834 u103 103) u127 127),Z7114,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z2855 64),Z7156,(R u65 Z32 65)⟩,⟨(R Z905 u20 20),Z4074,Z7771,(R Z905 u20 20)⟩,⟨(R u29 Z1502 29),Z5213,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2209,(R (R Z6334 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨(R u65 Z233 65),(R u60 Z3066 60),Z7360,(R u65 Z233 65)⟩,⟨Z1096,Z4355,Z1096,Z1096⟩,⟨Z1763,Z5474,Z1763,Z1763⟩,⟨(R u45 Z2302 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z462,Z3463,(R (R Z7457 u16 16) u80 80),Z462⟩,⟨(R u84 Z1228 84),(R Z4627 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z1873 45),(R (R Z5646 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2506 113),Z6922,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z585,Z3671,Z7636,Z585⟩,⟨Z1389,(R Z5021 u103 103),Z1389,Z1389⟩,⟨(R u8 Z2043 8),(R Z5819 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u84 Z2667 84),Z7023,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2888 u128 128),(R (R Z7196 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),Z4134,Z7805,(R Z959 u20 20)⟩,⟨(R u29 Z1554 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2232,Z6450,Z2232,Z2232⟩⟩,⟨⟨Z293,(R u64 (R u60 Z3281 60) 64),(R (R Z7399 u16 16) u80 80),Z293⟩,⟨Z1131,Z4432,Z1131,Z1131⟩,⟨Z1819,Z5516,Z1819,Z1819⟩,⟨(R (R u109 Z2328 109) u125 125),Z6829,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z501,Z3528,(R (R Z7481 u16 16) u80 80),Z501⟩,⟨(R u93 Z1281 93),(R (R Z4707 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,(R (R Z5692 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u49 Z2523 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3716,Z7668,(R Z613 u80 80)⟩,⟨Z1412,(R (R Z5072 u63 63) u127 127),Z1412,Z1412⟩,⟨(R Z2082 u72 72),Z5982,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2755 u62 62),(R (R Z7071 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 Z2978 126),Z7280,(R u1 Z103 1)⟩,⟨(R u84 Z1020 84),Z4175,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u64 Z1624 64),Z5293,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u60 Z2250 60),Z6574,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z343,Z3341,(R (R Z7419 u16 16) u80 80),Z343⟩,⟨Z1160,Z4527,Z1160,Z1160⟩,⟨Z1835,Z5552,Z1835,Z1835⟩,⟨(R u109 Z2364 109),Z6853,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z531,Z3569,Z7512,Z531⟩,⟨Z1328,Z4956,Z1328,Z1328⟩,⟨Z1969,(R Z5726 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2556 113),Z6972,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z694 u16 16),Z3765,Z7705,(R Z694 u16 16)⟩,⟨(R u84 Z1444 84),(R (R Z5126 u63 63) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u126 Z2777 126),Z7089,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3049 u124 124),Z7310,(R Z165 u20 20)⟩,⟨(R u84 Z1036 84),(R (R Z4250 u63 63) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5445,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2275,Z6726,Z2275,Z2275⟩⟩,⟨⟨(R u8 Z372 8),Z3424,(R (R Z7437 u16 16) u80 80),(R u8 Z372 8)⟩,⟨Z1195,(R Z4559 u103 103),Z1195,Z1195⟩,⟨Z1855,(R (R Z5597 u63 63) u127 127),Z1855,Z1855⟩,⟨(R u64 Z2449 64),Z6887,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z559,Z3618,Z7552,Z559⟩,⟨Z1355,Z4981,Z1355,Z1355⟩,⟨Z1999,(R Z5764 u103 103),Z1999,Z1999⟩,⟨(R u113 Z2603 113),Z6995,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z767,Z3840,Z7738,Z767⟩,⟨(R u29 Z1478 29),Z5160,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2176,Z6202,Z2176,Z2176⟩,⟨(R (R Z2838 u103 103) u127 127),Z7124,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38049 ok38049)
