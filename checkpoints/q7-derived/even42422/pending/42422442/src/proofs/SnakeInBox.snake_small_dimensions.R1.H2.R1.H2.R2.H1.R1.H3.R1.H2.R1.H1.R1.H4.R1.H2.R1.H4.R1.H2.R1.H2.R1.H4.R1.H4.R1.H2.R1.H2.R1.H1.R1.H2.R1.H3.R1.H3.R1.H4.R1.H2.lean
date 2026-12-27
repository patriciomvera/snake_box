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
private def s34217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 8560181053094384680996) (lf 57349)) (node (lf 999886538786652302) (lf 116561118134339) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (node (lf 119311441666201) (lf 7305586270103599759372) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 10268778631) (lf 3506487) (lf 8560226107782356140102) (lf 10268778631)) (node (lf 11745468587) (lf 7379472332187444281368) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 1008923976489680950) (lf 48933166948361) (lf 48933166948361)) (node (lf 843877) (lf 6051207674188580175886) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 783712102304301084) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323533) (lf 1071941932995690510) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 8560027921910960783380) (lf 16175145161) (lf 16175145161))) (node (node (lf 7896026205551422750854) (lf 819741998096760862) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 918839887703670814) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 7969633025762309292040) (lf 117112149942421) (lf 117112149942421)) (node (lf 64329148440629) (lf 129754184122416) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 7305793455477668479024) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 954873085252239432) (lf 12148121765) (lf 12148121765)) (node (lf 1614019) (lf 123156979892270) (lf 1614019) (lf 1614019)) (node (lf 778315) (lf 6125057699778824273932) (lf 778315) (lf 778315))) (node (node (lf 1155085) (lf 3293511) (lf 8781695132953935151192) (lf 1155085)) (node (lf 59927477723173) (lf 864791194214252568) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 16107700302) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 135249460641806) (lf 1990851) (lf 1990851))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 123158188490780) (lf 16308953267) (lf 16308953267)) (node (lf 52232104501263) (lf 15570526312) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057873069) (lf 135249997512726) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10330573028832560971784) (lf 131954482855966) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 963857187447881758) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106587207) (lf 129751499767816) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805928259798) (lf 127556503011396) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 7674737348549831868472) (lf 11074117765)) (node (lf 15503646887) (lf 16107462734) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 7527172400960118521908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 7969786150348663422988) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828892453707908) (lf 3424597) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433647) (lf 1008918476918194200) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 1008922878454431820) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 8707655914397899292686) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957683957892) (lf 711654507528044572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 1008922875233206300) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 828759098861748272) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449731119) (lf 9002983967960930648086) (lf 7449731119) (lf 7449731119))) (node (node (lf 972878684850651272) (lf 105564794544174) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548459) (lf 1008906383632285740) (lf 1548459) (lf 1548459)) (node (lf 122610110881991) (lf 7674737322161552801800) (lf 122610110881991) (lf 122610110881991)) (node (lf 958569) (lf 130857453863016) (lf 958569) (lf 958569)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 9076897063737167347768) (lf 4765048839)) (node (lf 15637815461) (lf 7379400274593406222360) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575395639430) (lf 954868686333313078) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6376054815) (lf 8560181039900245147660) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739465) (lf 3514795) (lf 1006739465) (lf 1006739465)) (node (lf 105015105872015) (lf 7526983236581629083676) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 792718755963994124) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 82473304375316) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985504407) (lf 107212853329948) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796951) (lf 783713201815928862) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 1071965573368102982) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 135250937036836) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 103914386137229) (lf 123157382455348) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581245) (lf 7822338316140471222316) (lf 1581245) (lf 1581245)) (node (lf 1777753) (lf 7231763265011608305676) (lf 1777753) (lf 1777753)) (node (lf 15839494332) (lf 7231916400593078714404) (lf 15839494332) (lf 15839494332))))) (node (node (node (node (lf 1204357) (lf 3358987) (lf 9076770951952484466724) (lf 1204357)) (node (lf 303139) (lf 15033958435) (lf 303139) (lf 303139)) (node (lf 864796144030826654) (lf 918839888777412654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709622395033) (lf 91268860657676) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187370117) (lf 3440955) (lf 9002983994349209714758) (lf 110511187370117)) (node (lf 15772016811) (lf 1080958478769815576) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 109964048318536) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 90169483231246) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 7379508363183486566428) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117504253868195217548) (lf 882790749048438804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 9076770943156391444500) (lf 15906726091) (lf 15906726091))) (node (node (lf 48929945346069) (lf 900806791725080606) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 123158188507166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237781) (lf 7969660047360073564168) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706483601589) (lf 107764488110136) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 8560181059691454447664) (lf 2483101701)) (node (lf 15369281669) (lf 131954818703432) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 1080981569990737966) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 8560027917512914272268) (lf 1827037) (lf 1827037))) (node (node (lf 5167751181) (lf 3375437) (lf 9076870059731589120088) (lf 5167751181)) (node (lf 90673421238059478307651596) (lf 900825488791502872) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906181) (lf 131955758202966) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852597349) (lf 7231862345302922264590) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657349) (lf 107215269855256) (lf 86321931657349) (lf 86321931657349)) (node (lf 29140480991253) (lf 7822320292945868685340) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 16510050422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 7231862349700968775702) (lf 16175177957) (lf 16175177957))) (node (node (lf 101715094462601) (lf 105564660326444) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 1080980469405351966) (lf 12953526453) (lf 12953526453)) (node (lf 47834326425623) (lf 7305703361494888349704) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805122822326) (lf 127556637229126) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 7969930289725995352120) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 123159530725460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 1008918478797242420) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305037) (lf 9076590794773249785868) (lf 15101305037) (lf 15101305037))) (node (node (lf 5301854223) (lf 3408215) (lf 5301854223) (lf 5301854223)) (node (lf 61026184060943) (lf 123155503497240) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181295691) (lf 131955623100494) (lf 7181295691) (lf 7181295691)) (node (lf 16443547813) (lf 7305793436785970806798) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836387863) (lf 810733699330375708) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 972874286937866288) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131957436268774) (lf 9076897045045469675542) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 221203) (lf 95668451000366) (lf 221203) (lf 221203)) (node (lf 1564827) (lf 105564659630124) (lf 1564827) (lf 1564827)) (node (lf 135804250415255) (lf 9076689871766028861448) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597305) (lf 135255768875116) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 9002902928456405270596) (lf 13355786375)) (node (lf 12416589961) (lf 1080949682676662296) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 7527172402059630149686) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321431) (lf 8560226075896518934540) (lf 15101321431) (lf 15101321431))) (node (node (lf 5435940873) (lf 3211625) (lf 5435940873) (lf 5435940873)) (node (lf 8781505959783715651750) (lf 6420241642551826022428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 698140415144149006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 91269397528596) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 963856087936163868) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 864790095105261598) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 1044953871208480856) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 114360350015526) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 990895282651873428) (lf 900819985864613942) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 131952938696748) (lf 12684992669) (lf 12684992669)) (node (lf 5973401673) (lf 8781289767206029213708) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 7231952429390097743908) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 7969822193439333613606) (lf 1204359)) (node (lf 1368227) (lf 16107700387) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 123158188638254) (lf 106115624304824) (lf 106115624304824)) (node (lf 977398781112287384) (lf 108861046964236) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1138699) (lf 3350935) (lf 9076843028238220197958) (lf 1138699)) (node (lf 26941055131685) (lf 783709903281045528) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125765) (lf 131954818678856) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876131) (lf 107761669537806) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7896026204447548293148) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 11007123492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458493610) (lf 96767089967126) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 31337759285257) (lf 89620801503262) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 7822320294045380313118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 90169080578056) (lf 134705007206597) (lf 134705007206597)) (node (lf 1103514964915290292) (lf 127555697705016) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 8781623053369664536624) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 963882476215304259) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 1080963978207084596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827027) (lf 6789149493632830849036) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 3490125) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 963875883574804504) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 1080976074177347656) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 8781388847497343172622) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 107212584894488) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864341) (lf 7822338307344378200092) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523156041) (lf 891802896575283236) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057627309) (lf 9076536757075279380502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307280490633) (lf 918828892922937388) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 783720898397323308) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103367511432038939215151174) (lf 7305739390291907379208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913369) (lf 129756331606096) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 8560262128882793775160) (lf 1543577607)) (node (lf 12416589991) (lf 123159664312387) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821732469624815622) (lf 131953475567668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1810645) (lf 7305793435686459179020) (lf 1810645) (lf 1810645))) (node (node (lf 96217938911371) (lf 3539287) (lf 96217938911371) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 1008923974476415000) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772246155) (lf 131956429455444) (lf 15772246155) (lf 15772246155)) (node (lf 7986815079) (lf 9076680867865308987406) (lf 7986815079) (lf 7986815079))) (node (node (lf 30238650327047) (lf 107215269888028) (lf 30238650327047) (lf 30238650327047)) (node (lf 6936804533563976614036) (lf 774706002561171486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 891820488761327684) (lf 5704933395) (lf 5704933395)) (node (lf 131957436235950) (lf 107763145932836) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1269907) (lf 131953073610798) (lf 1269907) (lf 1269907)) (node (lf 855787295240175770) (lf 131954281644076) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 122609976533143) (lf 8560262102494514708488) (lf 122609976533143) (lf 122609976533143)) (node (lf 729145) (lf 6789149506826970382372) (lf 729145) (lf 729145)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 9002947964452679057476) (lf 11208417415)) (node (lf 828759099600830600) (lf 7379409281792660979736) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 1080973873946099766) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025179345) (lf 8707836057283482812428) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5436219405) (lf 3244397) (lf 5436219405) (lf 5436219405)) (node (lf 8781505959233624260750) (lf 7379472334386467536924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 747682759824424974) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 108861583835156) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488007) (lf 131951864864796) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 1080962877219045406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 76974940848136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13651122103080490516530) (lf 134151559610406) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10551816850382935736334) (lf 109964048269347) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 6715425586424339398702) (lf 4228309039) (lf 4228309039)) (node (lf 48933972287513) (lf 81373255860236) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 8707691955289546227748) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3162391) (lf 8781623047872106397734) (lf 1335435)) (node (lf 29140078338053) (lf 918844288233209928) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 1080973873409228846) (lf 565315) (lf 565315)) (node (lf 761939) (lf 129751768203276) (lf 761939) (lf 761939))) (node (node (lf 13624254603) (lf 3293509) (lf 8781623070961850581072) (lf 13624254603)) (node (lf 33538393350181) (lf 7379508360984463310872) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 131955087114316) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 127552879132686) (lf 1892515) (lf 1892515))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 918839887569453084) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 13153894427) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639370194860933196) (lf 114359276273686) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10330428896601853558792) (lf 963877533244899358) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 7896125284738862252062) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 108860778528776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 135252279214136) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 7674728341350577111096) (lf 10000343173)) (node (lf 12282355879) (lf 116561319460942) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 954868686199095348) (lf 117111478853765) (lf 117111478853765)) (node (lf 1728667) (lf 8560036924712169029644) (lf 1728667) (lf 1728667))) (node (node (lf 918820095354028164) (lf 3457359) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8707655931444491223180) (lf 7822320290746845429784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 1080980472223924296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 7969741115451901263886) (lf 15906709733) (lf 15906709733))) (node (node (lf 6641530511650192507012) (lf 123155503407128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 954848888547295260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 792724804284579878) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855504637150434525356) (lf 9002902903167637831702) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 972861642219094152) (lf 131952939393068) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 417835) (lf 1008905284120641580) (lf 417835) (lf 417835)) (node (lf 103367511432038389123694614) (lf 7305793433487435923464) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974905) (lf 130856380121176) (lf 974905) (lf 974905)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 9076770962947600744504) (lf 2617368583)) (node (lf 15637880999) (lf 16107962563) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575462789314) (lf 131956429193268) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1810589) (lf 8707745985290935238668) (lf 1810589) (lf 1810589))) (node (node (lf 95667109314694) (lf 3473755) (lf 95667109314694) (lf 95667109314694)) (node (lf 97318524477583) (lf 6420178592157042720796) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921869) (lf 891797947497889800) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927719) (lf 8560226076996030562318) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546408279781031942) (lf 918823944650850332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 6641611579735509680158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1107993270875504708) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 127554355527716) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164980977407000588) (lf 900818886352986164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 7896107278036934131756) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 78074720927756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443613373) (lf 8560036937906308562980) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1122313) (lf 3522869) (lf 9003056050843736145988) (lf 1122313)) (node (lf 1044936280432230536) (lf 1080950782188306456) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933703852101) (lf 963870381587415094) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709958095064) (lf 9003074034455920082956) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10035389090457404407816) (lf 3539315) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 11879702701) (lf 7895981168451274506268) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301381) (lf 891797947900542990) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621353597059760200) (lf 129752305074196) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7895918115861830975622) (lf 783713201077731358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 7896026205547059920926) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 7969624018563054534664) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 108863462883376) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664369572064459407374) (lf 112163071557699) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516143) (lf 1008905284254859310) (lf 516143) (lf 516143)) (node (lf 119311441764553) (lf 9076464693983683182604) (lf 119311441764553) (lf 119311441764553)) (node (lf 3482023) (lf 7305793448880598712356) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 8560262117887677497380) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 116561320345684) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 1008906383766503470) (lf 12819292335) (lf 12819292335)) (node (lf 123709622493385) (lf 7674521151578461880332) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110511187370119) (lf 3522871) (lf 9002947965552190685254) (lf 110511187370119)) (node (lf 11611234443) (lf 7527046284777389129752) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1080981570527608886) (lf 57729259970569) (lf 57729259970569)) (node (lf 827427) (lf 6493929531958414721038) (lf 827427) (lf 827427))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 1008901984511967260) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886822541) (lf 10403086356) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 7969822183543728963604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1253401) (lf 878301993499017246) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 105563720106014) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 5534689829625983565832) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852433461) (lf 130853695766576) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1089541) (lf 3408153) (lf 7969876242132420296752) (lf 1089541)) (node (lf 11611185285) (lf 963880277192015939) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 131953072914478) (lf 1630403) (lf 1630403)) (node (lf 778267) (lf 6789140486433576091660) (lf 778267) (lf 778267))) (node (node (lf 3020005381) (lf 3342663) (lf 9003056061838852423768) (lf 3020005381)) (node (lf 59926403915789) (lf 7896026202248525037592) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 123159530963028) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990819) (lf 6125057700878335901710) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 878301993096364056) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 131954281512988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 15973179502) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726093) (lf 6125057705276382412822) (lf 15906726093) (lf 15906726093))) (node (node (lf 84122774184073) (lf 783720904101576748) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 123155906150430) (lf 12953526455) (lf 12953526455)) (node (lf 65426915254343) (lf 130851011411976) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259766) (lf 135253084520516) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 8560181064089500958776) (lf 13221601413)) (node (lf 100617059360903) (lf 16106766403) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241820701) (lf 8560081960708442816524) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 1080976070956122136) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 1080980472492359756) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 8781442890692871716878) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309060) (lf 774708756574732316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322573461) (lf 1080980469271134236) (lf 134702322573461) (lf 134702322573461)) (node (lf 131955422757064) (lf 882802294390292528) (lf 131955422757064) (lf 131955422757064)) (node (lf 13503516619794991923246) (lf 9076770944255903072278) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269787) (lf 105564793757742) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 1080963977670213676) (lf 1548443) (lf 1548443)) (node (lf 122610110881943) (lf 7969885227341442498568) (lf 122610110881943) (lf 122610110881943)) (node (lf 958553) (lf 134155988795496) (lf 958553) (lf 958553)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 7674737355146901635140) (lf 9597689991)) (node (lf 12416491657) (lf 7526974227183351070744) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 963875885588070454) (lf 1646665) (lf 1646665)) (node (lf 778319) (lf 8707754992490189996044) (lf 778319) (lf 778319))) (node (node (lf 3288457229) (lf 3162467) (lf 3288457229) (lf 3288457229)) (node (lf 131404458746023) (lf 711654508266242076) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 1062926485121359884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 6789077440436839301140) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171548823) (lf 954852741669879836) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930791) (lf 7822203200455068467230) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135158341) (lf 972891879123910736) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057660081) (lf 96768163708966) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121506572181645) (lf 123158390014004) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 7896125292435443646508) (lf 12685058221) (lf 12685058221)) (node (lf 48934106603593) (lf 7305550241306580729868) (lf 48934106603593) (lf 48934106603593)) (node (lf 134156258083004) (lf 7305703376888051138596) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 1335429) (lf 3457291) (lf 9076843009546522525732) (lf 1335429)) (node (lf 319523) (lf 15033958563) (lf 319523) (lf 319523)) (node (lf 106115691389105) (lf 105564793847854) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008925627905638600) (lf 96766418878476) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 13490004101) (lf 3473723) (lf 9076770970644182138950) (lf 13490004101)) (node (lf 15771984011) (lf 6715398552731947221016) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745161) (lf 954873085050912840) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925349) (lf 91268994875406) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 1008905283046899740) (lf 16174817457) (lf 16174817457)) (node (lf 8707800064226900869260) (lf 936833944576983060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 9003056024455457079316) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759301641) (lf 900827138461597726) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 131954281529374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 82472499068936) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 108863999754296) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 7969930285327948841008) (lf 4630585349)) (node (lf 125906229502117) (lf 112155421147203) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 131956429144110) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643))) (node (node (lf 42334217805837) (lf 3391821) (lf 9076897081329353392216) (lf 42334217805837)) (node (lf 130304007577771) (lf 918839887301017624) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 16107962560) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258181) (lf 7305649321597894688782) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339658901) (lf 900803493190197272) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538930286629) (lf 1008916278163341340) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364644900102929432590) (lf 792723704772952100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 7305649325995941199894) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 119307280507017) (lf 105564659540012) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 1080981568916996126) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426781003799) (lf 7674638242969750470664) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 130855172161606) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 8560226100085774745656) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 123159530078275) (lf 12416508069) (lf 12416508069)) (node (lf 47833655336967) (lf 1080976072835170356) (lf 47833655336967) (lf 47833655336967)) (node (lf 1843421) (lf 7231952416195958210572) (lf 1843421) (lf 1843421))) (node (node (lf 5301985295) (lf 3424599) (lf 5301985295) (lf 5301985295)) (node (lf 61026049810471) (lf 131951596519448) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302214667) (lf 131955757334606) (lf 5302214667) (lf 5302214667)) (node (lf 15369543845) (lf 7674728318260832927758) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447000599) (lf 819740898585133084) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 864785697058684958) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1044931880975925296) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 91270471270436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 221195) (lf 963865983540813870) (lf 221195) (lf 221195)) (node (lf 1466539) (lf 954868685662224428) (lf 1466539) (lf 1466539)) (node (lf 135804116164807) (lf 7969930263337716285448) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852466233) (lf 135255903092846) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 9076689904751377694788) (lf 10134610055)) (node (lf 15637881009) (lf 6346391613663047041048) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 900819986267308086) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321375) (lf 8781587004781436207116) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436219407) (lf 3309929) (lf 5436219407) (lf 5436219407)) (node (lf 8781442908838841073806) (lf 6641602571436743295004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 10403037198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 96766955749396) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488019) (lf 123155771842588) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 7379508364282998194206) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 1071984265065775208) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919390896) (lf 118758396592166) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 990895282651873420) (lf 963877534855512118) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548461) (lf 1008922876306948140) (lf 1548461) (lf 1548461)) (node (lf 48934106505241) (lf 9002650696090946486284) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 7305739405685070168100) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 7969876236634862157862) (lf 1335431)) (node (lf 1400995) (lf 16107700291) (lf 1400995) (lf 1400995)) (node (lf 106115624304816) (lf 131954281660462) (lf 106115624304816) (lf 106115624304816)) (node (lf 1008925627905540248) (lf 114358605185036) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 9076897071433748742214) (lf 80396297311661228071944203)) (node (lf 59926672416811) (lf 1008901984243531800) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147973) (lf 112163071574092) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925351) (lf 108861181181966) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 702645109250031640) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 1008906382558543900) (lf 3557187603) (lf 3557187603)) (node (lf 61028331806795) (lf 11141341222) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941613) (lf 101165136543766) (lf 1941613) (lf 1941613))) (node (node (lf 48929945329673) (lf 86866653634590) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 1080973872335487006) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 96766150443016) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 129754720993336) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 9002983982254581809200) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 123158993141827) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 900825490670551092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827019) (lf 7231871351402665394188) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093893) (lf 3539277) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 123158188458008) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 963880277192065096) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 9002749776382260445198) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 954846689523949592) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987297813) (lf 7896125283639350624284) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465229) (lf 972867689868099620) (lf 5436465229) (lf 5436465229)) (node (lf 15906676941) (lf 7969822184643240591382) (lf 15906676941) (lf 15906676941))) (node (node (lf 119309428007061) (lf 963864884029186092) (lf 119309428007061) (lf 119309428007061)) (node (lf 516157) (lf 1008901985585709100) (lf 516157) (lf 516157)) (node (lf 103366625961301253300994070) (lf 7969822176946659196936) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913337) (lf 130855843250256) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 8707836081472738623544) (lf 2617319431)) (node (lf 11879637129) (lf 131955757334595) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 1008922876843819060) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832803997) (lf 7674728317161321299980) (lf 14832803997) (lf 14832803997))) (node (node (lf 96217938911367) (lf 3359067) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 1080981568514342936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 10402988040) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274567) (lf 7969885230639977381902) (lf 7047274567) (lf 7047274567))) (node (node (lf 47830836371463) (lf 900809546141335580) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424759972) (lf 7822194193255813709854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7718232147) (lf 936856485035114564) (lf 7718232147) (lf 7718232147)) (node (lf 131407344877742) (lf 108862657576996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 131954482987054) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 7527172396562072010796) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 9076770936559321677832) (lf 135804116066455) (lf 135804116066455)) (node (lf 7047159865) (lf 7231871364596804927524) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 8560262135479863541828) (lf 13355901063)) (node (lf 1044936280432230564) (lf 7526983234382605828120) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745223) (lf 7896125297933001785398) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709890961617) (lf 8781623033578455236620) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5436219401) (lf 3285391) (lf 5436219401) (lf 5436219401)) (node (lf 1450033) (lf 7527046286976412385308) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 792718756098211854) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 114359142055956) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532423) (lf 774708756708950046) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 864791194616905758) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 7231754255613330292744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 135251071254566) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960965571011592206) (lf 109964048269379) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 864790096179003438) (lf 4228309023) (lf 4228309023)) (node (lf 5973385241) (lf 6493920523659648335884) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 8781478931584518651940) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597579) (lf 3211543) (lf 7305739412282139934768) (lf 1597579)) (node (lf 10773348927599370608674) (lf 109956397858883) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581699) (lf 918829986730311726) (lf 581699) (lf 581699)) (node (lf 761931) (lf 130851279847436) (lf 761931) (lf 761931))) (node (node (lf 11476787339) (lf 3342661) (lf 8781695128555888640080) (lf 11476787339)) (node (lf 26941055082509) (lf 810731501045317656) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 116561118134350) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 129751902421006) (lf 1990891) (lf 1990891))) (node (node (lf 46732801187861) (lf 774708756306296856) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 105563585888284) (lf 12148170899) (lf 12148170899)) (node (lf 61028197556295) (lf 13154607172) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639370194860933164) (lf 118757322850326) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10330573028832560988180) (lf 123155906060318) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 1008918477320847390) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 114358336749576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 108864805060676) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 7969876246530466807864) (lf 11074084997)) (node (lf 11745419399) (lf 117653516173379) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 963875885453852724) (lf 125908377247941) (lf 125908377247941)) (node (lf 1663131) (lf 8707610877302113878028) (lf 1663131) (lf 1663131))) (node (node (lf 918828891447050372) (lf 3539279) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 7896107267041817853976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 1080981571735568456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 6789194530728616263694) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822122132367603810436) (lf 123158389784600) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593222676) (lf 963856087936253980) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178579145) (lf 891803996086911014) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 9076689879462610255894) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850667668) (lf 131952938606636) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11584834534455200006170) (lf 1080962878158569516) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441748167) (lf 7674728314962298044424) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 134154915053656) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4764852231) (lf 3440941) (lf 8781695115361749106744) (lf 4764852231)) (node (lf 15637733513) (lf 6346382606463792283672) (lf 15637733513) (lf 15637733513)) (node (lf 963880284776317062) (lf 900825490804768822) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1826911) (lf 9076680866765797359628) (lf 1826911) (lf 1826911))) (node (node (lf 95668115988618) (lf 3490139) (lf 95668115988618) (lf 95668115988618)) (node (lf 131403519221927) (lf 6641539521041959993372) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 936833943771676680) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 9076734911060837531662) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301523) (lf 918820090991370268) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 864786796570329118) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 936857584546742342) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 129753378816036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020038606868) (lf 900827139937992756) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 1008916279237083180) (lf 12953559221) (lf 12953559221)) (node (lf 9076770979996205891734) (lf 6051171644292049518604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16376496348) (lf 9002758795676143108132) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1677795335) (lf 3359031) (lf 9076843027138708570180) (lf 1677795335)) (node (lf 1044936280432214152) (lf 6420241640352802766872) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 123157516763190) (lf 57729796874309) (lf 57729796874309)) (node (lf 123709958095056) (lf 81373390077966) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1225023082331226124) (lf 3252619) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 106114751783085) (lf 1008900885000323100) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 936833944174329870) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 130851816718356) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7896026205551489900690) (lf 810737553727979550) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091735) (lf 1008906382692761630) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771155) (lf 8559919828922833928200) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 114361021104176) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014031999119) (lf 112163273834572) (lf 105014031999119) (lf 105014031999119)) (node (lf 516127) (lf 1080962878292787246) (lf 516127) (lf 516127)) (node (lf 119311441764505) (lf 82472767504396) (lf 119311441764505) (lf 119311441764505)) (node (lf 3514795) (lf 7969876235535350530084) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1106053) (lf 3293449) (lf 8707836070477622345764) (lf 1106053)) (node (lf 999903581552459918) (lf 117660629778499) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 1080963977804431406) (lf 12819292319) (lf 12819292319)) (node (lf 123709622493337) (lf 7969669056758351577100) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 13490004103) (lf 3359035) (lf 8560262136579375169606) (lf 13490004103)) (node (lf 15772000427) (lf 774702704026288152) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 131956429209654) (lf 57730333810761) (lf 57730333810761)) (node (lf 876647) (lf 7674521152677973508110) (lf 876647) (lf 876647))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460909) (lf 1080959578549895196) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629901) (lf 738675560972320788) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 8560181044298291658772) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745439023113) (lf 105563720015902) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 954868684722700318) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237829) (lf 81372987424776) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662549) (lf 134152230699056) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 872488965) (lf 3424537) (lf 8560172052492199690288) (lf 872488965)) (node (lf 15369347237) (lf 963880284506996808) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 1008922876441165870) (lf 1663171) (lf 1663171)) (node (lf 680011) (lf 7231862344203410636812) (lf 680011) (lf 680011))) (node (node (lf 3020136461) (lf 3408201) (lf 9076843038133824847960) (lf 3020136461)) (node (lf 90671650296583557193433100) (lf 1008906382290108440) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 131955623985236) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 6493992582353198022670) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626131) (lf 105564056256536) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 7527172387765978988572) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 16375832692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726061) (lf 6493992586751244533782) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094462613) (lf 810742501865848876) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 131951999172638) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106488855) (lf 135249057988616) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928128694) (lf 114362497499206) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 8707755016679445807160) (lf 11074183301)) (node (lf 127005875364007) (lf 16107724878) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 1008916279773954100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241755165) (lf 8707655913298387664908) (lf 6241755165) (lf 6241755165))) (node (node (lf 3154239499) (lf 3539285) (lf 3154239499) (lf 3154239499)) (node (lf 26941189316623) (lf 954846689524039704) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 1080981572004003916) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 9076590795872761413646) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 783715955829489692) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 1080981568782778396) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430988) (lf 891809493645049904) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192090799) (lf 9076843001849941131286) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 237595) (lf 918829992434565166) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 900825490133680172) (lf 1564851) (lf 1564851)) (node (lf 135804250415303) (lf 8560181037701221892104) (lf 135804250415303) (lf 135804250415303)) (node (lf 958521) (lf 135255500439656) (lf 958521) (lf 958521)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 7969885260326791331908) (lf 10134560903)) (node (lf 15637880997) (lf 702645109988229144) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 123158188703798) (lf 44535120453701) (lf 44535120453701)) (node (lf 6375989279) (lf 9002902897670079692812) (lf 6375989279) (lf 6375989279))) (node (node (lf 5435940877) (lf 3309923) (lf 5435940877) (lf 5435940877)) (node (lf 131403384938639) (lf 1008893188418813980) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 1098963530625744908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 7969669061156398088212) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834823) (lf 954848888547205148) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 1008901984646184990) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 1044949473161969744) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 101166210285606) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 846763051944411276) (lf 105565331415094) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 1008918478260371500) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 7969633027961332547596) (lf 5973401685) (lf 5973401685)) (node (lf 974959) (lf 7969786163542802956324) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 7969786164642314584102) (lf 1597573)) (node (lf 417827) (lf 15033958467) (lf 417827) (lf 417827)) (node (lf 869299194305118384) (lf 954868685796442158) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8265118743802991411352) (lf 101164465455116) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 13490135177) (lf 3506491) (lf 8781695123058330501190) (lf 13490135177)) (node (lf 8633859947400709554314) (lf 864786796167675928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 963880284305670216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 96766553096206) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564880044) (lf 1080962877084827676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898132620) (lf 10403102742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 90170020102166) (lf 16040943819) (lf 16040943819))) (node (node (lf 48929945346057) (lf 918823944785068062) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 7527172388865490616350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 6789077433839769534472) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547829) (lf 114361557975096) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 8560262124484747264048) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 112163272900684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 864791196093300788) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810635) (lf 9002749775282748817420) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049483) (lf 3440973) (lf 9076870068527682142312) (lf 95118293049483)) (node (lf 130303739125901) (lf 105563317452824) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 7822338331533634011208) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258149) (lf 7969732108252646506510) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525703317) (lf 900827138058944536) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638464533) (lf 1080973872201269276) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 828752501791981604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 7969732112650693017622) (lf 16175177933) (lf 16175177933))) (node (node (lf 119309428007063) (lf 900814488306475052) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622745) (lf 131956429013022) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 7969786148149640167432) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 135253218738246) (lf 974965) (lf 974965)))) (node (node (node (lf 1105927) (lf 3162407) (lf 8781587028970692018232) (lf 1105927)) (node (lf 11208532105) (lf 123159530987604) (lf 11208532105) (lf 11208532105)) (node (lf 98530627489893313900199942) (lf 954862082686828596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101304989) (lf 7969822179145682452492) (lf 15101304989) (lf 15101304989))) (node (node (lf 43433863536651) (lf 3473751) (lf 43433863536651) (lf 43433863536651)) (node (lf 34637770711055) (lf 1008922874964770840) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 1008923978502946900) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 7969876223440722624526) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650327059) (lf 105564056289308) (lf 30238650327059) (lf 30238650327059)) (node (lf 103915996881045) (lf 7379472335485979164702) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1071953478740197424) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 96768029491236) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286299) (lf 123156979802158) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 963875884916981804) (lf 1466523) (lf 1466523)) (node (lf 118211661586583) (lf 8560226073697495678984) (lf 118211661586583) (lf 118211661586583)) (node (lf 860249) (lf 135256305746036) (lf 860249) (lf 860249)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 7969930296323065118788) (lf 11208351879)) (node (lf 15637815433) (lf 6420178589958019465240) (lf 15637815433) (lf 15637815433)) (node (lf 48933703852103) (lf 7896107283534492270646) (lf 48933703852103) (lf 48933703852103)) (node (lf 14967038111) (lf 9076734909961325903884) (lf 14967038111) (lf 14967038111))) (node (node (lf 3288440841) (lf 3342697) (lf 3288440841) (lf 3288440841)) (node (lf 8781505959783715651726) (lf 6715389547731715719196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 738668406630473742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 101165002326036) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532435) (lf 123158389817372) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 810734799580200990) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 5460866824533992112136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367650955440) (lf 127554489745446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8117414155484147122316) (lf 123158390030390) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 1080980470344876076) (lf 1548445) (lf 1548445)) (node (lf 5973401625) (lf 9076437672385918910476) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 7969822192339821985828) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 7969930279830390702118) (lf 1597575)) (node (lf 1466531) (lf 16107724992) (lf 1466531) (lf 1466531)) (node (lf 106115624272048) (lf 7527172397661583638574) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008925627771322520) (lf 118756651761676) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 9597722763) (lf 3178821) (lf 8560262142076933308496) (lf 9597722763)) (node (lf 24741897609229) (lf 1080959578281459736) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 963882483328925772) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 114358739402766) (lf 1990887) (lf 1990887))) (node (node (lf 29139004497941) (lf 734173610880778264) (lf 29139004497941) (lf 29139004497941)) (node (lf 7717953587) (lf 1080963976596471836) (lf 7717953587) (lf 7717953587)) (node (lf 61028331806791) (lf 11812429872) (lf 61028331806791) (lf 61028331806791)) (node (lf 59930564993069) (lf 107762206408726) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 48932092846101) (lf 107212987547678) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 918821190637289502) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470204565) (lf 101164197019656) (lf 134704470204565) (lf 134704470204565)) (node (lf 974935) (lf 130854232637496) (lf 974935) (lf 974935)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 9076770958549554233392) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 131955086164035) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943859833552900) (lf 918839889180065844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826971) (lf 7305658327697637818380) (lf 1826971) (lf 1826971))) (node (node (lf 112711552966797) (lf 3359055) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 131954281480216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 123158724722760) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 9076536752677232869390) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 963853888912908312) (lf 117108525670533) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 1008918477186629660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436465225) (lf 1071946881670430756) (lf 5436465225) (lf 5436465225)) (node (lf 15906676909) (lf 9076626829067826954262) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007049) (lf 123156845584428) (lf 119309428007049) (lf 119309428007049)) (node (lf 499763) (lf 864790096044785708) (lf 499763) (lf 499763)) (node (lf 103367511432038939215151126) (lf 8781478916191355863048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974953) (lf 135253889826896) (lf 974953) (lf 974953)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 8781623057767711047736) (lf 4764803079)) (node (lf 15637815463) (lf 16107962531) (lf 15637815463) (lf 15637815463)) (node (lf 118210990497927) (lf 1080980470881746996) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810637) (lf 7969876222341210996748) (lf 1810637) (lf 1810637))) (node (node (lf 783713206178758790) (lf 3391835) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524510375) (lf 131956428963864) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 792718755695558664) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 8560181040999756775438) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447049751) (lf 900805692213452828) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 1008900885134540830) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 972885282054144068) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107241) (lf 114360215797796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 105565197197364) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 900814488709169196) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 9003056017858387312648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872483031964266987576) (lf 7305658340891777351716) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 8781623064364780814404) (lf 13356032135)) (node (lf 1044931881714614408) (lf 711652309242986520) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933166964745) (lf 1008918478931460150) (lf 48933166964745) (lf 48933166964745)) (node (lf 1013431976714764496) (lf 9002983962463372509196) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1225005487863463944) (lf 3342703) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 3288719405) (lf 774704903049543708) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 828747553117241358) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 118757188632596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118209782210711) (lf 774706001822973982) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 7527091324072197799966) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 7305541231908302716936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662547) (lf 101166881374256) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399830) (lf 109964250579016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516151) (lf 810743595673223214) (lf 516151) (lf 516151)) (node (lf 5973286937) (lf 7231790286609372577804) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 9002839860469435924516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 7969822198936891752496) (lf 1335443)) (node (lf 10773348923200854310916) (lf 109964249645128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 1008918478394589230) (lf 614467) (lf 614467)) (node (lf 761883) (lf 134149814779916) (lf 761883) (lf 761883))) (node (node (lf 13624270987) (lf 3162439) (lf 9003056057440805912656) (lf 13624270987)) (node (lf 59926672416805) (lf 1008905282778464280) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906183) (lf 117660629778510) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925315) (lf 130851414065166) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840614172431630340) (lf 783709901133471768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 954868684588482588) (lf 16308936883) (lf 16308936883)) (node (lf 43435743043599) (lf 13288824902) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429720636300764741676) (lf 127553416003606) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84628054252196339615170568) (lf 131952335372318) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719541) (lf 1080976071358775326) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 118756383326216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805995245751) (lf 114362363281476) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 8560172056890246201400) (lf 13221568645)) (node (lf 15503581351) (lf 117660831105102) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 123158188687412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 999920077649821850) (lf 7231916387398939181068) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 918828892453707914) (lf 3375445) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8707709974640019669132) (lf 1080973871932833816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 954875276826361932) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 7231916388498450808846) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309074) (lf 131951596429336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973740181) (lf 123155771932700) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 936839992360697894) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449960495) (lf 9076734915458884042774) (lf 7449960495) (lf 7449960495))) (node (node (lf 7969822186296669536392) (lf 810743601377476654) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564861) (lf 7379517379178834346028) (lf 1564861) (lf 1564861)) (node (lf 135804250415315) (lf 7969876220142187741192) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815033) (lf 135254426697816) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 9003056044246666379320) (lf 2617434119)) (node (lf 12416589989) (lf 6420169582758764707864) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 918839889314283574) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6376054863) (lf 7674737324360576057356) (lf 6376054863) (lf 6376054863))) (node (node (lf 95668115988614) (lf 3539291) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 864778000342958108) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 666609712476880908) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 8560262105793049591822) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834835) (lf 89620667285532) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 7379481342685233922078) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 972886381565771846) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 130852890460196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10478164998020038606860) (lf 98966985883700) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 1080973873275011116) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061472918) (lf 6124958620587021942796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16376496316) (lf 9076545771971115532324) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 4899151881) (lf 3408183) (lf 9076870048736472842308) (lf 4899151881)) (node (lf 1400875) (lf 6715389545532692463640) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 131953609785398) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709958062288) (lf 6051198666989325418510) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1225023082331226120) (lf 3424633) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 132503030849709) (lf 1080958479038251036) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724033677) (lf 972862741193359374) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145191) (lf 134150351650836) (lf 16175145191) (lf 16175145191))) (node (node (lf 7896026202252887867526) (lf 810734798842003486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 1080963976730689566) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530389) (lf 9076428662987640897544) (lf 119311307530389) (lf 119311307530389)) (node (lf 1108019665060905138) (lf 118759067680816) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 122606218043535) (lf 12885540931) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 7379517380278345973806) (lf 12953575607) (lf 12953575607)) (node (lf 123709622509769) (lf 6493929530858903093260) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1138821) (lf 3326217) (lf 8781623046772594769956) (lf 1138821)) (node (lf 8191210140077751713934) (lf 117660831973462) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 900825490267897902) (lf 12819226783) (lf 12819226783)) (node (lf 119311307448473) (lf 90169349013516) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 10268778629) (lf 3391803) (lf 8707836089169320017990) (lf 10268778629)) (node (lf 11745452171) (lf 1008900884731887640) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 918844288031883336) (lf 48933703852041) (lf 48933703852041)) (node (lf 106994141370981130044981282) (lf 9076473702282449567758) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 864790094971043868) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 792718756500865044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 9002983966861419020308) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301653) (lf 900806791724818462) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 963875883977457694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007239381) (lf 6789068426640514777096) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662517) (lf 135251742343216) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 7969885249331675054128) (lf 1409359877)) (node (lf 12148056197) (lf 131954817695811) (lf 12148056197) (lf 12148056197)) (node (lf 1728707) (lf 1080980470479093806) (lf 1728707) (lf 1728707)) (node (lf 12765570287955020955674) (lf 7969732107153134878732) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 5167620109) (lf 3457353) (lf 8781713147352444665944) (lf 5167620109)) (node (lf 90673421238059478307651620) (lf 1080963976328036376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 123159665180758) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315726437) (lf 6789140487533087719438) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670547) (lf 105563317362712) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579237) (lf 900805692616146972) (lf 31339638579237) (lf 31339638579237)) (node (lf 100948774286038799349235726) (lf 16509747227) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 6789140491931134230550) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119307280507029) (lf 819749701120606252) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639129) (lf 1008922875367424030) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254295) (lf 7231916385199915925512) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 118760544075846) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 8781541992974418231352) (lf 13221666949)) (node (lf 127005338427527) (lf 963886874261880899) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 1080973873811882036) (lf 1630279) (lf 1630279)) (node (lf 15101305045) (lf 8781442889593360089100) (lf 15101305045) (lf 15101305045))) (node (node (lf 3154370575) (lf 3359063) (lf 3154370575) (lf 3154370575)) (node (lf 61026184060967) (lf 963853888912998424) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181279307) (lf 131956429389900) (lf 7181279307) (lf 7181279307)) (node (lf 16443547845) (lf 7969822180245194080270) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650343447) (lf 810737553593761820) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 131956428996636) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430984) (lf 936845489918836784) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192058031) (lf 9076870023447705403414) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253979) (lf 918829986596020270) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 918839888643194924) (lf 1564843) (lf 1564843)) (node (lf 119311441649815) (lf 9002902895471056437256) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597337) (lf 130857722298476) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 8560181070686570725444) (lf 11208302727)) (node (lf 15637717129) (lf 1008892088638734360) (lf 15637717129) (lf 15637717129)) (node (lf 48933166964805) (lf 131954281726006) (lf 48933166964805) (lf 48933166964805)) (node (lf 778271) (lf 7969930265536739541004) (lf 778271) (lf 778271))) (node (node (lf 3288457225) (lf 3178857) (lf 3288457225) (lf 3288457225)) (node (lf 7010555477762724118670) (lf 1080950782456741916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 698139315632504846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 90169885884436) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879239) (lf 963859940924637212) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 1080959578684112926) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 1071971070926241872) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 108862791794726) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 990878240020267148) (lf 105565330628662) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548469) (lf 123156845674540) (lf 1548469) (lf 1548469)) (node (lf 48934106603545) (lf 8707502790911056789516) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720439936224313406) (lf 8560081973902582349860) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 7305739406784581795878) (lf 1138823)) (node (lf 1351843) (lf 15033983168) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 963875885051199534) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008925627905638552) (lf 107761535320076) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 900803497552822404) (lf 3522875) (lf 9003056051943247773766) (lf 900803497552822404)) (node (lf 1417261) (lf 7527055291976643887128) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 123158725656648) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 101164599672846) (lf 1876163) (lf 1876163))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 738675561106538518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 91269531746326) (lf 15772246187) (lf 15772246187))) (node (node (lf 48932092846103) (lf 918821190502998046) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 900806792127774750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 7969669054559328321544) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443416757) (lf 118759604551736) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 8707836077074692112432) (lf 4630618117)) (node (lf 1368103) (lf 954875276826345539) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 1008906384169156660) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810587) (lf 6494001588452941152268) (lf 1810587) (lf 1810587))) (node (node (lf 112710479093899) (lf 3457357) (lf 9076897090125446414440) (lf 112710479093899)) (node (lf 97318390243469) (lf 954868684320047128) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668971721) (lf 7896125307828606435400) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 8560027918612425900046) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516071190661) (lf 918817891968114712) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 918820091125661724) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 882795697320525860) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 8560027923010472411158) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715094446217) (lf 900827139401121836) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 7527055302971760164908) (lf 12953526425) (lf 12953526425)) (node (lf 65426780905495) (lf 8560081958509419560968) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 127557308317776) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 9076734934150581715000) (lf 1006706695)) (node (lf 15637733541) (lf 131955623100483) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 123157382545460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832804045) (lf 8560117989505461846028) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863667727) (lf 3490135) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049777679) (lf 1080980469002698776) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1080981572540874836) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 8560172033800502018062) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832446984211) (lf 105563585798172) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718215763) (lf 936849887965347896) (lf 7718215763) (lf 7718215763)) (node (lf 131957436268718) (lf 101166076067876) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1302683) (lf 123158389964846) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 123158188621868) (lf 1400987) (lf 1400987)) (node (lf 135804653068487) (lf 9002947931467330224136) (lf 135804653068487) (lf 135804653068487)) (node (lf 860217) (lf 6494001601647080685604) (lf 860217) (lf 860217)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 8560226106682844512324) (lf 13355835527)) (node (lf 15637880969) (lf 864778000074522648) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 1008916279908171830) (lf 57729796874311) (lf 57729796874311)) (node (lf 123160269340830) (lf 8560262104693537964044) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 5435924489) (lf 3195245) (lf 5435924489) (lf 5435924489)) (node (lf 8781505959783715618958) (lf 864785696924467228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 738675560569667598) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 107762072190996) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782145171) (lf 131952335355932) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 1008905283181117470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 5534653800828964536328) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085497268139327664) (lf 129753513033766) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302559) (lf 131953610481718) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 131956429127724) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 5534689831825006821388) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 8560118002699601379364) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 8707836071577133973542) (lf 1204363)) (node (lf 1351717) (lf 918844280247222339) (lf 1351717) (lf 1351717)) (node (lf 106115490054320) (lf 1008916279371300910) (lf 106115490054320) (lf 106115490054320)) (node (lf 778333) (lf 127552744914956) (lf 778333) (lf 778333))) (node (node (lf 11476770955) (lf 3195205) (lf 8707836094666878156880) (lf 11476770955)) (node (lf 59926403964965) (lf 864790094702608408) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013063) (lf 123158994092108) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892547) (lf 118756785979406) (lf 1892547) (lf 1892547))) (node (node (lf 46731190542357) (lf 711652308504789016) (lf 46731190542357) (lf 46731190542357)) (node (lf 7717969971) (lf 900825489059938332) (lf 7717969971) (lf 7717969971)) (node (lf 44535523106831) (lf 12349300792) (lf 44535523106831) (lf 44535523106831)) (node (lf 59930162339885) (lf 108861718052886) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 48932092846089) (lf 963857187447791646) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655861) (lf 7822338308443889827870) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 107761266884616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974903) (lf 134152767569976) (lf 974903) (lf 974903)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 7305793459875714990136) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 116553870327875) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 105565196501044) (lf 117111747322053) (lf 117111747322053)) (node (lf 1728715) (lf 7969741114352389636108) (lf 1728715) (lf 1728715))) (node (node (lf 774704907278172292) (lf 3408207) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 900803493592891416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 131954817744968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 6494001589552452780046) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 963877532842246168) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 1080976071224557596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 1098968479434702884) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 8560181045397803286550) (lf 15906480301) (lf 15906480301))) (node (node (lf 828746454143238280) (lf 123158389948460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 103367511432038939215052822) (lf 9076626821371245559816) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974937) (lf 127557845188696) (lf 974937) (lf 974937)))) (node (node (node (lf 1543626759) (lf 3375405) (lf 9002983986652628320312) (lf 1543626759)) (node (lf 12416508041) (lf 16107962435) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044231) (lf 1080981570393391156) (lf 127008023044231) (lf 127008023044231)) (node (lf 14832738461) (lf 8560172032700990390284) (lf 14832738461) (lf 14832738461))) (node (node (lf 86871016292486) (lf 3440987) (lf 86871016292486) (lf 86871016292486)) (node (lf 97318524510351) (lf 6346391615862070296604) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388921925) (lf 882790748243132424) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927751) (lf 7969930266636251168782) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546404981246148614) (lf 900827138327379996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 1080958479172468766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 1044942876092203076) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107217) (lf 118758262374436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478020865789331144716) (lf 105565196410932) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 7822320301741961707564) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 9076842994153359736840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443613405) (lf 7969741127546529169444) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 9076770969544670511172) (lf 7305658333200028598407)) (node (lf 1044936279761125512) (lf 1008893188150378520) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 1080976072969388086) (lf 57729259986953) (lf 57729259986953)) (node (lf 1013431976714764496) (lf 9076842996352382992396) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1225023080049508360) (lf 3482023) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 167129056133164) (lf 7822194192156302082076) (lf 167129056133164) (lf 167129056133164)) (node (lf 130305886871693) (lf 882790748645785614) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 127553281785876) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 783715955963707422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 819741998834958366) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400518164) (lf 7674476113383164837896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 107763951239216) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399822) (lf 112163072270412) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 7822230230848925761582) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509781) (lf 7969660049559096819724) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 9076626836764408348708) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597587) (lf 3293463) (lf 9076626843361478115376) (lf 1597587)) (node (lf 10773348927598900822020) (lf 954873077803057219) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 963865983540903982) (lf 680003) (lf 680003)) (node (lf 778323) (lf 135249326424076) (lf 778323) (lf 778323))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 9003083079038570184784) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 1080962876816392216) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125705) (lf 15033958478) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925283) (lf 134149948997646) (lf 1925283) (lf 1925283))) (node (node (lf 86321931657363) (lf 783715955561054232) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 963875883843239964) (lf 12282388627) (lf 12282388627)) (node (lf 61029271330887) (lf 14496235547) (lf 61029271330887) (lf 61029271330887)) (node (lf 16175177963) (lf 130851950936086) (lf 16175177963) (lf 16175177963))) (node (node (lf 10330573028832560988168) (lf 131951999082526) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639157) (lf 954849988058923038) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 118760409858116) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 9076680890955053170744) (lf 10000375941)) (node (lf 12282290311) (lf 15033024579) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 131954281709620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810525) (lf 7305703363693911605260) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980775231620) (lf 3391829) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 918817892102406168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 131955086180428) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 7969786151448175050766) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 734173611149213724) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025331) (lf 131951864954908) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 1071947981182058534) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927727) (lf 8560262110191096102934) (lf 7449927727) (lf 7449927727))) (node (node (lf 972878684850667656) (lf 819750800632234030) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548467) (lf 7527091331768779194412) (lf 1548467) (lf 1548467)) (node (lf 119311441748119) (lf 8560172030501967134728) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986683961) (lf 129757942218856) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 9076843020541638803512) (lf 4764917767)) (node (lf 11879620745) (lf 864776900562878488) (lf 11879620745) (lf 11879620745)) (node (lf 8486466154191170060422) (lf 105565330718774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778327) (lf 7969885229540465754124) (lf 778327) (lf 778327))) (node (node (lf 783713206178758790) (lf 3318163) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 7379409283991684235292) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625468997) (lf 10403020812) (lf 59929625468997) (lf 59929625468997)) (node (lf 6912794663) (lf 8781695092272004923406) (lf 6912794663) (lf 6912794663))) (node (node (lf 87421443301511) (lf 85767142006812) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772796967) (lf 7527055295275178770462) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 1044943975603830854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 134151425392676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85837127663780156267462668) (lf 123157383241780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 918828887218683948) (lf 12953559197) (lf 12953559197)) (node (lf 9076798001593970114710) (lf 6493893502061884063756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16376365244) (lf 6789194542823244169252) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 9740205143286557491204) (lf 3424567) (lf 7969930297422576746566) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 864785696656031768) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1080980471015964726) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709823844560) (lf 82472901722126) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1225023082331209736) (lf 3449251) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12953460911) (lf 7527055294175667142684) (lf 12953460911) (lf 12953460911)) (node (lf 130306960662733) (lf 1044920335231418382) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145189) (lf 135249863294996) (lf 16175145189) (lf 16175145189))) (node (node (lf 7896026205551489900678) (lf 819744752982736926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 900825489194156062) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 78074452492296) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 127555160834096) (lf 2007157) (lf 2007157))) (node (node (lf 855771350710796430) (lf 13087801422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 819750794927980590) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509721) (lf 7231799293808627335180) (lf 123709622509721) (lf 123709622509721)) (node (lf 3383707) (lf 7969885242734605287460) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p34217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217647b885ca3fb079c08390e0a3f709fc16951f98d9608b28fbc5810c7947d604a80b6840b0f0c1de866b04090dde1be837707a109262028407049147ce2018386a3e3041c0bc51ef9156241445b41eb839a07aa8f6c401082147ae0548b3491db224447641eb8cb207aa10ec209005a0a8c10e51e9820e04fa8f3c09501b1479604a80d48f53025405d47a58f4a1a543d451e38802104a878c1cf21e218f28f0c2110cff1bc412444ed87fe13b233ec67f0c5219f2447c3bb1126223a8efc371121a21fe47f887ea3bb108436384450ca6165485951db856e0afc14180b8a3b307340f551d7812a02e28eac1d3039a02e23bec5570ef9474e04a80d6a3a3084c1418020a39f0ebc09c436786ce08da8e6c3ff0819472e36f91c98836113a830d0610f921f1c82c5061a0c21f4c85551c788360184228505186320f423d8c7b30f6241428e2c7511001470e08785bf0abd47061e1863c9afb03c40798d7c9087210c47dc903100521be47d886ea37f1be411a91bd8ea2239a435c90110d546ee44e8901100146e6008801701ad230647f88c0a36f1084255803d088523f61cc8c668fef1fdc47e51b5883210c26fac02d006a37d28d9c901113946c6104821ca35f019404751ad8dc21c0a8d5c4190d5611ec21851a98eea18f28d3c32d0d5a00c410f51a58502026c06a51a3a34603c40718e94a34737640758e12a3431e3c3ef40c1820e04ea05ec0bd000e030286ec40521b9467e32784370a1146760e383f3028e07d28cdc1c707ee033c0fb51998f161e143524203839e080a276c28105f60bb2273c4e70c3613b28cbc5b5232b44c441c44178caa1f820a1c7df0fc21dcc36086a4827b04f40048142882b105c1de8414a323011c21f47ef90061fb600187ef0fd9463e38684d2a2ff026427980ba88c301cc230482591fe2092230c4230ba61bbc23040dd8d7a10f2026c05100a60154027804d01da03747498f171ef23d9c16c82551f5245fc3788fad0f7a09447c5517f84aa3ea4108825104923e2c1c287bd1f59116e356821c81bb03b40288053009e0134211845b1a1a39fc7878f1105b21bcc06e8461227a19b4202820288b703b40778053009e013422d8f7b1d2a3da416c8255227a09447d783851f1a1ef47da445b81da014c027804d22fe116c379916704a246448c782552327464c74c51918de609448b382d92322464e74b87d31d1d459e2119166a2ff108c7b186f322fd464616c82551d31463e89e86f3084603740ba8460a31b163c30745918b8a117a2bfc57f0b2218f28c5c6ef0ee60e0c3d3518986420f428c3c31907114616023813ea3070a3c1865181820e05f222dc04d08b646047b5445b8846116a8c0c04d22d63db4211918308c21bbc8c05183809a45ac7b685d323031eec7b9517fa2d6457c2308f7f092e174c7be87bb1f0d45f6210820f009200828bdc5550c7945e62499168a2ef13ec3b18542a2eb340431e5173a2de23a28b8c6cb0092110244cc8df113145be4818842a2db1dcc3d3445b8b8e125c22d516b893245a6372915ea2cf171c24b845ea2cb04241e8484b808a0d3c09f47f58fea212a04fc1d3013d458e04e80d6a2c3108c22d515f884611728aec6eb22b71bcc174514f8846453a8acd12319e5455e1118020a2ab0f0417651538a4e43563fc883a9173435445c51518e0e1d228a7c6f308b945361088248a297041c0bb51498a7219da85cc64d2171049e09a81270041451e14082ec83d3194c0f451458c9e16628a1c6ef2283108c230513f88461bcc230513d84221bcc124513b87c2104a897c1cd225d22d648488b4902f23cc40b48f191f623c243cc72d0e6e2fba3fec7fd10f144e6325913787ce1f8289ac903112d231e48488c68ff31fe445c4859920a2162899c7010981233e47088cea2631fdc4654881919e23844405121839a4482897c3df03d544b644c88df109144ae1ee9104a177195c85d512990ea23fc416512782c606fa890c6592241449644b890311d1448e0e781d301ad44861f681eaa23f0bfc888511d85020ba288dc6e30e05446634487a29f873f0c3e387c91f1d3f0e7c887cb1f6d3eee7cb8fbb0fa63f0a88bc6950d361d2288ac6890d161d22889c6e90f4544461d7840ca21f0eac860510d876a0dc2885c39122130f2c1785107842608541e8510585020aea881c84d12022252880c4cf0c7943fe1e082e8a1fb0fac39b87e2a1f701ac06b50f98ff2204407d482b920a20aa87bc3b11ee943d611083e3056943ce0698204a1e3043c1014873920a21ca877c425084e18f2876c311067143ae2f2854d0ae143a62a685b4a1cf0c64872c28107c60f42871c3e5025642ca3ffc7ff118e16d2870c1eb03ce0f9409f50df86220dc286ec1cf02c2080a86dc6bb0e0543663638442a1af21043a8c90110991d3e3a786930ea1238e0638e8c81b7036c00780dc90d31ff443447eb8fd6238c34350d591ee243a869c3a7010243460b281bea19f0b4c487886591ee2192430c90910c143360838020a197073c10250c98aaa166a863c06301ad20d64848834a18b244441ec8e11079241e4848906a1870ea4860c3db081942fe1f182b6a17b1a1c473890111c542ee0e680b521730fa40f547fb8ff620c285bc1c5014a077407d90b59056241440741e9839a04b40f450b3839a07a2858c4cd0a0d) (ReplayFast.packedGroup 6 0x1a9c37c48e18dae48da46fc06124d123767e18fba91b7108495648d9836648ba46bc05324711a0e02e86828db7018436d48d580c249ca3d8c7af0f61116e104845a83b707140ed41f1838e07c20fbc1c703ed086e104821a843f082410f41dd838a07720efc1c503bd075e0e281d683b307140ec4435883210d20fcc1c703f107d60e381f483e7071c0f94231841608c2228c41b08a108d610582348467082c11948b1880e43ca226c41b0899224e23f92a2820b224c08248839126220a41fc893107d20ce4498832904f224c41348139126204a444c8e11111224647088b08fe722443f948079122201a3f8c8df0fe1228646f88a0903f237c40f47e991ee1fa2457c8f7115d229e47b88a6902323dc408487591fe21d2443c905110d2026482880891572414455488b9212222a049c909012521ee484887a80072404001477191f21dc2343c8e50d0d189e46e862691a7235c313488d91b2189a445c8d30c4d222646d8626910f235431343bb911a0eea40ac8890775202e44583ba9013221c1dd4105902a0412049c80901251fa6405809280071fa400147f18fe2000a3f9c7f300054ac636f80610a2e4722435c1cd10d549d602d9274a46306cc91852138bee484a91ec06124790e3e211838e86b7108c1ad4249842209228fcc20f23f10876358821ca387109c8e151cb80c2472a6fac0311be9463e212918ea33719948cd51918842464206ec42101b9459e0399166a173073485c411183a20442146c2130519134e21284d283cb07340f241e7839a079a0f6c1cd03d908b6107822c887f108421f44458842111222fc42308bd0c8e10a83228abf109c2af4201839e0802103c1cf040d07fe0e781fe88831084220443d884210f22e9c6ef0ba5495e1099256a27b01d489e5171884245c287ec65521f94abe02d80611d454ab627e8440a5570f2c1e38388857f056c01042b985720f0415f52a9892a457a953c06922814a5e31383bb252e236a910c47f24414a96377915ea54700cc91052a182724a7e00b80b6a53b01a494dc6eb22bd4a6624f84230b8a0e3a92dc6c324b5439e20190e6906320c41dd929791c2223294ac325027d21564488854a37f18ac2ea4903899e14321b9c37307a1227610582c7237d225e8de86f8889f005c06c4433813a0362218c033083623a447389031202225c44e843108661144227856b0aca197426288cb8c4e232c2da5293800e0362948d2250df1480e32b9202a41b1bbc90648bf920a22fa910c4190d564882944c41b251147de8d4863d021e157a89fc075227d164e2c991f6a51f10642194237841608da931c20b0daa498a92bc70b24ad4a361f383d0a46f082c93a82cf246d19fe0388211070a19fa945c027032601fa944c5a508a1177610585dca50f16c4942c6271197232c47f88d6a507026431e528180de450292cc6ab0d9e1be2928c7730d8e4942476c8ed100d173e2e79258a4ff1b94231915e893b01cc24e457d8afa18f22e9c42300e6174c22f481d80ba207293ec64f0b3549ee372845d884601a422e48ef920623ba930c1ad24c123d62c586108e871d0c42a889111e948ee35e923aa4f317ec3d0523b8b1a48ea442c909110a0eea926c6e5249948e61059238a4ef1dcc3d052698b4a49a293ac6d70a464722934c41b0dbe49a4939c365247949c60d8926f8072023a936c4230dca128422e526b8cd619ea221c421088549a6916845090d7194c0f3484d90d62132933c3c105cd49961fe8387077e103240cc90110311a0e341868124c70d9411b525b8842010c92d52618b920e0c0bd525f8696163c3c85217868a0cf41e8436784160d9a24ec6e50846127490b525d8582036236dc41b06da1b6c91e922da45a228292dc5030881493635e924ca4b3172c31e459188461b8c24e8590a4af0b5c155809b051949563bb83d0a4a718cc33d52518b2a0d2c3c846dd8416014c1b3c6dd06cd493e3838738a49b124c381524b883200ac21952498e0e1d328c0c1a52301491e3aa86e10e9949163aa9150a477108491d45d18ba218f2921c82b106d490614483d091f723ec44b45678056159a91fc6e50846127422e523b808e48ea91ec20b0dbe08da91dc4a9088548e616282348f4f106c10586df046e11441ae859f0f4d48de450922d046948d600280150d8e162c2215233a26a227a918c005002248be2c7834b027d48b646f8852a45718cc28352298562140c05d52278d361d4a2e1c5c30b7e18f2912d1b311cd177616382348acf106435985670865176e2ed86310bb9453e03a914ea44715542ec52218ad210ca90fc6c70b1646da86cc42121b121461b688508db71b6c2d78450a43b23ac90dc07f100b237c402438f8dde01a422f438d871a0f141c75219806e1ea28d3c209234d21461058850a42f171c22f5215801200140bb51c5800a05e2479c20b046a471403f48518daa017411b44598846116240ec20b0206061c1b2823702ae2144479881c86b701bc22e435786b60efc1ab52138c8e48463348676a41f058c33685d8a41b171422c52058a724812905c4a50d7a1c0a0bfc17f1dda064c7c7417f8322065c77a417b82fe00440bd5209a4123bd47c781871e3548269048eed031e3b82904c19503123c4a903c1070271481632386030ced480e00b80af21c1480633c84b10cf547fe325853f0cf5)) (q (ReplayFast.packedGroup 6 0x1adc7ea832d11361fd410f4fd58ad24a3a2e8c47f1fa117362e685d09fa700ec15c4fd18d6e46c4896928e9f9f0f1c15d4fc3a2de0e5c10f4f31a2de087a797c06924d9211e26a8542902f205c4234f2d8b1e04fa795c65721653ca601a86ad0df223a489a916f236a46c426a828f2431144601a928f043e158494a41018daa0402285c50b0c5a14425c7c7511e4648f400b8b8e9e4f1b7c03082c70a2a3f0a791c6df00c23c063a8925d04693ad617286ed22993ace95e8f249d6310141c545898da623a44739135236646ac29991c88afb16242be4eaf80be4a22756c3a508190ab61568ea78e163a9a755c31906a12ade14486a480af015c12b8ab71e9e3aac25a87d11ead3aae7a787cf1eb13aa62ca84449d4f025c1464ea58dd2445a751c4db23553a067ac87d31e9d39f632587da9c530dd40be4e2380ba498a676c3ff082110c6375914080af2adc2318057096a1284136826f08623f443e88fd6886310c475387d11d5910c67aa805908623ffc8fe8fe488633d5421886db0fa23faa218c7d11fbd015e7aa805708623abc0758fe68f4f191c2cc46db80b247f2218c057156e118c2188ced1d463a9402e86d51c463aac36d8eb50f9a3ab42558ea90d564ad444e88e71d621d448d986e90f4e1dcc9604e23893e1f347564ced9eaa2adc02b8ced1e023acc55b4ced88c6127c24a8e230f9a3f5a218c05704e62adc04284631c523c8c6768e811d463aac36a92af0f9a3ab42558ea90d564ad44738751236648f4228835d0f3246042188e7c9e473d5455b805704e638a47598f0181d63f3a759cf5508c61f3436a80eb1fc63f9495884ab23663fc47f04e2988c6127c24a8e291c463a0475687bb0f8e3ad48c58eb29c533c8c7eb87bb0f8e3f748c58fda9c471b543e68fe51ff604068de92b880af2adc04284631eaa09a408080571d5e3f647f78e232002127c71490029c47145c96c405784d2388c0808ab71eaa015c13487cf1fa1015e13484630daa015c3e78fe91e0248bc7f54f01810a127c7f68e29a286402a02bc05704d2118c24a84ab1c523fac7f685170db623849518ff71fe60d7437487c722da3fd2714c05724c6214c45092b121c1040613481011d5e388e3e78ea6820309a455b84631eaa04047978f231e4e1b547118f2b256246cc4738e29256a3ca2714c4ab0fa63cb2711c269010a450c798410184d22adc042808d08c63d547148e231fa640047ec8ffd0836145c02d92b104164b84951889f11460d7442a817d046a04040838f01006603143f64fd39eaa48dc7ea8fd30a2e016c3699009239148de7aa92e10f9e3fac7f4922fa56240268d98ff191ce4ad2711ce291c462adc7ac8269010a023404584631eaa40247f58fd10a2e1b4c95892a323660d74473817d002e48a44728ff0a01312ac80487d31fad40262558085011a022c2318f5525c21f4c7ff851725624a8c8d9835d11ce05f400b922911ca4012714c269156e127c7148fed08c2402a714ce291eb13fe632485069c531f4c3de84612011388e1348f551c521f3c0728e229c5303947144b8f86ba05f255bce891eaa3fe4917923724d22e3c0338909156e3d4a792c02f25592e3e12980eb1e492ade7aa8517156e32cc0a5814918d64b6c5c75269a4d23a22959c14b08a149a697192cb246e3fe47aa82691e1a3d4c28b92dea46f3d5491b92691d46019c484825b256549a67fc92371d023d5491792d324d24b24962923b1cfa487c7598eab0dbe09bc7538357030e0cc440e8449153549a69598eaf24d20e3c90f8eb50f5e3aca974c3bd07214b9e01e92e58d7a110291bd23704da4b8e9718f54a5c31b5436f9000a5a3101c0ff522f9d124b44965922f1ff24b847aa825325c703ac7a652e1836a3d4c7aa85171e1a4b7e7a792d91e954b761ef90b2a5a33a24965922f1ff23d547868f5725a23d4a96dc40503fd4b661b292a2a5af026405c522f9eaa48bc9658f5108ca3d4a917d22f1d114b5660f815517fd4b0e3719276a45f4b2c96181b1245d4b0e96592c3006e3d5496981b5243e0d5c91b86bd088618147a98ee71e9e3d7c28b8331189d48de7aa92cb246d4b4e965922fa45e3d52919d23308a14b4628b85a519653cc67978f270f7a3cc2967c66b04014b362ca90d8a59701a48b0500ba0163fdc3dd8feea59301a448244cf899e027a885c40322154b1e1e58390a5874b0c7aa52c59d5611947544ff99eaa3fe401b92c39d12039470352bda24a4ad28ded1bd25693fe60328ff9257a023a960c7c11d654afe95a86ab006623a489a928ea57b06a47a752bb8da6472295cc059058a4ade36a8234a56b1aac37c52b39d5e11bc75552699d5e11ec7544ff980ca3fe493452a3a39648b6916923ca4d33d54934806522c23a249178f530a2e09b412d92a2a4d301947fc9268a55b13748d552a39d123d4c7a58f4d00b61b7c1628fc39f86472a939c6c30881402e3df900aa4d33d5c3e98f58a46f3d642378f52a45f3d5c2368f52a0171f4c80551fda5621b7c1628fc2a22f445c3d05115a22a46b28fbc40521e719ac86550e18fa63ffa85bc64d03cd3fe60d5808e9f87228c42a82349f773eec7ff84651ff53eee23c846d1ff12426379845e920b1b9422f47a780c21e9a480d0ef23ed23ce02988f291ff07348fe48f9839a438247bc3d9216d227636a889c91cb) (q (ReplayFast.packedGroup 6 0x50be02a942d832e01faa15c6b90ebe12bc381541da83a0872a14caf1014e2f4aa13c497253550968918ce6a8471d6c2a154219a3a11a46904cffa24633faa0ec849100a4bfa69dccf9283a34eaa0fc1d3039e507617280de90db45bc4364d2d86fe4852687c1d1039e060c0c881851a5a343c1bf8176a837014c2ee4d3fa8360b241628d3ea83718ec31a862f0c7233c41639174a833074c0e780dea82f1c0425d5415878618bc3f049b1814e26c2a09cfdd08b5468632883e72341504605581dca81f08e41d38278a81b08f437a540b8e1a18f2a04c21304220b9aa03d121007e4edaa02c16d02e600829f3c53b0e5a19542aa85f9086e4f9c2cb90b12331500e2aa85f90b3150061208274a7ff0d3c9e753fd850e0bb29fdc421084a141a9fcc7290e3e1a9285ec7870f1a1a9238bc7170e2a42f29fbc4050cda05d410153f58d2a1a243c853f3898212e43729140a7e310140b081fea7df19b40b18200a7db1e5422485b10a4e1fe446653eb8cda058c10153e98e5a143a9f3c6fb08a612da9f2c6c72522110c9f1c0b303d94f8631b86330bb14f6618093d8a78317ec9e053df87b202940ee53dda0de37342359080a49f1d5c92753db853a0cea9ecc23905d542f685e86f8a7af1c2426953d58a9a179c2b853b78cb24eda9e9c65927a30fb43ef53898cb24e229e7c6c904594f3632c90e2a7970e9c11f827085df189426b856e85d70bbc1e382eaa7931cb428353c78a9a222a9e2c23907194f0e326867aa78304b42cc53bf84724aac17453bd82ce06fa9ddc79526fd4ee632690e2a76f0fb485953b587da44842808416a7671d0416953b185da4ebe12882f08cef19a42ff8676a19f1d0486787e6a75b0ffc17442a7842e0a9a9d5c55d0221447e1ff911ea7530f8479653a787be3cb29d2c3e10fc1431633383fb0f3643129d1c3db075610429d0c875066d21a616988690a514e7e3ef87e125eb1b0497a8738a73b1de42af539b86fe01c48a5539987b61042862c1550fce43140fc486785a620f4433539787b63cb298ac64726294e5611c82e8a7270f7c2085391861610529c7c6c90d8a1f8a9c6c3ff0606104a9c5c3fd074610429c4c3ed0fc14cd6394917f26694e1e1f681e8a70b0aa419c887510b54dee42c887326f54e0e1dc8291066d4e0626284e8a6ff15342f285b4a6fb19a433d537b85520ee419c53798d82493a9bbc58f0c214dd612191f2a6e71cac39086a49d5b0ff4756440d874610329b8c30508294d161f59344a6df08841a8536d8dce1c0a286c6330a194dae36184428ffb1ff446253698c961f7a9b3c4c509c54d9632690b9216600fc056811f00414d8e1b8936190fe20e29afc6c708814d7632690b2a6b70c7c9acc55902214d5e41988c4a6ab448432c82b10fc14d4e1108352a6a30f7417d9322a69f15542eb4c6d8f2e31b29a6c6690bfe19e29a5c30526930ebc20a53478a8619f29a2c64b26871cbc3f053418f2e0dc286ad0d50a514cfe1fe8412a67b19ac86e533b87f20fec5ae53398dd21e8299bc6ef08b116ae06786650e8214a445b88bb0ff2221c41f890f03f216ac3f35335a3521e42999c66502aa11248a981f8917322e42925331822a076a997c6930e054cb61e582b6a65715542cb5329881a0f1c15b46218c4213a245cc8b90fcd4c9e09b90b2a64b2244488488991122442991c3ff08254c861ff82eca63f15ec31e531d8c9a4b7298dc6310cf14c661888884a62b19a498a5263a4c6138a98bc6470cf1077e98981dea62b17dc33c486990d222ea989c8af105d233e4678910a6231bbc22e530f89a618f2986c82b10454c2e2cd8597008e49ca860c3fd073a4302984c23905cd4c1e3fc8526a60b193489752c98c9a47628ddc07322c13cb61fe83a50821202e408883a8fd3014c23a86df00fe46ec22844cb8d6e3fc21b5c1a323e10da625092c88533041c0d3803f1e59053e104841b100620048b78751236646c491e91c908a20a64148836b06d2053c40587ed09961fa2866c06b21994c0e36f8234a51b1e4418c928c9d6b01b475a53018b1e212a97fc04d00fd4bf636a8053256e08dc18883f105a6219440552fb80de479a97cc03f01754886037929a91f7009c94588fb24414bde36584a311b54bd634d8790a5e7221442b82a8a58b1b2c96252f19086087a288c6b70a214bbe33690ca86471ddc19152ed919216c2975c043087d4b8e3568ff0a5c31b2c0248444a5bf00ac03f52d38d361a2c3c852cd820e0d1c09f52c58092110a960c5c10b7618f208ec11d043d4ac624788daa5131aac94452af8b1a46427fec6cf0a2a3ff2956c6b71fa94a8e35b91b52362135414787a8a52b1af425288daa523011c96648db8086236a944d28f236a49b6320854d24d313a4931c8af1119445e35e91168bbb1b642ee523780ea45e28c5c32f231548be0399168a3fb1adc8da51258dca44928c5c6b5043d13362668710902f0c641c5411d902e04727e8c5691fa145b636c8234a287192c3f0512589320d6a88bc4930881438647386f8a0174a4c047500388de1be2800c1ab235d3ffe370875b0e05206640c88409ffb4a448e44ff5a36a449437c4ff380c602547914ff1805a0a6c8d84fef80660cb410f4fe780ba0d9411b4fe38b8e4b2a7f0c8c111a53f7e31485d89fbb45bc47486f89fb71bcc9544fd9806a) (ReplayFast.packedGroup 6 0x46b266bc589282a070c66d8cd719f634063aa8cff8dc2454267dc22f000a50640738cf919f63c9c6804cd7800a51542578cd699b70014a2a804308c6335c66cccd908d611f46ad4cd99aa211c46a94cd78ebe14042a14589800a51540e194150b1223ec91f803f0086335c66c80f31a153366021944b00a601040118cd9100644d40798f55255a358a66cd28b01e6358a66bc0f31aa516260e1800522d6335c2c481c3000a5154020803f00863364079825919b533be35b8fee99b7354c6858f551a9e3f646b14cd9800a48fa66bc1c3282a23ec0798d3c91f71b9435c875f09321c0a2c4c00524fe070e03c941528ae070c231925b28f2162423b848319b63544687800519ae456c67b45898386515ca0a846324b651e46ab847d1aca51c400285888feb083c02080208387070c690458981ce33fa0e1d45700f250540e681d30386108c3fa88fb004600ac014802728ca52042c480bf1a120acc7aa48fb8fea070ca2b88fb19de341466c8cef08465194a0f80431a213416a2b81c30fea23ec67784231a0a51940218d149a0b515c0e187f511f633bca0a81d103a634548be8d091eaa359c6a38d3d0d5a341268ad1231a23350c67bc0e719ed342636192b099df5054a40800523a923ee3fa81c328ae505447d800500de51c469748fb91f61fd40e18d0919b3344466c912319dd3366a0a83cf07923362688d415079e0f246a38cd999b251da684c8fb0d561fd4a2b80791a12351c687804104e9343ea3894149a13448c0738cf11a123416029889c91f71fd40e1842328ae01d4a32803f1a2a039ca1288fb0846519402086f300ea1aac0738d091a221b3c47488eb257e45bc40285691a0a01fc8918d0e91f7108ca328041007e01d4a0f8ce711f634be6a38cef81ce33ea47dd415039a1404a1380bd051e33bc02780e711f63522677ccef1fa233f2673cd0701ce339a688d2591a11343e027916719f5342631d86350c5e18e4a264d059a1e046410f47f58fea00140798ce981d245623facce928ae3414a0a81cd03a603cc3fa4d05a3aa515a674c1c30846515c03c9415039a074c011802b0052009ca3285890d86140c92d8445017e12441598d3328ea34122c4cd2f1a121b14159822d068e09e20e1d45700f2505469881c30b12008c0158029004e33a42978d110a06346a688c1cd03a602fc1598d2f1a0a1b0c92d84450b1a12fa674d415039a074ca4080bf05663d546978d050d861114a1985951a6e34ca2c4d415039a074c67480f3017251c405b8d11051e0acc44d85891ea9344626a9275290133a6a0a8005007e34448b984d519d244d493a80f329013446020803f000a0a3c674916f08b63442674cd3b03a2073c401889f00fe039c0c18d1d0da611442cf912302f2339c0c28ce89a77074c0e7805500a6013c69d5173839a02f20e1cd4500aa50540e681d328fe50540e681d3038602e43fad471016e13542818d47051e0acc6a191ab1a56226c2c4c7f508b5070e36980a1038607340218041286a350c6958589017a0a3c22d8841109246cc44c91c908a246d4262865d0a664a222c4c0431a861b4ca0a85011a8e162495a4d31a8ae01e4a0a8d311a8a353402a9175004645ca8bacd4d039a074c05c9471016e140ca2d84bb0e6232da8b9c6d3014250540e181cd00860104a1a8d431a563ff46a38501017a0a3c22d8841109246cc44c91729a63505431d86350c5e18e407380f31a6251ac8ba8d6728fa51c2a35c6d3282a0734a35948123aa02f4011804300820a3c69786ad282551ae36980550142070c015925911d2239c89a91b322e74724228851f0a364a22698d415039a35846ad850128e251ac05e8023008235441478d3124b245cc22d54818a02140c6a9547f804600ac0148d431a56140c15980bea8fb001489152758d5646d246bc6df11ad34d667792751a6951ee2479438a8f3352c2418d42a8ef1c1c37587570e9951d62ca8d378f8e34daa39c169037551c628091d4a5ab0b3c29192d516c151be3b086b90e7150ee2ca943a823b1ad4199811ca8871b1ca21546da1ae46c2a35c04309fa4752a34c3cf078607340e980b9017a010415b546788d64722a32c1d103a6084403a8020a8c700dc05c54618db23ace23d8eb2a8bf18242ff8458a8bb199c0fb545b9a8e14546a248ed91da239246fc47511bd51660c685a50fd1515ea2a8d1519be038c0768ceb00c6334aa2acd1519be038c6ae4d69806a1adca2a84ca9abb448c6754d559aaa35a4234847f1ab935566a88d5708e635526b4cd691abd50c6361803d094e50c2a10d4211a3535a62338d68a8ab44b48da5453a5c61ab47ee5451892a4882923c707248d50661e783c92831513e1d68270a35b1d548d6544da24645d2a25d44b1aaa11f46b1544b8902121c6a954438946510aa0cc2e92831512668d846b1a394cbe35c932f0e71511ea23847508d63552a23cd51090235729ffc04527fd336689182e699af118c94d8cd70916120c23b944699af33642348cd699b7336c24184891aa5336e66d847b19ad456e1e783c903a6073c06f915b06b5459e027805119fa459c67454479aaa509c6a85445894613eca21c58b087951061bf827aa87f018444e543d80aa1142a1dc34f028150e63619430a86f07440e785c702f150d635586ad1a86012469554338d86128ca18c4fb0881)))) (q (q (ReplayFast.packedGroup 6 0x762a60c829106a5302a65c633015a027aa5dd4bb107153263a08e9ca98f032c64f54c5814e10ac71954c38a9a34d2a60d303193d32063ca8c80a97f11a46e054bd86320e1aa5dc825033d52e6101806b219552de1638fcaa96b479c0ff54b380ca05da8d2d1a523ca0aeaa58c037011d50ae371942aa95f01f464754ad80ca05f2687c399156508ae1158d0ea95722fc41154a9848a0ba275fce411b5a038475f52038e56480aa53c0b1056943a62f390e8a94b051c1b854a38cce4672a50c0c90cca03f2a4fc6fd04e952765aa82bf1765526e5aa8d3d174d52661f38d06a8cf1cbca335497847a0ba2a4ac7930e761f9aa49c221060e0ae2a48d2431a09523e8778142a91b0294705548b97de34f466854898602382aa43c08d0a8134461f3830704421cbc8ed8d11025e0d42a42c72d082d520e0d68202a903453c2ed416782ce11542ed547f842a5062a3ec6290a1951e61e28350850b0a141e853338e822cf215fc6672665057e0af82bea85b50b4615547595ca031c58150f9a1f220eaa38d46b089218942dc546b8a6a11242935467860e3442872c3f703ed0c6e0e8831b21c943c606990f0a8cb1724307545b8192327aa26c85d105d512e33f8276a88f2c0c6828c1ca88b4794a1cc0050f5150de8658095266150d6092813300414f2e5bd8c7b0cca2dec9e581f6a5ff1c0418092fea85f5014101542d818e2eb2a12c14b0335507e1e583c1079e2adaa0ec3cb07820d4a878c0d10041296610190f102f9295652a8a590d49506618d802090cf466c1fb8866a82b22bca08d2e7193d4fa629784e9098a327a9f2c23b01a60baa55bd107156e0f429e5cc7b01922dea9e0c04123e94e6e3808768a7074764859803f0f514e060648e94a6cb1c043b75355844209d28d1d1a31c163dec0728e8ca6a703bc7055333818e07da3ddce991d421eec74b4cc1968234146604ba3974630840648b649747031c0658ba2a663080c865806b01b14cb60218444a54f130495384b6a64f10dc28353098aae1672981c0c90cca07da6a6c6531a994bfe11c808d04f14b9e2999380a56f155c2cb52b1815203ea956c285099902d61f480b505754a2617e8768a4ff10141e85245860e08846888350a47f0a143884fd187ca3f4291cc1550cc207d2919c30123f21da2914c281217d3ac618c8eb0a4370f94859520d844209ea901c3e305fa08ac8fec281056d47e63a287470d49355e1f9933299ff19546ab48fb88d233fa472c46f11f5186e36a88e485df186c17751e180a650b28eac475285d4726016941ca3830f549c145d1806a17427fec46f1ff9400e3699002820311ec08051ad800e480a69fc6c71a7d34de17e8d36849301d412443338d6a0cca8d5c05528cd465e04093caa2fb15549e051758caa4fa28b9c3eb26a9459e1eb9330a2b7009497f515987c64d4a7eac0331fa938a60868e288397010c91441c980b248e2082c1c90209024e0e58092a2870f646a950ff806a47f2830c0612605415e03994368acf12042b34fef834a4e6a1b5c06506d53f4632993269d53108c9064d67880243ca3ded0610f5e1ef43dd90569163073c4584d0187be07a267ec6c51a010d0e1a18cfc99ef1b1c67b4d6387c2450a6b0c4ad25cd242603a89089ab701248fc4d5789f613bc8e087e09aa71914a084d518cd6181433c4d4fa3b2501c05d4d4da166476404a81269a8f08fc03182749a8b0f9c098878f06a9350e11c91f29a83192429e86749a7f10f432b93e49a7b190c9ef4d058c8a34122e5c6ef0b96117a69dc3e926c934e669b86a5063a439269bc23d0e8e447269ad19703e903f60fb880b01f934ce330814903e934c687f840e9a5f100c9844d2b898a19043134d1582c210141c34d1187960efc11082b69a1f0f8c99683529a172c5c0538c869a1301b48f04d078e6e105a682c0a703b9340602082b3045933fe01586ab0da633fc03f8803100244d48d9928f0bca50f267fc6d300561aac2f985ed24664a3a124c6f3228219b4124820299fb04241914cf980a64ada288d13522de144267bc0471d5133d6256927a99e700d435b928e99e3019408381a302f91fd60e881d30fe933a638386eb0e910cce199821e99cf1b0ca2248fb80c23ff244bc8970469070e0e188fb19a53366355847f113923eea2b941519b223ea66dc08f036a09ca66cc005006e5152470c06111c1335e01a86b72361070ea0a9457038623ee0e681d301721cdc05b4589894a50e20e1c1c3282a0014a2a80430b12350c47d846b08fa12046a28d471a921b94a1548fb8b12335c6a280050386505447d8ce91a8d335e0029455007e162468380411a56010c6a18023282a070c02a8cfb1a8209646808d391a9a50644708cf28b130014a2a80410086008c0e194150b12335c66d8cd919e2096467c805519ea339c0c88cf700fe33ec40091b31a69339e0029455007e339a67ac0e719e933ee67781912436212267cc0e719f133c60029455039e474a66cc6e7000a515402194472856336266dc1c319ae1b9c922941499af335ca0a81c31a020014a0c80e719e1335e2c4800528aa010c0e19415045e014c66b944719b633eca0c8d3f19fa20043a885dd046a1b7c6b04cfd800a515401f802300fe039c673819319f933ee3af8cfe99b70014a2a80430b12335ca23941503861ae403c8cfb0972) (ReplayFast.packedGroup 6 0x539c69e550b87ce52123c6d3d30f1a1e1c1f39389290a283c18081cd07ce101c883865927f247e411e86fd2a160bac0f692190f52089c13a4e4f9c9a1f347275523800a04eaa90ced71cce03846e5551f801e001405d551d8036003405b551b8cce0fec0fa551987ce1e3c32887e285a70b4c8e9545d87f65172a1cc2872872035aa7bc613193e329ca7b8c8f08923e9a687cd0f18c9545e203841099db0ea467655158806544e1ed839d0821544605e95011c19543e8a590b299db08341ed8ceca74708341ff93a2899f0a1c05784cea18f0ba41758287218d543603882eaaa17542c099812521e24ff417582470041542e109821105d1502606b9408aa13018c8e95507847a0baaa7ec79b0fcd05c616f91f282d705c40b58020a9f70fcc98154f98f2e2c4a8bdc64f22f5538e00280d8841b083468894fb29fa538c186825104d609a412e94f92a0b44841f38d11064a4684a4295011c12385c6b88e070daa00a4356821f22de23a437c87cd08c6185470a54f9a9f63444a71830d041a0f9ca7294850179538ea7d94fd1a220834a7c94e529c6540e05e95011c15538ea7283e70caa538c3ef5501a3d62bec0538be4a9ff001c99854fd875a0832a7dc3a9041953e61d48dfc999b17cc66651eb814a47aaa7bcab30bda329aa7ac55d0c790b4641a886103e20b440a2822f070d53ce41c94f1904a066aa77c77f02264f52409c81301fd0a9e299853719690836153820d1955536e2028388841b0a9c6088d11179e09fc1068dfd07ca521464b8c9f25630fe406587410cc614cc2628868a4ff0c6493f4ea7a9b20afa6fecdfd1821334629992b0854f08341f291ed27222eb468894db2722524c10693d30f0e1dfc9c486c10e26196487191a107ca47b40e68bef29de441c1538319251a3a9c385828d03da003c00d86a5048252f41c4879f23e10a9e1fc827f15aa031c15f8c85106e20ec41c885910ca209443f87f705a208bc1cc814704fe1e5c66887d506e2067c37b83b500f20a9c13b54ef95aa031c1fe8c85028e0e648908e8f1e2601ac8f254db841a196487191a107ca47b45b28a93184a17cca6d840f061630aaa6dc3fd1806051ca518399107220940cd8113276d530e33085e72985536641e83baa19f198c8674199907220940cc54c792221f9aa5acea707a1527640580f4841b0834590820d27222d1aa3ac655298d37f617a8bce841b52d4a4e83e7041a46843ee87df0e2619546fe9474a98f1cb43f154b598225276688949d296a0f9c10691a10fba1f7c38986551bfa2fbaa5acc2b293b0f9c10691a10fba521438994b5293a37f61ec80a505ea09fc6fe944da89a0aa2a4ed4b5041a0f9c3ef863f0fba1c4ca428d1107f2531c41b91ed2939531e6888be5014e22aca62d2e717cd52d610683e70fbe18fc3ee8713290a46846888bb3183a02946fe882f115e4b9c61054af857e20ec4328ded1679526e035817686c31b9c8a6420d86c22c841b08c11041a51d2a45d4c71821083605283d90f1e07141928ca31a7a531c10654759a222f3aa33d4af15650c5e8f282d3800a47d2106c3f904fe0bd4414882f10c22214408885d05a60b4410680f505520a9439f873d00a61ac4014821f10821d4411b8317141a1faa9d9cc9f1bdb0fe406593b286c337b41b04e778c8639da9ccc4db21fd39de08b85f30aed38e63368175040d37b6200939897d714cc47b436197d637b43c783db1a220fe41b08bad168e0afc41b882b29150d86a4283610616103a1b0c3f904fe0bd41b08ae528ea2cd415f80a91076204443280fb01ea0b4429b8079045e0c2c13c870116550d861fe80bd07f209fc17a81c507b2029470683611bfa20a443082d11c722dec1af88849c7320d415f4dfd87b234f46604361838a0fe40638b7b29361e5c414888506160d7c1b08e2f1c9219fc6fe4ded97d61e3c6128b031a7a20a441a8b6507f6519a5f5cd1117d62fba684c7990a9a17940aa85b497d7344457d83db290a02f468883db290a2f94053878f17d6190c5d98b5507ee031c0e287870cce0afc41b883b107220f4415881110fe244468294cd076a044c185840f078a0ff41a88bc125c21e5c3f38d09058e03ec71e84d729b534265e08797014e0dbc3e78ded1c7234241278e769c73029ca628e390e022f6a6f6cded1bba526637887a28fdf1fbc03f549385ea2fbaa33cba328b9334656a85f319a1344668894d8a6e314cc06580fa9a231cbc9c493711a222c82a0ac09d26613446a49871328ce43f49b88d11192e19140539415299a4684a705415a82a20baa49d49928cf519c39794d8a8cf08841f194e91a0e1e3c9b88d1104420f8c5598b211946538464b85f30c865334416882519560c1ca499467056e476c1c9839f078e00140cd8c65028a051ca5a8b88a8cf08841f19467060e524c1a8803f23b552661f187dc9a23526468854ed8f3253ae2a68d358cc234d2688d371075a344465554e985020be415b54e19566538459054e787e65302986d30d0341537632194dca9cb4edc1a593d2a9c72acc590834b0f1e3baca70c1171945537e3cb8f86a9bb045c0ed54db8aca221aa6cd37119554dd6031806705cd05960b29374a6e30ea49b853298e5e4ca2a6bc11727a9535634b869d0e91534e006801f027505ce3368173040d53461e28410a99f1cbc3b454cd814e)) (q (ReplayFast.packedGroup 6 0x2c8461e8c6506220e5c0928c3d07ae0fac6558d070e5e325c3ee87e11a0a1dfc328882d1946444643a9544861f0b4c60882d305262c840928c3d07ae0fe41f58d07024a325c6828829105a241c43a88c107d6341c64b8645141e0f5c20281cf220e32ac183872f0fc21f74328877f27ea328c08d917502c20c3c3dc87d10ae215dc30f842b0fce323c39d939a861f0e9c3bf830706720cec187821707160a148ed87730d4a1bfc888517595664fdc9ea8ca6968304645a051118446021c13d4f09841e08441394615824a30bc3cb8a9d07322c2c18283dd1a0e312432280a718b21cbc9d287dd0c561944629813d27ea045c2f9954b03b23c24416860f0c2a2094380819b028a18a43b784970bbd391e26285330a5133b608d8cec9aa70c141ee933e902b100488842d385260c1420083dd08250a4e1498e47179d0a9639687da8527391c5908e47054a0b4c40a80bd014a0f640e2812522ea523461e8c9718ca0c446a9864507ea20a44178885115e0a4ca085175860232aa889c4750dbe23ca40ac2d307b2071472382a5024a1954aa988151956521439683bd07821f6c3bf9175171230f46328c9f07e60c441cb94fb106e21cc8e08808902b554c32a82d307b2071472382a5024a101caa894850e5a0f043ed877f22264fa461e8c6506220e5c1fa87971f920a4c14e93a110294fa62039175a226537c63251138ee61e8c88994968aa71084212951d22e90b4e1ec8e4705a6154c5c48c971aa620a441a945b28b9154e1528e47014a0b4c65580bd04720f640e293f71c12082c5068c97193e329c6a98645098a198c2998829105e222c70988af0aa615049f484630e02385c36a871685a7391c7248e47054a554ca7b8655080608e40529551290a1cb41e087db1a5e0ba416987450e8e382c70c829d141e282c703919927fe328caaac11b1be153de6558655080608e4a42872d077e0f043ed8d2f05d2034c3a39555074e4fdc8a094f72aaf14ec9b25555880608e46a1838902ea49daa2dd45b1711554e15283012aa3391c655554f822a075aaa6c0410459552e3b987a2aa93191497355478ca21f7a723ce47054952be89481d69c8f0f8443cc2ff26450b0e12282f0854b0b0c1528afb16aa2ecc1fb812517720f5c15f8837105634145f2865510f24e945e742a59c8e30447238dfd05860a9457283f704fe52ba152c2c31c8e37f45c48e4907f209fc1528837057d391e1f08e47290a540405e954729262c0aaa3c3e11c8e521405e950105860f64a498b65288e0c2c4148835267e300ca7d8c20a9270bd41858e0a9c8f524c7238b46a927524c6154e47824a31647238c2aaa8b046c19c553b82361e0c19c4e4784fe0b0c1fc82a5106e0afc5d642c385862f3c1618b21058630441618e471c93049461e4e47858637f413f83f9054a38e643193b2854b02941524beb880a38e2165c0cb17d50b0e1f08401039e0494a9d8afb17722ecc0e283d707f22fbc1859485081e54045f280bd07260e8c6828bc110520c443cb887b110a0dbc13e82cb05860f447238e490ef6444aaa1c77327ea1e8aa9dc40122760c2ca9d553f8ca21e42a9dd53b168d54f643a8814aa7754eca9e83f907ea300aa9ed53f2a7a0ebc61580a507b209fc0e28ad5190a045418895419062075aa9fc12518b154f61f091ecaa7710041d1832987c21042152c3d9038a20ac42c880903ae0ca4152510b8472442aa9cc3fb0cce0bfc1ff8239074654e441e8911081e0efc1e08389292a0ba2a9cc3a305fe0fec333945d03ea030c0a2952faa5e34baa99c2e9074e54be1e58d42a9e353c441652a1807e4a82a92c31f1a85545e185951587461052a82c3b9064e0a921ddc2ff08290a4614883baa8cf0e6c1cb8aa4a557090c17342d585aa4aaa0edc3d70c86046c0ed5465807204e291cc3f324714d8613e82baa48320b443a8334a39b0554330837126c207d2688c303239933b68948338867b199c0fa420d8032002c05c412599da539468883e719da083419e8403063207341e882872482441c6a182392a2a0e249db8125280e19641f393d327fe283c0a180210dc6019413b4ced841a0cf4a8a8ced19554e8e020803f06a133b619e839f1a22083419e8ced07ce5214a8080bd2342549c20183191a8608e41c48ab3194617cca328e1499db0834a938d11067a0e84a998a0b141e100c18c83e7290a02f4a888cdf0f9e49043e287b91c2e3874a928e1e867b0cf49d18caa8f1b0f9ca728410867b0834a93833d19da34443c6433da74632ac9d1952f1a1e545c1068ced080e073c1f38d1123425214a80951129c237c41a3833d06960f443ef86292196080c16f80c1007235c4a82870128cd54be9d19517041a33b42038d1127d6329c3d28c652a661e6470f55258dc642f2a8bd3a319563444a8580bca7470ea410683e72a2e33b2640c797190133b69d18ced2a4a44848d08ab329c254baa9bd243228554ce5e780a5164154969d18ced2a4a4edc0898fd12a6554d60748d92aa672acca97cd0f17123194651952f294617cca795531a9462b52a97cb891566051c63255259a2233b4a9280bcaa5b385ca95c7cd1c29549e1ff94e7860644ea9d1cd11279a549c9d18bcf17122c8463280a5075a3834a7387c51c3954a63e78e16aa4f4f3468880bd27465496a858caaa9cf34445e7878f1946) (q (ReplayFast.packedGroup 6 0x4bfa47dc05511f5475601491d4a35b07348d6557587e655d2a92c3a72a4935463238d50866700c419955bb879e070c38983c30575053e030814ea7db198c9f6539f8c964e7a5c7c06b171d4a8e01a92a2a6f70f549bd45ab87f616aa115c6bb045556ce2e395b2a06336f423d8dd085930b24818900cab73005c09d55b787b20772adac3bd071547c603891f0a1cb031c87255b380e6117aac6c00f000a02daaafd55f2b1a35fc0768dd8aa6b010c2204ebf9d7e3606ad98d8101da3792996c50326591e26a9a87891afe03cc74a428b85161c42ad1d5a11b7a568c6e855b381c6039c6bc55b1878a0ef41a955af802e002405d55ad821604eaad5c6590fc556a604d83d08efb01f40cf431d863a1df2ad3c48320d949fe0e7927eab4b109c35086970f461752a1ad43521655686ad0907308d64212ad1c4691b85568623b848320c90d5e8b8843d23221b1c1ab559f8cb24e0a0f2c1e5087d4d4e35e84429e871e647a14b118f2e2c420f2c3e50266010c0f24d93a6a6364aacec6550a0d51fe1f2947f06aa0d4c1079434ab37083c1088276ab2b083caca5599814e2b5a025c22700954c7e01e84408f1354d407380eb1b351df63c4877c8b0f161c98f5597917e15b2acac21104e1564e83f909508ee372aac8cf4f05463e4aac7c6c308794cb6361932c86b30f141de8358ab1b039c0718d70ab1751a4a2a55899d1e3e340728e0cab0f561cac48e1301c2366aac4c0e501d235c2ac3ce951bb203bc6bf513da27a09d2a9ace8d2a6a3deaac2c0a9014a2b829a9d3531c2603b46cd535381e203cc6b84d939ef64d4c6c9558388be560634a855eaaff01ac03694bcaafb029c577557b85ea303aa0cd10728320f4280ccb4b05ea2d6a164c2c9058a4062818c2cf2061513e110944eaaf339041518fe4903b1b6440e4ec79d8e36cc0708e4caaef00440028140aaeb19840aa81f8aae71a843478790a6f34f4c9bc9388aae319448cc87deaadf1e0c676556d8bda0524ab5d4f31a6555a61889362aacf3a643da8ea0881b0f7c206522787e6489aab2c399033d45f6329917c99f700ac67d484380fe210c8d855638ca64762ab0c06b02f1556e362822ca94f556ca4d42238446529a094c0b102520792aafce0b1b26038474654e3800e538aaaec007000a035aaadc01700220352aacc01901ad554e1398271011a1c0aaa8c311239b0fcc8e64bad8cc6032c5d654e1a76e047ca7093f0a9ef195c09494f6aa4b0574a92542f8cda50baaa2d0bb18910c3e1fa830e857f0fe415f4b41822a2d02a98c66d244553f60509120a9f30fd43338147033306640fa54f78166079aa70d40721e15366158830ca7fb4484a038d4f0f524ff2a5ad51f296152963ca8dd2a8cf519ca515227907221fc9135487875e4e42a33c83910fe1e5c913536384fe0f54404522786220e54a524bef896249c25d6c7411c8d2b5634a92268527521c655829307da2eb4182933f2692049462c946715a92eb61f6949717de0ffc17f840f07260ebc56ac12518b22eb46428ad52a620c441fd8797028e4d8a5f7cbef292f0fb49c5549190e60ce2a16c007002e04fa5f7c12518b232141888bee985719bc31e4bef824a2fbc615942d18b22eb41ea827f07f251740e394d8a91b4edca03813ea90f0a4c655945ba7124f4c1f681cd080247b489093b708260e8c1a1944785fe0c14a5a5425a9224c0aa04c01900265022a08c3eb07a14fa611c83a71a294f2e11282b8a6c31b1c3c8531981424d82920c22504e533b61eb8ced03b544a600c801301a9444600b801101b10dc61ca83709a0f0fc498c4cc18bda5092612c3d7038a54f219ac11507ae0714a9e8334968f44a48b342e387ae0454920916685a700fc09c429385a60a4c8888c2505c50cf661e839718c90cde190838885c70be4140812505c60e4c1f58d0719562c84397910529d22d1c3f087dd28d2085c1e886510efe0fbc2018c3d07ae3304414882d106a21d49e58311066d0b8e17c8281024a32ac1f5872f1a0e4414a748b470fc251a411183d10ca2475c05c83ef0806005c0a093e928220b8ca238267036e05145908c3d198220a441a833d1711511e3b7948704f150463b4824f05d54fa6a708d0f1dd94e8617c8239080644729cdc49b011d477e1fa830f0f36052c8ef4c2585260fac6125333a7d61e92612c2d3080e073c1498281024a0f44612911119554ca634c869f0e91476e00b8009017145d600b80b8a2230a4c9a882d2984b1cbc5a3d4e90fba1f8411287772a7d18561ca833485a70a4c1f582d30c2a2c0c57283f9057e2d1c41e830712222c84333933f29f24ccc3f3461585261854608812517f20f5c1f5830518561cbc99f8d07274a1f7460194470ca21dfc1888397105a44446124615852604941fc91750c2a30f415f883710560f5c6828c45a382325a30ac3f9057e20f448888371056199c06383eb024a0c148ed872f274a1f7499f8d070ca233049fa8c49185e1854629954b0f2e0ebc3f39329081e1cec11192e1078e533c15d870123ae31142158ed0a3b70fe415f8837105604948e08cc71a0a0f5c62c51c187d6341a8bac2d317120b4c0928b6f07ae0a4c1f5830522ea1cbc9d287dd267e341c328877f16f62e9c6608311072e33b28bac2d3175933061eb81db19810c3e32f94fc85a70b4c149830f024a) (ReplayFast.packedGroup 6 0x151caec95f71efa09b47db55f79c2a006c00a866b01ae038c74b55f188c657c4afacfb72be757b421084691f3d57c63af95ee9aab576421184211aaa09b40e155efa68e1522af6c4231f4d57ae20a8a14a05740ac23290229f77108c2108fbb1ea957a614d8e70abcf579c83684692129579e237846520e5579684c846520e9577e0a3814b13315686ad084750916120483355db88ce11cc6df49ff889227faaecd5d92bb611d423384211b2d577623f8dc4abb75764aed8423084212047cd55db88463662aecc423084254ae7cf8fa708d63672a5fc40721954fee32493fa8e87018416387430bb950ee24194bea6df0c641f1936ea6bf0324a2e5333880e080a465c12513c5210e24186ab11950de6358884286e70de41b9531b8d121a4c39c52cd80a24b32959c75123664acc11b52df8d5a1be2966c029031601fa38dc6b111de1c6a95dc1a929594a6e1ef938ca4db19ac33c522d9efa36740738e96a0174cf49994d6989ba35a2716c6af1c593f8e7f18f170b4e3eb27f1c5a50b463c827eec59926be166a6f2c6b11bc93a067408f569cf31ab480144c98c96132273ac053112d0b7616e874e80b7016c28b92ba9c5b00bc7164e458a9a3f849ea4cf186ba167c67848cb91d2239c475913523662014369802b24963914a1e91ab236a153432e84c50c82232a731c055004e064403f4e598e8232da725c7050e393916028818b1c55390e0158ea29c7f0d3c67e46f18de21e8271dc045259938d63558483249538ce91691c69c63010415787a89c5f0124a1d44518daa014c47388eb0ea246cc402923d08a2052c7154e2d89c246d2715c48325bd30063ca8c009c4b1e544f54e218bfe4b2a672c5c7237533868e38bd58b3e2e3a434c49f1fc51c6634487a08a3b1b7c0e490d719ad13261f087de83bf1d6c0ef853d2bcd077e0ef84c92bb1077e29e80bd10d21d6c3ab875d0a7e4a7428e81df00c6338438c8bd51cc638ec72c80610d56225c16080db0cd638843398ce497ab2f54710c0bd2a552f5635380bd0e3214bc338867317aa3844672c0630da6018437c889711ce0b0479180db000e40041018ce3877a1f825eac0bd17aa388413187cf1c611c660318ce10e32338c71a84691c65338e6718ce51c2137ae800803b04e521b643682f699cb1a9c031846919ca213c8b787cf1c9606d4131808f1c4a008c6f2c29d2361339636a806320c20b0406c8007011e40040da8dff1fce392a671cce308d211cc72a4ce39ca211fc72f4ce1a2e200f4220843f19c2023c363864704e606bc98d859a8e33398c23484731cb2338473841df8a3a14fc94e853d017a21a43ab81df0e32339401e84410d8e338c3e08e7899c74a74672803d08821b1c8b88ce30f8238b2672ce1108d2383a671d29d053a339471a92b9109e45bc66b8e510f9a338a672c46908e6383c671c03d08821b1c71f803d087e191c22086c70ce233842bc800f231e1f04672863c8e33378c23484731bc23794a2187c11bd5077e29e80bd0a7e14bc38c86ad17aa1b5429086f91bce23a414e916f03bd2f563568e3b1c6a0a743698fdd03bd1c6629e853f0e3238ec6f38e2b0a4245c43558e588e331a9c38c8e351bc6148602c85208e333764353805b1c12148616288968a3b14fc94e853d017a21a43ab8719049a390c7088e070da602f429786ad0df223a4473913522de46cc0ef829d19c6379c02d92bb08a214742908bd5006a4a3c93690fe97ab38bc3e68e7083bf2f4c5788bd5043646c466b84c50c8a0f5c01881df09c9390e3e68e1108d238bc72a803d08821b1c71fc7c11ce938f614e8e269c5f38bc01e8e0e9c5f019c0478605087e383a670c03d011e181421f48698eba382a38cc0671d6a0b9406d933d2015132629e80bd0eb61d5c3ae853f2bb6577c7218e2f1c8a132423b8483091638fc71e8e410dd64a6c22c85f7000a10fa264cce10e76132471f86eb25361164007918f2bc61f3472044c98daa014c30d88e70ea208dc8d988e90d4e225c29791cb238e19741f888ef0d4e032caee827f10d213142648718abbf576c29e80bd0eb61d5c29f852f0e76577c02a95e52bd21b4c0738e191c121a9c30d889711ce0bd48d98bd52bba471aaf4c53d0eb6579e05e8e16abcb11dc70b55e38ce64b02af0c6c72191577e29e80bd0a7e039c70892211bb1576e29e80bd0a7e453c708853d0eba02f4705853f0a7a1d5c3ad80bd1c2e11dc36980550a5e1cec07395db1c321a9c37c88e723664aeca1e95dd05ea37643ae853f05ca105460355db9c32039c23b86d300aa1cec35386f911ce46cc95d943d2bba092caed55dd8cba2f4c57884c50c8a391c0e288b7105622ac44394cd09ca153495f55db853a0bd46ed8eb505ca0e8c60355d98a7a02f46b855d789aa1c6244bc6d5112d575633383f923361d0441e94c6aba7045ca7894dcaba30f741848412ab9f19ac2008202ab9b00ac357928e90870a7442143cd879a0f241c355cb80c20b1c2ee884d909a0bdaae4c063011d471e36f91c6ab8f410423390389fd70ef41df85d312120e1a7f4cfe908ce3faaa91c669269d44b60089522886b44b421a55c587b656c420855c387c21f72a17c401285d432632385f7219157068b392431a6556fe1f09484ab7b1b9422c44cd8e4613322dbc7950b6d34263308d08a99b1914a6652ff874e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5472d5015a50a43a2177c54d022e0bbc445501385ee384c339867119be43ba7becf7d13e940461d49572a01f029c08b8df0a01b4f4c2c793b6a00f17fc79687a49ff70c149064e258f2e3892783c42308423c1a7f6c117299907de87c81f69dcb06447724fe988ee36ea7f2d4dd022e4c327ebc77f13c528f651e814912613eee1f587e09e0f51246694ed78e5a4e22713c701011d295608a819a941f20d4872496da8f2103a213ca0f084e25b48908e270525293632189ff8f0643aa4f6c65907da4e244dbd485136d278e1f5872f0fb9273e1f593428aa747042a945a18caa16824dbc72f1a9d232e0ed93570ae1219e13f80cf10cd109e350868f0d2e1a7452a8f071196075400f800d239e3c1c46589e3074627b418883af084d24ee328859d8e5e4e92213cf070726232c4f183d713fe167421383388b3b21dc3fd893b1196278c2ce91670c7e4e922cec72f1e0e0e4c76b89cf1196278c1eb81d5038a27fc00f800d136e09fc1d783a3027227b418883f1084e54f419c44278842109c3bf87830b3a29327a0c30b05253c1e9c882929daf0ffca738ed69e031cbc8fe4ed78d3a1a5c34786a114a9232e19288ca93ff044c4ff93b712d93ae61d484149c4f003400d95bf01762896397938893ff27fc49d81151195262e1ed898a8b3b19442ce4a219f3616bc7d14a1d9f16365423b8f90943311ac6cf49ff93b6283a4f5c311072e1e648e649dba90e0a4a4e9c56509c526be2d78f40934319442cc4999839a1964877498b86320e741aa498387fa0e1a49bce47116a20a22d0c42508424f2217bc2f7126e137e29f867c85ef19f4325893705ee0b2421180150842006c3af853d0cf2286450e865b0cd219ac2628a2501ae262c0e380c907f64c0c74b8e931d223a6c41b85a109be221a4abc6350cf124de49b886d8c961094213886c926f291400a801b01ae2684064864b05ee1a7434b86790e9219a474e8a150fca13249618ea089ff131429985aa85f70bec89542f789fe0bdc50a486d839e57ca27fc2c90cfa14f429f8a1909fe54b405380a912ae42e44d744ff8cfa14f4006801b268a02ea17bc2f7272224b400d801505ee105427f80d70d3a1a3c6b1873905f6464c4d080c713a513fe33e853910d90bde17b84ff061621b2496c66b1247192c33c486d859228a227fc423084209a425e42f78846007c21082f7097a0ebc1d184ff257619a4ad244ff802a006cae784ff01ae1e94436893713d6266451e95df019239fa48ccfe31e3521b627f886d1246260c71281491e4121b63cc8f210296055448c44ff8846109c1b3c6690bad0bde1d782f70d2e00541d483a306ce4c146b1913b19fa0ffc8a6827486cf0b244ab892d003e00341d489db0272045427f9573144217cc3c18f0685ef0054006808e8593005400684632bb2023c17b95d9059209b4713841485930b2417b83af0fa20d9a2f7c40125dd0bde50782c905ee191c2f78a0285ef0bdc33c85698cd227fc50342f79d720bdc2b48e270d1e576434b826d0592118c21184210e061d7c3ad826704b61f447f4900f20364114823829d2bf60b1c4364eb98ad2389c164842308421f4481b45698592108421185690f9a419a2b4d5d908c60054006808f08460b2423f85691d72410a2b4c2c908fe576421181af1e0a15a4aec81af075e280c27f8a0e9d731f4416442f78592108c75c82f708ce11fc23c90809d7357641648ed708f2108c2108eb89daf108c2108f9b0592108c210846d2bb23ae613787d12b8d389e13795d891df19ac437c64d0cf113fe21084270f4d0d9e210836708ce11cc81e436788461084821847f206d0bde211842105ee419c242906285ef11cc236906e85931084af682c92bce0d9caec826f05ee13fc43786970d421e84507864b242121beaec84212bda0b24af3826d04de105227fc4210f7241da1b3c4212bda0b24af384630d2e1a3c38195ed08ca0b241b390972bb21084af3825b202a099c7dd826d2056003400d87552bca572c147829b1cce1cb405d4367abda0b24aec84212bce096c23290150dbe01841338fbb04da40ac00a801b2bf657e44208f011dad0bde81d846520910b26af695d9084213fcafa826704b609bc1b382c9207640448298fed2bf6018442087510bba21bc82a42c986ce5764afa826f04ce09b427f95ed001a108400d82c900c20bdc8028ffb0d5e57ac3ad90070bba1c14ae5884f051e0a7c4778e272bae02ea437c75b29a90bde1b395ed059257d427f84630d2e1a3c3dc87030eb60bdc85395cb051e0a6cafb8e7085ef57d4347869708c61c0c3ad95ed05920d9caec826709fe1a84210829d2b9642a480688410ea23f92164c3672bb257d412d826704da13fc23186970d1e0054210801b20263f5c80b829d2bf6211443782f705821c0c3ad82c901b23ae2806d075200e57ec8534fe5a47a0d743d14367abb257d4137825b04da57b480e900d00c23f944208751247a0d9c1ae90352bfa1f1481955fd8d2e552a7f2c4212bb257d4136902304ce3f9427f902f19ae087414795f71c8157ee14e8cd6abf30a7428e55f7a7125472af9c66b0c7957c620393ea8e871b5c3a155efa68a150227fc463001a006c27f85012bde1cbc05d4f7d93f610ac5014d558c5242ca27fd5f309fe1d7c7db44ff884a57c427f84270e263554af9863d08c6) (ReplayFast.packedGroup 6 0x34541078947014602344a98295034605a40d589670bd23d5c1968ef4852b0f5449f83930422085410791f322522514063827f1d120c9c71240a3a9fa0e4c34c82110016007435180a3071a06dc0df92790281028e05194fd014a251c198821107260f5410a8d15127e05140b489670cc2444c1518295064e0cb44048d85034e1f446ce4809927e03840f98837127e071c9a18ceb1d3e3a6c40483ef0fb2441a9a1c0132ab1444e009820f00324d0a198c20f04220e4c13b82151a2a060c0098019065e0cc47a58d911dce03840778e891eaa035489282c11a863d4c0d391131ead4d0e6c880e101ae3a22977c3bd070d4b561fe83df220d4afe20182f086e30c441b852bb8472461a955d5db1b714aa60078005017138a6200866b2972573c6b381cf07c2358c89d841124ae38a286fc155072e1e641f990dea50b1794a7640b58e6e02d2919c40721e524de49b8d048a57197429a84490a55471620391c4990b321463351fd811e36528fcc3ff05fe430a642d1f916fa32143c694e507fe105460282f322e62f0c13f82bf107621948fe4c85a7a619641ef8c8521660d0c9829389039a48cca238412a46748cc20a83ff180a30c432c83df190a42cc089930501424f4c3bf93890e2647e45be92851786470463b82bf10761fe45d68c7ca50b0e4c17a937b106e0afa919c3ff180a4e2464293051862028438982f322e62f0c1ea827f0552215c43091fd9bda31f227fc1c709fd47361ef864d2592473485951f987be27bc9db8c85239a4b228e8c7830ae1473ea56800920014736ae7914d1acd455e9ea91571a65471633590f3001a080a8ccd4f303e946161f387de9197190c08d88caa3070524a615157918220e2044c02900a651b411b40838112020c0104f518d5627d47a8514d812a00fc006512ba1960ef48ec51238c9619ac1f690b32592501c8798203012a003288ec6e90fc21c1c0a150f1850244741de82b69e6300c437c92bf11d204647984951830a2542877c06f22c143ae7da8ea101d23692866c0f5216a07723c0c6b30832335c10f87810e2d42f6021932d088a42a636387e2a14f1c2404c84d2801b00348665097801a50ba83ac00d28694156006947ea0a70034a0c5049801a55c20b5c00d02d5057e006815ea08f0034a705045801a43c255bc00d156d403e006941e9a9b00346a64d39801a34e269dc00d1a753f0e00693729efb00348fc4f07801a48ca753c00d2809396600693f89ab300349f34c29801a42f2093c00d024d2ec600691d0948b00348cc4143801a050a352c00d0d4900860068020947b11f49cc4a398daa014c0148a39046e28f41cc807e947b1ab47e188029473014c3568029109e214c8b78805043e0e6c03f4a2d8e061d94138496d87b625b2514c2b10f5128568af869309a5281e36a92de93eb01a495448f5835a128ca2188f509f213bc2e14999933236642338d969333120423a8f9a932b16348c24961807a10fa4a8c02900a201fa498c107034600e428848ad8d4e1c6a436c6ad0e351fd60148cf908b60b048c1471b859e016444b46a1976203245a446978da64b7a2d0c6af006a0a74a09456999961d0461445539cb23062213c03900ca068c04744258aaa17dc2cb41d9822e076215dc00d05760adc04a915688470a04697840307a2350c0e1806b0e26037c15b431b801a100c140831921ce0c6c0e995bb27460084abf92aa88430a7438d42c99e2636540c28eec81bf00343fa9454803f00248e2401b8156555200ac5af1f4d003606f801b13ea0b2400684270bfe281c302801f0d2e108c35084210f4200543ca864b1efa3564835856921dd0bde46088ac803f0b24213800d27721934302957327a1006e00684270c120bda00ac0df0aa62852006c42705ee007c00a800d003621b421286710cd2035c0bc8951132a291451e93450b423c6473f80bb01ca37ea212c64b05ee10942118015133243bc33d83c31a3a348c75387e11e0e1c4c0e187631452180c29c91231262148c6754931803e003409d801b0172258451c8931201e28b24a8c42512a1396e7d98e5b1f4940ee9db937727a540d62d78f78a067520c8f640df81be109a40bc3fd102d40ae1ce9186a03b3dcc7e582cf1d41406e20095d0a02f0c2c99f501387b2537240bc39d102d40461fd8d329c5338a41e84ea7802a0034258808e9c4b071c1fd8ea692a338944a88fb31cb7148c74a4e25884a254428a85171d39280ea9b945c81bf192c06f47ab87c24e2a347c46f091236e206fca030cd21a3c43687ab07461a5c35087a1084a108c7128fb51f5a3f2c06f85152a4e29123d5ca030cd20f8443686970d4210441ff83fd0f56389406fc01f002a060434b914d0036037c21284231e423eb47e58ea125aa3dca501c67b0d1f358c38984c907c20bdc212868f08461a84210867121de0f240e1841104d6497c6918d1b1a063474a108d210dae4afc2b0901093f70e949c84951884a108c7d28e930a323eaa494c66b0d3b10141014425884e109432694d500364d141f694851a9d1096213869d29aa14f49fd873108421094324951d0a111a76a6a89290d3a1a5c1f0938d0ea524a621382f70d2e0034350801b13f6254405c80a71cb624a4809853713ea180c2fe8a0329a6281c3d081170f2a37e272dc2f70d2e1a8421085ff0c0a182450387a11efa)) (q (ReplayFast.packedGroup 6 0x4c0f08295011a12dc0bc82150422256225bc3770256083c1088215070e47cc20284b68b23381c1978e0c852b07841bb82110016004c10a8019011e345406b8377042a084409581e10016004c0478d150dba400414a84030efe084c173826d11b90a561079129052a238c2c889768dbb0ddc108821503c2002c009808f1a2a04ac10791f3096f44a414a84b7018e164606489c8896f083c1bb812b042208548f99129052a1e4c4bb42959d1e0cbc74441e186ee084410a81e1070e47cc1fe8405138244a451641e1841e08441bb8277025600b4009835d03c2381c7048e0d1ae21ad41978029043e21044248751100a48f436e8e111c3e16442e98e1508c647820f0c3770256083c108827704e2002c00c80b70176195c0f08701039a0fb44ae8295220d0786107821104ee09c43bf86990d221c0c3b087da82570ddc016835d03c226441fe8405080604aa25ac00b003202dc79580ba825744a41de800b003226a425a812b0b2a238423189c1011a1d2c784830d140e464c4b18e17017614ec61584b692c7118c5038059156e12dc3ae89b912c5281e1088a0698571654005801d041e464c02c8ab71eb23e84288884f11c608c255bc699041e1b5411b875111ce1be496f8f508e97118c34f869904221d2a4e0c211041e2702470ca2d0422002c0098019011e07a455b412ba2520ef44d484b50d22084400580130d4600643c888e1145a023c0958ab7816e38247068dd91c2a160c3e98e0b04da385a516c6990d220844005820f003209c413b830d145a1d84ac39389016d2386108820f11c2270613882770e020c32470c46322521a7c34c821113821d2e1368701094212cc3a58ab711c23a3474a8e9d1e4e3a4a470c5831f0623847bc4ab79ec63a2c0758f6893830064005801d011a04ec89080bb077a2702503cf651ed61f4c7b649b98d5a1c6c7ca87d31f71258e1078e80896b0ef400580130032163c4dc80b70176078c4b19271096a270678494850619258e00c800b12c602ea4dcc6990d220844005801d041e448409d81b104ee561c2578a2c935344a40058215041e00641a893b7016e381c7068dd91be20cb44a6499183c20ddc01686910422002c10986a3042a083c00c835d07120e1c4b380b71c0e382466f8e0d251a15844c8858f0b1637c47078df50d6e33bc42088490ea2226491e928f1c22118c2e94991805a002c00c8967016e0ddc70687d11c29259e0e68213042a0fb41e841e186ee00b400582130026085410780191c3a34947cb8f5f016e257482a89671f0a26441e881e11dfa0cb44ea499184223dc420284032252160c74f4967801600640168e1d016e257405d8d2507da441ca3a8294929b25ec06389bc8b070b144e0437780160064016839f07460e9c4a680b70176195c0e68213002600741f6948d220e0ddc202840306f644a42c1808f12c71f84280872d061a1e222c1c00b003202dc1f693b70176195c00e843727a623642c189630bb24f8433489670a021f824b3d59d0e5a0a4a4b1c00b003202dc9db8583003a236405d84372252195c0e689631322259c135826f0f1126468bf8c2a92cf10dc34c92a692c71a64009853927e609bc953494da242002c00e81391be2275449281151299250e4d2891b022a250a4aec1cd25a9238e063879381962642098c2f511c5028e34f86990ea644a44ae813129922512016c793005a0294051801300320364a7e895d128a258c0658e8e8f27100c34f86990422084c00980190f26502406b82f106021d223c9c403005a073c3c94963874625323c9c0a5014244843c99106928f3a241518e9a809b0bcca04402d805a0e8c4d4402d814601344d1802d080a25cc89483bb818e3a3a016c21101463d941078f4f1a2e08541ae8389070e441c016884122de1d44474923d1f16174c4dc84630e02281c7c8402d805a0eea026c20f01463d3c01682111eca345c34c86910d4608541ae82c10806350c55b8389009a213c8b783bb843a46c47c986b50fb23e5a026d23d046608c47c586d5009a174c7c884a11b29028e1c980a3128e0eec4d4494781460e4c1088215128e25cc9fb8959880a0e244a9c6990d461e824a3c0a31346031c0f7912919d626a41fe88ad87c2441a436cd8b031e3672404c3311eb60a6c7c0433185460a7c7a640e58e5a44844ac40a381460e4c0728331014a004c4048d5d220d0cc60528331042608541e8880987da1e4e1f0894c8663073c0e68131927e03244ae40e5814208440058013041e0ef41fe8405080644a409880e501c60384198830d04e23c248d184b3011d0cc6108800b0026083c1988f4d1e9636447aa826d011e1d8c3ae8f5908c63d6c4568f5c86630a8c108800b0026083c3c9808f2b2a0cc413b47938422118c3808f090f263dbc7df8fb10d5a1c6c3ae8fc68f271d8c3ac8f691f5e21b47d94131880a100c89483fd0422002c009820f1d123a2c151829b1d363a3418688090ec61d64acd8e991d2a3a7404786ad28c2239474884951d25028e05280a907260844a7e8959014604c4a5e83bd290a25ba098c0a50422085468a893f041e05140b489670cc20f9c1a881310346258caca827722260a8c19880e103e620e4898880907121e4c9bf480987fa100c894830d0ec23a6a198ccd31b42441c3b083fd052b100c18640a3a9fa02941c98211042a) (q (ReplayFast.packedGroup 6 0xb0404a80d900d63c84959814f00fd26c635690e08db71ab436f90e1095b1d447f992b91d41086e36f86db1d42086c7e286ad2006514c4738ff31c3d086e36d8ea101e2387c01b8ff3108222549518fa3095a496c7e4826f0d62379414e8f990062086c77f832f25223f324d4c9a91dfe33bc7ec884110923ef48d98899238e33cc2cf8561035618424d4c6df00c224c4427889f046e33c48e345ada4f60d4c0329001011e3ef413781a313523e621a9cfad04de3c8435b8d271f32235496c8365109e38cc89a916f0b5216b467990ff2bf63fc4299835293533f6477f49a780d20bcc10b822f19ea12547e2808f0d5a227413981a900ba3c824d2c7a9280e02f24d1c7c91f3126763e98fbc93331f347de499184d226363e98f9892ff09547c3497b81de33ec70f914d1dfd25de002916092e70264279918e92df0bf4882496787da56aa4b1c6030a7e19d24aec4410886255e27c84ef12a715e431e460d8c7a4b04338860c8c9f3c0c0c28db28b6f197c2db44178c9e105a43dc3f310f5076632181d8929b046c526494588ea576a4a1c6a71c9524fe23d943a924b259c891491f87fa40aa212c6470849246e0d28e3a80b711bc02d41f38cce07ca428c3c7201d1d2e6428b1489ef13dc85347278e4e4ab2351c49b25391a7ea5c8a588d33480c69c46918cba51c22d5c5e927d9160e1f0939e896b071c2d5440d87ca41d21dac3f328cd0dde1cc8cc0857b0ed4a8242958cba51aa115c3f9219d07967e881e4842b1ae4115421387fa1032106c05d0bba3f2c4288fc082571c4c9c4401987da19644db40138032004c50540e587d604aa00cc01901ca0854adf83e10cb216746a740e580260a4a05bcd1319d60b3c69140a387ae3412009c01307da028c25a91208147284400983ed0d321a8c4ae93050e961e8c25a894480af0294aa7402d8af2470a00ec2f10619004e48d82bd268a0834005801d041e00b402b8013016e04e414a83b11c1a3bb44a180a52b2202a40724013a68a00b4325801300320ef43f080a30cf619ac06b89530811028e108800b0026083c29f87630ebe023c13a405792360af49a2820d0c961a440058013003a083c00c869f016e0ddc3ef87db0e5a084c33d867d0cee19ac304860501ae11040a091a32b0e255c3ac876104d2015c05189252b12247c196894d1bb1084e1088213002600643ab876305d20364102858286ef0af4106891b0d3e02dc9a2864b0d22084400580130d4600643c886051aa219e433e837701ae18d429f8441220e1f6449f94090b07028c48f8e091c16160c6ec493f8026006406b82110426083c3ae876505e2028c48f8e091c32386c7038dd91c1e385c70a82cf00b21ac423f8896816f4d14325800b0426004c00c83e720a61f8431a80b70ec619ea34fd345005a192c34f8211002600641de87e10fbe5214269893f080e035c4ac867b12ae19f24acc7570ec60baa4abc67112a70c048d1493f8792004c00c80d908124b3c9f7866b1aa2240248dc2bd042b08341858214857b24fc10689530f56004c00c80d72652255c109820f005a25bc1f582bd0e6e246a4abc21104264afa48dc0130032035c48d8dd9014e27da48dd3290422246c0538e091c360b3c4e842158426083c1f082b50429254e49f86a30d321e8c4a2c0130032035c520899d13de03243cb8ea0927f28443a5c1cf0e9524961088ee91df63bdc6f88ef328c23bba48fc0a51361246e4e280c7131918be3178956922b153446548e3873e4aea456c5fd0cf920264048e1906630cc4703829d1c1521ee0aa928490e705142d942a58caa0a92311c5f32ba50db605281d685231fec14842c78cb2079a14ac2c713c9085675c88ad042a0ffc1fe840107de0db44b9897b12fe25dc13f831107aa238c48a839510e61e5c14a88710672044c08a93b7127d0a56483887b110a0dbc311829490e710041fe897f0d321a8c3d194de86db22b410a83ff11c60db443989a286db238c00e821507fa004c200817707fe006406a83ef0d321a8c3d1836d0262269a1b6c211018e0db417a89a528ce246a1b6ceb71d8a0db474148e38d321a44108820f075e4e44aa9487387fa0ffc4df89bd06220fbc48f8147072a21cc43e934090e70ff41ff89bf072a0c441ea88730672044c08a93b7128923863a080cf218922b610a877f09920ef43bf89df0f06551c52444178a764c9a10ac00b0426004c10a801907c2259c1e881c328aa1c4c20b80be8f2711ec7fa40b78016004c00c81cd016e51523a5c40111591b763b1867c8b230844009801d042a05e4a6d817c8a1b2664a9543718f360dc225bc1c70cca0b4225ac00b00324d14a4280ba884717c47f2420d8016006405b91c104190dde3258d410a7a1cb428643538c820b462629268858f27541ca8924852b0b1c3f341e185f2108a095c2fd1e01013629c867c805b0854107837702561dfc01683e706a500b61bb8295096a08541088389005a078403c89a5009a4fdc4a9404d92f60b4402684b70192277225bd49d28b90b464bd8215137a253413f83f705ea03d4168880c896b0a54095877f06ee083c1fe95b113a90a560f0812b0efe0ddc016800b003a083c00c8325052a02342c880b70176195c25b86dd12ce0ef425a813f086e4caa36ec2110016007410a85f9027e12d41de83890b920e1a25bc377003a) (ReplayFast.packedGroup 6 0xb943838752920b36940308f731f8a00c410b82f31bca21248b7880511d21a5c7d686f311ca4b7c4a886cf1e423f2ca208eb491cb118c1ad469788ee1a5a14dc0611ee63f14472916f11d224147d6829b04ae3e62482c06d1fb52396971845b1bca387c1478fc90a064862150c0271f8a23947b086ad0542039c6d28495094e3eb47da805b244a400a3b0cfcb0d9e4b7a14dc6d325be11cc14d42a191ca3d840138fc51dfe00c43b080611ee6038c70f82a111e7453c7d642a180c23dcc92d8fc91bca21048d9805b1f6a236c12b86c7054123960738da5049a039c6d286cb0186009c7e28f73058a4ae442988a111e63eb402d8fb5094e236c47248f3804e3f1417989f50dd60bac1318f9911e6267424a8ce491e73e647b980271f8a3bfc790838d030e0d943e48a8b1f9a487c0dd48d7931a3ef23b0c0e71b49009e3b08f87004e3a8446b8fb5252a23960718e1e91af009c750876101d63e1a40ec0e91d411d863b0826d1b49072694a81c88ec3009c75084a180f2038470f929521d507260708e1e804f009c031806d1b4a3dcc1968f610b8e03cc0e48fb4804f12847b080271f7a12a4962858b1f9a09943e28f98804f45e40138fac8b8f09847c345ad81de3ed2013c4a11ec2099c6d2824f1ee63bfc0c980270bc251643f484751e42167c029807f100209940e08b8e89433bfc2508f7304aa3e1c2e38fb5252a387c07685ac8b8f3bfc2508f7304aa3e1c07985ad84b63692250c4a11f5a44940e58fb4894301847c3826d1b4a00c435e8d2903963ed43b29295094a387c25085ad08ea3ef42e38fc9043a21043a890610582151c06c8671000e25722e3c4a522ed16b6029807f239220047e48f23000e1622250c19104d63e62196c0611f0e09b46d280290d7a0014035806f1e423eb4a2c8fbd095248ec91a84431dfe3f342b08185020604720e5c0611f0e053c7e2826d1b4a09ac7cc81cb08c611c42438fad1f7a2414910923b0b8e167c7e58eff103a3c820e5c14f1f8a01847c3826d1b4a09ac7cc84a10052014c03f8803100245bc3a891b323163f341968eff2522124c7d68f2320c2472c04a81ca865b053c7e280611f0e09ac7cc826d1b4a00a402984a100fe20048d9880322de0cb410f86810d6223cc7e482c10ec249347d691cb0a2a235a250c19703223ef491d8efe8843479c70f41cb8582145470f8fcb2392491c7e4414f80c23e1c2108e1f039636940a784851f7a09a490f82a1841a3e620a7c06300c23e1c02186d50d5a1be447488e722de1d447f98fad092a023c1348f99234e3f9c0a741cb8842387c0308f87012a072c7e486ad0186349c01484890c3639d447488e7058245bc3a8845b043e0a8414b92fd11ca4bec7d64421884203bc6d2442180c23e1c1348f990fa60a6e7de921f041b1f247e641a983463bfa0a7ceff03463c82030c29b1f46053c6d280611f5a083475094511f9606a47da8cf51f8a00f424a806905e6085c1178cdb134e12147de420d835203ac7da41a9829e36940308fad0d463f2c14d8fa328623f243828cf5007a125403482f3042e08bc139808f03523c841068421109d0a6e250829b1f6912864d48ea1029e36940308fad0b5a3f2c9108463094235a47e28e1f0daa3ca22d6c9a91d42053c6d280611f5a1b644d88d691c3e00dc7948fc5094216b24d8c0611f5a053c6d2806908c611ec8b48fc4853726a47508035029e36940308fad224a1a8c7e28fcb0536116c420916f0ea223a410692591e4211fc4348fbc85370a3c14e829b1f92387c2809218935301847d6814f1b4a01a41798217045e01640718e1f006e03ac7da849b0d463f2c8b58fc519b633647de45dd8d463f2a198cfb5224a0d4a0a7c14f06623f120a7c5dd1f461adc02980611f5a1b5424185a1029e22740798fc905823f2ca3b8fb48bbb014c0308fad06623f1436a89a90bba4ae47e58ea12442123c10d49a98052213c3a8916f13624b8c6f284630db7387c92d8fc886a7039c750433180c23eb40738ea1224a086e0798fb4829f1b542418cf90ea226c2030c14f043601846d2847108d63ed47d181c9a52a26da030c21b08c6053c36f806106623e8c01a86b708ca119c7da8fbd04de3e640e4884f22de3fc46f28cd72316387c7e4828f1f9a1d7c280931b21b5072611a81c91fce0b047508f2100c64a4c8004331829e1af410d8463007a110c2b083311f6a11b47de900104de487c91d8f211f323f3477f80310206061c08e4331829e1af410d846300c250c494a8fc91c3e087442087510bba3ffc7e5421b829e018417982170db6369410d8fb509660d4c7d19431252a3f2415c8e1f0662087442087510bba3f2c3ad8bdc86a7053c36d8da504363ed4259844706a626a41378f988db703cc7da86db136f03b470f48d7a48e3f2a36dc029029e4a547d186b70db6210444a80e7236243fc750828f09aa269236dc6df00c21d442ee82351f960b043ad874e829f3f1446b86db1b4a03b40a746db9f8a235c36f821b1f6a514c36d48d79f8a1b7c1798217045e118c23b846f08d211cc6d28fb51f463ef436d803d19b64b8c03188411d421d440e446db9f8a0bcc10b822f1c3e053c231847708d211cc6d28fa31f7a00dc27e8cdb2552547c975865307d21634859414f9c3e1ab436f80611a4e1b6c6d2802913621d4446b8cf91d42)))) (q (q (ReplayFast.packedGroup 6 0x50601380711f8a48ec0448f6104ca3ef47cc849325221f2c7e6408980e23f140448fad092648dc7b98141065a45a20a0cea100e212847e24089804e01c47e2923b1f7a11d402a8447005202247b981411e423f8c0c6807f100620048b791b31d5e113436b8fcb03963a8428b81c91f69072e12a82e51f0e491c6f28fc8828302247b9802700e23f1491d8fbd00f209647cc81411f9a4a442528fb521d6084412a914d1afa3e1a044c02700e23f1491d8fbd08ea083401486bd008e34a4a2c86df1e42072c7da9295094a16242778e1f08863f242c986b1043a0a8c8e488410112060c3a8835d01c2418475082c103fa529a0e5c029004e01c47e2923b03963ef2106c029004e01c47e2923b1f7a1af4023911708823eb42528fb5041a3dcc0e5d4591e4203a4750806b0395083601380711f8a48ec7de8047222e3eb467b8fcd028209647cc41418d6a00a48ea832f25e101c6013804900e233dc7e6814109461612038c07102833ed40a08f7301d23a84036842101e63e1a038c04908c6009c25184fd09f63ef470f8fc900e23d848e48183031a1244790407189f213f402484a3086e05047b98079004e011c2e0824b002201c40df88f9027505060248463004e1b5410682a1100620048b791b3055e10dc0a084a3091e13f427d8fbd1f5a387c7e48eaf043a3c8448d8f60828301241578437054220043a88cf905820834013804711ca3d841a3825d1ab63e1c85d92b9028255dc2278ea0855f01240138cf71f9a1f1c7de858d09464b847da874d1ec10a86029804908c601e401382af1ec200a403f8183068a128c7de818d1e420a84248c107008e10dc27e84f911f20302157c20d04ba3e1c0768e1f055e13f410d42af804e33dc97085811f9908360248463004e3e642488a391f0e3d8434b860d1c3e0abc9ff820c8d2f009c40087511c461f247908fcd020e33dc9ff90bb1c5d1836012846301de478430646859e424534750460d9f6a128c7de45c188423e1c12584919f32267402484a30435108602484911f960b6c1288f990fa63ef42518fb501d23a840778420892312447d685c11f7a1f4c1288f98854333dc15045c180aa0124013858d09463ed47fe80ef0d4e387c9968fc88923012424889988093009c9488fcd0f92009c9488fcd00923d8496285818b1a1612024cf99004e4a447e686a9008e17040248f7304a2095c7c38da5005216042c6919126d613547e48de5053a21148b788f111d21c7434286f88b03095c6d2802904a23e1c2e080271f7a16047908051031a03b41bc86da8b03084402381071fde0694038837f02fa0084336860d0b02453c2ea460d808e46448d680c080933e6401392911f9a16140308f8704d2369402986d50b82009c0238d29036616348c8936b1f920d1402484fd09de13e408581071c3e1834790821d23923eb495988408b83009c69485c11ee601847c382691b4a122c23b84891f7a3eb47da81b30b1a01248c8810b09de13e430645c184ae369423b88f28b0b1f1c7de43459f6a053c8754049808e16344ca919102760d1427e84f923b1009e0248f99004e1f3c7e2433399ca3c82024c0491f0e009c7e288ed00923e1c46b8eff13463d842e08da500a6257400380050086387c2c28fcd066621043a8823501c20b0406c8ea08b0b25740218e1f13463d842c285c11b4a1a5c77f8d29131a03bc4a88fb511ea3c824c6c0271f8a1ab440288eb0df125762e08da50d2e257470f898d1f9a1b1c2c58443094616b24aec9a31ec2009c7e285c11b4a25743e08fcc92bb009c7e286970d8e162c22284fd11cb3ed43a6c14f1039170602482691f0d16164d18f6100923e1c2c282691b49161623180271f8a08bc34b805308ee12247d68fb50b0a001c0028043284e387c2e088410ea208d416080d92039170634b8eff066608747e68ce71f91161634b8d2928f63f242e0828f0546387c46d84fd0d124baca8f917f0b0a4b0422f45c1a8f63f240138fc51dfe00c4117869700923e1c694845b108221143a888f1046a0b042e08fcb203a250c47284d50d1211022e0c75d0dd61d3422c868b0b8225724d1c04904ba3e1a4c6c027120b1f047e248ed8daa235e1288f728d2f3ef401385038f9a3f1214dd14f1ee501260138fc50092140c90f8fcd05363d8413189a283f703640fd95a88c373ef4131898c8a07009c024829b1ec2098c46b8fc485431f1c7e6404985363d841508ea1004e3f146948da50d2e01247d6850308c6122424592c522e23ed47de858509de4b0487745039ee636947e2861b11ca140c3758fca8c37086c6d240499b4a086c0138fc508ee1a5c7b980531dfe0a6c7b080491f92186c47580ed134d012602480271f8a50cc4cc450380a6012444e80ed0d4e387c7e4850305661ea234bc0271f8a3bfc14d8f610d2e3f2435388ed1f961b3c4828fad08ee015437c80f301da23ac7da89a79c3e201497b928b1f7924161508ea10de6239410d48ed8d2e3f240138fc505363d841508ea11dfe092c7cc88ed1f5a4884248899c91db11dc36988ed1cc52396247835a8ec31f3c7cc4697804e3f1414d8f6104360124a198fbd0fa6092c7cc429b85423a840138fc51dfe00c414d89051f921a5c474916f25c6116c70f828f0086140c3d446979b4a3f143b086971f591d860308f731f8a1bcc47287610de6) (ReplayFast.packedGroup 6 0x78e00588ed1f8906a647480251f4600bc6d2800b1f8a49640738fcb1d4248847d686d3256900be0178f7300163f1412b87608283094c7b94049863e4eaa017c1411f92002c7e280251f461aac0248f6104be3e1c0d48fad287e3f2c0e58fb50eae1b542a184d50a02387c0178ff48397002c7e286d5004a3e8c355900311ce3acc2568e1e835301247b0825f1f0e072c0d48ea0839700947d1800b1f8a1aac08080591f6a22742ee41a980d201247b0825f1f0e00ec0058fc5004a3e8c35592211f96227492c805d11d23c8489a88691f7a3f540d4808e828301247b0803b041e002c7e286d5004a3e8c35586f911d2239c89a87511c5a387c12f82631f0e3e6495c8e231d423c848a690011dfe224c7de404980163f140308f8700923eb40a0884f04d226447cc8fbd1c460cca0a0c0491f5a01a40308f87004a3e8c01a800b1f8a34a489a916f24ea116c26a828f020a239c3a8814103963f2498d845f03f63ed47928e1f006e02ec05e8099276e078c4c892c11f7907ee11786a306b63a8402c814e8397002c7e280251f461aac01a916f043e116c89a8cf324ea018436a820b00f210640e5414180163f140128fa3006a45bc22d86ab043e44d4679927500c21b541058079083205047e481cb9d461c5c27087810a9e0c544098770828301847c3800b1f8a1b540128fa30d561d643b18fcb1f6a518438d8e1f1e523a82082c00b1f8a1b5401292b51f4503360128fa300163f1436a9008811323ac95a404980c23e1c0128fa3006a002c7e286ab04d23e64024889f114645bc42a821f072e48f2024d1c70b3e002c7e280611f0e00947d189911f7a09a47cc86d5237a002c7e2923d1c460d7479080278356473a005c00b1b4a009c0248f728017002c7cc80271ee602247b0806104d63e1a044c00b04ca3e62006c0ed1f0d002e0138f7300a600947d1802b1a4e002c7b08089001a213c4299135100a22848f0807f1f7a060c0c8818b1dfe3c84083849d26023eb47e691c723961acc32e91b5249613143208563202902260058f61004a3e8c235847d019a3eb2006c0271ee6014c0128fa30056003444a889b2366201c8f0807f1f7a060c0c581051e4212746708fac801b002c7b080271ee6014c0128fa3005600347d681411e4212740398fbd22d6159c7da8fcd03921a04357823501123f220e4c0251f4646d47ea84db09ba3bfc7e48e3f1c3d05060068fad00163d840138f7300a600947d1802b06ca3f9c34182310db246d41608fcb248e3f2426d80cd9f6a0984892807186a63e1a006c00b1ec2009c7b98053004a3e8c0158d2911aa418491e8f2105820d7400688a3100e4784038807f1f7a3bfc0c18045020e4c047e686b32496158409f8341069a0334082c00b1ec2072475040cd80d607eca53400d804e3dcc91e835f20c20b0446a800b1ec2471c8e5800d1f92491c7e5941b0b8d003632e8053004a3e8c015820b1a4e1abcae691b50a9a1904262800d11a6200c89891e10b69022616080271ee6098492394b71f0d0036262865d1e42083c0128fa30832349c2a6842d0c82234c89885b51faa3bfc08280450fda0244066800d1d41002e0138f7300a600947d1802b1a4e1adc0448cfb1dfe002c4018801226a45bc3a891b321fe33cc66b821f23161904193832b02823ed40e591251f5a418491e91c7239609fc1b1854d0cba131494b41cb9f9a1aec14780251f4643fc26a8cf323661d440138f730d6e082c20c8d271d42053c9278fc91c5a0a5c38a8e1f2a3e45ac7d686df20c2471c3f582cd0a9a223c3b841058aa20414695414f9ee63f2c80e916c828300947d190ff09aa009c7b980611f0e03bc51e8e1f1f9200fc514881c8017009c7b98053004a3e8c0448cfb1dfe0e4c015807923c24b3403f8fbd1e42060c083849d1f5a05047da90eb12f6002c2c885110b3e227c8e34141804e3dcc0308f87004a3e8c35b8765095e050410f918b064a3f3486d858f27e905064248899108e43fa044c0271ee601847c380251f46118c235847d1f5a3ed4372876521b61f147e64027804a3e8c12d82551b4a3e1c013846b08fa0cc47d6402781123bfc1278f6104b6369412c8f9904aa3e1c10880ed1c3e053c401916f0282009a0a7c0e7259a1a120a0c0251f46093c7b082551f0e096c6d280ed1c3e00ac6f28cd71f920a3c28089a506a502260128fa304b6369412c8f9904aa3e1c1278f6119de212440280e71d4201c47d69125004d01c62358e62804f3ed46d280f312fd00960128da5004e3f14038825b1ee501c60138fc5004a3694024c26d04ce3e1c0308f60804f02247b080251b4a01242538fb509563ef423180711f5a1b4c013814111ce46cc757805b1e423a840a78f730422094c8a68f8728a6387a0a0c0891ec200946d28049094e3ed40388e791f59022602480251b4a009c0448fcd0b2a33dc9ff834f2176023409e4089809200946d284ab0b0901c60128da519ea12540248fc4804b01c47e281411e4200947d6807322f1009601380711f8a02247b082651f3234a402381411e42093c7b9810724763ef40cb820f08ea072c750806b229a003470f809d004a456c3f488010b3e1d4491e835d030207f42c992c5094a16b20e5c0891ec201c47e281c981ce171a0a0c02700e23f1491d8fbd01123d841328f9902823eb446f824f1ee5)) (q (ReplayFast.packedGroup 6 0x57a107c013208d083600990448417004ca4741fd802635320fdc0130d31078e0098fc28397004c7be41c980263c1a0d4c0131d4d053e0098e588287004c6ac4141802630a2093c013024d04360098d3a8213004c52241058026050a080c0130d4900860098020819b49543ef40898e82219a03fc66b27850186326867680b70f9c3c840558c8e258a028c7970001013e29e867a805f15542fb85d880570894a7440258caa1f8a006c76d0e0e1dba005c5fd242100060058fc50ec2002c7e280251f4600042418da508d23eb4034847f1f7a118c0da826929623e1c70f82631ec201847b986f301c60d6c750400180163f143b0800b004a00040068fb5009e3e1c7d18da500563f140f1805111d223ac89a880524ea390c79284d51f92387c01790ea80a3002c012804f1f0e078c7d192b51f8900360128fa300163f140068fad0da64af40058fc5000236940128fa31c6a00ac93a8641001a3eb402a805b00fe1b4c3558d270df2239c8d98051287a13142a6865d11a644c49bf87c1030a391202dc00b1f8a00347d686d3004a3e8c4028088801b003424b80cc80a31b4c8d5404f8002369410d805b1ee600046d280251f4600ac02780e71d4201b40058fc511d244d493a84d522de084469480511c5a57ec70f8f61012a474c02080d9080e41148eb80bb05be0fa41e8810d021201c66aa820280a314bc02d8f73000236940128fa30056013c0738ea100da002c7e288e9226a49d471a88e72366084400686ab1a4e3f2402887571f961b3c0388fad092e3ef47ea8eff01da387c8e9914d049101467e4852f00b63dcc0008da5004a3e8c015804f01ce3a84036800b1f8a23a489a927509aa38d447391b3042200343558d2700a23f2c36780711f5a125c7de8fd51dfe03b42a28e1f012a474c01f91c501b101c632091ab287a147c28d854d01da49a2028c6ed05ca4922027c04f1f7a002c7e280251f4600046d2800d0d561be43698fad092e086a027c00b1f8a00947d192591f96016c7b980011b4a01c47e487d31f32040402780511d423c841bf8eb48203002c7e287d31f32016c7b980011b4a00947d1810104963d82080c02b053a0de42f985d080e3002c0128001001a178426084bd0eae33a202dc0011b4a00340058fc501e63ed402d8fad092e266202dc0011b4a002c7e286d5004a3e8c0068d27088e23ec25e810511ce1144421875123663c847cc92b9287a06b45ea8ea0800300340058fc500e23e1c02d8f7300c23d840008fb50962186a000c0011f9201c47c3805b1ee601847b0803b041e002c7e286d5004a3e8c75981cb0202387c7d68ea1012a33f41598069243247d4282840c8003002c7e2805b1ee61b540388f87001a00947d186ab0df2148447488e71d4244d40318e2d1c3e3fcc04a8fad09363ed4751800124ba225a02dc00b1f8a003402d86d31f5a127c066cfbd0016140a02dc0cd001a00947d1800b1f8a1aac37c8ff511ce13548d981411f6a136c7598fc91c3e053c24f8fad00b63a84794921905663d820a7c0251f46002c7e280cd0d561be40a08fb51d66387c474913500e23e1c7de87c71f9a07247b08f2901d63a820a0c0251f46002c7e286ab11d244d4947856111ce46cc00684b109363ef47d687c71faa3abc7e68eff1e42068c498810710963d82066c0251f4600d41268f6080e300947d1800b1f8a1aac0668fc900e23ed426d81410f2600d412f8f608283002c7e286d502810336006800b1f8a053c12f8f6103523f2c1298f73019a002c7e286d50eb200340fd8fcd0f8e3ef424f8fad00b60b7475041fb8eb21c1c0128fa3006a1b040128fa300163f143558ff51d66135470f82b10e7106a60128fa304be3d840058fc50d561b3c0388fb51d66387c7948ea10e360502038c00d001601c47e2414f9f6a01c62588998805f00947d1800b1f8a1aac0fd8e31145238ac7b0803f1e623bfa006c00b1f8a1d840fe8fad041a08bc0128fa300163f14355802f1b4a06a489a800d1f921be44738751029e00ac93a84d51c6a15848b780711ec2168466b821f1f0e0a3c19282510a923dcc2c187f480e307f47d680251f46002c7e2802f1b4a08d47e681a9226a38d42b0834904ba4fd4038414f804a3e8c0d49135001a3f247168e1f03fa3eb4106822f00163f140178da5005649d426a86ab0df2239c3a8820b1f0e1d743e78f9903f609441838301029e547c8f3420b83fa3eb4106822f004a3e8c0058fc5035244d40068fc91c5a387c0178da5005649d426a85a101ce3d8475080412bde1ea2006c2351f9a08340178da50416387c14b876300190a5e11a8fcd0416387c0058fc5004a3e8c0178da5005606a489a92752242029c596423580162412105c00b1f8a08d47b0820b0ec108d60128fa300163f1435581fd1f5a08340178da5005606a489a927509aa38d42b0916f19ae087c147832525ea4fd43b1807186b601c2117c00b045e3f12106c00b1f8a00947d1802f1b4a00ac0d4913524ea13548b78fb509ba3a8c70f8fc90f9e1f047cc8fcd04163d8466b828f0fae1f64106422f8daa0a6a106d0eb270602f2105c34919f907f60058fc50da600947d1802f1b4a06a489a8e350ac223ec7de92b50da6015447388eb23662014a1e8e2b0b3e060c30841fb80a6235a0d4c1a91f0e23a40128fa300163f143e78f99256a) (q (ReplayFast.packedGroup 6 0x107c20d842113e617a43ca85b1119222ac20c8a13099a4e249a289f90e2626ac29b80a909cd13b624e865f0cce25a4124899689231a744f340578842107c20d84ed0922197c3ca86af13e628044fc85e90b62232441584cd130a284ca4293451aa246841e989ab124e015c4eb44cd8cbe107c20d8795084227cc2f485b12262243432383fb0fce1cec509853d290a1cb41e087db0ece133437e81088d5f1abc24887950cbe13b420f841b0d6a17a42d89131121a1acc4c783fb0fce28d4a9389c70e8228aa35ac42109da285c359c6af09221e5424e84212b7e1acc9d485888d671acc2f485ed12551ace3ca865f083e106c2d888d1107e267c808893c8d5f12443ca849d1c5210048058000892312742768a31093a124234bc3fd2a2513b60e286450d6a1a5c35983dd0da613b424e81c50c8a1ad434b86b307ba1b4c52386470cd61abc33c44ed893a10845118645038a107c20d841d132e199c4438a3b116e14c429385250186033c39d84ed13951b4e35a849d08421ac42f485ed1256152479689e88d67127421089b30d6626b235ac49d084227cc50286b38bd21ac234bc6b3125a02ac32281c5083e107435a865f0d2d1ad632281c5093a108420c841f083a288c4cb8667111a22bc51d853109c91ace32281c5093a107c20e85e10d5e1ac44cb86670d2f1a5c31346b1883e106c20e865f0f2a4a1a357c5e10c8a0714ae781450d5e148632f85208d5f127452386051c511a9633493c2893b127434185ff0bee178420c86af0d4a1ad43598a2f125e123445288bf0d62192c264895b25ba1dfc08983788d671ad4352849d0d0617fc2fb85e108321acc499848d114a22ac3698965260a028427386d78e26358a369c419083a029c32284e48d671a9435946b58d4a1abc34185f70842285c50f86b38c82127434185e10832107c20e8d6309921c4c3bf82f68d4b108435786b30d4a285a359c6af0a6e14d451546af8d0617dc3578a4f0c92013e334804e8d5f1abc35888c510661abc24e86830bfe56fc8e0893d202626ea358c643093a1a0c2f08419083e11342b646af8d0a135424e86830bfe1784210891312aa1abc24688a5117e124a357c4210d0a255429a895e8d0b192433493b50cf5128633284a088a3114450d449d884227cc342849c8d5310844f986858a6a27f224ec9fd0d0a261434185ff124e17dc50085e127ee279c3318419083e106c20e86a921e6030c29388b7124a22fc24e46a9883610741f7840713861e5c3a088b888a3107c20d841d0192199422846a58a66286a34cc8b30d2f20cc8a1468587f6128a341c669124519de33486768a43107c20d85208d031e0c1bc46778c9219e2017c669005d195602190d88c37229c246460d8832106c7d38f9f0bbb11648b08689000a11022e8c4410849171e039915e8b8317a42fa89348b5b175c2d0c6ef06b5092e1f490b9015a42cc058824a894703242514591869a4bb2246c419083601f4246458d8cc628ea2a4c35d0a9116263d280008b0b10f4ac786c70fb516067f0856e8aef01a404742f789c60bdc2b6457392ee10fa2b3c1c5110d158e3c188ca8a931e943cd80008a430d3446485b28a371e5429083788a074d5ca6e44218a06146c21089850cd61516325867a8a37108428889930a364d14adf8975131e0aeca9389788a4316c428fc8c71179146e2888421133d140e210852f0a7214fc5098d630e2614444c78503132514461f0864b0802573c33584110cf206b42fe8e288a07198c28881c50a05144621089710492267a256c6030cf1128e20d841d0cca454c98144218842128c29c853f1469108621084df0959141620d841d0a66149a256c4d50cce106c20e84ad0a0a290c29388bb107e5172282c0c91485140e20f841d0c8a029c93444f9883e106c3cd85b889b7199c3f344b18a7e002a256ca430a6628d2252c6492291128e210867c8943106c20e80c90a4d1146983888c884317842fe86030c12114449a89330cc2107c20d87950b62232421086410c8624bc48983ed290a24f224ec94f0c86045c2b74493883213243bf837902264c7422dc95b2b7e25c2228c5fd0c06116c45f84510bc2198422788d1107e4042228ca470926114222dc6030bfa1784464845b0c2e113c52384938c8228c4248ca052b7e294a22dc6030bfa116c33286611475116e46485e1038e107c20e844f148e3f84228c5e10832107c2b78113022e4edc4b4444f883e106c0a485b2889b1dfc2644421883e192c45f84190ada1dfc3c1918512411036336934e85ab0b5417843798ae618642bb436386c6032c0638ba486c7308c0648b6686bf0c1c11286ff04f50d4e14083bf063e0adc4b7804100410d3620e841f110d0d2620193be868f186430b87950b610d16391810086830fb432c93fc86670e641cb8a9686633e247c884691f150cbe32587e2865b00fc8ba813a86570be469743278cd605ac101431b8ebe446a17dc4fb2b1d0b7639882fa859b0fb4acf42bb84fe0bd495842af804204e409f80ad2ac50a861f491d885370f14884423184620a6c530811b15710a6e08a8119165108c65848a99022e310a02cc2c500b208c2009c0132299020e0098082852f004c88e424b80264712124c013239908d6009831a845f004c15d421f8026425a10dc01308190846009904882d7004c0b5415f8026) (ReplayFast.packedGroup 6 0xea47fd44cd8f2e2de2193c81723e2247a04ac64d259242cc01f8405064e025487944a3a76e004c89044a183c60d4a24ec6590b39033e262919b019e1d0486a4493a44e4672248c66b08020f8471490331245107e324841d8a7a49aa05ac28105f202d220dc7a500a10c0e1f591c1087a563c36387dc85bb1b1c21e41dd87c2084202bc65102121f6a012c057141a015c01281dd0c8a106c51941dd80ae107420f8025038a0c0c445882927be26d40ee899b2036295a0eec41d083e015c01281c50606222c414812513c20f5c0ee80a1014628cc9ef89b50c4e20fc15f89cd05ba0a4a181c05706051236105863d08b71c243f04445822a0e6c876412d8f6e0002012c05712d60094222899b07da116c0f489390bda04b4528445b80ae25ac9e993890d8211144cd80250bc2292c2f985e5127229449e693f70f22550c3ba920e888b015c5068057088911460439525010200820f6c4fd069904ae1f6812b1a7e07b416340b3815e02cc010444f8d761ae44b344198cda155432981cd040244ac94181a88257011c948936b12cd0096095802500ae294402b8a0d00ae10644cd844587f611145198a3f0a66128a222c057083756fc52b441980ae04b60968a0c8607198c51f41eda65a259a096c66d0bde100489093b70026080a012c0250257015c4b54025804a0c0c0959387088904ae02b8a33083e106c09588b5118e28fc32e85050b66030c06480cb028a266c96889cc8257196420c841d115222f409681ed025504b602b8419083e044c096856f149507b602b80a1015207b41f489b4888b015c5258641146504ae09584ea8843101c10681fe8607015c76b8292804b009402b896b0606292a1bcc12710d50c0e3ca93b707da194c02b8419083640349e987e114ae1e142ca814f20ca1bbc83b402580ae25ac181865f0ac2106420f841b0cb20fb41a690b32242044c99680250efe146a1a6c3ed0cb242f4163804719ee11143618966860715842cf80570832183c7cf429582321a0202bc44f00ae106420f83030cbe0a540e28643091a22f41bc834d0bc61484266856f0ada05143cd811302361dfcae78981131625f21a6c65f069a2324227805708422624ae781450a4213e42f389e9267a24aa1bcc3030cbe015c14a8643038a0d3441b848d1052113c21083fb1a660de4495923903b627a49cb89d886f30a5418180570c8607142f186b0852b0c0c32f805708420de4228895512be178c2c8842112aa113c20e89410926359c46680c30ff20a52228c4910c920de4181865f08b6113c02b84210832107c12492dd022611444c485e30ace15bc48b861b1185114622784910c924b7408983790606116c02b84210832107c0e3848d117a15bc2f1845089230de42484493889e015c210841f083625544a085e310e6573a248c3030cbe116c22780570ac2108420c841f083a358c389958f0922178c50b8d1924c5124622784c90efe358c389865f00ae106420f841b083a15b445e88c3118e123445785b3038e138c0a295cf131d0de6181837900ae190432f844f08361074248849d0942256c124929b0926263c4e388bd019e1d0445a852c8943113cadf8490893b56fc515449194860c0c32f845b089e106c20e8491117a22d429380c31ace12844cf449186060de402b86410926113a1bcc0570c8210842f085e30cfa25549da8a168607116c2278057093a1064181896909da193412492dd132e044c248864114624ed42648a3b0cfa12843bf85e1116e22fc1bc4491893a113c1248997038e116c1a688b7094228ea181c45b089e015c24e841b083a07143218491069a22dc51d85270a4a030c39d874114a6272c1ff938d06064552248c49d0b19116e24880570c861904227845b089e13243bf83e10a5e124431f867d0bc2015c320849d0842106420d92dd02260de445e88c70b560d1c51845aba90a289c29a8a42892314bc24e84210cfa17842488a230c9619ec335859113111246297864b0cf619ac32d867d0bc2015c2b0849d0842124430885670b56071435845ab928216460e386b08acf113c02b8419083e106c96e83df02263cb42b788bd118e12342d881c70f362602248c44f093a28ec2988a532b7e28c2227c057093a108420f841b083a27cc50285e3089e249c32f8491130a19ac99e89e70f3616c446485910a5e01fc33d894f0c7e159a2c8c9fd093a281422789270922261499e89e700ae10844f985e3083e106c32f879b0b6244c4486830f119a1fe420e85270e82030c91989c289231aa44fe849d140a10844f9841f083a03242d5448d883e107432f888a889f015c24e8a05084227cc2f1844f119a229c354848c889f1274502865f00ae10844f985e3083e106c22785b3130a05140a5866b0921133620f841b0b21015e24e8421099a1abc02b8a23148e34042e0849d0842294c8068ed70c19015e26686af260a028402b84ed0842106420f841b0d66287c3ca85e90b6223244558a4f1ac63b5c3898a2f146e14c427346b3a60a403433e93b50cfa10846b1925b093a106420d87950a864d143b1951f227645841fe87a520d51abe3578057099a13b424e8421083e106c4b2895512d225042f487950b62234444183e12342252486f938b12951abe02b84cd093a09244b28d511c51133602b8a01129e13344c2900d11dd133624e8a050cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456215ec3cb07820d5206fc2bd26c502b605691890e56078c0e594a8815b0bf4140840507d207344b782b7015a037c1e882e701a60d4a2dac14b0f3216d248fd40723d24eda479c7d711e6134a48dc6c30d8e570a48bca89228629a2489c7f52919241618087472a0d23ee09e8df091ef08e413b48f588064142423c0a915d91bee3a386fa855f211c15748f385120ba244dc239258e34ba2c8c42b26cd024e0498591113523b60a38399233123ae8a180ab289920c60e2883127bd23a615d8a6491cb2a140678a6a91c70fe4ab4456f8ade1be246fc30b04252366054959891af1b3404746fb8df61db2466c39b14a9232e05380a915d1231659f8741160910be2f8842e90e7011c43948179762205a2d6c5550b591cc61838730888b0f5c22242958be60a5218dc6b9063515262cf854886e30fd41b8432b85020caa461c40311c507ee18081fa86e3052c1b8411d8062047211ac3e304691f8e1f5872f0fc522fe8a18bc8803704f400d456d87ce05043ef442f88560a52216c42f085a15b245dc42b1d9522e653d914314b9229e05482f526e1229608b8c38914729fc15d8aac91431e5c550489f98260bd45e8428b89a20a2a2bbc6cd0aed22760768d948f2708b40228041058d1b3601b8792845308a4366803d04e922661398279007700ec04740df8502037a250c1c3094256ea44bc7bd214522568f194a69127113c381488fa712196444747318e62555a447c0cd0da5223637f8100910f54fc4f1424581ce120c2358ed484871f843ee865127e9037e121824501be0f42441c1c328ae12863899468848b0c8412284a0909b15544d043658c5248aa162c68d223101661628365109a0162433c55510d2219c0474873a4e64a443f14869807a00e42cc486780ca01a49a74855a29e21520b7d14f26220e32024c16f0091215635f86e504f11afe13c86bf04e1213e06485049097062c6c2421fa9c6087a424c06d00c609e210fc4010cda073c101821f013a170a0bfc17f1b0a36540ca8d9c8a1f18a4319850e908f07448b24843a55252c2006c76d001a1d4a40ec0c7019629d240bc0210db2027a2f1c6ff0bc5204e245847f1b75202e6308c5d0856316a402c80b100a2e0a405c0c901962d6a2eac3e32489116e2aa85d500e6488a105c45b0415201e3a08b5a900b031c6054761878e4cc22d6c3eb0c56156c3ef87610fc1058e0b1866d0b5a483a35fc6bf0e05200e01e92729003200440184691431200e7d484831b3120067cd8fa108ee365a3fac1d129e91fce01e804703711fc650e803d06611fbe74b80e11c291fb61f490b28fd71c943f4d2d312cd1f5e38687c7813a134a199c3330f8d1f4e1108307217d1f1e550839b18591eee3158fde83534f7449f8fe920c502c605680b10351088e14082f904451dc633680d10ee208323c9c039058d1e0609f8021015a0b1a3bac0170ee31574987422387d2088a36cc0ad0db11d8639a87908eb30c7ca08472780d24e6a15ac28105fa0ad20b6c66d080e432c101816d0419059e30081668e3b180401080832779141e037802083bb0b2c0ee94870e39077616583e127161c7416595bf0cb2167489793b727a6501c9d2871f2b5e0b34a9385072722539446c948d03ba1bf4393474d825a48b2393c7a500021eec26680c70b811c7616583e127161e9434380008e371a6c34987a086e70dcc8c481cb05d11c5611e82748b570044002813e8a4333345684507a8b60b2a20ec3011a5d106e9e992f527110b2e6538ca90596106c32593450e5a3b5c3ed948507ce14f433e867b0c6651f4283958d0086487c2c586c723a6110c3c493f50f2212a434d876706021d4a20dcca70c9632a420e82cb994e32a49a2852105962e1c64e80c90e290b2e2908ca719520b2c2d5933d083516ae9a285b10c9632545e68b1f193a2ac41ec8645228620bc41688af10ea4b9c389829d0fb61f843bf83e7187604541cd833a8597329c65493450a4232545e68b1f193a0b2c32285330b5623da38acc95179a2c7c5018b868d5339ac3f28e6c85971aa464a8bcd163e303c64e8645059514866538ca927121c4c9a28c95179a02a464e84c50a661c545c3866501924d7c2828837107601e445587f909ce149c214844708d6148238bd3b50cf910de29c84370c0612e238ac925080a106a384c407124915be2b788e68ddb152c93446dfa3524d8236dc3d106464f4a364d0fd01ca1b2414081cf080e504469b877703961c9c08046d981620082369c7350e4a040235ad2071dd91ace17993488d631e5c63146af88064e52354d57b17991a1e3cb8c828d030c441cb956e8253101c14083e9025201c4210820d02be532c865407182b6047c0384621a552474a30dc53d28f918361de94368837106c63145ef8dfe0c04228940e82530fa4094458da73a18f22b6c56d0b19178e18392408b831e5c60045b38f2e31ca2d8c5b10152029c57c45b197c6029459945ab818648ca2cad1ef25cd13e629980c909f1092e326824a8007000c4204025804a1fba2c8c0250fe5000e01280028b1b0094343456f804a1faa2b6c0250fe1159e3cb8c788a5b4a7c0bc452584fe0bd41544521991a14fca0b451b861604c2282d45d101603da27cd0f928b913b69759191216d03ee06380fb101a203c41a88ab0c424392275c3e50129133e10684ce89c7) (ReplayFast.packedGroup 6 0x56fc48d843c841f211c5874209841255e414f8e3c84134014af4902e82bf0c043ff415b9182135c4694033874e23da001c0330412000c677412382ba048a088c8bf192501c60388407039e4edc32c820f07da047c6a782870db501c6a7b807102b6133c0af4071880e1084101811f00e218c40884993874e4f124c8d3f705951e4e18883970f25263e4288710931b0c646a1498b8ec64e2246cc8d92b0a2d3a4c4c06b2a1925060538940930b000478c85af1f4926064bc87a500a22a8a4bfc3d9289a56da4bed0b10e91257e8818e34928b46e4ab04721ab46257cad089452bb907ee14087d30e4207ea4bdc4712109212e0c3884a92f3167c4bbc7a512eb1e54000428985120bb24b8c1551e8525be7728d8e92d70bd48fd49698e822e92378c6f129790a0e1838282929305544a4436186c209c24b1d3c11b25256e6f5827892ab538cae4494f8e823282358c7950d612326acb88c8929b09fc17a879b045517063d285c1000124ee2fd947291d7204c475492b877e4ba2088c3bf0221247600480050301204e48e881312c9247623c8485090e36fa48bcef51dc206346c2490b9b9a564c2398dc091d740c46e548cf808e1102187c8b9119e0c3a474c6e902010b8e32282e28ffb060c3fe48e5800a04e239ac7350f16259a471c3c707960e9c1c347e38ca21e143f148b98cbe24aa450c3fb0f2a460a44dc58b06c922563ca822a8ed719443ed876b0f161e140e548898dd6457a440c3bf25dd048e18f812326b10dde0a5837686e3197c1b8879b02962202410c0010fca3e52285c50b1ab620223ffc3fb106a241ca2e951b018605149ec94950df5033e33380ce8f3304540cd87ff12710dde08a85ed06ee1e6432e894f0fff1ffc41048638f4a207664080008ffb17b42904793929a1ff427346fb8806226a2eac3ed0cb24e3c3c9428387421f4c11085d5025f465c141812e8daf34248ca957482c7058c9f7451ba7ea49da273c3d72a7504be090812f0041106e32c90e3270e106a167c54d0bca158a10fcd670cd2549c325821e856319ec2fe8542848b207454880c914d9084626287410c821e542a688890fcd05463cb842b207d022632e93c6804b0ac41679345004900d692190e4804b084416782b12a4e00945418a8f04fe0bd401a8a630112218c6f68abe81130f6405288590dae0aa201ac249157e02245394025804a02f401a815114d619ac6b3864b12d5054601a951707c2192c6b1815114da359cae7926b0ec622520a8cd630e260dbc474414da7ee124201ac1ef0cce00d4a8b814d117220a441a84e6829b256ca494025849200945358a6d057629d2012d3050c9a0f7c6a780912a3e56bc1249445263a199c37d914b006a00fc1ef938927a647749ff8024806b29ec542853311c90096050851b123a2a4454580c90f2e13e42998e891cfe3a440008e950a0a05440a680352a961bbc3af824500491bee982931d007e0f7c1fe939308260e7409f86dda712403436e44e7952253ec545436f87b209fc17a88ea84230b3c1589345059e0ac41b782111555093e1e082871a9d084653f80a90c96238c179821114be19148a18829105e20d44578aad098a14cc9af92e709ca29bc389829d080e1f843ed83c107ce139c554842b155e1e143c581cb03920ba411c949904b2093c45083331fed139e29f936484231c241f6938914de1c4c38f8667155a1314299935f019220dc41d850511561fe497384e70a4e19042358aaf1552084429f86fa91c7238c05e8a7f01525222471ca7f01521c2453784f91559228eaae95c890fb1e1c0a7483192c61162207c14f0fc10dbe55588a315190b3e1588ab32a4e2a4c55982b1059e0c241ee849d1276299c4f18acd0efe0dbc200840f0726049454e8ced0622405c552436f94ee0c244188a9d21820dbc552483192762b3424e8a6703b6245c41442cf85622acca93887d150e2a4c13f82cf14ee2acc4718aa506220fc456083d528b6299c322883091c72acca8b82b0859f2a1c55982b1059e21f60928a9c86df1e5caea8ac8859f2a4c1fb81c72a2e2a941cb83110f2e199c471890b106e21f43f3945d059e0dba48bc83523362b22158c293156a245c9a882b1158629a454a8d630e2625a445b895492d3029c32288ab12d125ae248821f843e19e2158c9170992358c98282b1227610541fe94e5154e15243cb8ad300024c54aa14917922e2a545448ac305762b2a48bca891586358c26486c10e721c2c383871307c2192c054896f14d2245c322896a92df0ffc209841127064eba0a0c241028125ae41788af12d34b9c5654965a0de42542408dcc92c743bc37547598502100c3ac495fab465684955411b94be2abc08d8a968dd71bac8a782ea92bb0324565495b8152029c52d4955975a2b2a4a8d35b0041253e1ca89399272459a2c0c58122cd1ffe30c87fe9297052c0a48b7492930fcc3cc8d34927b24f44144941814a2efa2c0c115073653c226ed14317d9136626e84d90b0124f646390e885df20a4177882c92730454a7848bf917e2c6a49acc5f0892316a499c33307623c4a498c14b02922dca497d1830f5a455a495c14b0f3643a2440c88121d10bbe46081c505dd02b617e840507d2073c14080ac924f0e7ca5e4925873a3aaa490c3b31a090d561f68d2f120a0a24108435386320e7c110835129de)) (q (ReplayFast.packedGroup 6 0x19a46b1871324262134297842919fe312c32293668d2313fc58683fb18a24c0c41b882b0f62045c62a8839226220ec3fc80c9030607bc62c8c57029217b43ca95d50d222fec62395390c0630c43d2817b12e11ec6a668c4b23822eec1b6c3d906d913fe62883fb09fe2a7c62c80c9260620ec41c8811104a1ec461f9305263a028408980f701ea14bc179867d082a17841c981a08f630fec33384ff153e316403e8c470f62312c61f931d07be4e2c02681131862178447647b187f64c0c41d87f9175a2fec61f83ed10f11d5627b891289ff13fc0388c5689ff13fc62c474d906a4c0c628472b9e5a2fec4708c308e3b46e409c4655897e195425d466f8cde2c9429a8b2e8cdf14dc2998b268cab180c970460d8e564f2a2f3c64d21c602ca2e6c839226216da2cac5fd0cd2129226cc1170c86179c2a68661038e0bbc26c81d88b23072c42882ec896b17cc476445f907a199ca63412f84420f8c87a812f1d55113e7ba889d1c1910c61de8fce883716545d6436580d2117a0f6d1e50f1106ce06d91a2834b193490d41a3838a191426281a5096a068a0d2cc190b22309a0d1cb930b222ea20b3c06f086100567f18015000104ae39682a506ca1954a3e411f823e04aa0a8c64d00e24d340ee412b912e1ef482e87bf215d047e3bf87b10f7a42943e5905e816701c40ee84ff025602cc9db91210362068c046881c816704ac2ba807103ba19641f693b72242113c9c394070166110c9e9938927ea4b4c44981051dae1d7c3aa82cd2a3e4fbc8b4811f036606942ed411f8c1a4f6419e815081674edc08f93870256113c2ba912107da196403881dd0c024f4c9c493f525a61e44082855b02ce483c05991d328de1d320d7c099017504ae0d79387276e01c40ee93d327121b0409581b1034619ba095c57527a64e1c9fa81af025644846558ed72a3e457c4008c8e835f44849db811f270e15d41f6865900e2077430093d327124fd4969932d020a059c05982cd083607b40d784c10ec61d320f6c07103ba02348909407276e047c38e80990c024e1c32c81cd037e173425f81ed097920769c493d307da19642ba807103ba496c8be93f525a6224c0828ed70bb6547c8af475989fa4baa38bc8eb0eb21c5c4b2847d20e51c5e24495a68daf30f43c18ca28cdf4fd43c8877308ba176a0a8cc8f194631940a88c968c1b51146518c111712323c64b80c70a6e22ea2f1d23f020115d603881dd09be13fe2ff866910dd137e32c812880e34f34038442d8c120132204c7c12149059630484de80e3167c4bb810d00e2100c32681cd07da4e1c9db940727a64e2408f86c10f220c848c48281050e093c010871724620592124c77b0e8e1e820f4d3a104720e9c2f181ca80e3043403883ed0b3e0a4c0f491210cde19640e693d327124fd427b840882a708e4a994129939e0a4a038c12900e1043627f93b9021a054c2ba8d0117ee09245ac93a917e210b436b4575821a13fc9dc815317e510b60648bf482a7054c27f8575021a4ee42168c3e8aeb13fc08693b916d2031c3ca8575176a0bd413f822b186d15d69dc938718722da41fb8661038e42ec61a8211186d13fe08684ff279a2fe227fc10d09fe18342cf83f91902207420085751e82443a2bac65f189e032c2ba481d821a133a306d3f121ba030c314865b21c6313c3ca83f90aeb1d043f3890f10ca1fe44b58bad2a8a2ee227fc10d0c1a15d49e684fe8c1b04349d384ce8aeb133c68093cd18a513fe61789a916dd133e9e68c3c898f4b3c10183bd270512de326866b216e1834859442d8c9a19ac0e693872242501c9a2807f27a64cd49c44409a352053a086c409021a4cf44bc4409821a0a4c192859f0cb20fb49c38ed7139e4f4c9c192d327ea4fc4082881c869b0bd45e343158192031c61042ad8c824b9a0adc1550f363a1a086c10d02a74ea44bc410d821a3b5c0a940df90b2037a0a9d0bb113e0c3406d874f129e2014761410d821a4e1c89093b7069a02840898153268a0b349e9938902b62e045ad8b4b05762e0a0adc713100a0ab4192859f27ea49dc0ad42ad98123034605854d0c8214cc25b415b82b6324c5e382a98f2a07e617a827f0455056e0ad8bcb0576326a0adc1c70cbe153432084ff17921e544ff82f51da2056c4524153a76e044c89080a10cb2197c5048b89192e304465181c707f6031c2a6864127a64e244f689cf0efe1c4c0488bcf07aa0bd413f92f305520c54189885710b620d4430888b118207e44b584c70aea054c39f842c821b0a4c9c3912127120c9467e82ad29b24f4c20d93f5021a133c8cb84089353031c36b494f929e304a369c6d329d1269e085813e934b1b9c1c649a387c2447a4cfd57d178d267618086510ed61f6c2a0878b0f0a1c040e4499baa5e212444c49998f2a2c424cbc27f1a0d2656032817892d30fcc469c3d7284922fe0ee8b44914b3b143b18eda841f2504107488f877e56d2439c785029d1e661cd8798908f046c40988a483ff45848dd806f03fd204e08a8119163916462628089115216423f4c70b0fd1166e4b48b66874319442cd88730b2d08d61d082348b6b17b42da44cf87d2133a105c63304151dd632194d68ee3197c9dd47598bc2204a36dc1d10eb1135e0e7877086e7100c1b944cf839a223a105c62d041510860e887748107020c8688020853f) (q (ReplayFast.packedGroup 6 0x1d3605380a903391cce6328c11132e2f3a395d3cd01651a4661e8b2118ca1a0465143458e660d12347c39f26dd1a0e242846f1ba1121630a8619090a11b46e246198912121c4bd46159216564c24584752101127e24f92ca8bdf3c7c7dc818f1f29147e2d185a51e8906a628f81a9127e1a3a2f2d0570679170696095828b6b252c0a38b988b33065c78d4531922e14c40c281931e3514c66ce81891b150cbe363832e8a3f06a428f847d08ca371228fcdbf08e2419a1fbcc1107ee2e22217c62d24a50ac61588cc5085e32642a4869718ed0ac61588683198d0ac6663864b056110be64c842f004a331c28f81452b9e2e740a48147198a31dc1fe864b09924e9436085310bee1e443b9877707460e2a298ccc71932147c0a2842f004a573c5ce81490d06331228fc4ff085e0094663851f173a0fec2988b37022a0f5ca8d8837105653746619315198a159e1cd956c8a633264663931d0226147c5ce83fb09fe10bc012839b0a6255b46624531998e3264982864b274a10bc33493150ea9147e6638c990a2319ac2a285110a8512c628f90e8885f326421784ff07b612c47968c768963331c2a487bd198910be66384b10cd217fc217886f166d10be66384b1085e31dc3409315198512c664c84b1198a27ac5ce945b166e1e4c6618d51198d12c69d48c76885f4ea464c429b8472100ca8d829b28b90f8e27f811916850d4e1f18352883f4ed42a144118d2e13fa19fc64b23090a7e3ca85668537030c0a28993070e0efc14b829a833b2bec0ce829f125a2b5a0cecafd053e2b5c57d819d14b635442ff84b115dd067657d829f15ae2bbc0ce93150921067657d829f15ae107c57995cf028a178419f8af7096204649fb85fd15da2bc41cb807d085e52ac0ce433f95de2bac14f8ad715f60f6c2008d67039e430c20884c91ac60cfc92b83d0895b191c256429f95de0a7c57e41f58cce0feca5d81f489270e7c4c6429f83de0a7c298849314b514c657d829f09622be430281650cfa2bc4297853d15ea2bcc06484c51aae4ea4576429f95f64c5414f449395de2b5c57c84b1061619841f091a1267e2bac5768795092512c657d829f09222b5a14fd52715d20fdc57d8af7053e296c0b28af11ac656fc9d4871315e62bb457a86670c8210ac3cb87410a624d9c99287e6853f2bdc4508af915f656fc579864b15d207bc57b84b1018e036c578829f08563a420f4c115295e07a226ec0ff216a075a267c30b012a0a4a24bc8cb014a2bfa070cda11c32038474d409586160bfc04a4423a34213fa04ac3e127161704602864b09924c5433489230a8a17f42ff87970a86306454a8001012a550a1fcc2c91b160644770419587f225bc0cb81951b050fe66c68f3303263b8a1d5d15112f90d5e0a4814b16f90cf66818cd3030a3432187c30b08250bde80d82928483179456641e98622045430a41e18f72000206fc0df024a0cf206fc29304222acc1c980df03c205862018239060205849f4952f11c60c8406893950bde072a0f0c241164207845e780a525fe323c1808125187a0f5c5c4866707f61ffc4148d052b6e076c0eb8c970c32328c089893b194e1e542f48d35028a350c1df948483c307a419083eb03c1037e1088ab30482049461e8b211822037c61e83d7193e032c3318741126e311206fcc1107f22c840e28bcf1bfa029413f80df1c7108ae13f822b193d09060598325099d08461cd8e48812b060c1f387e10bc2118c3088669012a073cae7867b09e2170a0d1c31907fa0e743cf8241071102568e086970cf614bc9da81a317522d5c5be8ae7073202520d1c1a318fa199c10841a38cca068c108d19d107220940a383990ef9068e3a58bc3014a01f4427409580fa0f6421140898bc20f9c3ef877f0fc21c4c15881a31942329464c8ca90c8213142a6865d04223244304802505ee231c2da8c670ee202240a481c51716025459142f78c8222f49ea87750b3108462628641085614c417b41a38bc20f9c248830f004a0eac9dc93a90c12401c208835707de0ffc0d18ba91992333c63f88e1184d068e24b84dd04222e745c981a315cd13763a78cc50d0e32ec2b4842b20f9084633281c710f631dc1088c04834714c40d14497974a32fc65b8ccb18fa1904215854d11923422187c4910306184426e830f174a2284665430f8922178418781c50c86045c24b8665022e190c1fd915711da1a5c641449797562e7432e84c51c890c3e248849717562b9c3c683ff07fa166c1878b7c892f124445f83fb0cca060c0a487950ee223448988697107e24343a5817b0f4a55d43f385190a463cf424b8f3a89bb12445d48cc9199e1e5426e8b430f1a0ffc1fe8c2711c21d2a26eccc32022575441b8c2710564d4426e42b18cd20ac22cccb230226069227fcc5909fe2dc40e7866b0c9630fc24895cf1ace13246b1854512464c542e1809d25a613c426944ff987e13fc5868c5907f61a4454f87bf18ae1d3432386050cf219f43188c51260620dc41587b1022616643e58bbb07ba4d4439547cb98b2450c62584fb1ac51d3662a87cb0e9a2fea3e5c4ff161a1a4454f82bf106e20ac69e934b17751d3662a84ff161a190c1fd935117764f7c3a688288f7f31643488a9f0f7b19a42ff89228d230fec27f8b0d18a24c0c41b882b11561ec4089811718aa1a442aa8c590bee) (ReplayFast.packedGroup 6 0x5404012813d112237c217bcb1707c24e2c17b8adf16562c5c1fd86670c964e940e382ed05be1e5c33487bd26fa4c54000867914c20bec59485c90b7a17848ce814711da3c54686863d107e15942b584c30c4d0bde595821f162d0bb663782ed18b62ef463895272b7e2ff463482bb18d50bb69a28c70843f19ac0e7864b2b9e12444968d63043e19ec3d884f10a210a26269870d05110b8e22095e1087d0b7e3d2800105831e54636421d843a0a8c42288f11285054e2018152852324142c8427d909208ba139c29307ba0c24756802884670f6c492422b86ba0b0423187010472385c70486d504661d4447392df256a381c6ad8e0e819b193485b90b32962018c1024029852603340148025042f56fc559416da3820092029cc3d07ae2c82014c29302da00a4a4283bd27d6218a014c29302da56fc09280b30e5a00a418080532aba0a948e091f5279e20245e7405380a60a920f4c25b05d5014e18089052b7e037c3969485077a0f0417682e70e8a015c029825b0eb61e22029c30105ce08ec482954b00021dbc29d88930ee2014c12b955f0eb22002029c3310fe24362014c16d238205b414995bf1bfa036c5d18e8d019a037c747826b04ba09a41288e991d1235fc74586d500a600a42448e95052656fc396852f1bfa036c1fb81e91712199c18a81f71d1a09744a38bce83d3037c06d948b1d1d05b614981e9052605b4092948718ca30f45c48c97193e25a459041e9a90e1caa014c029243a4b7a0b6c29302da07a419280b3192e327c30c8b21014e1a44414882f116a22bcaa48713175a267460841e99c9205b61f0830b1029042621882e6819b0bdc35a816d021207a432c81290526392419285d518ca0e545c48bcf07da19640e6818307621e5c10b8c11080e0c0475d901f01a609cc16f80cd2931085e6328797045507a608482f70d6a0a4c0f48183024a2f3c5908c3d07aa071437580a5022a075c41483010e6507a618381e882130bdc35a829305e6042414881e98e5e0fac0928c6517122c8461e839506220b8c60883f103d2085c15b827d184a3f5c22241e986220e541eb8335263207a2171c6c901ca325c10b82e2852304946328c3d06222f3c59083d5038a029408a82908213137c6fe83231dae4f4c9c4810917110c8e9c4871f1dae19642b682cd120904266fe84070e3e31941f68659039a0bcc2ea8c3d02120b2c336863f0842034426b832309a61b341e891a905be527c0a7410986220e540c1837123be328c39d810927ca0ec411e827282db0bdc35a829307ea060c0928d0f07620c1c7ba818310c604941d88d0f01ce36540718e0d006e2e240b6948a87eb0bdc35a8293110a10641fa4891968230f21fac301179e04946328b21187a30441f8831107b204541fa4419a7a62e24061812501be4edc0c183b108320b2c64087a5231a17b482c4419a80e19b420c891f040122165c488630186060c31f8dfd024a037c87b485f979e327c64b82bb182118fe33694be84e709c413986cd1c4d0fd60e280a504fe550217bc12505261ad41fa849d13c616743bf863f10be0bdc5728b6f10e32d1c222485f85260fd424e95bf2a4e31d46178b131806028c41488b511750fd635a88a70c3a0fd45bd945b162518765aa945b03390fd635a88a710be0a4cadf861d07e9217e5b7945b161518768f580a928b62e6a1fac8a705261ad4adf88bd28b6100405e83f504fe217a1fad45b07aa0e5418881830c3a1c4cae193a50efe194409e8b4119ba0ce41fa88708c3b10041ea861d0a4a217e267913a8c3b56fca2d8b3507aa0c4442b885f11222cf4973861d07eb0fd444248bd852656fca9388bc914f0a4cadf81d5017a060c45f8c75185e2f044a080a30c8a04541eb882f105a2044457887518f64b9c4538713099e300cae18415133a1dfc1c9813d06760a746f948bf83aa0a4cadf88bf17722f94051874d0c8a20bc41688af10ea11143bf95c30e26531245fc2932b7e075405e88bf2b7e31248a1882f115e204432281d523d6231c08b8c530ca24e9438992e7189d231eadf8c4923d6060c62792e7114e1c4c5fc95c3133a550c09e87971bf122fe1ec82932b7e07548f580bd07c2060c1888395022a075c416887506721dfc3ef865111f522f65aa8ae516de2dec5cd8b6504fe0bd405483d527124f4c9db8311072a1c4c3bf811327091ad614986b52a4e0494adf88bd076a1e5c5fc95d5189d22f663a8c03057e20ec3fc88bb975a31ea35acc65028e07bc149812501be060c49983b1242a30f435a8b2113da4edc007914a8d6b060c0ea81150d69229604e857c913b0e6c27f46ab814e10d22b7c6ab0add0a461fa81e90522075a375c115014a3bac9508e0a82e30f2c0b84691824a028c61e468385fa451a0b5c0850116049c0b589508c33049434844e5898a14cc27246158dd61172242c615090a18643418dc2912f09ec9b68270912745748af488d8292052c5bb45b58b6a252c639485b827a15f498b47198d1a1c62428c28f0e9a0294592484f909e064c0c48d6e909f37bc0c68d6c8ba3213c2e848478e9a267c0528b189027211c4098b06909f109402390c887c713fc08a83e2903b397c84384e120c91ffe21e958f21510d461d483508f9752c47e947bf8dfa22323d8c6730b851df68df86788eef0e6410747718f2e31ba3aac11718a5)))) (q (q (ReplayFast.packedGroup 6 0x323c049866b0036191c08682f7191a197c3ca814d04322aa42f691a10cea30cc1eb811507361e640a2814b05da101410380c308323244052836d0a7a20bc4168c871912204445788750c8a4b9c9ed8cd0843302542048c8e829b02546468095191e006c3028aa90bc21e5432f80930cd6043417b91a118661e640a2814b0d3a0bb2049c0950036323c08682f716fe199c04985e10c0a17dc5548c8d02921e543cc814c8127025400d8b7f0862321c647810d05ee47045e28c8907b2029409888371056075c0898093191a1e54aea8c0719220c0429e872d0ed5024e334863e80370254647864b003608c49368b7e8037006c30880951922006c646823116fe043417b8c8b191e4cf4176879318660254645801b191a153432f8c8f04622dfc335810d05ee190c0e2864b07ce521433d87e11912321c685852f0e260b4200dc095191e08c45bf8c8b0832324416f85e10bfe2aa4049801b1911024e08682f7022e190c9ef882d118221d441480a507b202544f884d52a160a94619877f0d02158c14a839b05da18942a884e706763f945f583b9043243fc03d80c30125006e08682f7012a322c32193df105e22bc052828f191e192c64380bd25ce1c4c3f083e7003630ca16fc095125a323a160d137027908c604a81ef046220dc0988c8884630254645810d05ee190c647882b27be10620d1c5171f5505368d08c32812b154c10f855305be068c1608231012a4d148e083150a86484a04ac10d05ee053416085531ac61c4c04a833903462f745db95bf01462f4a19cc3d9014a4f7c2928617141e215a118c55303460534246810d05ee08c4a66836d07aa0fc204ac55303460534246810d05ee0254118836d06720f568e08bd703b62eda04ac2df03460b0408682f7012a0ce408a83d518810ce60a6810d05ee53341b68c1526a22f4a18ac10d05ee0fec1ea8c41195e0c4608a8566812b0b7c0d182c1029a043417b95bf238202541fd8311022a311a188c10d05ee0db45db856717b102562a98d630e2619a490984f122f602540e142df891a0c420d1c2df0582053424681a3021a0bdc0128ab9238234f454041a387f6199c2a984c90f0e358c0a6810d05ee0ce408b901303b2228425a82ed062a47041a281a317b10c56860810d060a0c5219cc553029a043417b8339195a450c5eb934519710ce6adf8cb885bf1a5c2ea82de85831234538814d0aa6043417b82c116d646845c89013169a4d145c942c1891a29c40a6810d05ee459c3228b8d2b7e2e4a0a6c553029a0b0410f8b6b0aa60b0410f8987091a29c4264877f07c220b43fb88c11052241c08682f723422e4408b86430be615c473b861f0a9e47e45ae933b06720bb480b8b9286731e5c1cc87e70faa1cfc39e856e85830b044148835091a1a5c17694a306230094adf8abc85830f840a68829106a123454c94a305da405c27f414d8622164441688750aa6123408682f709921dfc0a6849105da0b045c98397088a554455d414d8b22123455e83110aa616440a68b93105220d48088cba8623154c334810d05ee0f5c4168875091a189c1768311072e1a042b5844d088a0ce455c81130bee18fe909855519fe4512226c44d0aa515ae176848d021a15ac17b4627a7ee16445c98591105220d415f95391831175698a85528b23545c1768553105a21d4246810d05ee56fc2b5c025089a11122b2c0a72a91154e0148511aa2e0a4a169d1db05a5123624689da855b133c9a4410d821a525c156410d821a144434282de89f34ed42a244d78cae4f3c9ff93e2855b043476b8c9082634d7c5bf410d8a22043464381311912301c15d8418826304342888c9102624d145e24131821a32242888c870c9a02a40988b7f26be20dc45583ed0fc20f5438982ad191504c63848510821b144409883df271a135c326898b0dba19f49be81dd021a184226bc3df0a22104c1fe84d7262a0b7a098d45b0a220f7c3268b9309f2154c147938302624c8c60c455397ba154c9a88c188aa7516c5c98cb1057e20ec3fc8bad196d13e6a2d8b931962144498280a105e613e465b4511991e0a4c1858c8f07be4cfc01444d7a7a60fb4209841507fa5394176954300a1102699e82de87ef0fdc3e187ad08110fde1fb90af0f6e428a1fbc7b50f9a42aa1eac3f7262a0b7c26a83f708624ea401283e107aa199c1fd84d70a2220f448885650f2a1f9c2a9901717b9154e9a893450aa5159665d934517b114469af90111965135e98a83f688630fdc1ea8419978a4d1464843f787aa2f6c328812887ab199c1ea883707ee43946478c172a7200a21fbc3f709aa0bdc1ec83d5106e0fec20c8025086212369d487bd05bd10c6a128c8888334044a5182ed262a0b2ca8b8cba87ef0f5441b84d507ed0f56147882b22860bdc1ea84d5059a32d42a082a727010f5626a882b22860bdc1ea931d0992163c98a934705be1b74a8a43d589aa20ac8a182f71fa24e1c012828f0baa216461983d5076a02a417693d3271232443c287130e3e053c2928c07120a0c043df8d4711ae50021fbc3ed2a36051432981cd270e009480894a303ba0bb43348555005e1e7c24643f58b7a18421f8cc4103b632b2118c113263a08c21cac74d166202945f04371909e37da19ac53100490cc6164884b07f10c96319867886472d043aa8b0a862b2144a144309817a) (ReplayFast.packedGroup 6 0xbcc16f880519362e0ca97854d129224d230bc2f31d26185c40245c18102054c31d86710ce617fc16585e70c0a021c0d585c11c42193c16f8f9b1d2613f40718e108c9f14f465045c185e6220c4b08e911e2a038c70780b923b6026431e85c1273a288231dc15305e6468c2f386050c9e18ea32bc49705be3e92327c64b268a19ec09580bc8c77054c2ff82cb0c0a06c431d889f07d617d434793690c7f4fd493b89748c770bcc2ff81b50356185ea9785f482a7185c13981ab0bfe036c17985f502a63a944c9461784e606ac0da85ff01b60bcc2fa824982a6264c1248d428c1b1dec3d0427384e64cf430686170c1217fc01395cf0be918b616f85e98bd2326a313c62708e6119c83d4627a14a11a483b460d8c2e1834139933d0cd617fca4184010be9185e49682728c1b09cc17984150c1a17fc89345f19b3a03b470a410d8c8e15549a7810d0c7909ce14985f10c2e09cc0928c3d0aea037c6088b210c4e0b2c9fb80288c4f09cc1678ca30b3e218c1d387950fc6000499c8c9f0e823e5230bc5f10d6637f22f8c5f10c2e0a4a30fcd990b46367230bc2f32692101c9f5860da67a17d22f8c5f1080e4fac99e94870beb1e9435880008be357c40b088628bd717ac7d0846b1f5117ae23b84831f3517a60988c9289e713cc26945d584b2063a2e6c66922f5118e3a888e708c5169e06d80d900d6573a2d2c9090719168600284428b23375484e8471211d07ce28c85150b9a07ca2b7cc67028e2e2a22dc45b22bd13066ca8f8f031a3c4a154c4c1055115b629f88ac8a5b007cac6852c8ad71e54aea40f5818e03d4866880d0c2e283a1cfc39f2839159e5c28ba717524d145d48b532b7e549c5cb8b6305762e7a2a8c539233d153e3b988e887bb0f7479645378cfa12b425386310f4d130626089af215514d696587a50029147e28f8fa91f6e119c7d0452b85be3e9a28fc51f08e611fc7cd451f9f4e11a47cf450f8c561eec98883668a1b4b2c7d3450b9f6e169c78e4507814e032429980f7101a203c41a882b09eb248498144e7807a10fc3238fdc89ab11bc2349070864b18b419244c18b4a168c7a444bfa04a40a4233902c8903408c239902088c7118c37c401b8902006a241c483003511fe23f801a897714dc00d44978a6a006a23ec47d003511ee23d801a890f121c00d448b8bd6006a244c5e9003511de23b801a88eb11d400d447388e6006a238c471003511be237801a88db11b400d446b88d6006a234c4690035119e233801a88cb119400d444b8896006a206c48b00350b9e244801a83f310340fc4291a2ba0b9a127c301052104be1d6812e84330a04127411b8432046a122c4a904890d461ed8350841718ec10543d58ca20f52248c3070c190bde17b856c867f0cfc09242ef8c820bba0afc66702bd0d561808354891b027447944858022239223cd55b04e9113623c801a889342ec01244458be2006a218c26f1d1e436c3e28e9e80b71f8402d87da88334e94165440d8a3e3cfc2d790a4802b005448c42a9a126422479c85db0b4e13241654245804a181406e41f99e6e42142d3909082b712f40d4853919ed0556334877c80fb01f400d404fa60a009402785011ac5013e0ad82a906ba516c0278a790d4a07740bd879b02aa1e9479e404f82b60aa41ae80252176516c326929b009e036c12281dd02f63a143cd815514ea29ac0fc8a6c82b7516c1ef815b048a4e3418ac95d14f1056e15480252176516c326815b14f229d4535929b009e29b44a681dc82b70aa41ae802528b6193418a801b0a6a2b2c94d804f01b607740bd87a502b50c56154835d004a193418a8980855310641ef840d004a42eca2d864d2536013c12281dd11be29f41548a8a885714ac00d4419804a56fc565440da7162a9a204c4970e9a2eba03ac6f300ea19a48a043f985661ce21f8c03d065d0cd603294ad23ee05e20c7c1c102fe00920c4c189031e0fe20dcc017027106560dc8334831306543278189031a361a1eac785256d0e862cd81490ad10d6e38b84c10035063e0c3818f03163622197d273065e110218ac53900150bde325812485834e2416042ed8d8646da173d13f25020b9a16fc44900350b462018d30854f17b446642318aa639220b9c40722ba224c418835b02e508660c18812840f1d1c37e940c83af459c08a930c835312fc242801a82c30e9c0b0403ba2420c040148405024a4fdc5e781a90e5a142c29d8809003607fc3098d5b0a1e1434458803a8353540464b822b0a820a9c70941639dae448402183ed23ba4f4a0a6c4bb0352006a0a5c721003504c6215801a821b027428340958bea006a049c93d29b9006e04a80931866468400d4093812a323c00d810d05ee024c2f086050bee2aa4646865f0f2a1e640a2814b02920bb44948b7e8127025464781310cd63224648866301261dfc04a8c8f0036191c08682f7038a350433a87db190e342c29787132616191426286ec826302546448095021a0bdc049877f00362dfc2188c8721fa2f1405283d7191e04c441b882b03ae044c93e8c910c623502049c095191e006c3238093039e19ac0a685f70aaa18f410c8c33040e058c55442198aaa17dc3c783e72a32109427a83a0840f006c049814d012a323c2fb820705da043417b8115088a21dc3fd836d0831081e0ba8beb081a1684a98414d812a)) (q (ReplayFast.packedGroup 6 0x45c08c8ada84fb36742398d98842b367c10a8d9c845708ac13e8fa108ca3ea213ec47b08de3e6a13ccf8b1f1211a47c84251822a08c20cfc07d033d09262a98b20845f412c81c8469208108ae7d28f9d08d23eba0b6c0252b7e014655a805115a60a4c0278a69045629e4565816d26be2a2441b8839105621fc69e8acf0992358c3c7871309fe437c19c8aa72a722a52115c21f052501461158acf0526013c534864300a229e40b68a8927be20a441a831528b901461498669004a1924ae793f70cf22a9c2e4805084570a4c2fb8677004900d601a93de844b36b42359022842711d42338da6842312fc240846908fe409a069c3bd24cd02a60158540807700ac64b803b014e327c2998f7b1c26017618380bc807704940538123004a08c408a803b1de60b4c709403b8a66327a015c03b0a7e14ec380802b044a017405e95010052037c1ae80a9004a540c70b95110eba1d8c13482511c3638646b88e090d9e1a9c03d8463046d02a629f853b0056089402e802901be0e9ca88405d8a7e14ec01582250052217c201830127121d5c1a0405783c6178a015c27907d614fc015805d00ae02a456a8125110e273a054c6890d161d4a02ec30727420a0419587570db6034c117402b860e14ec2508701007614fc02b875700ba0a04195802b06e61b6c13e405d81b62e8c7464057860e1c04a67403b85e6015c38087690e5e0bcc02b87010ed21c4c13c853f0a7600ec5f38be500ba07bc5e78213056e1874a808bb30c8a106a02ec2f30ed20ad46fe8125080608e49ec90c72aba11e201dc70104f2015c29d853f05e600ec15a8c971bfa049405486af27b250e4115403b85e61da43898123042237f411c93d9024a00ec90c805c84230bd4091802505e60adc11882111842307408a824906d90ade1d1823905a10ad6179951485071314072405780ae089629f85528423516c0f78b0305ea187202bc7570a7614fc091802504f20a0c3a387450422015a072c663019243549af4057824a048c01282f311064e2402b813d06460c24776828101ca0fac1128372850714fc29d8c970a7e304464f8757175a22dc415869127122c8213cc53f005109ce201828126e909269898564846b01f46cd40eda24a1d6c17540e781da039c11a801b049244946f0423581da360472a912504690926076801b08ea394211ac46b1cbd085623f8d9683db0ad41de8682821325641408108834f069c7668ed308d23b720d3c1a71d9211fc76a41a788ce11cc76741579b32119c6cb4153825e39bc73084671cad04be0978e5508d2397a097c47308fe3942091c6b3023b0474139804905e637f41498b891822031c01483eb0e5e434c1d380df234a3a3a08ec293005204bc06f812501660124179812321a60e9c08e9511290a0a941e087850f16072c357412f81be09cc092812f1712328c61e956f03b60edca60411d85020474195412f824a02cc590411d87d61cbc117404980921824303860100e21acc1658125187a040e59082cf194501c603881dc80931acc024405d99fa09d2024c04900b9024612c809081730264279409184ca43c2040cfaf09063e72024c0490bfe181400182f3074e020413c827b12124b1402cc5eb00b1020604080490bce000c13982f30122040c05c8049268a0202081c6ff074e08e41388103268a08b2081c0410061024637e83a70bfe179c13982f30122040c12488c30472069c93b8271057a1abc697875b12c5040e17980b8818b21f419f40b9817214f405e80db2abd02e66c983170f110246a278235025e0a0c11f875f03d9020600182f301020eb402e8091113e08849068215112d020602486050bce17fc04082ca81230e9c11c940f0d7e1b8c3708348810313fc59182cf1949017602485ff0be9012614980030092037c02e805f874e00a202ec2f306be365422780f301ce3e3474788db1f1211ac2418f8b224a3e4202ccd971b3e11a46cc404980060a4c0928dfd05e6037c01483a70472503c22782710dfe5532018d55d2abd000e001803101be0162018c0df0bf6167c0da81ab0362060c7898eed00ba040c1ae804901021e7c2e2879d1f160a4c02f814f02ae3e4c40d881f22de214c91e8f65049a3d3c0188de48103021c04082f313260e346fe8293049a0fac3978bb1056d017609280b30c3101660da81b11dda06ac7898103000604940c182cb00b2182c2b0838f1f1601747c882671e9e04749618f9680bb11a47c4921f1f2e04747a7917121fa356a02cc0010b5e4b2c00181b501be3e2a001c087010206d40d581b105e618142ff85e70596054c31d86730ce21704218888300b2000c0718e9325320da4ab34003818a096c1b482671ece3bc478b8f8b1c223d4c02e81030172024400140c5818a54a470640c58172476c04c858d00020314ac1863c818b1ee47c5405985e6220c234861701c6016470b8f1d0172476c2d780990b1a000202cc0e304b6099c02c8dfb1e1e3c3405e828f0a39016622585af00020c6c02c8f931eca57e47a7405981c601640628ef92bf23ba2062c103018901667038f4b017a0a3c02c40c5800633bc04880c51082518c3a890611c11185e2348e7f1cf63a3c74c825b04ce3a2c74488d521ae33ba218c5c102a618ec2ff82cb0c0a06d40d585e104e614f4710861708d2193c73f8e990b5e10c437180008c9f) (q (ReplayFast.packedGroup 6 0x364c02fc30101a900ee014808904a2037c1498eed007600fc01c8e0d1b2a01f4077802b1f1900ee0148125015a037c04482511dda12149038f1300be00ec1658149171100ee12482930206050c01d405f80fa47f2014c125023a037c1498029060e017c7ba4029815a2e240598249023a037c1498bcf014a00a41d38f751c1a0c0418b83bb1821031e2069028815b02b401440af860208e44ad899a8113009410b8292809f17b478d402f80f213040c5859880334edc00c830b052605449c49121005e140433e8129015e525c04483ff28b60fbc27c85e10cb6013c08981d5018e166c476874a818f1d3c06d809786c63a72044d3b70cb20f7c3ef83430b1e07343c683d110f20ee2017c3df27160064185829302a24edc89081292b5e19641ef8d4f012e4e2498d93792a3e013c17980a10fbe516c0e6834302ee552c1e883ef07fe102c267802f291a022414989230cfa17bc32d852f0b36031c0fb402f805e163c0ee81eda282005200cc3df08260ff40149121271213dca2d83df08260ffc1fe83ef082a539432c87df276e1b040a8804f03e2163ca16801903d907c60a8945b07be104c1ff83fd025219643ef93b727fe4484491867d0cd24ed40ee817b2a3e1e940f89161002904a69c4865907be1f7c360945b0252127439b8725260a4c742ba802526a245cc1fc8415227653941f783fd09ee07b449193470cfa19a40ee817b03e31e9400a849b093244f20f6c74f0726044c0e685e10b1e0a6492f95432352196c33481dd03da0e848cc859a83db0b441ab8f46829f3b5c1f68029224219640e682cd1a9e025c42f93890e52100c8c4814f03960b0a0edc64b0ce906de6519345194903f603e80fc830b45fc2e14169874e106c0b4416f870252020b4c0a9134a1c0a097d23b036d048e243846d089a36e2054c41b2235021e1d387bd010e090414940878f7a05a42fd8087229e176c9a7879d0f3e18a409180a907c2037c0df82531ee9021e3de816911020e343ce879f0bf6021c9a7862901531f840a78292810f05a42fd816f037d000e05e80a902c603240b381df1636058c5e4852f02c601e46498645015200acadb8829105e20d440880ff05e6185417593d918be096ca8d94a32472051401282cb010e000c334934f193610fc098812f1cad059e3a68bdf014a2cba0b1c30b02ce14f4a438025030a058c061951703b607b40f887571ac507c699082eb0782095c68841ed830a059c29e81ed017a058c061830b2abd07b60b3853d290e00940c281632a2e4d440edc0c9018e07bc5808c1b17fe528c41b882b22864d1435041638616058ca8a81da82c700ac0b3853d290e009403e83f3028e07c441c882502c5076e0c2802b02ce14f4a43802500fa14bc2829345041d061601581670a7a521c012807d061614bc1ef9305263a4a6c20a84130142044c1c983fd0a0a031c06494f917fd05ae0c28e0482cf56fc0544163828e0254ab241618c96103a0afc2eb049a07b2068cf171e3a11a478a409185f20242056c2932a2e058c0b58dfd05260bcc11c816702be194c20281cf015a15543368beb0c7a3b5c24640ad82c605ac6fe829305e6327c0b080ad012a01f40b381830596112c41882df01a2370a0b5c293144a059a056c0ad02cf05840c1829302be10140b3416382c2060c149815f080a058c0b3c24904624fdc165865f0bda1e543cc8145040618cc64f816700761cb420b416783fe184c295416382c2060c1498167015a3b5c64b84bb01a202a40ed83011b55034676b815f0d9a57241aa81da815b0a4c0af8ed7015a05ac0ed80d106a902b61498ed702c61c0401580ad02bd059e0af8161052601e403e802b0e023b5c0b180ad86b605342fc81db1dae057c20280ad06aa0c040b3834082c3057c328812905262acc5e7812302c2304413f93f7193e522c44a82ca87731fa4146415f82be0a4a120c9fb0205057e2888102823318242fe816d156218240128ed72a161824012859f0c0600aca4293450e5a47fc1df83bd054a10bc7fc861b0cd64fd4969927709521d9c3b7875305b614b41c889808207049461e802902be0464081899083b7137c42f41199946076c55985f301be04640af802927ee0b2c120860f1dae153432f88271a3e325c6958c9e8483076c120860f034201e403e8163005644ca0edc029024a02cc12481230a76037c61e8ca318221b5c0ed8ced10520ee443093b28a7705840afc1250a7600a41248c3d19462e240ed8667105220d40af90e5182114ee0598521a76e50b44f642418ffa0904290451da046177481344c78c9a19ac26343f98d8a0fe2279c34b25e90946128824889c34aa48ed8178897f09b412d82e889031924481447988361c0a231c4bb0561112e0388612854713841518bc6876f0edc7ce415782ae006c23a8f9a887706ac00f9000886310c48368dbb08ea418a218c431003611ac83f44319b82119c6e5441b8dfe1aec35c8e7d05250fde73e8546844b089481343b79b3611ac7d243ad9b2e11c47cd43738a32145474942b7919e164c34482b7001e457a1afcd9708f6367a1a4c47d1f410a9e0a486610bda0c4408a839b054e1e641db88230f5a524219cc77f067d0c8e38c83f686370e3c2d24315893e08aa184c6950d124c6c02d42d18f2a1a1a15ec4771b350ade345843b09a502060408d9a856b) (ReplayFast.packedGroup 6 0x65c23a8193031a10348218f051fde3cda063c51108ea031a288cda908e636ba287cef108d23bba280c1fd01de001c00284d328aa18f210ac66505be454caba401b842a006c241840d1f3d13f6372847889f318e42bd890088b7053c22d8d4b1b5e40b423a84f92051116e0a7842908b636b466a84731b5213e68af85dd00e607fc2e7922288b7053c20684771a92147481381ff0b9e116a27bc0df0fc113d6396889b054913b62f2802489d7156430842ab85565042273c00727ad135626a84e708f6119484744e7a0d211bc83c44df9bfe380c2328e0086f30b1c45283788843108400388f889ab427426a90828867073c111820300de43bc2038433258113768168dad08ee409a268cdd3214a11dc84544cb803e46ba00dc01b0429132600f819480373edc00d8fa0897b3edc2d18fa884fb09f420684771f4d082610482b9178d10c60ff814f10cd048e2188123086212f46de84651b85131e3b280b4897b10c4238847d20c90d0e0ad8343016912de7488e9708fe3a62256c0d502190d0e1a180d50a85040608081cb131d12a65e880a51645129625287d11c9d129673787cf1c99128e06a81d3220112762b288a9116620d441984f4892b0ac42998ca089034a4422441db8286201c5c1402383b6008a0b0c161004511ae240802288ab131c011444ba272008a224ce7d0045046608c8022886f14dc01144359c42008a217c50f004505460a88022885b548c01144258ada008a154c2a900450d9e1b38022882f1544011440f89ce008a205c5cd00450ffe2d3802280eb01d40114245848a008a1fcc59500450cd619a802287e30fc401143e9a6d2008a192c32500450f56317802282ab055401142e385c6008a030c06100450f162e880228777216c01140cd819a008a10fc21f00450ee69be802287571ef4011436389d6008a1adc42f00450d56256802286874d340114341885a008a0d2c1a5004505960b28022865f12dc011431789da008a17cc54500450b863848022859b21bc011407f80fe008a161c92300450ace25280228017002c011405580aa008a157d26d004501360268022853348cc011429391de008a148c4250045077e0ef8022850343240114271a63a008a135d5cf00450996264802284c7578c011425d9ace008a128cd510045093693580228497517c01142499ac6008a120d305004508fe8798022847b4d1c01142318b06008a112d33d0045088e9678022843b484c0114217a40a008a102c2050045084e8ff8022841f480401141ff8cd2008a0fec671004507de2fb802283e31814011418b8c06008a0adc5ff0045055e2fe8022829f191c011414b8c12008a0a1c66b004504a629e8022824b14e4011411d8cf6008a086c6790045040e33a802281df19cc01140e18c9a008a06fc64b004503563248022816b19f401140b38046192437083aa815b4c5401140858c7a15f44d3405380a6018e9a2802280a7008c029823b0472088c9a8857507d20a0412581cd06660ec40318085015a18dc1e882e1102e157406a40ad8046092c9a882f9010a014c11c823d0476088c1f4864d015a552c3ef40ad804615d41d8833307d21934a87802301aa19a42ec85df0bfa023c42a40638aea014c11d822307d20a041e282af00c5022e03e8d94810b15d4224406380460fa49ae40538046014c2ba824b0166037c03180852966041c9db406380461b342ba85f70bfa018c0474085804602d406f8575010a15dc2d68366810b008c3668085015a548c24a8453011502b601186690aea193405640df804615d49a883b1066602d4012824b01ab0b2c3d2817b0d6224c479a40b3804615d4029935107620fa432682f904e2476415993888117008c2ba864d0cd2115404580ad8fd610843c0408b804619a432681cd0e6a15541ea94030c7a0404268812680c70044a4640538db615d419584a3291a008c36d822306564e8405a82f907d24d140e682810806462402982911d4a0e3405681fd00464d141f4864d00c6351c04591d92166150c159860302b6259a056c2650dc21b4a045c023029a19541974089897a052a02fc4370045014e01186690bee043201dc2250076084c810404582ae36747d3846b1f3d00ee1128213003636a2011c55300460a4c26f814e805309ec13a83b1047208fc8f34023805202b4092808905260924029825100760ec4011804500be022c05992a106560c1c3c4802b00fa2e8c6bf40b3ab0e557c297802b05e609ac12e87630eba01f426e8d9f1b2203846d180a70439022e014812500460a4c04480ad04a200ec38e804480bf00a409280230526022405682510076011409c91b9052600a404480ad04a200ec0928023008a1214937802b04d2468c950873105a50116022807d1b0a09bc13495c9011e3bdc7758e7b00d2038c0758ef11be23bcc234884309fa3bba022c02b1de601146c2808504d23bac07880eb1be2474c73d404581d203bc0798e7b1be23bac18391f4804700a40448251049202b414981030ac2001c0028045004600ac0458ef31b0a03a40798e7b00be3baa011c293020615840148089015a092401d804500460014128807d1b0a098c1378269296200f47738ef71dd637c477786ad0d56132a022c023007e00e40238045016600ac03e8d711b2e364405380a50d6e10d466b40b3807200fc00280072b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d445718b9506de2d82065c20901962d7c5a486990ac9032e3a080cb1bd108260ce8ad905762b820dcc02b001a04a4012807d01b635fa0ccc3fb0292066205fc03f037202fa0b5d32d0316496a0b2c3fb08be4042079c075228201cc1c840e7a42e04f2019c84f06e205ac6bc400d82ca0034019403b9eee3dfc2348f7880670b741d580330ebe14e416e8033025200ec972800701ba094400280d7252a3584297848901e500eea43848907560b7401995bd0eca1d6c3af8071025200ec133825b00c602f4104874d103a39047388e731c6e1c1416f8742807712241d582dd006656f43b28071025200ec03180bd01ce370c2328d7880670eac16e803302521774965801a8067147c16e8129075600cc01e84410d8e0c8a0dec6270a7641ac23f9090818f050c1614033875600cc165830b0d66031a019c2dd025202241d580330f2a10342684033a2e21c643d288cf00660e9ca2581bc876f0edc2118e5d08ea35da211c48708da35d21dbce671cbe11c46bc43ad89ba119c236844d1ca10bbe2ca800085cf1644173847708de373a173cdc705ce420a16ec00d0169092e0e581010dce131c17541d383fe175c95285d883a321342168427011103cea9087651d7d01560e981d0801b00340a581f102b60154125854722c256f429f80f30d26003c2c981fd01de04a4987405585de052c0f8805501de04a42c24055829607c402a958f05ba112202ac14b03e2035402a42efa90e0bba1c5c00100921652177c14b001a0164190876505de01247bb42ef82960034190812902b60b2c02c876503e217a416f82ee86430eb41db42ef80923de2006c00d02b6127c0f88129095606d49c882cb02960bbc224844b0c7d0bbe09493910ebe09e43e78fa10c5a3ea2126ce0f1c2211a470b422f8f4a1ba43d0840315a908763d286e90f421dec1c3412b825223640ef411180c602f2006c15b029607c406f811d093e04ac2c2800d018a1bf41154061892e008a006c0df029607c408e812b0b0a056c24f800d04da08aa006c0df029607c408e812b0b0a056c24f81b5272206ac030800d043a1dbc3b681110fb20a5a10ed2c304b622041f4400d81be0e3444787e10fbe1ca49fa879106420e2c201825b001901860ad82cb02961e940308000822308bc3e284d481e7052c0ad85472b7a0202030c657053d0156095811c80470af4211821300aa018464984bb02ca009421182bd042601540308b830286324c25d856100450186297830b00c22e5425d80a702ca00940ec882d11820994212877f0eea2e82030c14304d6100420a80b5028a104c1c994830bc20f4cae9802480ab108c2978055172a32f40a7824c80ab084c3228423057a12ec05380611706326c0a1805480c3084c2118061057a14bc1858165004a03cc0a1826b0802015405a90c3028a17842c08c4c81e70c2c2978567029e08740c58ba10bda46842aa8b6d1c820e6c07981d68047018415e852f00c6109401182cb0bc2197c6498c9b05de0442109c42300c20af4571866f0286084a211c06108462c6c2118c9300c20af421184bb084a0b2c32284bb00c6199c0888bc9105200d441a8c0b202248e401292ff18bd0316062844a884707bc03082bd0a5e037c0d9c55507c20c2c9c681b280c314bc07083b900c10fbe07083b880c314bc0308025057a0774211945b07be4e4418780b507260fbc1fe85e108f615245bb447b83ba516c4468271022655aa211c1dd0a5e01840128c9309760d7e1af807f17050d7e3ca85ed02922284a8d8c9b1072062c8d093d322621fdc61b877f0b6e0e6c3ea844703ea1bdc03c81a8857b0d2415e8b3f0032125215ec3490a5e118c06f82bd0016332a15ec2b10c8a0d2415e802506be2e9426c83fb19925704211435f843e1252140c78f02260a021a4c53305610b1e1688000857b118c0a5852f01690186030807083a711ec23882e71f510206040834906bd07467d282bd1f5d02ee3f680bb058d00860e981cd03a213b489680208b2b40d478845939a42346c23484831a3a127c669458d84da096c45182ea8b0736c42d78db68087010c02382c68aef3c5c78e846f1e310da60348369121222622bac4150ae7094c440938a8adb0b7c03e8d988ab301b406b446b88d6557421f446baaba474c06b936b08d51556adf859d01790d2604082e70691154e7548058835f053c0e6886b0fda18f402181ae88fb0c2c3b6447b9b3e11bc6cc446585be059a1e1c1fd0af2162c0a78cff08921f7ca1983c3000e4f5c31e422f88f608ba1d6c3ad08ca11f46cc447b8aa6119423d90428aa740f423790368aa324ac1f4443d81aa0472016c0ef03fa18f428e802d0d1a10f21e2d44308910b8e23c82e3000a003c31e812909a61c3c8bf92a90fda1f4c2d542e381c2035495442b78bba07fc15b82e3000e00148af8a150d1210f42bf83c4856f0adc8c84545a2c2151422c454782b607c412591610a8b1a242d04541804a07c40ad85728a7f458422c80112b0112ae25589608a7b1cb48d083e70ffd14ee313908a89cf139ca19453981be1062206c40d1b9211cc6eb440d88ea1034848453795aa4ce2295c5552b5913767338e5508ca397a233ce5d08ce394a063c0c709b914760a781fd12a5043e0d585bf021e0cd222ed14f08ba09d2288c0df0209143e2878ef6832f3a4c2348e98831b) (ReplayFast.packedGroup 6 0x25cc0254043815a0c044184037806200240018069025200ac01b80432552016402bc7652abd010e00780ef0252010c31b918f09a64f5c34d868b0d26012c0298d4f077a093a025c1cd000a004400780ef03fa04a4015800d026e0f9447c8d4f05c64a22021c1cd000a004400780ef03fa04a4015800d0c7a15f4042861111f2170c2ad92f900ee480c12381cb00ad00de0048003005600dc3ad8058806f001400880ef03fa00c403481290056003401b8043039a18f42be80850c2223e42de855b0f52480c1038056808707f40188009000604a4015800d225a01642be8765110500de007855903fa00c40348129005600dc2018301091900de26986930d364f5c31b90fb001a1e8c2ef86110b1e1122018c00300d200340948025006e07f407780cb00620cc419e863d0096003c8c784d327ae1c3c02186af08960ec2025c03703fa032c0778003001a04a40128031067a18f48b183310122010caaf40318196012c01b80ef03fa00c4004800300d204a40158ce500860164a11875f1312562c31e916325ae557a065c0690c6e00dc31c800d0056000c00480d30c22098c2de855b00b21d7c10380ca81a718dc077802b0aae0c0405080590ebe1bf4065c41b020102ee2ae84ea814318e431b92c11061024602580310012000c03481290056475c05e82fd11120164a11875f0121012e01b80ef03fa00c40018069001a04a401281cd0fda02ec0f38219034a003c00b80990f5218f40258331083a0ec2025c5bf02f100de00480030056012c0348003001200dc050800d0252262406580d72372526c04d840305d20dfc0c740cb806e01a4001800901422624094802b05d622242ea8088814300ac3ad87470b8e022201bc00302520652018c003025200c40ca800d006255740028009000601a40948025005605fc696803700971d9400d403780562224175875b011100c6aae8005000e01a4094800d03fa03bc01b8031242a16fc2018043051218f40e69455094202f2021c30100d100c6018955d000601a40068129004a0cc402183010df5010eaae80050012000c0348129005600341d88301034a089c0258889017a01643af9228806f00c4aae8009000601a40068129004a00ac308801f06620c0448286fb07623f44113831d009602f40f1922880635574003800300d200340948025006207f40778037003e1c643d2833d08060c0412782890ef218f201bc0ef03fa003409480250b7a1724198833d0c7a134c8c7869b0d261c3c3d1840307020bc2018d55d0012000c034800d025200940158031006e062490a83850ba60224a11876505d500deaae80050012000c034800d006e0e0c90a4037825200ac0e986370b96156c04494230ebe1d9412582eb02de0b12018c003001a04a42644009801200c401b81ff059900de0048031059a000c00482cb006e00ac0068129004a122c018804325ca11043448069062e18cc18085f108b500de015800d02520094245806903ca014c01880430f520c049164031825200ac18b81fd255e15e40d74009800604a401580310e261d8c93982fb0386001c00493d70a3900260238005001200340948025005606540bf801f02ee0e0c1ea82b702a900c60158129000601a41808037252a00c4972403780d20c040158003001a04a48b880250e2a09ec13a845d047208ecac580a128864abc1d8876906b20b9401b40a184fa3edc0c68d9e806f01a4180800d000604a41d881fb017a557a001c129014200dc0658757078a032c3ab80a1006e03bc006802b00d204a40718003255252d410c87d300a5000e05080cb00d2003401583011146038c11d80d30c2a04a408481eb0005038e0658757014200dc0778069001a00ac45183010c2a04a4047926f29621f2c0f380038256000c0cb40cb814200dc0778069001a00ac45183010c2a04a401282eb27b21da412b8067286249bca5881e702be09e43bb824c8143003401580690252508c2c6403780d2003401588a3060218540948037007a0824220808f05961b1c38c8065055200043d781f8806f01a4006802b11460c0430a8129034e084405082cb006e023c0718273296a032a071c7a50f2a06f201bc02b001a01a418088a30c2a08440d3803701950286034800d00560c0445186150422069c05094b10197038c0a940a180560c0430a823b00ca0bac069842f052e176a034c06902c6032c031901880d301a400c812902c62d6c5c081b901420aec5a540a180560034094802502c62d6c5c08805037201f403480e10a5e0a8405080f9101a22d45d641b99706058e03180690372199c0b183fb001a04a4012802b0a5e094440280fc84a32f2417a8c0a837300340948025005601f429780c929fa1412034c0690197058c0654069900a036c0068129004a00ac0dc807d19d635fc15b8727259601a47978007096e2854131420992c2077e0fb84308373094405081df001a04a4012802b0a5e01f40dc803d0882124446c816704120feca50425181b600340948025005601f46ec88431afd077e06d802b0372077c0cbc1971d21077e006802b0252210c06d826d28461d7c12d82670572077c1048de91bce37746ed829d2b96378a104c12911b21d3420481630699077e15c81291bbe3af47608f4d11b2058c151411182520442065c0db0252018c00c824911b202f40ef87130196)) (q (ReplayFast.packedGroup 6 0x60c01681f1029601cc06a811d0286151c1d78415075600340d5805501524d4c12a80431239020e097805480ef0c8427e808080e70914255854100a901be84d904d0f92427a036c795099901ae82d87b9215901a62a1805d83fa13c431e402d816a00b49a483ab049250c4136808d2596147a025c3bf29a101060068542805b0ebc20a83af00820eac01681bf237602240e0804700964a4417f82770cfe047a025c6cb258a4684182822c805b087c1928041009606a40928089075601c401683a507ba3cb40e081bf017a0f04023815d0106027c17f80da80970ebc025405781360b5c1ff404b875644fc0e081bf020e01cc2308043043e0602021c3fd07120efc7964041805a0e9420a8041005a0e941fe8f2d077e09541c4402da692010417f83ab001a1d3c016812d1f7101069d483ab0f4900de0068342805b1e9400087950ad100ae32281d680531c4c22540218042050c011c00305f10086001800d0042009406a83b9001a008401280d50052000c0168ac509ea0472010c02b007e2e0c01080df00c656fc2aa83e10046059c80b8040805700fc1fd803700860b2c188802b0061010e06f8021000606ca020c0030f4a0a7c736403780422b8c01b803f8006037c1dc40378042000c59d87951142059459c873b029e2c6c23e95bf00c6155413292c30426059c35440319706326c4508c9c805b00340108a65004a00a42f08ac70a9a158ca858a9a804300840068ed700490086001802d07de0f7c18783fd004100b6070800307720b2c014800d06be40ea015d1a1186d00a600180b480430a7c2c440138982025405a84b30f9a3e42003c543000700ac0068129004a01f4001800705260084006802b0006001c004945b01c204a4009832f0fda079c0d2830104321ea4020802928461abc0184013801a00ac00180070012516c0098133026a18449fb803080270084006802b0006001c004945b01c2050c0e78129002610cc999820308aa44441e3840505421b64036802d076204fc19981f71b1a0b2c3d28582805b000c183800d005600243e9875f26a9004e070806b00260de447f4021801a00ac00180070012516c07081430532088c895823f065e101401f8021005a184409b803187620ccc6ca402d81c2073c058818480430a4c0014009819a00e421395c90445001e015800d000e1d8c010830112aa002400180ef040a1f82010c00706020084077802b000e1d8c0018143039e003401686110fc211241de8205282a161a016c021000e000c9fb81f701de0c2c3b18765001a04a4012802b0892112c160858527ea0ec402c95b306610086015800d0252009404a8007061604a40108847060e001a010c007025201746bc400f82865724047820100220cd2003c0070013031c00140078006050c0e78129005603bc003863d001208040878ce5005a003c0158058801303bc001802b039e001c006802100621d5c004895529c650cc01b92c100b100de0188007004200ac3ab800929c650cc006895521de0162004c003001a00ac0778143039e18f400480bb27ca4ccc05085c302fa08e435780af07060f0437a8160806303bc00181430056073c003863d0042003400480bb0ed200c499981c9041a0b942e184f9045100c6015800700421da4910800d01de000c0a181cf0c7a04a44aa94e3006215e402c4031887e0162010c02b01de000c0a181cf0c7a04a4007d4230ebe003400481430dfa106c00787bf0e220a2c3b040098ab60022007c143039e003499981010b8600262ab8610800f000c094802b001a001c04e87c70fae4f5c38787690012255420384be801304a400387d7013a4f5c3b4800301de00240a1800d0222003c6719330801f1f1c387809d27ae1f5c203848d0d5e09642258333089d001e0778003040a001c3af87e0800f00ac001814304023394094800f0ed2139c9eb8059000e4002007c0030056050c1008ce5053218dc07781cf02520034a058973231e1d4c280800f0d12023c22080588013000c20084130782050ca5c812904ba09ac20a800d00560024a11922f04b24eb406c895529c602749728045000610041358143039e003407785c32a2e1a7a004c0030802104c1e090c30252406c12e826b082a073c015800d001203bc672802100b22554a8b8257004e12342e140218006097413581cf025200ac01684e70fae1da2004c0bd0286073c012810d064a18ac0a783bb004200241ca84450be236b2010c955081e05cc28f40099af635e4239847f1aea0adc6b9400380d2549c01080310012000c015804480630084004800300d200ac00d802b229e1d94076402180860084006803701de07f4018800300d204a40158611065a1fd409d955d009500860068037004200c40048003025200ac8b18043065a015c02c8a15000e56e2025c3012abd010e0188009000601a4015858f008601643af8448806f008407781fd0062000c034800d0252009401581cd043200dc09b81270afa0c0404e8d2f07620ccc0454037804203bc0188069224200fc01b917f0132086c02940378062448401f8021001a00ac3088037039a03bc0fe80690c7a02142de8207018900de0e680ef03fa04a4015800d22be098c3498a1501721082010c0ef0062000c0348129005600340088005006e453c0378959008618442d5813b11f2008413185bb08ae) (q (ReplayFast.packedGroup 6 0x13fc48a8ca5053620dc41c882b2262028c15891c117a232849ef8347088e0b7c046805e813b0c646a28ca529d605146a14085982657546504047804e1f143dc802d02da0e641cd8411008d01ce321827f014a25fa023c02d02da13fc641874b0cbe087c8d08357008e31fa030c5030ee9009e3e787c50fa20784030824904ca009c961808480c300341c9809f004a0e6c030870100e6062c05892770dde000c3b993390eda02743ec87190f221e9401080ab2102357c846851901423b52055c02100061dcc99c876d013a1f6438c87910f4a02ac84d8d650a46028476c40ab8042145c28a80aa81634f4c19f813d02363c2a055c7190f4a000c3b9809d26721e443ec876d1dbe35ac050d25724fe23d406d40738006425485180210ee649dc99c86ef21421454842406181be000c03980a10106018483f40a180e61e9403180df0006003430891a1186a2ed405093d308920fa4583871f1fd602ac8478e650f7e05ac05f93088143162c93b92c30dde08aa04fc72d054a02763b9800326724b0c3b34069828a011a032c39903061f3c032833318ce037c212950b2342031422580030a7a202c62e86fd097641ba032c39b0f721f3c01f84ff08960cfc3ec80df03fe047408680010b7a1e7c105942b1a4218f202cc4050de23ac2023c4b10ee900ee0088543001213ec01c803b007a011c3f981c1074e247201dc00921b2112201cc011059600240288039007a011c00f85308073122c7d38fb705be09f45d2808f0292019478d40118012007430883c3003a184416580090b1600440578b8b092e40348d083e907a62cfc15384fe80230b2c0578b8b029201f42bb843b1b3500260048043007208ac28f801d0006016421d8011013a0342004c03b008608ac28f81fd080a52e400e80030a86470402c8009296212a41264043801e0bcc20a83a3007725dc01cc22b0a3e03bc00e8611001e0bcc00182cb013e106489d857b079201a2013c707008500460018ab4801f147c01d822b003a1844007830500b209a412f802717de163c01c80112b8a0734a324027845601641348279003a05b417f81fd0a1e061c01380d08137163c1324027804e400421d840529fd00e60fe801d17de00e42c7857d2b8a45fc1208484801f0164115801d0c2200ec00180a10012003c01c850f2342026c057c01d15690286115826904f200743088003087640340688051003a061c28791a1090a2fba04ec1491715026e27f8115164500ae158802b09fd01ce001800d088e01cc04e80250132077416588430616018c1f0821f0b620fc499f83ad0f4a05ec30884df015e16d437e84bb00021ed47344073813a026c2238003001a028403986110dfa0264057c14f083221cc04f40a18142026c35e9535088e000c1db809903ba018c2d840a1813603742c58099013f0994165409b8136125c010409b80063ebc223809a813b0264048409b800606a40068611029a162c3e082e681330b7c0104091ab7e0b2a045c12508790216001847c81074cdc75481ff020501de04a819e80e712e4091405da25a49ba024c6110169010e360854e803b012402181fd0296003423c869501be106c0f8805b0e2601cc8e186e7222a00b42a191c1094601740e783c9079e070c87d801c8087052c00684790dce106c054911501be01cc0d6804303e2056c0168077023a4b1418193530286225c1868005123a11ac20182d480ef00340a5804300ed01ce006814b009202a4000816902b60b42024c043029607c40ad800d009203bc0398083010a150c22c853f0d2a1a2402e805a810b334c69084831a35020e0a5854680e70124021814b00b2052c0f882fb03fa03bc006854319fe0fdc22584ef0c721b7a024c14b008607c40ad80550a8a0202021c1ab00830124020814326650106046804300920eac0208073010607f40f887a508a254949ce84a2810701cc1d5804325960eac00680a90f4a147c1d39431090206ea039c3ab2596020c136802d00e60b2a041c3ab259600b4165801500860034041921f28620fda041c1b507564b2c0f0827880830104021407380e60052021c02d07560b2c00680b503e2052c02184ab08c6021404180a91309021624f80b4810702d40a5822a808702d40f883ab0092010c06a80b5093e052c1ad800d0a12542411580b304da07a2039c02d07160b2a024c3ab011a01cc1d3831b00e60034046816900920e9c0dd851f25222372039c049005a0b2c04685348093023421a808d00e6020c07781b103e200b400680850f4a1c648db804900760c341f5868f0a361f7a042c08d010606d40f8802d0596003400080490b2a0c341298303071a021413c4083805a00340414073805a0234006849f00e608ac041c1690be901ce0f88043a43e0bb4224402d801a0eac016814b075e1054021807300ee09b418a407380860ebc20a802d02960eac04181ab04da01cc13c8575010b1e940f04073875e1054016808302960eac48486a306ca097c8778072810700b402183af02960eac006808300b224246728ea9071a0b1a041c02d075e10544d1814b001a11e488a826104aa01cc10f80da80e700b41d582ad26961a5407783af009607c400680b704ca092418493f500ba0d44090855e808700b40f8814b00860bec1244043805a07c4021891b236d010e021802d0296151c1d780828087) (ReplayFast.packedGroup 6 0x20e4898883b0ff20324001800d0cb600141a080111c8e0ac2008c00301920fec981883b0ff220e48988005068207fc038800d0e7601cc15883a7274202f43a680271c190016001801d016a14bc00681ff0596196c16f842b0a4e1f9431285b900e605141d38041037d000e0018011004203240024011800a000c0648ca0800b004400280271d1d004600281ff0286036c4a2801100364f14018401b8286036c02282e5000a006c01c4045802200140ff8143128a0e3401cc1ff0d6200440004031802207fc0a18945000a0b2c028835705a223f479a401183fe050c4a2955d01b600143d287190806004400d803123e62204a5e860d0dc64e8411688f711465424349863304860fa439c841727e900c60ff87a5028608e406d40118286036c0ff87a508060b9410e4003800a07fc1658795006200040088039000607fc3d28143267208bc56a877b060208e41c38945065614b48d14039802207fc1658795028600043d280050036036c40281db1d3900c60088021000607fc1658795000a050c314802707da018c76b8b4b170214cc15d904f16b61e9414b801b83fe050c18093d90d5e25140b8401182862e2a002c005007200440fe8031008a00c4008801b0286046453c40458286159c56e81ff05961e5400081430cb618a40e28643022e0b3c5c18b6907ce0cfc14b877f06963bec72285131de500c600881fd0bc2006c0a1800503fe0b2c3ca800124c201140a48165006207cc78c4045823202ba008c0b50036050c0ff82cb00060494012804500222e2a022c01b008a12cc024814303fe0b2c0bd838300021ed425e40458092006c0928025028600e400281ff0596011400f817b128a0e0c27080c10161012600d81250006050c01c800503fe126c022817b128a0dec1ba838309c203cc34486950c6a18a4184805b0556557a022c195027a00ee1a5833e803700140ff8611007656f49658545003500ee024800303fe00143088143059600ec13780a9008a005400f9352809307fc00280488073001401c94e50a4100e601c81fd271200140ff82cb028653949e993b722420ec448f948d27ea16ac8dc915124ee450488594d9009e227c85d82bd1309013e0ff82ef059500e61f68629276e00140ff82cb29ca4f4c48f93f525a616ac08281ec8023052402740058072015400280110006049421b8025022601e41c981ff0596050c32d81991715015600281ff028609bc96580b3007302d4008c00503fe050c0fe818b093e09a413788a3002208ac3b7925b234500160ff82cb0c5200140fe818b0072020c02a80a90132008424b8fa4807300e405b800503fa01d40c58055064209642c5855080eb062c0fe81ff00ea56f449583e90b16020201cd1a10761001605b81ff028602e404480b5000602fc01c807508b245848d080050762006ca3d892b048502fe05a8003011202e405b856103fe0b2c0a18125004a00045c591a102920ec400a850b1b160d7403a848f0da201ec7878f1512be08da044c0b503fe18a43188089266e1bbc24792770b2d02260ff80031d4a1e941be80b9016e050c0448039024a10e40ca925123424f4c1f4813905a60f041f591b92abe4ec418640b9816e07fc3148631016a000c05d80b925861b8c90585968177000c24c84fc817307fc00a82ca816f050c0ff817b070607fc4ba82ca8167000c01c40b18002187c3f785a303263bc2055c1ff028618c44d0817f094e132a009c0131f1d02861f3839f24fd027600682b08057009c98d8713017a1784158874d013a118c03e80a101562fb45a183d9228600ac41782f710222174383870b01fe03dc29282f30186309c9908ca481574cbc231931b03ee02ac6bb880306ca08aa055c1f7078635c424f824c81431584098958f1c1d02761588713017a055c0c5809d16862d144508b23043e2b9a04ec18b0e9a009c04e8bed228620bc457856519910276322818b02ae178408b81d9105220b441a88251182068404e80e9013e1534165821f28ba2eaa04fd1d10ae20ce427f409d83b220b4460882f115e191427486250bc2060c08b85710efe0cfc47d4093803a1842046c7950b65021e16d82d9227e396c1b981a31d39021624b82348053055c01440618cc205242f681170c8624bc1d980612ba61ecc04940738f4a0b1a034c52b06cd01960108ca080bf1e545d5405989de03bc0fe801d12ae0fd431e4047859600fe016816c8053107c03f4027804e00fc01381ff0052011c01ac02d00a20e641cd874b09fe087c8d091f916fa31fc6028667022e190c15f8035106e01645e1404780ca02bc1614029804e07fc0238065156a02bc0a88087044a2c8c1598b8b056232841fd88d3093a00a427f4047804e0e4c01693f707fa01449c9839b09fe4304179804715ce09248d08d53099e1c4c5d4807316ad011e0168051073613fc860839307fa4e4c3dc8047099e575459f4059a38220aca6682b0808f00b4028839b09fe430417987b91aa6133c15f95d5106e20ac5f480a507b20db40c880f4804f011c013805f015e016406f8c6719520e5c15784ff1716468443d8ca480bf0164023802711f9016601380470f8a1ee41c9805f113a32a432f91a1067e32943c3805911422e2a02ccca906c601640348b2280bf009c02380df0fa21f143dc839300a2054411282cb17160fec5918085013a)))) (q (q (ReplayFast.packedGroup 6 0x4c0068829105e22d445784e508520a443bf801b016e21c48d080aa80370014058817517d610b406184470cc6149a009c00500be021c03284c50c8a03dc05881c5059617b432e91a101de02ac0518377127220a405b8145116a4b6c06185270b52222a006c0a3299a0a040554005800a00340ea81ef003e008c09280130c4255748dc8087093a1c4c053801b030603ac09d8df1089603b2009c00d000a007c0118125010e127438980a703aa03246ec80130179008e00280c900463a5403880f6804701c40f78005001a075407c80870c42029c709401f80360034002807d0a0e021c06a80830036060c0f78005003e228c006807d0a0e021c06a807519a6008c6cf87b5000201642a940238036060c0f7801f114601f407f80811b461f94000401f803601f400280c91afe003400d807d000a141c04380d50106009c0068005003601f4283808701aa032403a8ceb1d1e007c13787b500024a6402c8196803f006c03e800501923a3c74c826f1afd006e00d8051003a01340068005013a127438983fb284a0f4c27b401b80a2007401f8005006e011c16f801b0912040c04087952115006e002801b016e0b7c2448037003a007c8778fa6803f001400e80c9074e464a00dc489000a125c06482150c4a2522006c00d0032001400f8087098a03e4072801b01d1007e00280c907f64d7c41d88652382067400d80e912d6023200dc00d005a01448fc953901560ed405c401581c24ed4041400d804e001433281c703de02440a88051002a02e407994fb106e20e441f88ab104a01dc9c4801b076a1c4c07c8087015613148d080b50c8200344e98d2a802b05440288005019219941fd935f107620f43fc8911002a007c00d849701fa0bcc06c802f0045006e0a8805107f2017c00d81dc805f4e2439193d307da073400280c90cca1cec06080390a52010446184c30f2a4fd420581dc804708e420193890e464f4c1f681ef0d5e431c17583cb050e43ec1c884930a221b8c26b8714803f0264002935f107620449c493d30d82032407c808701b602fc0678cd10e1602bc17986ae802b00148e0804f01f2021c0718282800b001400a801900c9006e45080b4802f053c0fb80d71b3900160028065004e00bc00b805f015a025403e81f5029200c200bc065002e0014075801a800b01940168017049209940118005005e0184052801e805f00b40174061804e045c0ec85f3105a018441283f901e301f40d04005804e07540b38025000a075405e81170be637dc07a8e4c80c3199c032803f105220d48ce90e500c2307ca9c8c78803700b401281d5049200140784017804e4704083802501ee004c1f5871300ca021c9a88645014e005c1fd80fb057e0bcc41b8839267e20ac43f801b1a0a1e5c0a3910c820f00b4032402b8aca22cc0db883303b100a60148292800b0014015409f800a027a01ac0050069041600288fc8207001427e4101800a12a207fc005222903e6002834881ef001415e405b800a016a07ac00509e50146002805081e700142b740f1800a08f2077c005113903b600283e28007000c4ab40eb80060d52074c0051189038e002894e81bb00142cd40db800a4de206cc005113d035e001886681a7000c16140d1800a5362066c0030afd032e0028230818f000c10740c580061762060c0050e9102fe0028738817300143a540b7800a319a05ac005194902ce0028b7c816300145c540af800a304a055c00509fd02a6001863c813300145e84097800a2d5a048c005164502360028b04811700145734089800a1d3a043c0050561020e001811c80eb000c086404f839a013a029c00300e9013e87380528013013c0044081800a02a203ad0ef23760802014c005005101ce00184ac80e3000c21e40638006022a02fc003042d016e06f830880ab00b4193404f83ee0742024c151123d01160a8948c80830fec26d403981be0a5a010c021174900c60108cca805f008456540238042332200fc02117d1006e0108c7c802f0084611401580422cfa009c0df1f75004600e82ae801b0fcc25a40058046000e00187ab000a07fc039400583fe18a400284190e26000c1f081dd0286008404890170b122664046849d099900160ff8977000a545c001400583fe25dc00b800503fa07fc001803f005a00640068011241204f434b89768023000c0ff802d028605ec1fe8328801b07f40ff8003007e00b40a1800d003e05ec0558697240d00360018415009607f40ff803f005a18a4318802f002621b443482530e4e00544c187a4800b07fc001803f028600140a4800d0022006c02f80008037051400181ff007e050c752801b01b60e8404b401b800607fc1fe801700960e1c0438414802f0e8c001401182862e92006c1ff12ed00160ff8977000600b40ff8143000a251400695870032354c296400d800600b40ff8143128a0ff431a899506d6354c1d18017063e09c429691a304a60bfc1c4800d051a0f841e8400d83fe1c6a002c0051e32362c008800d1e2100460a180f101d637eca848e7e801b000c1d18572800b02d40ff8003007e01f400c8079005a050c0c58697027a00140c88d5307460b2429689452b110016001802d03fe050c7798ee101d2251473d40038286000c0068b8b000a000c0068c1303fe0b2c2b58010800b0014008c003001a3282002c3fb2606) (ReplayFast.packedGroup 5 0xf6c1ce914b039e097420091e300ae039a001c00507f2060c1968157000e09ac2b385f30006557401d800880070014003826b0ace17cc1fc8183065a055c000813b00d203dc8dc95211d7e02ec00140098002009c7634003800a0ea418288d9094900060058009000e060c006830504d2094c00083fd0006461c1c683370996077c00793f504920d14065400f84ca001a001c0010306003412f80070032000c0ef879f00ba08cc13292d307c21442001c005000e00040048183001a0bfc136825304d20bcc04a84cb0a6e1c641c783cd001e00f498f844301ba0054001921f019a13bc84c4003800a002400a8007001a0bfc06e826904a600041e6826d012a01bc0018fb8802b001424b802080030014003800d00120bfc1368269002a000406e80890f6a01aa00ac0070012060c00680130032077c02e825f04d20994aa1804b06a100360c18009001a077c0098183001200340ef84cb000e0e8c1b492650306001c033825b011e00f402140138b120014036400d800e006400280090ace060c04a8079000e01741f0933f001a02cc01a86811fca02ac1ec83a912da088404b400d800a022a004c21f000f004c0068009029e001c041400d81d60026002800d001202c49e9938901be0b84014807f052644840d294e5012603441a780c7095e09ea004c0050012005456e8013039a037c0c19121276e0114a1695af02161fac26980a8802b00341708049008a44441114013802a003600480908017037c06340098012002c05a800d104620ac009400d8016002405a800d105a004e7f691c1010d00360028009016a045c2f9800b0162190c46091310026006c165801f020a00340cd8145002d007e11081cf07d6101418c8175124e02841428140803722e41a980b6802f001400580b1001202d408b85f30c86073c1f580170efe1f7487e8713010e029c0158064802f055c46080df0ae2152c05480c506ce114c1054013800a230443a8009016a045c2f9800b051e03bc05581a103360f5cab782cf0d021e0c14a807b06260cec0ac881919ad002e00280df001207540c18027016202d40808099039e190c2f9811703b20f647f2882d0c4601e403e88c1028a027c2a5854d01520b2c0ab93e106ce0fe40058453017602f410584a500660ef41e080e6801b025407840098012003403e80950306005c0328007003500260028183001a025403e8017059602c40e7801300ca006c0018053001215b407f808104de009c410401b85960b7c24b808525963e92009c183001a025403e8017059601f404a806505be1434165806505be370c99b94a4801b062c02f808700ca03dc32280a7098a)) (q (ReplayFast.packedGroup 3 0x40038075031601f41d180271b290026003821f004e001c00483a3000a159c00580031dd9002e0028007000609c415a40098d2e001a001c0030306002409e814f000e026c03a40098032001a001c0070032000c00480eb0006002c003839d030644b48c0826b0025002e001800901d6003c1a7800707b647b40018183225a002c006805b002649dc02a400d8006018c004400b800e47e400084e31aa60c141b04009801246840494003800a001c1ed800f069647b4001807d000247e401380dd011236d2004c07d012a00040038027075236ca001c0eb000e0f6c0c1912d000600248f68697229500260c1912d000e) (q (ReplayFast.packedGroup 1 0x142001c005016200fc000c007043e034c004800d000a034c00480030002001c03e8d85004e36541d4800b002607dc2b3400d82ae004a004c009029e) (ReplayFast.packedGroup 0 0xc00080df002100060028001004900160008073003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34217 : (runProg 6 (evenMask 217) (s34217,get4 s34217 0) p34217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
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
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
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
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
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
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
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
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h80 h84 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have good : Claims4 f s34217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7533,(R u1 Z3 1)⟩,⟨(R Z772 u80 80),(R Z4527 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2277,Z6923,Z2277,Z2277⟩⟩,⟨⟨(R u84 Z175 84),Z3578,Z7770,(R u84 Z175 84)⟩,⟨(R u93 Z1070 93),Z4956,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R Z5693 u48 48),Z1833,Z1833⟩,⟨(R u49 Z2490 49),Z7054,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u84 Z1234 84),(R Z5107 u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1966,Z6154,Z1966,Z1966⟩,⟨(R u84 Z2673 84),Z7209,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z564,Z4207,Z564,Z564⟩,⟨Z1395,(R Z5259 u32 32),Z1395,Z1395⟩,⟨Z2171,Z6741,Z2171,Z2171⟩,⟨Z2956,(R (R Z7429 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z7643,(R u65 Z34 65)⟩,⟨(R u84 Z920 84),Z4564,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5561 u48 48) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2303 45),Z6946,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z247,Z3649,Z7819,Z247⟩,⟨Z1113,(R Z4991 u32 32),Z1113,Z1113⟩,⟨Z1854,(R (R (R Z5728 u32 32) u56 56) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2518 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,⟨(R u93 Z1293 93),(R (R Z5143 u32 32) u48 48),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1995,(R (R Z6326 u16 16) u80 80),Z1995,Z1995⟩,⟨Z2764,(R (R Z7305 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z591 u16 16),(R Z4240 u56 56),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1442,(R Z5286 u103 103),Z1442,Z1442⟩,⟨Z2191,(R (R Z6788 u16 16) u80 80),Z2191,Z2191⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7447 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z7697,(R u65 Z67 65)⟩,⟨(R u84 Z971 84),(R (R Z4634 u56 56) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,Z5608,Z1761,Z1761⟩,⟨(R u45 Z2334 45),Z6975,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3710,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1148,(R Z5024 u48 48),Z1148,Z1148⟩,⟨Z1870,(R Z5797 u48 48),Z1870,Z1870⟩,⟨(R u113 Z2553 113),Z7113,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z510,Z4123,Z510,Z510⟩,⟨Z1341,(R Z5173 u48 48),Z1341,Z1341⟩,⟨(R (R Z2078 u72 72) u103 103),Z6450,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u63 Z2807 63),Z7380,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4378 u32 32),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5449 u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2220,Z6848,Z2220,Z2220⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7475 u16 16) u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7730,(R u1 Z104 1)⟩,⟨(R u84 Z1028 84),Z4911,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1817 u103 103),(R Z5656 u32 32),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2395 45),Z7003,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3763,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1191,Z5064,Z1191,Z1191⟩,⟨Z1943,Z6054,Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z544,(R Z4160 u103 103),Z544,Z544⟩,⟨Z1363,(R Z5227 u103 103),Z1363,Z1363⟩,⟨Z2136,Z6586,Z2136,Z2136⟩,⟨Z2879,(R (R Z7409 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z714,(R Z4451 u48 48),Z714,Z714⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5474,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2242,Z6891,Z2242,Z2242⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7502,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3361,Z7550,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4533 u32 32) u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u127 127),(R Z5533 u32 32),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2286,(R (R Z6933 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z182,Z3593,Z7779,Z182⟩,⟨(R u93 Z1083 93),(R Z4962 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R (R Z5709 u32 32) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2506 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1242,Z5117,Z1242,Z1242⟩,⟨Z1972,Z6194,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z7276,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z569,Z4215,Z569,Z569⟩,⟨Z1408,(R (R Z5263 u32 32) u48 48),Z1408,Z1408⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,⟨Z2982,(R (R Z7434 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,Z7654,(R u1 Z38 1)⟩,⟨(R u84 Z925 84),(R Z4576 u56 56),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1712,(R Z5573 u56 56),Z1712,Z1712⟩,⟨(R u109 Z2313 109),Z6953,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3671,Z7828,(R u8 Z263 8)⟩,⟨Z1119,(R Z5002 u32 32),Z1119,Z1119⟩,⟨Z1858,(R (R Z5739 u32 32) u56 56),Z1858,Z1858⟩,⟨(R u49 Z2524 49),Z7085,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z496,(R Z4080 u32 32),Z496,Z496⟩,⟨Z1315,Z5150,Z1315,Z1315⟩,⟨Z2001,(R (R Z6342 u16 16) u80 80),Z2001,Z2001⟩,⟨(R u126 Z2771 126),Z7310,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z599,(R Z4326 u32 32),Z599,Z599⟩,⟨(R u84 Z1450 84),(R Z5294 u56 56),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2204,Z6820,Z2204,Z2204⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7705,(R u65 Z71 65)⟩,⟨Z988,(R Z4654 u48 48),Z988,Z988⟩,⟨Z1770,(R Z5620 u48 48),Z1770,Z1770⟩,⟨(R u109 Z2357 109),Z6980,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3718,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1158,(R (R Z5031 u48 48) u103 103),Z1158,Z1158⟩,⟨(R u45 Z1885 45),(R (R Z5819 u56 56) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2557 113),Z7128,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨(R Z2082 u72 72),Z6466,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7395,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4390 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5456 u32 32) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2225,Z6854,Z2225,Z2225⟩,⟨(R u60 Z3067 60),(R (R Z7481 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,Z7738,(R u65 Z118 65)⟩,⟨(R u84 Z1032 84),(R Z4917 u56 56),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1821,Z5663,Z1821,Z1821⟩,⟨(R u109 Z2409 109),Z7010,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3794,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1196,Z5088,Z1196,Z1196⟩,⟨Z1948,Z6106,Z1948,Z1948⟩,⟨(R u113 Z2612 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,⟨Z1374,(R Z5236 u32 32),Z1374,Z1374⟩,⟨Z2151,Z6630,Z2151,Z2151⟩,⟨(R Z2888 u128 128),(R (R Z7415 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4475,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5484 u56 56) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2250 60),Z6897,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,Z7512,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7581,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4538 u32 32) u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5537 u32 32) u48 48),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2292 u124 124),(R (R Z6937 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z194,Z3613,Z7785,Z194⟩,⟨Z1096,(R Z4971 u103 103),Z1096,Z1096⟩,⟨Z1846,(R (R Z5713 u32 32) u56 56),Z1846,Z1846⟩,⟨(R u113 Z2510 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨(R u29 Z1255 29),Z5132,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,(R (R Z6294 u16 16) u80 80),Z1976,Z1976⟩,⟨(R Z2731 u125 125),(R (R Z7295 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z579,(R Z4222 u103 103),Z579,Z579⟩,⟨Z1412,Z5270,Z1412,Z1412⟩,⟨Z2179,(R (R Z6779 u16 16) u80 80),Z2179,Z2179⟩,⟨(R Z2996 u124 124),(R (R Z7438 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,Z7669,(R u1 Z43 1)⟩,⟨(R Z957 u20 20),Z4599,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,(R Z5594 u56 56),Z1735,Z1735⟩,⟨(R u109 Z2318 109),Z6960,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,Z3677,Z290,Z290⟩,⟨Z1137,(R Z5006 u32 32),Z1137,Z1137⟩,⟨Z1862,(R Z5757 u56 56),Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z7091,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,(R Z4092 u103 103),Z501,Z501⟩,⟨Z1323,Z5158,Z1323,Z1323⟩,⟨Z2031,Z6366,Z2031,Z2031⟩,⟨Z2776,Z7318,Z2776,Z2776⟩⟩,⟨⟨Z606,Z4334,Z606,Z606⟩,⟨(R Z1462 u124 124),(R Z5423 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2210,Z6830,Z2210,Z2210⟩,⟨(R u60 Z3055 60),(R (R Z7463 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,Z7712,(R u1 Z90 1)⟩,⟨(R u84 Z1020 84),(R Z4675 u48 48),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1789,(R (R Z5628 u56 56) u103 103),Z1789,Z1789⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6992,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z340,Z3724,Z340,Z340⟩,⟨Z1169,(R Z5042 u48 48),Z1169,Z1169⟩,⟨(R u109 Z1917 109),(R (R Z5843 u48 48) u56 56),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2577 49),Z7135,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z529,(R Z4148 u32 32),Z529,Z529⟩,⟨Z1354,(R Z5214 u103 103),Z1354,Z1354⟩,⟨(R u45 Z2090 45),Z6534,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7401 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4406 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5460 u32 32) u56 56),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2233,Z6863,Z2233,Z2233⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7490,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,Z7745,(R u65 Z128 65)⟩,⟨(R u84 Z1036 84),Z4927,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1825,(R Z5668 u56 56),Z1825,Z1825⟩,⟨Z2466,Z7017,Z2466,Z2466⟩⟩,⟨⟨(R u8 Z369 8),Z3813,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1200,Z5092,Z1200,Z1200⟩,⟨Z1953,Z6118,Z1953,Z1953⟩,⟨(R u113 Z2616 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z555,(R Z4175 u56 56),Z555,Z555⟩,⟨Z1383,(R Z5243 u56 56),Z1383,Z1383⟩,⟨Z2159,(R (R Z6716 u16 16) u80 80),Z2159,Z2159⟩,⟨(R Z2916 u61 61),(R (R Z7420 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4513 u32 32),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),Z5509,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2257,(R (R Z6902 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3325,Z7517,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3422,Z7614,(R u65 Z29 65)⟩,⟨Z900,Z4556,Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5547 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2298 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,Z7799,(R u65 Z227 65)⟩,⟨Z1106,Z4981,Z1106,Z1106⟩,⟨Z1850,(R (R Z5721 u32 32) u56 56),Z1850,Z1850⟩,⟨(R u113 Z2514 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z475,Z4056,Z475,Z475⟩,⟨(R u93 Z1281 93),(R Z5139 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1987,(R (R Z6309 u16 16) u80 80),Z1987,Z1987⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7299 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4232,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1423 60),Z5279,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2184,(R (R Z6784 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u60 Z3009 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z7689,(R u65 Z63 65)⟩,⟨(R u84 Z967 84),(R Z4624 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1753,(R Z5601 u32 32),Z1753,Z1753⟩,⟨(R u109 Z2324 109),Z6965,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3684,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1144,Z5014,Z1144,Z1144⟩,⟨Z1866,(R Z5770 u56 56),Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z7100,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z506,(R Z4103 u48 48),Z506,Z506⟩,⟨Z1330,(R Z5165 u103 103),Z1330,Z1330⟩,⟨Z2067,Z6402,Z2067,Z2067⟩,⟨Z2783,Z7367,Z2783,Z2783⟩⟩,⟨⟨(R Z613 u80 80),(R Z4354 u56 56),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5438 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2215,Z6839,Z2215,Z2215⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z7470 u16 16) u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,Z7716,(R u1 Z100 1)⟩,⟨(R u84 Z1024 84),(R (R Z4696 u48 48) u56 56),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1812 u103 103),(R (R Z5643 u48 48) u56 56),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6996,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3738,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1180,Z5059,Z1180,Z1180⟩,⟨Z1928,Z5994,Z1928,Z1928⟩,⟨(R u49 Z2588 49),Z7146,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z538,Z4154,Z538,Z538⟩,⟨Z1358,Z5222,Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z6562,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2870,(R (R Z7405 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z693 u16 16),Z4431,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),Z5467,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2238,(R (R Z6886 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u126 Z3202 126),Z7495,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z7756,Z141⟩,⟨(R u84 Z1040 84),(R Z4933 u56 56),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1829,(R Z5681 u103 103),Z1829,Z1829⟩,⟨(R (R Z2484 u80 80) u128 128),Z7028,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z376 8),Z3841,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u84 Z1228 84),Z5096,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1961,Z6134,Z1961,Z1961⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7197 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z560,Z4199,Z560,Z560⟩,⟨Z1391,Z5252,Z1391,Z1391⟩,⟨Z2164,Z6724,Z2164,Z2164⟩,⟨(R u113 Z2933 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z750,(R Z4519 u32 32),Z750,Z750⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5516 u48 48),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2270,Z6915,Z2270,Z2270⟩,⟨Z3335,Z7522,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7546,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R Z4528 u32 32),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5527 u48 48),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2279,Z6924,Z2279,Z2279⟩⟩,⟨⟨Z176,Z3579,Z7773,Z176⟩,⟨(R u93 Z1076 93),Z4957,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R Z5694 u56 56),Z1834,Z1834⟩,⟨(R u49 Z2494 49),Z7056,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1236,(R Z5110 u48 48),Z1236,Z1236⟩,⟨Z1969,(R (R Z6174 u16 16) u80 80),Z1969,Z1969⟩,⟨(R Z2675 u124 124),Z7241,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z565,Z4208,Z565,Z565⟩,⟨Z1396,(R (R Z5260 u32 32) u103 103),Z1396,Z1396⟩,⟨Z2172,Z6748,Z2172,Z2172⟩,⟨(R u60 Z2962 60),(R (R Z7430 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z7645,Z35⟩,⟨(R u84 Z921 84),Z4567,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5562 u56 56) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2305 45),Z6948,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u8 Z259 8),Z3651,Z7820,(R u8 Z259 8)⟩,⟨Z1114,Z4996,Z1114,Z1114⟩,⟨Z1855,(R (R Z5733 u32 32) u48 48),Z1855,Z1855⟩,⟨(R u113 Z2519 113),Z7082,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z4076,Z489,Z489⟩,⟨Z1304,(R (R Z5144 u32 32) u56 56),Z1304,Z1304⟩,⟨Z1996,(R (R Z6334 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u126 Z2768 126),Z7307,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z593,Z4314,Z593,Z593⟩,⟨(R u84 Z1444 84),(R (R Z5287 u48 48) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2197,(R (R Z6789 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7451 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z7699,(R u65 Z68 65)⟩,⟨Z979,(R (R Z4635 u56 56) u103 103),Z979,Z979⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨(R u45 Z2336 45),Z6976,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z300,Z3712,Z300,Z300⟩,⟨Z1149,(R Z5025 u56 56),Z1149,Z1149⟩,⟨Z1871,(R Z5798 u56 56),Z1871,Z1871⟩,⟨(R u113 Z2554 113),Z7114,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z511,Z4130,Z511,Z511⟩,⟨Z1343,(R Z5174 u56 56),Z1343,Z1343⟩,⟨(R (R Z2079 u72 72) u103 103),Z6454,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2810 u56 56),Z7381,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z618,(R Z4379 u32 32),Z618,Z618⟩,⟨(R u93 Z1487 93),(R Z5450 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2222,Z6849,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z7476 u16 16) u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,Z7733,(R u65 Z115 65)⟩,⟨(R u84 Z1029 84),Z4912,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,(R Z5657 u32 32),Z1818,Z1818⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7004,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R u8 Z356 8),Z3765,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1192,(R Z5065 u103 103),Z1192,Z1192⟩,⟨Z1945,Z6081,Z1945,Z1945⟩,⟨(R u113 Z2603 113),Z7177,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z545,Z4162,Z545,Z545⟩,⟨Z1365,Z5228,Z1365,Z1365⟩,⟨Z2144,Z6602,Z2144,Z2144⟩,⟨Z2882,(R (R Z7411 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z715,(R Z4452 u48 48),Z715,Z715⟩,⟨(R u93 Z1531 93),Z5475,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2244,Z6892,Z2244,Z2244⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7503,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3366,Z7555,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4534 u32 32) u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1637,(R (R Z5534 u32 32) u103 103),Z1637,Z1637⟩,⟨(R Z2289 u124 124),(R (R Z6934 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u84 Z183 84),Z3594,Z7780,(R u84 Z183 84)⟩,⟨(R u93 Z1088 93),Z4967,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1838,(R Z5710 u32 32),Z1838,Z1838⟩,⟨(R u113 Z2507 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1245 84),(R Z5122 u48 48),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1973,Z6202,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z7280,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z573,Z4216,Z573,Z573⟩,⟨Z1409,(R (R Z5264 u32 32) u56 56),Z1409,Z1409⟩,⟨Z2176,(R (R Z6764 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R (R Z7435 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,Z7660,(R u1 Z39 1)⟩,⟨Z927,(R Z4591 u103 103),Z927,Z927⟩,⟨Z1723,(R (R Z5577 u48 48) u56 56),Z1723,Z1723⟩,⟨(R u109 Z2314 109),Z6954,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z267,Z3672,Z7830,Z267⟩,⟨Z1125,(R Z5003 u32 32),Z1125,Z1125⟩,⟨Z1859,(R (R (R Z5743 u32 32) u48 48) u56 56),Z1859,Z1859⟩,⟨(R u49 Z2525 49),Z7086,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,⟨Z1318,(R Z5152 u48 48),Z1318,Z1318⟩,⟨Z2002,Z6354,Z2002,Z2002⟩,⟨Z2773,Z7311,Z2773,Z2773⟩⟩,⟨⟨Z600,(R Z4327 u32 32),Z600,Z600⟩,⟨Z1451,(R Z5299 u56 56),Z1451,Z1451⟩,⟨Z2205,Z6821,Z2205,Z2205⟩,⟨(R Z3051 u127 127),(R (R Z7457 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3496,Z7706,Z87⟩,⟨(R u84 Z1017 84),(R Z4655 u48 48),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1774,(R Z5621 u56 56),Z1774,Z1774⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6982,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u8 Z310 8),Z3719,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1161,(R (R Z5032 u56 56) u103 103),Z1161,Z1161⟩,⟨(R u45 Z1886 45),(R (R Z5824 u56 56) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2558 113),Z7129,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,⟨Z1349,(R Z5211 u32 32),Z1349,Z1349⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R Z2835 u127 127),(R (R Z7398 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4399,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5457 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2229,Z6856,Z2229,Z2229⟩,⟨(R u60 Z3068 60),(R (R Z7484 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,Z7739,(R u65 Z125 65)⟩,⟨(R u84 Z1033 84),Z4922,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1822,(R Z5664 u103 103),Z1822,Z1822⟩,⟨(R u109 Z2412 109),Z7012,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3799,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1197,Z5089,Z1197,Z1197⟩,⟨Z1949,(R (R Z6110 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z550,(R Z4171 u48 48),Z550,Z550⟩,⟨Z1377,Z5237,Z1377,Z1377⟩,⟨Z2154,Z6658,Z2154,Z2154⟩,⟨(R Z2890 u128 128),(R (R Z7416 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4492,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5489 u48 48),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2251,Z6898,Z2251,Z2251⟩,⟨Z3318,Z7513,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7590,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4539 u32 32) u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5538 u32 32) u56 56),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2293 u124 124),(R (R Z6938 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z218,Z3620,Z7794,Z218⟩,⟨Z1099,(R Z4974 u48 48),Z1099,Z1099⟩,⟨Z1847,(R (R Z5717 u32 32) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2511 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z4051,Z459,Z459⟩,⟨(R u29 Z1260 29),(R Z5133 u48 48),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1980,(R (R Z6298 u16 16) u80 80),Z1980,Z1980⟩,⟨Z2734,(R (R Z7296 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z580,(R Z4223 u103 103),Z580,Z580⟩,⟨Z1413,(R Z5273 u56 56),Z1413,Z1413⟩,⟨Z2180,(R (R Z6781 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2999,(R (R Z7439 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z7670,(R u1 Z44 1)⟩,⟨(R Z958 u20 20),(R Z4603 u48 48),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,(R Z5598 u32 32),Z1736,Z1736⟩,⟨(R u109 Z2319 109),Z6961,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z291,Z3679,Z291,Z291⟩,⟨Z1140,(R (R Z5007 u32 32) u48 48),Z1140,Z1140⟩,⟨Z1863,(R Z5762 u103 103),Z1863,Z1863⟩,⟨(R u49 Z2530 49),Z7092,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z4095,Z502,Z502⟩,⟨Z1327,Z5159,Z1327,Z1327⟩,⟨(R u8 Z2034 8),Z6374,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u126 Z2777 126),Z7346,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z607,Z4347,Z607,Z607⟩,⟨(R u29 Z1468 29),(R Z5426 u48 48),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2211,Z6832,Z2211,Z2211⟩,⟨(R u60 Z3056 60),(R (R Z7464 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7713,(R u1 Z91 1)⟩,⟨(R u84 Z1021 84),(R Z4679 u56 56),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1799,(R Z5633 u48 48),Z1799,Z1799⟩,⟨(R u109 Z2362 109),Z6993,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z343,Z3733,Z343,Z343⟩,⟨Z1172,(R Z5043 u56 56),Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R (R Z5970 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2578 49),Z7138,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z530,Z4150,Z530,Z530⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨(R u45 Z2095 45),Z6538,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7402 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4408 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z5464,Z1500,Z1500⟩,⟨Z2235,Z6867,Z2235,Z2235⟩,⟨(R u60 Z3072 60),Z7491,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z7748,(R u65 Z129 65)⟩,⟨(R u84 Z1037 84),Z4928,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1826,Z5674,Z1826,Z1826⟩,⟨Z2472,Z7018,Z2472,Z2472⟩⟩,⟨⟨(R u8 Z372 8),Z3823,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1201,Z5093,Z1201,Z1201⟩,⟨Z1954,Z6122,Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z556,Z4194,Z556,Z556⟩,⟨Z1388,(R Z5247 u32 32),Z1388,Z1388⟩,⟨Z2160,Z6721,Z2160,Z2160⟩,⟨(R u113 Z2921 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4515 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5510 u32 32),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2258 60),Z6905,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3327,Z7518,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3424,Z7634,(R u65 Z30 65)⟩,⟨(R Z905 u20 20),(R Z4559 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2299 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7804,(R u65 Z232 65)⟩,⟨Z1107,(R Z4983 u103 103),Z1107,Z1107⟩,⟨Z1851,(R (R Z5725 u32 32) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2515 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z478,Z4062,Z478,Z478⟩,⟨(R u93 Z1286 93),(R (R Z5140 u32 32) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1989,(R (R Z6310 u16 16) u80 80),Z1989,Z1989⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7300 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4235 u48 48),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1429 60),(R Z5280 u48 48),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2185,(R (R Z6785 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u63 Z3018 63),(R (R Z7444 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7690,(R u65 Z64 65)⟩,⟨(R u84 Z968 84),(R Z4627 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1755,(R Z5602 u32 32),Z1755,Z1755⟩,⟨(R u109 Z2326 109),Z6966,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3688,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1145,Z5015,Z1145,Z1145⟩,⟨Z1867,(R Z5775 u56 56),Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z7107,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z507,(R Z4104 u48 48),Z507,Z507⟩,⟨Z1333,(R Z5166 u103 103),Z1333,Z1333⟩,⟨Z2068,Z6414,Z2068,Z2068⟩,⟨Z2787,Z7368,Z2787,Z2787⟩⟩,⟨⟨(R Z614 u80 80),(R Z4355 u56 56),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5439 u56 56),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2217,Z6840,Z2217,Z2217⟩,⟨(R u60 Z3060 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3530,Z7719,(R u1 Z101 1)⟩,⟨(R u84 Z1025 84),Z4906,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1813 u103 103),(R Z5653 u32 32),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2382,Z6999,Z2382,Z2382⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3739,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1181,Z5060,Z1181,Z1181⟩,⟨Z1936,Z5998,Z1936,Z1936⟩,⟨(R u49 Z2589 49),Z7150,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z539,Z4155,Z539,Z539⟩,⟨Z1359,(R Z5224 u32 32),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6570,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,(R (R Z7406 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z694 u16 16),Z4432,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5468 u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2239,Z6887,Z2239,Z2239⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7498,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3572,Z7757,(R u8 Z146 8)⟩,⟨(R u84 Z1041 84),Z4952,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1830,(R (R Z5682 u48 48) u103 103),Z1830,Z1830⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7038 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3854,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1229,(R Z5097 u48 48),Z1229,Z1229⟩,⟨Z1962,Z6138,Z1962,Z1962⟩,⟨Z2660,(R (R Z7198 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z561,Z4202,Z561,Z561⟩,⟨Z1392,(R Z5253 u48 48),Z1392,Z1392⟩,⟨Z2165,Z6725,Z2165,Z2165⟩,⟨(R u113 Z2934 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z767,(R Z4520 u32 32),Z767,Z767⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5517 u56 56),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2272,(R (R Z6917 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3337,Z7524,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7547,(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R Z4531 u32 32),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5528 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2281,Z6925,Z2281,Z2281⟩⟩,⟨⟨(R u84 Z177 84),Z3589,Z7776,(R u84 Z177 84)⟩,⟨(R u93 Z1077 93),(R Z4958 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R (R Z5698 u48 48) u56 56),Z1835,Z1835⟩,⟨(R u49 Z2495 49),Z7060,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,⟨(R u84 Z1238 84),(R Z5111 u56 56),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1970,Z6178,Z1970,Z1970⟩,⟨(R u49 Z2682 49),Z7259,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z567,(R Z4211 u32 32),Z567,Z567⟩,⟨Z1406,(R Z5261 u32 32),Z1406,Z1406⟩,⟨Z2173,(R (R Z6749 u16 16) u80 80),Z2173,Z2173⟩,⟨(R u126 Z2978 126),(R (R Z7431 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z7646,(R u1 Z36 1)⟩,⟨(R u84 Z922 84),Z4568,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5567 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2306 45),Z6949,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3653,Z7821,(R u8 Z261 8)⟩,⟨Z1116,(R Z4997 u48 48),Z1116,Z1116⟩,⟨Z1856,(R (R Z5734 u32 32) u56 56),Z1856,Z1856⟩,⟨(R u113 Z2521 113),Z7083,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z491,(R Z4078 u32 32),Z491,Z491⟩,⟨Z1307,Z5148,Z1307,Z1307⟩,⟨Z1998,(R (R Z6338 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u126 Z2769 126),Z7308,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z594,Z4318,Z594,Z594⟩,⟨Z1445,(R (R Z5288 u56 56) u103 103),Z1445,Z1445⟩,⟨Z2198,(R (R Z6791 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7453 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7700,(R u65 Z69 65)⟩,⟨Z980,(R (R Z4636 u56 56) u103 103),Z980,Z980⟩,⟨Z1763,(R Z5612 u48 48),Z1763,Z1763⟩,⟨(R u45 Z2338 45),Z6977,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z303 8),Z3715,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1154,(R Z5029 u103 103),Z1154,Z1154⟩,⟨(R u45 Z1873 45),(R Z5803 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),Z7116,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨Z1345,(R Z5179 u56 56),Z1345,Z1345⟩,⟨(R (R Z2080 u72 72) u103 103),Z6458,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2817,Z7386,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4386,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5454 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2223,Z6850,Z2223,Z2223⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z7477 u16 16) u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7734,(R u65 Z116 65)⟩,⟨(R u84 Z1030 84),(R Z4913 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1819,(R (R Z5658 u32 32) u48 48),Z1819,Z1819⟩,⟨(R u45 Z2397 45),Z7006,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3773,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1193,(R Z5068 u48 48),Z1193,Z1193⟩,⟨Z1946,Z6090,Z1946,Z1946⟩,⟨(R u113 Z2604 113),Z7181,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,⟨Z1368,(R Z5230 u48 48),Z1368,Z1368⟩,⟨Z2145,Z6606,Z2145,Z2145⟩,⟨Z2885,(R (R Z7412 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z718 u80 80),(R Z4470 u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5476 u48 48),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u60 Z2245 60),Z6894,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7505,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,Z7571,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4535 u32 32) u48 48),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1653 u80 80),(R Z5535 u32 32),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2290,(R (R Z6935 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u84 Z187 84),Z3595,Z7783,(R u84 Z187 84)⟩,⟨Z1091,(R Z4968 u32 32),Z1091,Z1091⟩,⟨Z1840,(R Z5711 u32 32),Z1840,Z1840⟩,⟨(R u113 Z2508 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1251 u72 72),(R Z5123 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1974,(R (R Z6234 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z574,Z4218,Z574,Z574⟩,⟨Z1410,Z5268,Z1410,Z1410⟩,⟨Z2177,Z6768,Z2177,Z2177⟩,⟨(R u126 Z2990 126),(R (R Z7436 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,Z7667,(R u1 Z41 1)⟩,⟨Z934,(R Z4592 u103 103),Z934,Z934⟩,⟨Z1729,(R Z5587 u32 32),Z1729,Z1729⟩,⟨(R u109 Z2315 109),Z6956,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z281,Z3674,Z7838,Z281⟩,⟨Z1131,(R (R Z5004 u32 32) u103 103),Z1131,Z1131⟩,⟨Z1860,Z5754,Z1860,Z1860⟩,⟨(R u49 Z2526 49),Z7088,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z498,Z4084,Z498,Z498⟩,⟨Z1321,(R Z5153 u56 56),Z1321,Z1321⟩,⟨Z2003,Z6358,Z2003,Z2003⟩,⟨(R u126 Z2774 126),Z7313,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z601,Z4331,Z601,Z601⟩,⟨(R u84 Z1453 84),(R (R Z5303 u48 48) u56 56),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z7459 u16 16) u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7708,Z88⟩,⟨(R u84 Z1018 84),(R Z4656 u48 48),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1787,(R Z5625 u103 103),Z1787,Z1787⟩,⟨(R u109 Z2359 109),Z6985,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z316,Z3721,Z316,Z316⟩,⟨Z1165,(R Z5037 u48 48),Z1165,Z1165⟩,⟨(R u109 Z1905 109),(R Z5838 u48 48),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2574,Z7130,Z2574,Z2574⟩⟩,⟨⟨Z524,(R Z4146 u32 32),Z524,Z524⟩,⟨Z1350,Z5212,Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z6478,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),(R (R Z7399 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4403 u48 48),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5458 u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2230,Z6857,Z2230,Z2230⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7486 u16 16) u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,Z7741,(R u65 Z126 65)⟩,⟨(R u84 Z1034 84),Z4923,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1823,Z5666,Z1823,Z1823⟩,⟨(R u109 Z2421 109),Z7014,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3800,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1198,Z5090,Z1198,Z1198⟩,⟨Z1950,Z6113,Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z551,(R Z4172 u48 48),Z551,Z551⟩,⟨Z1380,(R Z5239 u103 103),Z1380,Z1380⟩,⟨Z2157,Z6714,Z2157,Z2157⟩,⟨(R Z2891 u128 128),(R (R Z7417 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z722,(R Z4496 u48 48),Z722,Z722⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5490 u56 56),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u60 Z2252 60),Z6899,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,Z7515,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,Z7605,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4540 u32 32) u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5542,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2294 u124 124),(R (R Z6939 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,Z7797,(R u65 Z221 65)⟩,⟨Z1101,(R Z4975 u56 56),Z1101,Z1101⟩,⟨Z1848,(R Z5719 u32 32),Z1848,Z1848⟩,⟨(R u113 Z2512 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z471,Z4054,Z471,Z471⟩,⟨(R u29 Z1261 29),(R Z5134 u56 56),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1983,(R (R Z6302 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2744,(R (R Z7297 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z581,(R Z4224 u103 103),Z581,Z581⟩,⟨Z1416,(R Z5277 u103 103),Z1416,Z1416⟩,⟨Z2182,(R (R Z6782 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7440 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7671,(R u1 Z45 1)⟩,⟨(R Z959 u20 20),(R Z4607 u56 56),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1737,(R Z5599 u32 32),Z1737,Z1737⟩,⟨(R u109 Z2321 109),Z6962,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z293,Z3680,Z293,Z293⟩,⟨Z1142,(R (R Z5008 u32 32) u56 56),Z1142,Z1142⟩,⟨Z1864,(R (R Z5763 u48 48) u103 103),Z1864,Z1864⟩,⟨(R u49 Z2531 49),Z7093,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,Z4099,Z503,Z503⟩,⟨Z1328,(R Z5160 u48 48),Z1328,Z1328⟩,⟨(R u8 Z2037 8),Z6386,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u126 Z2778 126),Z7351,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z611,(R Z4351 u48 48),Z611,Z611⟩,⟨(R u29 Z1469 29),(R Z5432 u32 32),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2212,Z6835,Z2212,Z2212⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R Z7466 u16 16) u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7714,(R u1 Z92 1)⟩,⟨(R u84 Z1022 84),(R (R Z4694 u48 48) u56 56),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1800,(R Z5634 u56 56),Z1800,Z1800⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6994,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z347 u72 72),Z3735,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1175,(R (R Z5047 u48 48) u56 56),Z1175,Z1175⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨(R u49 Z2579 49),Z7139,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z531,Z4151,Z531,Z531⟩,⟨Z1356,(R Z5217 u48 48),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z6542,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2867,(R (R Z7403 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z671,(R Z4426 u32 32),Z671,Z671⟩,⟨(R u29 Z1505 29),(R Z5465 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2236,Z6871,Z2236,Z2236⟩,⟨(R u60 Z3076 60),Z7492,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7750,(R u65 Z130 65)⟩,⟨(R u84 Z1038 84),(R Z4929 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1827,(R Z5675 u48 48),Z1827,Z1827⟩,⟨(R Z2482 u128 128),Z7019,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3825,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u8 Z1204 8),(R Z5094 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1956,Z6126,Z1956,Z1956⟩,⟨Z2626,(R (R Z7195 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z557,Z4195,Z557,Z557⟩,⟨Z1389,Z5249,Z1389,Z1389⟩,⟨Z2161,Z6722,Z2161,Z2161⟩,⟨(R u113 Z2927 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4516 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5513 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u60 Z2262 60),Z6907,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3328,Z7519,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,Z7636,(R u65 Z31 65)⟩,⟨(R Z906 u20 20),(R Z4560 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5554 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2301 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,Z7805,(R u65 Z233 65)⟩,⟨Z1108,(R Z4986 u48 48),Z1108,Z1108⟩,⟨Z1852,(R (R Z5726 u32 32) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2516 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z483,Z4065,Z483,Z483⟩,⟨(R u93 Z1287 93),(R Z5141 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1990,(R (R Z6314 u16 16) u80 80),Z1990,Z1990⟩,⟨(R Z2757 u56 56),(R (R Z7301 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z589,(R Z4238 u56 56),Z589,Z589⟩,⟨Z1440,(R Z5281 u56 56),Z1440,Z1440⟩,⟨Z2187,(R (R Z6786 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3041,(R (R Z7445 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7691,(R u65 Z65 65)⟩,⟨(R u84 Z969 84),(R Z4628 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1759,(R (R Z5603 u32 32) u48 48),Z1759,Z1759⟩,⟨(R (R u109 Z2328 109) u125 125),Z6972,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z297 u72 72),Z3707,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1146,(R Z5017 u56 56),Z1146,Z1146⟩,⟨Z1868,(R Z5789 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2551 113),Z7108,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z508,(R Z4107 u56 56),Z508,Z508⟩,⟨Z1336,(R (R Z5167 u48 48) u103 103),Z1336,Z1336⟩,⟨Z2070,Z6418,Z2070,Z2070⟩,⟨(R u63 Z2802 63),Z7375,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z615,Z4370,Z615,Z615⟩,⟨(R u93 Z1484 93),Z5444,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2218,Z6841,Z2218,Z2218⟩,⟨(R u60 Z3061 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,Z7720,(R u1 Z102 1)⟩,⟨(R u84 Z1026 84),Z4907,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1814 u103 103),(R Z5654 u32 32),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2393 45),Z7001,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3741,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1184,(R Z5062 u32 32),Z1184,Z1184⟩,⟨Z1937,Z6033,Z1937,Z1937⟩,⟨(R u49 Z2590 49),Z7152,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z541,(R Z4158 u103 103),Z541,Z541⟩,⟨Z1360,Z5225,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6574,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2876,(R (R Z7407 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z695 u16 16),(R Z4438 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5469 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2240,Z6888,Z2240,Z2240⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7499,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3574,Z7764,(R u8 Z159 8)⟩,⟨Z1042,Z4954,Z1042,Z1042⟩,⟨Z1831,(R (R Z5683 u56 56) u103 103),Z1831,Z1831⟩,⟨(R (R Z2486 u80 80) u128 128),Z7039,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3860,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1231,(R Z5098 u56 56),Z1231,Z1231⟩,⟨Z1963,Z6142,Z1963,Z1963⟩,⟨(R u84 Z2661 84),(R (R Z7199 u16 16) u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z562,Z4203,Z562,Z562⟩,⟨Z1393,(R Z5254 u56 56),Z1393,Z1393⟩,⟨Z2166,Z6729,Z2166,Z2166⟩,⟨(R Z2942 u125 125),(R (R Z7427 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z768,(R (R Z4523 u32 32) u103 103),Z768,Z768⟩,⟨(R u93 Z1580 93),Z5522,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2273,Z6920,Z2273,Z2273⟩,⟨Z3339,Z7525,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7548,(R u65 Z20 65)⟩,⟨Z776,(R Z4532 u32 32),Z776,Z776⟩,⟨(R u93 Z1593 93),(R Z5532 u32 32),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2283,(R (R Z6932 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R u84 Z181 84),Z3591,Z7777,(R u84 Z181 84)⟩,⟨(R u93 Z1082 93),(R Z4961 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R Z5708 u32 32),Z1836,Z1836⟩,⟨(R u49 Z2505 49),Z7066,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1240 84),(R Z5116 u32 32),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1971,Z6186,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z7275,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z568,Z4213,Z568,Z568⟩,⟨Z1407,(R Z5262 u32 32),Z1407,Z1407⟩,⟨Z2174,Z6753,Z2174,Z2174⟩,⟨(R u126 Z2979 126),(R (R Z7432 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,Z7653,(R u1 Z37 1)⟩,⟨(R u84 Z923 84),(R Z4575 u56 56),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5568 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6952,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u8 Z262 8),Z3656,Z7823,(R u8 Z262 8)⟩,⟨Z1117,(R Z4998 u56 56),Z1117,Z1117⟩,⟨Z1857,(R (R Z5738 u32 32) u48 48),Z1857,Z1857⟩,⟨(R u49 Z2523 49),Z7084,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z492,(R Z4079 u32 32),Z492,Z492⟩,⟨Z1309,(R Z5149 u103 103),Z1309,Z1309⟩,⟨Z1999,(R (R Z6341 u16 16) u80 80),Z1999,Z1999⟩,⟨Z2770,Z7309,Z2770,Z2770⟩⟩,⟨⟨Z595,Z4322,Z595,Z595⟩,⟨(R u84 Z1447 84),(R Z5293 u48 48),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2199,Z6819,Z2199,Z2199⟩,⟨(R Z3049 u124 124),(R (R Z7454 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7701,(R u65 Z70 65)⟩,⟨Z981,Z4651,Z981,Z981⟩,⟨Z1765,(R Z5613 u56 56),Z1765,Z1765⟩,⟨(R u109 Z2356 109),Z6978,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3716,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1155,(R Z5030 u103 103),Z1155,Z1155⟩,⟨(R u45 Z1879 45),(R (R Z5807 u48 48) u56 56),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2556 113),Z7121,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z518,Z4138,Z518,Z518⟩,⟨Z1347,(R (R Z5183 u48 48) u56 56),Z1347,Z1347⟩,⟨(R (R Z2081 u72 72) u103 103),Z6462,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2820,Z7393,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4387,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5455 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2224,Z6853,Z2224,Z2224⟩,⟨(R u60 Z3066 60),(R (R Z7479 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,Z7735,(R u65 Z117 65)⟩,⟨(R u84 Z1031 84),(R Z4916 u48 48),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1820,(R (R Z5659 u32 32) u56 56),Z1820,Z1820⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7009,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u8 Z359 8),Z3793,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1195,(R Z5069 u56 56),Z1195,Z1195⟩,⟨Z1947,Z6102,Z1947,Z1947⟩,⟨(R u113 Z2605 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,⟨Z1369,(R Z5231 u56 56),Z1369,Z1369⟩,⟨Z2150,Z6614,Z2150,Z2150⟩,⟨(R Z2887 u128 128),(R (R Z7414 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4471 u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5483 u48 48) u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2246,Z6896,Z2246,Z2246⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7506,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,Z7579,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4536 u32 32) u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u128 128),(R Z5536 u32 32),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2291 u124 124),(R (R Z6936 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z189 u72 72),Z3596,Z7784,(R Z189 u72 72)⟩,⟨Z1095,Z4970,Z1095,Z1095⟩,⟨Z1845,(R (R Z5712 u32 32) u48 48),Z1845,Z1845⟩,⟨(R u113 Z2509 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5129,Z1254,Z1254⟩,⟨Z1975,Z6238,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z575,Z4219,Z575,Z575⟩,⟨Z1411,(R Z5269 u103 103),Z1411,Z1411⟩,⟨Z2178,Z6772,Z2178,Z2178⟩,⟨(R u126 Z2991 126),(R (R Z7437 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z7668,(R u1 Z42 1)⟩,⟨Z936,Z4595,Z936,Z936⟩,⟨Z1730,(R Z5593 u48 48),Z1730,Z1730⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z282,Z3675,Z7840,Z282⟩,⟨Z1133,(R Z5005 u32 32),Z1133,Z1133⟩,⟨Z1861,Z5755,Z1861,Z1861⟩,⟨(R u49 Z2528 49),Z7089,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,⟨Z1322,(R Z5157 u103 103),Z1322,Z1322⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,⟨(R u126 Z2775 126),Z7314,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z605,Z4332,Z605,Z605⟩,⟨(R u84 Z1456 84),Z5422,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2209,Z6823,Z2209,Z2209⟩,⟨(R u60 Z3054 60),(R (R Z7462 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7710,(R u1 Z89 1)⟩,⟨(R u84 Z1019 84),(R Z4659 u56 56),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1788,(R (R Z5627 u48 48) u103 103),Z1788,Z1788⟩,⟨(R u109 Z2360 109),Z6986,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z320,Z3722,Z320,Z320⟩,⟨Z1167,(R Z5038 u56 56),Z1167,Z1167⟩,⟨(R u109 Z1906 109),(R Z5839 u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),Z7131,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z528,(R Z4147 u32 32),Z528,Z528⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨(R u45 Z2089 45),Z6502,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7400 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4404 u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2232,Z6860,Z2232,Z2232⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7489,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,Z7742,(R u65 Z127 65)⟩,⟨(R u84 Z1035 84),(R Z4926 u32 32),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,(R Z5667 u48 48),Z1824,Z1824⟩,⟨(R (R Z2433 u103 103) u127 127),Z7016,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z366 8),Z3811,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1199,(R Z5091 u32 32),Z1199,Z1199⟩,⟨Z1951,Z6114,Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z554,(R Z4174 u56 56),Z554,Z554⟩,⟨Z1382,(R Z5242 u48 48),Z1382,Z1382⟩,⟨Z2158,Z6715,Z2158,Z2158⟩,⟨(R Z2892 u128 128),(R (R Z7418 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z724,(R Z4498 u56 56),Z724,Z724⟩,⟨Z1553,(R (R Z5499 u48 48) u56 56),Z1553,Z1553⟩,⟨(R u60 Z2256 60),Z6901,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3320,Z7516,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,Z7613,(R u65 Z28 65)⟩,⟨Z883,Z4555,Z883,Z883⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5546 u48 48),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2297 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z7798,(R u65 Z226 65)⟩,⟨Z1102,(R Z4980 u32 32),Z1102,Z1102⟩,⟨Z1849,(R (R Z5720 u32 32) u48 48),Z1849,Z1849⟩,⟨(R u113 Z2513 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,⟨(R u29 Z1267 29),(R Z5138 u32 32),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1984,(R (R Z6306 u16 16) u80 80),Z1984,Z1984⟩,⟨Z2753,(R (R Z7298 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z585,Z4231,Z585,Z585⟩,⟨(R u60 Z1417 60),Z5278,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2183,(R (R Z6783 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7441 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z7688,(R u65 Z62 65)⟩,⟨(R Z960 u20 20),(R Z4623 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1749,(R (R Z5600 u32 32) u103 103),Z1749,Z1749⟩,⟨(R u109 Z2322 109),Z6964,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3682,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1143,(R Z5013 u103 103),Z1143,Z1143⟩,⟨Z1865,(R (R Z5764 u56 56) u103 103),Z1865,Z1865⟩,⟨(R u49 Z2532 49),Z7095,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z504,Z4100,Z504,Z504⟩,⟨Z1329,(R Z5161 u56 56),Z1329,Z1329⟩,⟨(R u8 Z2043 8),Z6390,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u126 Z2780 126),Z7364,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4352 u48 48),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1473 29),Z5433,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2214,Z6837,Z2214,Z2214⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z7468 u16 16) u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3527,Z7715,(R u1 Z99 1)⟩,⟨(R u84 Z1023 84),(R (R Z4695 u48 48) u56 56),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1811,(R Z5639 u56 56),Z1811,Z1811⟩,⟨(R u109 Z2364 109),Z6995,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3737,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1177,Z5058,Z1177,Z1177⟩,⟨Z1925,Z5990,Z1925,Z1925⟩,⟨(R u49 Z2587 49),Z7145,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z536,Z4152,Z536,Z536⟩,⟨Z1357,(R Z5218 u56 56),Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z6546,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2869,(R (R Z7404 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z692 u16 16),(R Z4427 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5466,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2237,Z6872,Z2237,Z2237⟩,⟨(R u126 Z3201 126),Z7494,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨Z139,Z3569,Z7752,Z139⟩,⟨(R u84 Z1039 84),(R Z4932 u48 48),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,(R Z5676 u56 56),Z1828,Z1828⟩,⟨(R Z2483 u80 80),Z7025,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3830,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),Z5095,(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z1960,Z6130,Z1960,Z1960⟩,⟨Z2628,(R (R Z7196 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z559,Z4198,Z559,Z559⟩,⟨Z1390,(R Z5250 u103 103),Z1390,Z1390⟩,⟨Z2162,Z6723,Z2162,Z2162⟩,⟨(R u113 Z2928 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4518 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5514,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2269,Z6910,Z2269,Z2269⟩,⟨Z3333,Z7520,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3428,Z7641,(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z4563,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2302 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z244,Z3644,Z7812,Z244⟩,⟨Z1111,(R Z4987 u56 56),Z1111,Z1111⟩,⟨Z1853,(R (R (R Z5727 u32 32) u48 48) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2517 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z486,Z4066,Z486,Z486⟩,⟨(R u93 Z1292 93),(R Z5142 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1994,(R (R Z6321 u16 16) u80 80),Z1994,Z1994⟩,⟨(R u126 Z2762 126),(R (R Z7303 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4239 u56 56),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1441 84),(R Z5285 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2189,(R (R Z6787 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3045,(R (R Z7446 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z7695,(R u65 Z66 65)⟩,⟨(R u84 Z970 84),(R (R Z4631 u48 48) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1760,(R (R Z5604 u32 32) u56 56),Z1760,Z1760⟩,⟨Z2329,Z6973,Z2329,Z2329⟩⟩,⟨⟨Z298,Z3708,Z298,Z298⟩,⟨Z1147,(R Z5021 u103 103),Z1147,Z1147⟩,⟨Z1869,(R (R Z5792 u56 56) u103 103),Z1869,Z1869⟩,⟨(R u113 Z2552 113),Z7111,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,⟨Z1337,(R (R Z5168 u56 56) u103 103),Z1337,Z1337⟩,⟨Z2073,Z6434,Z2073,Z2073⟩,⟨(R u63 Z2805 63),Z7377,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4374,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1485 93),Z5445,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2219,Z6842,Z2219,Z2219⟩,⟨(R u60 Z3062 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,Z7721,(R u1 Z103 1)⟩,⟨(R u84 Z1027 84),(R Z4910 u32 32),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1815,(R (R Z5655 u32 32) u103 103),Z1815,Z1815⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7002,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R Z352 u103 103),Z3756,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1186,Z5063,Z1186,Z1186⟩,⟨Z1941,(R (R Z6042 u16 16) u80 80),Z1941,Z1941⟩,⟨(R u49 Z2591 49),Z7159,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z543,(R Z4159 u103 103),Z543,Z543⟩,⟨Z1362,Z5226,Z1362,Z1362⟩,⟨Z2133,Z6578,Z2133,Z2133⟩,⟨Z2878,(R (R Z7408 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z696,(R Z4450 u48 48),Z696,Z696⟩,⟨(R u93 Z1529 93),(R Z5473 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2241,Z6889,Z2241,Z2241⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7501,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3575,Z7769,(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),(R Z4955 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z5689 u56 56),Z1832,Z1832⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7053 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3861,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u84 Z1232 84),Z5106,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1964,Z6146,Z1964,Z1964⟩,⟨(R u84 Z2667 84),(R (R Z7200 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z563,Z4206,Z563,Z563⟩,⟨Z1394,(R Z5258 u32 32),Z1394,Z1394⟩,⟨Z2170,(R (R Z6733 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2946,(R (R Z7428 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4524 u32 32) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5524 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2275,Z6922,Z2275,Z2275⟩,⟨Z3341,Z7532,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34217 ok34217)
