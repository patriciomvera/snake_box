import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s17645 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7896071250339426730030) (lf 1138823) (lf 1138823)) (lf 35737953558553) (lf 16175177963) (lf 8855121781696298680336)) (node (node (lf 1466515) (lf 9372026958916594040896) (lf 1466515) (lf 1466515)) (lf 15302557900) (lf 16577896665) (lf 8265096187314162008080)) (node (lf 1368227) (lf 1744981) (lf 3391789) (lf 8855301930079440338968)) (node (lf 62125695688721) (lf 6510338079) (lf 734173610343907344) (lf 7896107270340352737310))) (node (node (node (lf 92918464454791) (lf 7822284277342989189172) (lf 92918464454791) (lf 92918464454791)) (lf 499755) (lf 17114734831) (lf 864783497096069136)) (node (node (lf 47832447049751) (lf 9372026971011221946454) (lf 47832447049751) (lf 47832447049751)) (lf 1495245659191222346) (lf 1040507) (lf 7526983234382605828120)) (node (lf 127005875364007) (lf 118211661586583) (lf 3408183) (lf 9371909843336049639448)) (node (lf 132503030833297) (lf 6510288977) (lf 864780749256523806) (lf 9372026940224896368670))) (node (node (node (lf 1679499) (lf 7896071254737473241142) (lf 1679499) (lf 1679499)) (lf 4362592287) (lf 132507057660081) (lf 7895990169053459496976)) (node (node (lf 7895918115861830975622) (lf 9076590800270807924758) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1071971074081079438) (lf 1153061708313116862) (lf 7527046284777389129752)) (node (lf 8633859947400709554314) (lf 14564384981) (lf 3457357) (lf 7895981169550786134046)) (node (lf 8929043885775664726162) (lf 1990891) (lf 864785697394393132) (lf 1144024267790205000))) (node (node (node (lf 10671480971) (lf 8855337980866691924032) (lf 10671480971) (lf 10671480971)) (lf 17114325167) (lf 2007221) (lf 8855256889685120040976)) (node (lf 104464276177038) (lf 16174948557) (lf 2105585) (lf 7527082313574408159256)) (node (lf 91277957943850287122169894) (lf 1007711) (lf 3514795) (lf 9371756724247253647390)) (node (lf 93696104730989123407855638) (lf 16040911015) (lf 1008918477656555596) (lf 7896071249239915102252)))) (node (node (node (node (lf 1335435) (lf 8265042160611307880494) (lf 1335435) (lf 1335435)) (lf 106115288719513) (lf 16175177933) (lf 6420178585559972954128)) (node (node (lf 1253523) (lf 9372026963314640552008) (lf 1253523) (lf 1253523)) (lf 14430036103) (lf 17249001657) (lf 8855401004873196158992)) (node (lf 99517413531813) (lf 1531287651155091538) (lf 3522861) (lf 8855337958876459368472)) (node (lf 62126769446929) (lf 15101321431) (lf 810737552788455440) (lf 7822338308443889827870))) (node (node (node (lf 110512261111943) (lf 9371810779537410097204) (lf 110512261111943) (lf 110512261111943)) (lf 1007659) (lf 17114718439) (lf 1080956279210246160)) (node (node (lf 87421443301511) (lf 1107982273275625499) (lf 87421443301511) (lf 87421443301511)) (lf 1495254456089575501) (lf 2097388) (lf 8855148807692109463576)) (node (lf 8486285992611741450374) (lf 9076770979996205891734) (lf 3359035) (lf 774711505488019486)) (node (lf 132504104607889) (lf 123710025179345) (lf 1144003926154002462) (lf 900815594260594734))) (node (node (node (lf 112161729937546) (lf 7896107283534492270646) (lf 112161729937546) (lf 112161729937546)) (lf 8523341879) (lf 9445818464106941382832) (lf 7084360451406527102992)) (node (node (lf 7896026205551422750854) (lf 9076870023447705403414) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1712209) (lf 70927023743041) (lf 9371720692151699734552)) (node (lf 11068532865974057410602) (lf 14564384921) (lf 3391829) (lf 6641611579735509680158)) (node (lf 11363716799950966136882) (lf 15906709733) (lf 1008901984982138926) (lf 1080981569588297814))) (node (node (node (lf 11745222791) (lf 8265060184905422045248) (lf 11745222791) (lf 11745222791)) (lf 8657575993) (lf 17114783987) (lf 7896071233846752313360)) (node (lf 999903581552427150) (lf 16175079633) (lf 17248952513) (lf 7084369463003828371480)) (node (lf 7010555477762724118670) (lf 614427) (lf 3457393) (lf 8264961087021922041886)) (node (lf 135802505339063) (lf 9076870068535266164902) (lf 1144046257687216240) (lf 8265042159511796252716)))) (node (node (node (node (lf 11208302727) (lf 8265105211006091182126) (lf 11208302727) (lf 11208302727)) (lf 12416639129) (lf 15906480301) (lf 7379409277394614468624)) (node (node (lf 1482905) (lf 8855446073854818779212) (lf 1482905) (lf 1482905)) (lf 1646665) (lf 17248985273) (lf 9372026932528314974224)) (node (lf 1368103) (lf 16443416787) (lf 3506479) (lf 8265060162915189489688)) (node (lf 106114751783081) (lf 1827031) (lf 918823943845543952) (lf 9371864810638310735902))) (node (node (node (lf 900812294115631238) (lf 9371846808334429126708) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466539) (lf 1974385) (lf 7084324422609508073488)) (node (node (lf 118207768879239) (lf 6493929531958414721038) (lf 118207768879239) (lf 118207768879239)) (lf 1941709) (lf 115457138711704186634747998) (lf 900812294651969560)) (node (lf 8560118005452542083208) (lf 53332287348821) (lf 3375425) (lf 864783498035593246)) (node (lf 8855301943827497287824) (lf 140752589619408) (lf 100066833752118) (lf 1008905283852566580))) (node (node (node (lf 96216999387275) (lf 8265060179407863906358) (lf 96216999387275) (lf 96216999387275)) (lf 12953575607) (lf 16443662515) (lf 7896017190651223769104)) (node (node (lf 14563877015) (lf 9076590809066900946982) (lf 14563877015) (lf 14563877015)) (lf 62128917192781) (lf 17249067249) (lf 7379481339386699038744)) (node (lf 15906218155) (lf 123709622395033) (lf 3539285) (lf 7895990176750040891422)) (node (lf 16443154597) (lf 15906676901) (lf 1080963977066709046) (lf 7895990184446622285868))) (node (node (node (lf 1140973577) (lf 8265096213702441074752) (lf 1140973577) (lf 1140973577)) (lf 1153027620231119024) (lf 17114783959) (lf 7896107262643771342864)) (node (lf 4362330129) (lf 132505178579089) (lf 17248821441) (lf 8264961083723387158552)) (node (lf 8781505959783715618958) (lf 1728715) (lf 3359103) (lf 7527136360068471586846)) (node (lf 9076653869361651925158) (lf 16175145161) (lf 6641512492847125954576) (lf 8855446056262632734764)))) (node (node (node (node (lf 13355901063) (lf 8264961099116549947444) (lf 13355901063) (lf 13355901063)) (lf 12953526441) (lf 16175194347) (lf 8264852992934283558928)) (node (node (lf 1237015) (lf 9371909876321398472788) (lf 1237015) (lf 1237015)) (lf 1679563) (lf 1153056760913526968) (lf 6641539518842936737816)) (node (lf 100616656707719) (lf 103367511432038939215151126) (lf 3473717) (lf 8855392002071987912728)) (node (lf 132504104607919) (lf 1826975) (lf 92369916723224) (lf 8855401012569777553438))) (node (node (node (lf 11476787339) (lf 9371954894725486215220) (lf 11476787339) (lf 11476787339)) (lf 4094074925) (lf 132507192107241) (lf 8855211853688846254096)) (node (node (lf 100615985488007) (lf 8781442890692871716878) (lf 100615985488007) (lf 100615985488007)) (lf 13624729743) (lf 115457101795695841518534718) (lf 6641602569237720039448)) (node (lf 3154485291) (lf 53332287348761) (lf 3547567) (lf 1008898686111711262)) (node (lf 12282405043) (lf 1876131) (lf 123156577935456) (lf 900825489865244736))) (node (node (node (lf 96217938927759) (lf 7527172407557188288576) (lf 96217938927759) (lf 96217938927759)) (lf 12819292335) (lf 2007283) (lf 7084369458605781860368)) (node (node (lf 972878684850667656) (lf 9445804919216218685488) (lf 972878684850667656) (lf 972878684850667656)) (lf 62127843385361) (lf 17249067201) (lf 8264925054926368129048)) (node (lf 1433647) (lf 761939) (lf 3375457) (lf 7379508364282998194206)) (node (lf 65424767508519) (lf 16577798375) (lf 1008911880586788928) (lf 8264952087519248678956))) (node (node (node (lf 11879456905) (lf 8855401031261475225664) (lf 11879456905) (lf 11879456905)) (lf 15369609417) (lf 16577650871) (lf 7822338300747308433424)) (node (lf 6509764625) (lf 14430150867) (lf 3547567) (lf 7527136356769936703512)) (node (lf 26941189365777) (lf 6241820749) (lf 3473791) (lf 8855301933377975222302)) (node (lf 9076653868811560468630) (lf 15906726091) (lf 7526956208386795044880) (lf 7084369475098456277038))))) (node (node (node (node (node (lf 1204359) (lf 8265006131814288850990) (lf 1204359) (lf 1204359)) (lf 35737953542169) (lf 15906726093) (lf 9371630615761105649680)) (node (node (lf 1728659) (lf 8265060189303468556360) (lf 1728659) (lf 1728659)) (lf 14430052551) (lf 16577896633) (lf 8855391997673941401616)) (node (lf 1400995) (lf 1531274456747122770) (lf 3440941) (lf 9371810764144247308312)) (node (lf 35737416605713) (lf 8523604055) (lf 92369916657680) (lf 8265042151815214858270))) (node (node (node (lf 110510650499207) (lf 7896071253637961613364) (lf 110510650499207) (lf 110510650499207)) (lf 516147) (lf 16175194287) (lf 900812294115098640)) (node (node (lf 87421443301523) (lf 9372026976508780085344) (lf 87421443301523) (lf 87421443301523)) (lf 1495254455284244554) (lf 17181868268) (lf 7822131139562495524888)) (node (lf 127005338427527) (lf 9076798002144061571270) (lf 3424567) (lf 8855446045267516456984)) (node (lf 106114751733905) (lf 8657838169) (lf 900809546275553310) (lf 900814494748966956))) (node (node (node (lf 1417361) (lf 8265006136212335362102) (lf 1417361) (lf 1417361)) (lf 8523358271) (lf 141303419117745) (lf 8264925050528321617936)) (node (node (lf 7896026205551489900690) (lf 9076734915458884042774) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1071978771065159822) (lf 1148553160883421374) (lf 7895981166252251250712)) (node (lf 11068316686594672508964) (lf 15101272279) (lf 3490125) (lf 8264916051025648255006)) (node (lf 1482805) (lf 1925283) (lf 1008900885470511148) (lf 1008918477992099916))) (node (node (node (lf 11745222795) (lf 9371846814931498893376) (lf 11745222795) (lf 11745222795)) (lf 17114325151) (lf 16443547829) (lf 7379562399781945344016)) (node (lf 122056462221454) (lf 14027432081) (lf 2105569) (lf 8264952076524132401176)) (node (lf 91277957943850287122169870) (lf 778267) (lf 3539297) (lf 7084369466302363254814)) (node (lf 93696104730988573316399126) (lf 16577781959) (lf 1008923975214694486) (lf 8265006130714777223212)))) (node (node (node (node (lf 1335443) (lf 8855337970971087274030) (lf 1335443) (lf 1335443)) (lf 12953526455) (lf 16175177901) (lf 6641539514444890226704)) (node (node (lf 12147957907) (lf 9371900864724097204300) (lf 12147957907) (lf 12147957907)) (lf 15503777927) (lf 16577798361) (lf 9371909838938003128336)) (node (lf 1026915284316102818) (lf 1531287651155116117) (lf 3359023) (lf 9371846792941266337816)) (node (lf 97318524526761) (lf 1843423) (lf 819744752043212816) (lf 7896125284738862252062))) (node (node (node (lf 92919001391241) (lf 7527172400960118521908) (lf 92919001391241) (lf 92919001391241)) (lf 94905178124558540946620442) (lf 16040911023) (lf 1144006673993547792)) (node (node (lf 100615985504407) (lf 1153018270220419099) (lf 100615985504407) (lf 100615985504407)) (lf 1679563) (lf 1999084) (lf 9371657641756916432920)) (node (lf 8486322024707295297670) (lf 9076798002144061472918) (lf 3391803) (lf 783718704742776862)) (node (lf 8855301943827497320616) (lf 123709958062288) (lf 94569275613228) (lf 963865989043896366))) (node (node (node (lf 1171471) (lf 8265042165009354391606) (lf 1171471) (lf 1171471)) (lf 4228243487) (lf 9445818463007429755056) (lf 7379508356586416799760)) (node (node (lf 1253401) (lf 9445840933719586553878) (lf 1253401) (lf 1253401)) (lf 53331750395977) (lf 70927023611969) (lf 6641611576436974796824)) (node (lf 11068532865974057410596) (lf 15101272277) (lf 3424597) (lf 6715398556030482104350)) (node (lf 12416622771) (lf 1908965) (lf 864790095440904244) (lf 1080987067146436704))) (node (node (node (lf 11745353871) (lf 8855355995265201438784) (lf 11745353871) (lf 11745353871)) (lf 96718788228421268288241712) (lf 16577880279) (lf 8265006115321614434320)) (node (lf 2080579601) (lf 15101206673) (lf 17248821441) (lf 7379517368183718068248)) (node (lf 8781505959783715651750) (lf 104576584825608356753915930) (lf 3482023) (lf 8855256897381701435422)) (node (lf 100617327796375) (lf 1908841) (lf 5829855753602429288464) (lf 8855337969871575646252)))) (node (node (node (node (lf 10134610055) (lf 8855446057362144362542) (lf 10134610055) (lf 10134610055)) (lf 12953526453) (lf 8855504637150434525356) (lf 7526983229984559317008)) (node (node (lf 1745049) (lf 9371954907919625748556) (lf 1745049) (lf 1745049)) (lf 128107132035271) (lf 16443580601) (lf 756691609017630744)) (node (lf 100617059377319) (lf 16443449557) (lf 3375413) (lf 8855355973274968883224)) (node (lf 97318524493969) (lf 17114587351) (lf 1008895936393117712) (lf 8265096195010743402526))) (node (node (node (lf 1171595) (lf 8265105214304626065460) (lf 1171595) (lf 1171595)) (lf 12752142506) (lf 70926084202601) (lf 7379472327789397770256)) (node (node (lf 118209782161559) (lf 6494001589552452780046) (lf 118209782161559) (lf 118209782161559)) (lf 16040730827) (lf 115457138711704186634747966) (lf 1008898685709058072)) (node (lf 8560118009301034123400) (lf 48934106603593) (lf 3408193) (lf 900812295054622750)) (node (lf 8855301943827363070096) (lf 1892581) (lf 105564391891008) (lf 963870387090407478))) (node (node (node (lf 87420906365063) (lf 8265105215404137693238) (lf 87420906365063) (lf 87420906365063)) (lf 12953575599) (lf 16577880275) (lf 8264952072126085890064)) (node (node (lf 119307280507017) (lf 7674674293757002055728) (lf 119307280507017) (lf 119307280507017)) (lf 53331750395921) (lf 17249067233) (lf 7527055291976643887128)) (node (lf 15906250925) (lf 15101272217) (lf 3424599) (lf 8264925058224903012382)) (node (lf 1098979476296319140) (lf 2007269) (lf 900825489529700416) (lf 8264925065921484406828))) (node (node (node (lf 3288473615) (lf 8855392024062220468288) (lf 3288473615) (lf 3288473615)) (lf 140750441922744) (lf 17114783927) (lf 8265042144118633463824)) (node (lf 6509813777) (lf 8855446076609772716176) (lf 141303419248833) (lf 8855256894083166552088)) (node (lf 8781505959233624260750) (lf 14899888330) (lf 3383707) (lf 7822284265248361283614)) (node (lf 9076653869361651925142) (lf 16175145129) (lf 6715299469142098378768) (lf 9371954890327439704108)))) (node (node (node (node (lf 13356032135) (lf 9371765743541136310324) (lf 13356032135) (lf 13356032135)) (lf 12953526425) (lf 132507192090799) (lf 8855148803294062952464)) (node (node (lf 30238650343447) (lf 8855446078252865290324) (lf 30238650343447) (lf 30238650343447)) (lf 1925323) (lf 1108019664322756792) (lf 6715326495137909162008)) (node (lf 127005875314855) (lf 119311441748167) (lf 3506485) (lf 9371900836136794882072)) (node (lf 132503030849681) (lf 17114587295) (lf 1008895936929988632) (lf 9371909846634584522782))) (node (node (node (lf 1187979) (lf 9372026952319524274228) (lf 1187979) (lf 1187979)) (lf 1564735) (lf 141303419363565) (lf 6641611572038928285712)) (node (node (lf 118208171532423) (lf 9076590795872761413646) (lf 118208171532423) (lf 118208171532423)) (lf 14966907023) (lf 1153061708850118878) (lf 6715389545532692463640)) (node (lf 11745468587) (lf 53332287332425) (lf 3375437) (lf 1144006674933071902)) (node (lf 12148170899) (lf 1925351) (lf 131952670957680) (lf 1008911880922333248))) (node (node (node (lf 10671497359) (lf 7822320312737077985344) (lf 10671497359) (lf 10671497359)) (lf 12819292319) (lf 16443662517) (lf 7379517363785671557136)) (node (lf 253979) (lf 62128917192721) (lf 141304358904033) (lf 8855220865286147522584)) (node (lf 25841409253391) (lf 761931) (lf 3408225) (lf 7527082316872943042590)) (node (lf 65424767508503) (lf 15638257863) (lf 1080969474624847936) (lf 7379517379178834346028))) (node (node (node (lf 14027202705) (lf 9371909865326282195008) (lf 14027202705) (lf 14027202705)) (lf 15369674953) (lf 9372058511608756486326) (lf 7896125277042280857616)) (node (lf 6510092313) (lf 16309215443) (lf 3359007) (lf 7822284261949826400280)) (node (lf 62125695688749) (lf 1826911) (lf 3506559) (lf 9371810767442782191646)) (node (lf 1515577) (lf 15906726059) (lf 7822104113566684741648) (lf 8264961095818015064110))))) (node (node (node (node (node (lf 1335431) (lf 8855301942174068244526) (lf 1335431) (lf 1335431)) (lf 12416639157) (lf 15906726061) (lf 756691608480759824)) (node (node (lf 12013723795) (lf 8855446071655795523656) (lf 12013723795) (lf 12013723795)) (lf 13490512007) (lf 17249001705) (lf 9371900831738748370960)) (node (lf 1466531) (lf 12544308438262711230546) (lf 3457325) (lf 7896107267041817853976)) (node (lf 62126769446957) (lf 6376054815) (lf 774708755769425936) (lf 8855337962174994251806))) (node (node (node (lf 92919001325703) (lf 8265006135112823734324) (lf 92919001325703) (lf 92919001325703)) (lf 516139) (lf 17114718443) (lf 963862688898400272)) (node (node (lf 100615582834835) (lf 936845484885409819) (lf 100615582834835) (lf 100615582834835)) (lf 12249124504285802504266) (lf 17181868268) (lf 7895918115857467949080)) (node (lf 127005875298439) (lf 8191327264458147414166) (lf 3506487) (lf 9371954879332323426328)) (node (lf 132504104607913) (lf 8657838161) (lf 1008895937332641822) (lf 1008900885806055468))) (node (node (node (lf 1679505) (lf 8855301946572114755638) (lf 1679505) (lf 1679505)) (lf 4228309039) (lf 9445818464107210014928) (lf 8855220860888101011472)) (node (node (lf 7896026202252887867526) (lf 9445705825730765193238) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1071978771065127054) (lf 2105473) (lf 8264916047727113371672)) (node (lf 90673421238059478307651620) (lf 123709622509721) (lf 3539277) (lf 8855211861385427648542)) (node (lf 31339638579237) (lf 1990819) (lf 1080958479508570156) (lf 1008922876038611028))) (node (node (node (lf 96217938911367) (lf 7822338327135587500096) (lf 96217938911367) (lf 96217938911367)) (lf 9371810785588483047582) (lf 2023543) (lf 7527136352371890192400)) (node (lf 122058542669974) (lf 16174948553) (lf 2105537) (lf 8855247886883911794712)) (node (lf 97318524510351) (lf 680011) (lf 3375473) (lf 7379517371482252951582)) (node (lf 101717107957911) (lf 16577781927) (lf 1080987066810892384) (lf 8855301941074556616748)))) (node (node (node (node (lf 89070240874630) (lf 8265060175009817395246) (lf 89070240874630) (lf 89070240874630)) (lf 101717107875993) (lf 15906676941) (lf 6715326490739862650896)) (node (node (lf 1482899) (lf 8265105227498765598796) (lf 1482899) (lf 1482899)) (lf 127008023044231) (lf 17248985321) (lf 8855446040869469945872)) (node (lf 1026919682362613922) (lf 14564368595) (lf 3408175) (lf 7822338305145354944536)) (node (lf 106114751783085) (lf 17114603743) (lf 864780748316999696) (lf 8265060166213724373022))) (node (node (node (lf 110512261177481) (lf 8265042163909842763828) (lf 110512261177481) (lf 110512261177481)) (lf 1564851) (lf 17114718383) (lf 6420241635954756255760)) (node (node (lf 118208171548823) (lf 1153018270221033520) (lf 118208171548823) (lf 118208171548823)) (lf 1712333) (lf 2089087) (lf 774711505085366296)) (node (lf 6789194545579406164104) (lf 9076798001593970114710) (lf 3473723) (lf 810740302507048990)) (node (lf 8855234388183685070992) (lf 140752589668568) (lf 95668787241006) (lf 1008901985317683246))) (node (node (node (lf 25840603766799) (lf 8855337975369133785142) (lf 25840603766799) (lf 25840603766799)) (lf 8523341871) (lf 16577896691) (lf 7527082309176361648144)) (node (node (lf 10268893321) (lf 9445525689442251440164) (lf 10268893321) (lf 10268893321)) (lf 62127843418185) (lf 70926084087873) (lf 6715398552731947221016)) (node (lf 11879686315) (lf 14564368537) (lf 3473749) (lf 7084333437505344225310)) (node (lf 16443154611) (lf 16443613413) (lf 1008905283517022260) (lf 1144037461929738336))) (node (node (node (lf 6420178585566483398790) (lf 9371864829330008408128) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 141300197744817) (lf 16577880247) (lf 8855301925681393827856)) (node (lf 4362330137) (lf 16174948497) (lf 17248952545) (lf 7527091320773662916632)) (node (lf 8781442908838841073806) (lf 1827027) (lf 3449251) (lf 9371765731446508404766)) (node (lf 135801968320663) (lf 16175145191) (lf 6346364587667236257808) (lf 8265060173910305767468)))) (node (node (node (node (lf 13355835527) (lf 9371954891426951331886) (lf 13355835527) (lf 13355835527)) (lf 12416622761) (lf 1957999) (lf 7822131135164449013776)) (node (node (lf 1745077) (lf 8265105231896812109908) (lf 1745077) (lf 1745077)) (lf 8560262142083443769480) (lf 16443449529) (lf 6346391613663047041048)) (node (lf 96218610196615) (lf 2007253) (lf 3391797) (lf 9371864807339775852568)) (node (lf 132503030849705) (lf 14967038111) (lf 1080953530431176720) (lf 8855392005370522796062))) (node (node (node (lf 1400971) (lf 8855401024664405458996) (lf 1400971) (lf 1400971)) (lf 4362575925) (lf 111225898279995991998988336) (lf 7895981161854204739600)) (node (node (lf 100615985488019) (lf 6789194530728616263694) (lf 100615985488019) (lf 100615985488019)) (lf 14027415695) (lf 115457138711704186634616894) (lf 1080956279747117080)) (node (lf 8560118009301034107016) (lf 48934106603545) (lf 3473729) (lf 954855490583167006)) (node (lf 1466419) (lf 1925349) (lf 112161461657676) (lf 1008906383364194358))) (node (node (node (lf 96216999387271) (lf 8855446061760190873654) (lf 96216999387271) (lf 96216999387271)) (lf 12953575583) (lf 16577880243) (lf 8855247882485865283600)) (node (node (lf 119309428007063) (lf 9076626843361478115376) (lf 119309428007063) (lf 119309428007063)) (lf 62127843418129) (lf 17249067201) (lf 7822203197156533583896)) (node (lf 15906218149) (lf 14564270233) (lf 3490135) (lf 9371729702649489375262)) (node (lf 31339772796967) (lf 16443547813) (lf 918839888039215168) (lf 8855220876281263800364))) (node (node (node (lf 11879456911) (lf 9371900858127027437632) (lf 11879456911) (lf 11879456911)) (lf 140750441922736) (lf 16577781975) (lf 8855337954478412857360)) (node (lf 6510092319) (lf 1728595) (lf 3449251) (lf 9371765728147973521432)) (node (lf 1450033) (lf 6510321749) (lf 3408255) (lf 7896071241543333707806)) (node (lf 9076626847213796245654) (lf 15638012073) (lf 7084234350616960499728) (lf 7084360467899201519662)))) (node (node (node (node (lf 7305658333200028598407) (lf 7379562419573154644020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524441) (lf 16175194343) (lf 9371657637358869921808)) (node (node (lf 47830836387863) (lf 8855446079352376918102) (lf 47830836387863) (lf 47830836387863)) (lf 1663115) (lf 1153056760108089528) (lf 7084261376612771282968)) (node (lf 127004935774343) (lf 119311441748119) (lf 3522869) (lf 8265105198911463276568)) (node (lf 106114751766697) (lf 1843297) (lf 92369916772382) (lf 8855446048566051340318))) (node (node (node (lf 13758505099) (lf 7379562420672666271798) (lf 13758505099) (lf 13758505099)) (lf 4362592311) (lf 141303419363505) (lf 7084333429808762830864)) (node (node (lf 118209782210711) (lf 6494001593950499291158) (lf 118209782210711) (lf 118209782210711)) (lf 1071978771065159878) (lf 1153061708850118846) (lf 7084324427007554584600)) (node (lf 11745452171) (lf 53332287332377) (lf 3391821) (lf 7084324430306089467934)) (node (lf 12282388627) (lf 1990887) (lf 139649252352126) (lf 1008916278968844360))) (node (node (node (lf 11745239183) (lf 7896107289032050409536) (lf 11745239183) (lf 11745239183)) (lf 17114325175) (lf 2007269) (lf 7896026197850478526480)) (node (lf 1302559) (lf 14027432137) (lf 141304358904001) (lf 9371729699350954491928)) (node (lf 61026049777679) (lf 778323) (lf 3473761) (lf 8264952079822667284510)) (node (lf 65424633258023) (lf 16577847527) (lf 1144019869408149568) (lf 8264961094718503436332))) (node (node (node (lf 936845489248256136) (lf 8855446067257749012544) (lf 936845489248256136) (lf 936845489248256136)) (lf 14228750536) (lf 17249001717) (lf 8265060158517142978576)) (node (lf 6510092305) (lf 14430134419) (lf 3490079) (lf 7896071238244798824472)) (node (lf 35737416622097) (lf 6510338135) (lf 3539327) (lf 7527172388865490616350)) (node (lf 35737953558581) (lf 1941613) (lf 7895891089861657165840) (lf 7379562416274619760686))))) (node (node (node (node (node (lf 1204363) (lf 9371810776238875213870) (lf 1204363) (lf 1204363)) (lf 106115288719529) (lf 16175177957) (lf 6346391609265000529936)) (node (node (lf 14161207443) (lf 9371954905720602493000) (lf 14161207443) (lf 14161207443)) (lf 15503909063) (lf 17249001689) (lf 8265105194513416765456)) (node (lf 1351717) (lf 1531287650886656082) (lf 3506477) (lf 8265042148516679974936)) (node (lf 62125695672337) (lf 8523603999) (lf 783715955024183312) (lf 9371846796239801221150))) (node (node (node (lf 110511187370119) (lf 8855301945472603127860) (lf 110511187370119) (lf 110511187370119)) (lf 417835) (lf 16040943791) (lf 1008898685172187152)) (node (node (lf 118207768879251) (lf 936845487771353136) (lf 118207768879251) (lf 118207768879251)) (lf 1495254456089550922) (lf 2097396) (lf 8264852997332330070040)) (node (lf 6715398561535624495238) (lf 9076798002144061571222) (lf 3522871) (lf 9372026936926361485336)) (node (lf 132503030800529) (lf 106390194929471084095537232) (lf 1080953531370700830) (lf 810743601713020974))) (node (node (node (lf 1679533) (lf 7527172402059630149686) (lf 1679533) (lf 1679533)) (lf 4228309023) (lf 9445818464107210014896) (lf 6715425569931664982032)) (node (node (lf 7896026205551489900678) (lf 9076843001849941131286) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1071978770662473870) (lf 70927023743073) (lf 8855211858086892765208)) (node (lf 11068532859376786292772) (lf 14564384969) (lf 3375445) (lf 9371720695450234617886)) (node (lf 64325255864357) (lf 1089999768121016482) (lf 864786796906020910) (lf 1008923975550238806))) (node (node (node (lf 10671480967) (lf 7896125303430559924288) (lf 10671480967) (lf 10671480967)) (lf 1581121) (lf 69826975031351) (lf 7822284257551779889168)) (node (lf 122058542669966) (lf 14027399313) (lf 17248952545) (lf 9371756720948718764056)) (node (lf 96218744414351) (lf 679963) (lf 3408241) (lf 7527091324072197799966)) (node (lf 135802102669491) (lf 15503777959) (lf 1144037461594194016) (lf 9371810775139363586092)))) (node (node (node (node (lf 9597689991) (lf 7896161322331974303790) (lf 9597689991) (lf 9597689991)) (lf 12416639145) (lf 15906676909) (lf 7084261372214724771856)) (node (node (lf 1745043) (lf 8855401037858544992332) (lf 1745043) (lf 1745043)) (lf 1035945575462789254) (lf 17248985305) (lf 9371954874934276915216)) (node (lf 1026919682631049378) (lf 1745107) (lf 3457327) (lf 7896125281440327368728)) (node (lf 132503030849709) (lf 15101321375) (lf 900809545336029200) (lf 8855355976573503766558))) (node (node (node (lf 110512261243017) (lf 8855337974269622157364) (lf 110512261243017) (lf 110512261243017)) (lf 1564843) (lf 9372026984762366017710) (lf 6641602564839673528336)) (node (node (lf 100615582834823) (lf 7674638242969750470664) (lf 100615582834823) (lf 100615582834823)) (lf 15906513101) (lf 70927023792239) (lf 864783497632940056)) (node (lf 8560118009301034123428) (lf 1777753) (lf 3522875) (lf 819747501761806366)) (node (lf 8855301943827497320592) (lf 140752589668560) (lf 98967322124340) (lf 864790095776448564))) (node (node (node (lf 87420906365067) (lf 9371846809433940754486) (lf 87420906365067) (lf 87420906365067)) (lf 8523341855) (lf 16443662547) (lf 7822230214356251344912)) (node (node (lf 12416393367) (lf 6789194543922755797030) (lf 12416393367) (lf 12416393367)) (lf 44535388905489) (lf 2105599) (lf 7084333434206809341976)) (node (lf 130304007577771) (lf 15101272265) (lf 3490133) (lf 7379481342685233922078)) (node (lf 16443187381) (lf 1941733) (lf 1008906383028650038) (lf 7084333445201925619756))) (node (node (node (lf 1187857) (lf 7896161332227578953792) (lf 1187857) (lf 1187857)) (lf 106115624272048) (lf 17114783975) (lf 9371810759746200797200)) (node (lf 6509813785) (lf 132506252353741) (lf 17248952513) (lf 7896026202248525037592)) (node (lf 8781505959783715651726) (lf 1827019) (lf 3416479) (lf 7379562407478526738462)) (node (lf 7010591510958326464662) (lf 15638257833) (lf 6420151563962208682000) (lf 8265105209906579554348)))) (node (node (node (node (lf 11208417415) (lf 7084369478396991160372) (lf 11208417415) (lf 11208417415)) (lf 106115288604825) (lf 69826572574767) (lf 7895918111459421437968)) (node (node (lf 116560313385106) (lf 8855401042256591503444) (lf 116560313385106) (lf 116560313385106)) (lf 1663051) (lf 17248755897) (lf 6420178589958019465240)) (node (lf 127005338443943) (lf 1761367) (lf 3424565) (lf 8265096191712208519192)) (node (lf 106114751783057) (lf 2089183) (lf 1144003925214478352) (lf 8265105202209998159902))) (node (node (node (lf 1663115) (lf 8855446060660679245876) (lf 1663115) (lf 1663115)) (lf 4362575917) (lf 111225898279994892218925104) (lf 8264916043329066860560)) (node (node (lf 118208171532435) (lf 7674638246268285353998) (lf 118208171532435) (lf 118208171532435)) (lf 16040845521) (lf 115457138711704186097745982) (lf 1144006674530418712)) (node (lf 1400875) (lf 53332287348809) (lf 3522881) (lf 963862689837924382)) (node (lf 3691421747) (lf 1990885) (lf 117659019796566) (lf 1080963977402253366))) (node (node (node (lf 9731956871) (lf 9371954895824997842998) (lf 9731956871) (lf 9731956871)) (lf 17114341567) (lf 2007157) (lf 9371756716550672252944)) (node (node (lf 14564139161) (lf 8781713125362212110384) (lf 14564139161) (lf 14564139161)) (lf 62128917192777) (lf 17249067249) (lf 7895990173451506008088)) (node (lf 1062946280693907620) (lf 778333) (lf 3359067) (lf 7084360459103108497438)) (node (lf 31339772698647) (lf 1876133) (lf 954868685058244672) (lf 7084360466799689891884))) (node (node (node (lf 14026940559) (lf 8265105220901695832128) (lf 14026940559) (lf 14026940559)) (lf 140750441873584) (lf 16577781943) (lf 9371846788543219826704)) (node (lf 4362280977) (lf 5839167571) (lf 3482023) (lf 7379562404179991855128)) (node (lf 35737416622125) (lf 6510321741) (lf 3441023) (lf 8265006123018195828766)) (node (lf 9076653869361651826838) (lf 16040960235) (lf 7379382255796850196496) (lf 8264952088618760306734)))) (node (node (node (node (lf 84122371432583) (lf 7527136372163099492404) (lf 84122371432583) (lf 84122371432583)) (lf 499763) (lf 132507192058031) (lf 810740301567524880)) (node (node (lf 47832447000599) (lf 9371954913417183887446) (lf 47832447000599) (lf 47832447000599)) (lf 1679437) (lf 1153055660596461752) (lf 7379409281792660979736)) (node (lf 100617059360903) (lf 122610110881991) (lf 3359031) (lf 8855401009271242670104)) (node (lf 106114751766673) (lf 8657838173) (lf 783715955963707422) (lf 9371954882630858309662))) (node (node (node (lf 1417355) (lf 7527136373262611120182) (lf 1417355) (lf 1417355)) (lf 4362592303) (lf 141303419347121) (lf 7379481334988652527632)) (node (node (lf 118209782145159) (lf 6789194535126662774806) (lf 118209782145159) (lf 118209782145159)) (lf 999913480043151502) (lf 1153061708849987774) (lf 7379472332187444281368)) (node (lf 15772016811) (lf 48933972287513) (lf 3440973) (lf 7379472335485979164702)) (node (lf 16308953267) (lf 1892515) (lf 810742501865848876) (lf 1080973873006903368))) (node (node (node (lf 96217938911371) (lf 8265042170506912530496) (lf 96217938911371) (lf 96217938911371)) (lf 12819226783) (lf 2007253) (lf 8264961079325340647440)) (node (lf 86441664369572064459407374) (lf 15101206733) (lf 141304358772929) (lf 7084360455804573614104)) (node (lf 91276186993368266130636814) (lf 778315) (lf 3490145) (lf 8855247890182446678046)) (node (lf 65424633159703) (lf 16040911047) (lf 1008916278633300040) (lf 7379562415175108132908))) (node (node (node (lf 1237139) (lf 9371954901322555981888) (lf 1237139) (lf 1237139)) (lf 15302557896) (lf 16577896681) (lf 9371864802941729341456)) (node (lf 1351843) (lf 1089988771796639890) (lf 3375405) (lf 8265006119719660945432)) (node (lf 62126769446959) (lf 8523620447) (lf 734170311808974864) (lf 7822320294045380313118)) (node (lf 31339772813337) (lf 62129722466349) (lf 8264825971336519286800) (lf 7527136368864564609070))))))
set_option maxRecDepth 524288 in
private def p17645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105c197899b06960d0c3b2877f013a1e041c182f708ce12e418cc98b0631159e2b2843506be267c2b349db89ca27664e289ba93af105c25b49bf879e09fa4d2c1c909f215420f3c1e701ea03c44df81e713a60eae021899c83cf079c4d283ab0ded275627184a68a47148c25a43ab8756274e1a989d189c611524e7c38d09a60eb21d5c85f00860eaa06bc0d707590eae079866285d30ba41d543dd87ba24624e6c4e7135d272e27589ba932f095c1c68273090612fa0e5c1cb132d272644380f30ced079e0f389c3138f13944e2c1530951270e272827683cf086c0f34991831a26424e0c2f9064926fe0218672937b13bc4ddc21b04ed26e61a28924936f105c2b249b389e226a61a9845587160eb20f3c9a51366067c2fb80f313521c1a0e5c257071a137c0a684bf04e6115404081cb03ce07024d9c9a513661c1c07980430bed26ce4d289b2936b0e2c17583ae936713c44d8c27704321ac24d7c40b0951232e05088ca934b010c4d249ad842609da4d5c25709b209d24d2c0ef01da03ac3398663134a26a60a989a789e212a22b2c565096d269607580ef0ce603b433189a1871626824d1c4f104e9268627883ad04ee1254253499f8a5a0a92279c4f312b526764ce80f101da17da4cec69f01ee18424cdc251041609ca4ccc24d049e1d3a4cbc25709be09d24cac38906860eb24c9c1971323094c13a498f88ce12d24c6c1a304ed262e2a9857a9313044c0b4420984a20824139431380fe034418943118622021a471c01311c5261e04081c0930b10e427f814893070e54073445188a207020a0c14104650c7e04182fe86370c7c18d837285770ae415d43e780fe0392094c3e7025104361ea810c930305dc2f6497f927212ca189c313012d25f622c83c692f7054448ec3fb123925e61b683710585247601a814091e7095c13a48ef84aa09d2424c1e5018915ce1298272813b02743c0809b1091027604f809d0ec915be12d80e08adb08440fa456b871e038a18ac31511dd030603f80c0857f0db41b882be8ac30e3c073455f8732098c07340c18182031412d839901cd155e48e82a88a7307f447940df81b6037a259c4a1096512e625084b8896b128425a44b1894212c225bc4a1096d149e29c85268a9f15842af45438ac2153a2a0c5610a8514f62b585408a2f15b428b452b8ade14aa296c56f0a790dae2b9836a8a3f15cc28f436b8aae0daa115c52d045514ae295822a87af03fc1eb414182060502094c1010251043e07f810e821b03fc086410b81fe042a093c101024d070608281c0861b0e5c1864039820600e24bbc231045e07c24bac0a3001925ce12f80e692e30dc4196496f87320a6415e45498ade1522043c44f06e6021c17f44c381060dca0f6c3e7051d00e61fd80388257005c08081ed0255018e031800c86df00dc1b9430d885a130a162c30d06e50aee15d837285830b041b782c48a530e341d744398ae614a411543c987920fdc21c841292db0954070496b807600324b4c47903e900f601e800c83d30a6416141e783ce07a40a6430f9276251a155c30f1289053e1558372807305940a780390281259e23483c692cb0fdc2094911819e24424b1c13f04652586131839b01c905360a6823286570f04217432986520db419541f787a60f1a0fac1f5045a07da4afc2eb124925761c882830645256e174895987160eba28ec397084212ea063c2610a39030e0638003018512f623984bc92af0a6415f45058ad61412284c5390a110f5e1eb810e92ab0fdc217495380c200324a8c415057907be12c81ee876b0ecc1da842e929f13c41d8494d8732038a49fc1fd0dfd23960b184a111c9140649f8500929701fc04b494987320dca4a3c03300d925161c88372928700cc02449418d8a03ac3a1493f8ade15d247ec8fd06e50f961f2872301e61aa21f2c0eb01f21e72095c3e5025524f610c827692770e6407249398afa14be11585390a5d24de17e8395064524d60f085238aee15b4291493387a60c541404931926224cc07e80f30d3924ce49886a701e21bfa498c0eb01f203dc3bb490784be241a497c03312110f8608083e1078d0c76043831d05fd24b609d81688a9715b42a5492b847e09aa494c8610f0a03b438449278bfa17cc05085ea924b0e2c1d5444f889e0dca491c39b04c61302478c25b11e1247612b838d09be12fc1adc3dd09520fdc48c42a9871a2472151c2a306b60aa2490c37506760e9a48fc45f0955247626f891b84ae130248cc4a7095211341e683c6922f237c2ac44c384c2130a25ec25d097924560df823287b70a4c1ed828e92270c5404b491180fe0312487c081046524361e88412921704040954909811e0032483c39900d6039a28ec397085a130227cc4f90a3915562b785008aa715842aa44f589ea154a2b8c5550ac214922b4c1911209159621a85710ae6159227bc4f70ad1241610b826e920708c40b949018206041411948ff882212aa479c23d11e523f604380e48a2b15bc28a48fb836e072247cc2f7063123de17f837291eb1a7c048875891e706dc0f048f181560392477c3d304fd23b62be88eb84d614de27c853691cb239425b48e9804a239e05780d891cb15e4287c56b0a1d142e2b9850a91c701fc00644fb8ae613ea470c57b09fb158427e48df8ae615c246ec5710ae614c246dc29b0579) (ReplayFast.packedGroup 6 0xd4c4e584f10e66265434f83b10412094c0d682ef0092000401880c901b1056610d89c301ae1ef407987bf0352188a06bc21701ae05643f540d7842e035c0ac8091105d035e28784f10a1e08e410b80db04ee05d40d281911016092c09c80d70412222442684a1036e257c4c24633842e0562287c50f01e6085c0ac84e50ce9143e10b81591109065e1d0812b013a065c39f863301e61fa40c38091105a08e43bf82170ad21afc4048887049604e4026841702c6143428785550af2277c382878187fa1314254477f8862086c272876504ee1df612981ac8ecb086c31fc4e504e518ce319863f0c9713944af463f8ce60244325876509fe237c31182170ad21afc31f89c9098e1c223b2c23913be18fc311856984a615a23acc4df132e129a3a7c04d13be058c28584fe8e67086c399473f93660e82399c4f104e51c2e27583ac8a530e1c12784670a51035e12b84df071a035c1394709882e1c161278387096d1bae1c683ac8d7f095c26a8272832f0e84095809d0d7e139410d819704ae09ca368c2d10ac9065e10d8277032e05d42b987a90496011410480910dd6212c42787db108e0e04263895f0da11bae3d1824b01b604e44af86eb047206dc4c284a10f811bae125882d106220ac1c084c70da30b442fb46bf87421a7e1a989cb09e201ec1d8467786360b1a195c3bd065519c609c89848107020c32dc45305fd17de0bd89b68a53028425c88e101bd144626f8528874313941d0812b013a266c28880eb01de17dc33a869f0c4619cc32d8219132a091c13b827312be19c40ba8191045a095c1c2863f0cee04e420b8467097215d42aa89df028e08e4083864b0d6311840e9469f8ae626d43de46758cea15cc3df45f78fd226d431945a3842609ca288c3a102560274288870701e617dc358857384322632288c99b0dd6091c38486bf132a1c141c280a10d62086413b827302ea068c0c882570bee1b44385804d0272105c28881628aaf11cc25f43a189de04ac1d080f301de17dc0d489b0874313bc1d084f30ce606a413b82190f79144606f84fd0a210e86277812b01d6256c383434d854a0d7c1d34225882e12ca0e3c50513bd056627481a504ed04ae04e873f02b208e43ac812b0ede23d41a68783038e08943be821304ee09bc12989e4869b13ac4944225813a1cfc0ac82390eb204ac3b788f5038e03e43be8611032e2794494415982561dbc2728158838f03e4022861082b308943c1812b0ede129c22f899b0efe1d941ba81c70f0e128412489ed02b21a7c3a7821b0ae5071e12b89e882b308943c18159095210243c283fd094e0dfc2638417096e071c2ba422582b204ac3b784a908121e141fe809d0e7e168c2ab8787069a1d3c4cd89950eca1e041c18467044a15d42aa89de869b1dbc129827503221cca0acc12b0ede168c3be834d0aea05643c1855709d61e1c253899b132a1d943c0838308ce08941298273092a1152112c74f1332089425c436784a6066413a4225882e256c3c24159813a1cfc095876f09ca0ddc0ac877f13d61e1c250899b0eca09244f6869f043609cc129874f027212a425383fd08ae1184112875909fe140c28381b70872152c2a0836906ce0a941d0830493db04ac3b784e513361d9404e873f01f20cf43088993094e1d3c22b846102721d640db81ff0a370724289851b0872150c1b3830493d704ac3b7825709aa27a613982190e650566095876f013a024c34f80f90c2205644f1874e82b31cfc0ac89e513cf117c25349e58e9e131427484d50f0a1e1c1ff82d102f6105c1bf89990ac9278e2728992869b04ac3b784e50699277e09c817b02910d361a6895f87fa12a21a6c4a7038f115c28a855502561dbc04e873f044a07ec0e781c70eb1089613b827302ea094c4f18148838f071c0e48175036e09d41288764825704ac4ce861101fa277a111c4e30759079e11b81c70a6609ac11282230292072428b8502838f155428a89e48257257c0f3809d069a04ac39f87830f0a1ccc266802b043a036403f80930efe279c3c0833106fa0bdc0e349e78b4602c44b5412b869a079c065809d11ea070c4f38733005608740d383f301b204cc09a812b021e0f5424d49e783ce0d342d1803b0e66066c015821d07e60364099807f022a00321a6c95f0f06079c04e873f065e0d241a687810efe0df417b89e7038d158e10e83f30269071e1ba80cb046e168c47a8045007602243be800d13d21e140c283ff05a20e9c2ad85630aaa152429b814b02920c1411281c704d527a61ba85a309c2129c254845708ba11642008305078e15242ad83a70592015c20e828b85160b024f3c95f0f06131426584cd0f0e1e1425384810a39278e09c874e92bf079c27cc35312bd079e04e869f01f61e0c0f3869f13c6011439f823709c61df434f873f094e12a41fe8457132a118422f87810eb21dfc19a82f706f20c142a685510a0a13e44f2c149044e07224f1c2030eb22596271892988c2129a1d5c3cd12c9079e133869f01f61e0c04e873f030a13b4494409d813a079c1d549e1823e07ba4eec2430969079e0f389dd13bf274c3c144ed89da256a4eec09d03ce03f40218610933f086c4e1434380ba05a204ec1e7013a1dba0e5c4ef135902760f389db0d3e010c30880f90f0613c44ad81cb0f0e13c44c889990e9e276c34f878508aa)) (q (ReplayFast.packedGroup 6 0x27c608b816c8857119c25c4427884e10ac1e340b9817202d400649ef82da05bc08f800c92471e940c387ca839f073c25343dd89520f741fb89228c47118431142c385860b024b3c2fd06e5242e1cc89668aaf0ffc1bc89e0817b096c05e441984ba155a161c019018907de14c82e1058610640fb4831837220c2424c84913de200a09ac1d307a2042a008c12f026a0044485491d923a08ca1b4c149130a141c1b48541054927be0be81790fc527b620484aa83bb093428581dc89bb095c26e49eb849a27a620b816293cb0914126885690c30e6447841f785c20b0c20e81f689bb1374430485d807e054c42e800c93c30b540c0824d082e159a4ebc0a912991ee605789e087bb1ee41ee892291ff118447f49cb84aa09ca0aac15503a50a4e14982c69393218c4a649b187da12724bfc29912fd26761a483288027039400980e6861f237c2b741d5861e03820adc1d502b525fe14182bd87220af2260c3970d3e1cfc260415b848a07640ad897e91c30e6407288e101cd26661fa8130932f1234098498f84a209ca21bc3fd086d26361c1880891f30cd447c40bd88f202f40f949898d6608043da497588c20d924b8c4e11109259e43180e692a7102c27087a891eb133c06348e18146218a444c3fd02910a2e215800d00c60a2a443c2d5111921862108860910b102425440d581aa0392095c399084601ac09541bb820a06ea056c0ad01d107760ee8160910702a44ba4333866623e2431c06712a521861cb84c080c701a4031484d80ca213242ec12f002204d242dc08d0019202e1a3880a90b305f40c48812909f04540148130846308c40e9484d80be0032085c10b03a5212e2f283c6837706ec006484982fa060c3e944d789ae1e1a423c007018920f60c481830fe120c612d8232905f0f1c236882d824207c2236c46d08ee0f1a415c419083a0f1a40ec3910585202e14183288837106c20f83c68bef09342fb431186e20c423dfc4c90f7d015604e8054901309344eb47db86fa1f6a2b1c17d0ac50dae012836a8f0b0214424456f849215ba34fc3970f0907b612a856081d30e64074410f87a2043a0e6c1cd0d3d006e00d81ec8ffb12ac206840306e60bec1e341ef822607ba2b7c383131d03a612f806b01d112ce05e856e83bb237c25b84b306c6077421c47eb89d209d23f4c3990fbf016c07347db866223e23e0c25913111efe121841702fe15923dcc39b04c612fa3d4c46109491e8e12a87648f0f10844914785885211bc25d477f88e212ea399c7330585104620884a88e7f10941e34733928e005415e444787e6111a383c46f12cd043e0aa810e8def0f341f0469f810211420a7c2f9029d19d616e89568c8b0874097429385260b0a094c01b025118e628285348c5b139413a4623899e129a2b6c459094d15162a285630c6205ec336456382ee05fc31c45458c5a19140c2863c87c30fdc1f04543827212840a4898509fe237c28584b903ba058229dc4e1094e12a422c84628a1f02dc05d800c83a307441d8416f827a05ba231c40708020f1a22dc45b08c60f1a284c25b072a02f4072448186fa0dfc43d43a1850224cc20384aa84c3096c05580e084430e5405680e28297096c05c80e0828f052c1108146838f0e444b882c682570b840f4407b86fe0e043bd403180ae0db41b882c3058e01ec00d816c803f04ac00f82610062071a130c12b04c2007c4ce8031013a26d402a4261806204ac00f809d00aa1bdc0758663136a00c400f812b038f0274271805483830bdc19a8304813b03bc07a86f680ab217c0768706803f00c4095809d13a6015407a80f10ce60e8400f809107621ef401581a70ac5007e022803b003e0244416401f8fd2221444183ff030a115c11b85df03860224006801f0902079c26284c90952221c1e6845908260fdc1fd84bd109607040db82330392098428c81c7101112060fd81fd0f7a212c057811901b212040fa43a180aa03d4078867304820d943f48885030a08dc2ef80450076220c1ff8091094e022441684c5001a007c284826b0a661554125814b1012041c3de821d03260e82284c1fb03fa1ef442580af023212d606c848703e9092e11b817704950d9627084a680ab217c079866300aa011442c40558fbe0d9402a83fd07fe2184229c4e109510f561bb854306150ec61ea810e86cb08e4048881c80ab217c07986630ba61f7c01d8089001a0d9402a43a1822a04b21b5c20d023204b21b2c0f30cc6007c176805700fa069c3dc417186ca0c0a02ac85f01e6198c2e9803b0112003400f809310b60ddc4308055052e0d9402b836b0ffa277c28185070a96153c0b884c50746129c22b830486d7216c1b58863072e0c34216837308a608a417f436b8702093c26381710ab2237c38284b5082a1194114885d08ce20f4057811f0ad908a61c88289058d05c6168837707020e9c197833110ba02c414480d90652120c24484a680ab217c43082d1003e0ddc1c080db054a14ec2a2850913be1ff402a817106d612841148863029205d43dc8115085a05b20b8c2f710ba02c40b884c5098e218c130822f88e20e4c25f41718a5a156c168837707020e9c19783a101b105b60b8822f02d90e8610e87b885df11c428e424b827205220cbc11303e905661c684d3075d035e15784a88063027409583a1032e056406b80890436) (ReplayFast.packedGroup 6 0x277c026898509fe140c1b084fb0a16145c06f815f03ae072206cc0f701d621fc3cf891d0f99032625380c9082224ca064c123011212a41fe84a7079a115c04880d901e20324037883d024a13240d989070e8616943ae81e7140a04fc39c41b38992043c1fe8243094206bc45588cd03661d0c3a9875d046e04e40e7c1e7038a26120d9c4c907fa0e6447881b311b2105c3e987f7144e079a0d9c39907ee104c21782af077e0f7c4318956824b022422b80910bca1e743f88125102605460ea825f109a07340708233027a220a092c837046a092c2818517073223c442a8a1911f5048e06c80f7019201bc4988723094e12a40c484c9079a0ff44838399147a048c2088a3b05aa27841ab87be82471c8c20b83fd0992090c36281af046e277c09c88d909fe0fdc217850b08260f7c4f482af0096255a06cc0d9095205442538125039a08cc0648843007e17640d98089001a10141e689c50ada0f1c0e7825f0246081c1138a21016207c2113c5d9009628a2103c41503f301a40b641cf8192036425484a702a204940e68233036602440e7826483e30a3423a899c824b036401f80c90bb206cc044800d0952101425383cd015e08442b6846d078e04940fa41b3819224c406c84a70bb200fc0d98461039f07c43dd41b384b602e449d40d9819203643dd8089094e07442ec821d11a624ca06cc0c910fa20f43f184a712be036442181b3147e24c20d9c24908ae081c230882481b303243f1895f01b2024404488250472073c12c84a9094e0f342ec806f08b204fc0d989f4827f096425484a7079a24dc0898943082604fc1fb817283ab02244268260839f1f8c41e887d1006282c09c89df10c213fc3bb850b009a27a206cc0c90bb201bc06c893082cf241c0d740d984b6129c4f38461012e001c00180b5037a01240ea80e1046628440b381f8819303644ec80d913fa036410d822701b2082404884a907fa01bc0b289e504ee05d40e781ad0112129c1d883cd08ae032420b8433040e1d742e6804d11a614a40248943082620cc01b83f7103910ce20b80890122129c1d884a9079a01bc2e1874311a601340248943082614a401b83f7103a1fba064c4a708b2089c06c8209012212a41fe806f02ca279413b8175039e06b404483b1079a1d4c2e488d3009220344f98943082600dc16a83bb07ee12bc219881d1022032423d8467119512be037881d0ea62044064847b08ce028446444338ea610cc257881d1022032423d80a11186283c4634207847206dc25084170272277c52284ff0a060d8c46f850b0a2e12e40b081d90391073e3ee87fb10321da420b813904721d3a0b2c4a70412073412a89cb11de292c11980cf02ca038206cc227148e036451782191469036611380d9030e248c48e894081b3089c06c825304ea06444838a3481b312a41fe84a708ae291c0e784a100de292c5198941146e093442e80d904a2081c0d68274949723bc524c91d0359291e250827704e605d411d825504a2094c51980d9094e12a44e2845707fa250442e8461146d217609c81b7047226144ef80db0a061a9c28b885c844f1284113820910aa092410d820910aa09dc139817504aa094c3ce88130952271404880db07fa1fc441b8a458272290e11c81b71309089e1f2891d0f9502960528226948323b42b74a3f920e28f640180f70db128ee43480f70e2128e60508128946f1d7407586e2946b1acc075873894671d4c07586d881b31da407586f0801f02c400780d89463241c40a4a2f938a23ba215c24908551df63be8272841709441054a2d846a0722515c1bd03dd28a6213816c944f1fdc0fe87fa9433286441b4a258092250c0b742fb88d60bec19149d790c6275c0064a13848e093c42b49fb827208e4295493d834a24f249bc21d1426100c50883ef01a212720f7c20f03dd20761c889fb1039234e0208403001a04761f78025023a04c242ec1ff039109c6003809683e312a4202891d0bb2129c1e6856d078e0fbc13881f104be04ec5004271843a043c044885c83e321f443f8803082e09c425484a7079a10142ec856d078e279c4128843036e104443482d500de1bfc0f8893510ee11d44e288d3050e24dc04b48d3892a0d1c469491d8952129c12a89cb04ea081c0e68191033a2472511c21904e523f61cc8901053223f4485485990b209c44014a09899e279a501c009000a01b20f0c1ff03c124fe12b84d9141107c6501893e837f06fc0f84a218eee14a443b4935849210ac233809f126912c620a84b091a70bcc46949c3833a08644e1442b870610aa097c0ff020204ba50fc34908f21272138c859030221f2105c4e5041609c2482c2551209287604f8128943706f40f94a1983fa215250bc3b1025d285620a81729427083c0cb8a1188ee100a206c40d12fb117425144038952129c201840d12f9283e1fa82f2941b117c2514a0b847e093443f4a09843209c24f2c9e50ff6092440a4a0787ea04ca502c75d03fa1da2501c1ff0406210a113c1bd03dd050e11381c5028504a61248467126a15ba059c479016625a4094899c94030734119410d821a055a4ffc4150ac918fe109863e93fb094c3b24145846e05124fdc2c705060bca4fcc555029127de09a84aa93eb109c4f749f3800201224c4c9890f7520f641e87e3030e21f20b5c103020205aa4f7c06313dd))) (q (q (ReplayFast.packedGroup 6 0x75e0ef81d7119d22ce46a81d7118122c645988bb03be22c2509c00b133e179404b4a11836e150a0b4c05902d1282e264812893a3095448048cb86a6232a4d1c099025117160c181890b89266612f81ae805700ac20c41e188ce07824cac9d106960d3c1dc827e917b0fcc097484589c626523dbc02f13311e16128890083c306dc0f04675880212a21e5c259027608cc0de803f001909ce1c882830ce907b612a838f00260f2c0f689a709d6268c13980390f0905c60b882a08ba322f442a87b7108a1744505876b01f603f437986610076220c507c05b1299283612f805901c1282e45e88550f6e03d442248bd93a20d4c37988bd0cc21edc07b884491fb05dc49548bd89c626d2153c379054d088e1c482228f6f139445e876b0f6e1bcc07580ef11fa19823dbc21b0f6e09dc0d18661117a1dac07580f30de626a442a498f87160b7c1d748fd936a215245ec8bd09ca241c037825504ea28bc52448bd840e198239fc219131d0e4e12a88fc83b711c422c81db072512ee1c684df04ae12fa214c3fd123d0e4e1c984ba851b12a42538a050519076e214873e83af076c0eb88d083b323040ec88bc905f00442c94027804e00321d9c3bb040a06e41de83b3105d15861c7856101ca238e01988e2940b15b406c84a9080a0f1a3bfc3f707be0f1a1e9c2b105020f4c255446f87261dfa0e3c287038d0cd6237887110ee0cd437f453f8a9614fa4afc39512bd035606a89ca93eb139451749e9830209344db49e586fe20224ecc4e50f51263e0c8826e8f0b1e14119477d8efa09da2a1c24d0a85260e02e816c92ef094c0cc826e92e725d404b495f80b225ca463c18d118d253e272899a845f098c267822e9283095c3b2493f84c608ba49dc46109ca129a29ec045008614f221fc4a7087e12aa49cc40b08a524de254892d910a246a252c40b0949248e229891b881601220e5c1a90395246626a813e91f713a44d748f384aa18fa29ec4130951122e29e82a2832f044c0cb848b026123c6272801091b309542d1483b86fe20ea469c917074d232e16f892488ab13c422a48c984aa260a463c2531259230e0d489bc916b0e2c1b948ad87660eec209485d871e0eb242cc3b1126217fc33580ed0c31211e03a8942907b11d4191483b89962772212c02b08490f2e1c7825501c907461ee81d10c4d0a4614883cb090a279c13f45af8b6216cc0fe85ae9067132c41d481589d6129a3f4c353129d1f7e0db8a1c8f971394254474f88c212aa33cc18504d5071626781c48c4313a4442460583fa09aa2f2c4e513cd170e204856989c228322a1c4a1027224e440440df848e037a052c20d014914be3b1856f0ef5148e1bf838106fa1e6a289c3d3050113ee1bf83810c3910461c8832487570db41d542b18562104225cc22d03a512be003804882af03fc081815688ff0ddc1ba886488e70ddc1ba867883c7092429181e288df11bc37d833910dd11be19e83310df910e630e80ef0c0510ce2038409050106ee0dd81d301fe216a212c1a700f9106607f8101025910461e782808117022c43143e182f220021eec3dd0c4203cc39843dd81ea03f430243b1873a24c41d880ef01f6183a1d8c5eb01ea17d21d5c371058d00060008846870b04e41b4436180b6088206fc3850142037a134c9df0a0220220a2c23f070e05120e2c69f0805051626484a1030a08d409c88090aea15f42aa89fb0a6e05140e2826a8457096c3f44165848609043cf415180b6157a09fc165027e1ec409f87cd027e00440a880430c4d05464cd822b027e05441038045132627943d287ad02f609a21a1c4a7075612a2146c3cd082509a639c87b50f4a1f0c3d680db070e08e41ff84170a8508ae09f87ca844f0a1c1964151827e0044313413f82a2086409f4207873209543ef413f827e09da0b0c113068504fe10c801103461a3c48e8619070e036c0ce86370322190c09c824d0d1a105c3298239094205d44c7865f036e14bc29584390afa143428984b902c2076425380c988ae0722008c011019204fc0e841f1836e27ea0f3c0f10eb907463dd81b381e21ce2064c0c902cb095c4808397018f12fc48d842508522462008c01102ea032406388f310b1004606480c70021057e107811312ee1f02008c0c902be24fc09f8931043a188c25384a908ba11640d9810f072e1a7c20c801100de032409f81e702be0fbc0f88165072e07420f8c0c9116a22ec1cb84bb084a0f841e388b303b2173a0f3ca03072e1a7c0e8c73f097506ce239846f090611fc087801082bf0324063815e82cb169402685c882bf057c03789c5035d057e064815184ae288a09fc123019104963da87b103fa1eea091c26312020f72036c007000601b206cc40f12f9032606485e701b200fc09187250112049443f80f113ae1e7a092c0c901b2048c4ec8724824703dc075887f145e1e7a06cc4a70192179c451806f0fe6061c06c87250112048c43f80f10f3e054443f87f3012220e411c84a703a212a41fe8457114620540d78a0b0272277c28185050a2e04fc09287cc827f08e40f388ad115623340e2822a824b21fc3f98091107208e404484a703a2115c2f38269043a234c0e48943036e098442b412381921fcc451818701b21c940488839047212a41fe84a708ae01bc104816510ae1e7c0db80db14261f342b488150272) (ReplayFast.packedGroup 6 0x11ee0c587c088db08dc33c4463845a240a22dc35310b910de21b84aa8887241c00f43f9879a02e61fc802e800b001405c405f800a017a063c005018d10f60028484886700144714027800a009a213c0050efd0d6e002835a88370014502428d800a0a320edc00503b50f2e00283ca876700141d94403800a25aa01ec0050079022e002808a878f001442d41c5800a07121e2c00513ad0f0e0028882877f00144e443b9800a100a0eac00503a90d86002842683ef00140fb4281800a20aa13fc0050981077e00288e083b300144854063800a018a0d8c00510c506ae002884c82d30014497415b800a1c1a0abc0050ff904be002841a820b00142364103800a143a080c0050a7503fe0028462819b001422d4079800a2422017c005078d0036002800c80570fc413f400b849a2392002c02f00160014015400b800a002c29e88bd043a25ca017c995000a00bc0ec8078805f16e401789d10b6603f402d8582805f00bc4e885b2805f157c2de84a10b7200141df8101078a03f407d802f0486160c2cc80430206077c13082210b5616b42d8847b0b6e05dc233856f117622a4468857d02b623aa004c13913d5001600280090a7a10ca004c009008a00141dc8569050100be2dc84cb0b7900160ab802f000a04ba03cc5b30b3a03d42dc402f805e0114004402f800a06c400280cd00f200bc25580ff0b6606ac483816881ff040407f8491132d0336021800880f300241e183b90086104a017c0790011001600481a90342069c0cd81750b5a16ac2d9823f046e0014017853104d607ec11581050b5d00be0028009034e06a42d988df09c21e1c2de802f0b6215bc2db8361136a166407d85b8805f00141158008800b002417684430b0e10f416081a70b3a06a42d983bf000a03d407685b90b32249401780cc8b0f00240d381a90b66167407a895b0b71110e03a8008805f0e244dc834508860eb2004c02f0012138449b458584be08ca2c0c2f906820e44143883c83f304540fc40b989ca100a032c44907ee112a02fc06500be003405c8a2a8aff12bc04b45618782104a29ec45f06c9121605c80e882d709640b5442f84a61cfa1b6c1ff0fbd058612c816086230db41884419898e27921eac4d10ce90576480856082b705740ad41dd894207720a2c0db028905ae0b589ee82c3064c0b04143843e050a145c3bf05150a461088a1e851f09443f540c784ae1354063426d89a222120efc0910b7d06ee14782c0820b041407f86b0805706c401585b3025e00bc1e183b90086011420981bb095500ae01781df0055075e0db8a38805700bc0eb826d020600bc021802b02d3167407a816884db0f0c1df842f052200bc1dc826d0b7616f420b8043008a16ac20985b507fe235a136c26d005d0a4601785ad04db010c01541df808600ac2dd81850b55075e267812e836313940974169932a16e20abc4c5025f00bc1e183b90a7900be0178595025e055c4ca859282af00bc4e8858102ae05a4017890104a6161c12b8597098e27942ba841713a216041c384a101b61e142c5823b012216240db89fb0b0a011c2c882d1090905a601789d10b0205d44cf815781de15fa097c157132a04ba0abc995005e16542c6890104c6165c264825b0b16097c2c3859313ca15d428a815707fa12ac22b84610b4a16220abc4c913ca15d42aa837f04961efc2c282d1008e1642017c00900de26541368901005e1314254892d02ae098c0ef415780de2654136812e805f09b40eb8157005e172a0abc4610b4d00be2d38457132a09b40eb85d9120201bc080800b01fe00240e185a10bb610642ea80490b3612a40ab816904be098c2e381b10bba117c248848d13ca175c04b81310af60f5401782908833265413681d70bb21684480806f0b6616a425483fd083116a6136806f008e26542d38901037606bc12f812e8b4f01bc00484ab0b4e27b448d45a78956166e1fe899504da075c2ec890100de106609785db05b6097c131841883af2404136899500de0f0c1df83b9078a04bc2cd80fd04be096c13180910b9a17242e785e7046a05f40fe892b0a6214cc29a88df0a2a13dc2b785a50bc6115c1b284ab109610bc1fe841703ae10d22d2c1fd036e28b22d0c97100de0024491459f840a074a136c06f001209b42c7c4e90c4226bc024426d932a2744480826d04a6095c11d80f30b52167c2d3837f082e131c16d8181090b192c2b2426d80de094c50183c3077e095c21783b9078a17242d2882f1096179c026826d0302105c45c44198bba171c2ed835186fe27a20efc4c503be0042148c5d70676174a0efc1df0b82176a0efc4cd098e17720ebc2c905b20b542ef897f0bc105a6021826d025f04bc2d0858101fa1692097c12f01ea03cc2c6412f8bb203c42c940b3842202ca066c351051d00ae0b4821d005604bc1f983f5132a03342428291105e03f42c740cd83b226540b4821d005604bc1f981df0832040406681f503ae162c07e85ce83771234248812e82d300140048169042a11840dd416982d226542cd83c30772129c27084ab008a104a2cdc59b01ee03ec2c9459b8afe03f42cd41698016244a081c1010206097c0b445bf846a08dc2df45c5894204e420b81dc8b83132c2f441df83be17142c281850b29077e2c685db030e17020ecca13020a03fc10986b083af22cc0eb81d9117d)) (q (ReplayFast.packedGroup 6 0x7344c384ab076e1582036c0d500da1884062c8fb078501b606a893b0bca025c3e5806d095e0abc2728369010603144ac801080db0da406a84e51336030c3e5893b0bca0f5404b84a7010626440a9806d04ee086424182a9024e1cdc3d587b3009a22c21eac003012d0f1620a83aa871b225c263889882831c8419e88988103001c0408140836b148c3cc87510f36131c4f4415d836a057444e436981aa0c1e12a82b2807313942f2893b0072025c03f896c85670e640ecc3e703b1035615980d501060c1c07880f713a61a92183c0d50566020c3ba80eb13a61bf215ac4e7126d09d613a84aa856707ac06ac083071a035443b80f1056a1e5c29d809307410436270840b094a036422c810c822f065408b864481ab0e3404180f3056603f43ba8971012621bc1ba84d710f61284041886705a603520efc43f094e12ac21d8a2481ab02444118089012612fc430890703be0e641d783bf0fc2210406a8801047600dc11c81b70272021c183836883ef0a6422781f682b7147434f83d508d2056c07f897c878714f4287438d81060e341e28877113a004426280f101261e5c044889506b2227c1e187ef0a7622342ab890710210f161c6808301e603f43ba887906b20a841e283e1920e20021e2c09310de02241ac887b07861f842ab853b10cd0f0e01f83c485430a8443c84c710f50e3e1f5848d086d076e50481da871b0ad404143538c46282404b430d807e10f2174c40f080a00ba15ac2b30e3a03dc43b42b381fa03e437e42a1899a132c45041ed8736098c0f640d581aa0a82154c7ab03021f22150c7d102fa1f8213fc0890ad200fc1e1419d833a241213ac457061109be2628217882e002a0d6c9cb04ea085c0d641f3843625da0e4c299061a0e5c32d8372836b0b6c443416787e6126200cc29700320b1a0aec2db05a6223a0a6c4ef11dd03560c183e0818b03cc07c86a48157095c26c85a28107020c05583590d1502ae05580c501aa138c4e240c58156020c06280d5056a26640ae40ab8d0e02ac0a685990cd1053615080ab0d0e020c06a85fd01f619a412a814d01020762055c6870106035413f82a10cd2024432880ab03fa197413081d5128625c40d740ab854219a404886510c6a08dc121826f010603540ba826b0a6214cc46f8515107611940558457087e059a055c237010616940e4865d036a1894055825b041a07ca150c7a3010509fe04186870bfa03ec2cb866884df035426384cb0d1219a40d286248107185c137866901ea1a1c4e9808284df03544e386350106185c06d80d502ea139410d876513361afc11d82530cba1a2c32084a102720244254865107fa290a0c8c353139d020e30b80db01aa17f407680ef0cd21a1c041868b0942093c27589c50c6a269c1fe84eb01aa05d44b2899b0ca219740db8239130a189409c819081070e3415484bb09be144437582b30542020c1b94191832219020e7c4e308b505ae20a816a81ab03544e981ce81ab09bc334827f0ca208d40e785fd01da080c30b815d0476096c12f865d0c82035415a868902fe09ac2998515088e169215ac38f056a0ba206ac26f0cd203b430b81cf098a035213fc965039d09be4d081cf8d0e073c137866901ea0d6430b426f9356073e34381cf0c8209bc33480f504fd09be0e786410d0e094c137821b0bfa03bc13fc9070c2d073e343827f0cd203ec2fe80f50c2e1a2c265824d06fe12840488651046a166431a813902ee073c345868904d20ffc29d867a839f08d422984e106ca0ff408788ab119a115c0e7459981f617f407a8617097f00fc1d7427f8d0e12fc31a84e5137628bc13f44bf8d0e1a2c25f8689098e0dfc49d86510472192c13444bf8d0e13bc4dd88ef04ff17f4077861683db133c06c84bf08d209fa0f5c4e301ab0ad442e40c5871e095427581ed01aa1c2a042c1eb010a03122cbc25507320e4c4a180e686b702242b480410785031600b80c486470d6c213832289870954261459588ea11ac017459385c607a22c8c4e5027d163e26884a68b1b103c25542bd85060a6416e82bc8b030294012800c831f0dbc2198169002a063a248c4e509210f7e4b883d2851b133c23784a907be133c23783b902020fdc1464491856212a21e7c0b10557010400641db872e133c25384a90d3e116422e81da8173247c248858105560f3c23580b886df0e5417c80e306de040a13cc2fb04f20a0218ac315137e12aa2c3c3950b0d162e2708101069211d44d8448f8952123c2554589872a232412a843301c9161e02d80e30076040a2c1c53d07a5031e1cb80c68ad7024c1e9405380760eba027c053009e00322b4c25f0356038229fc4cf002114ee02083ae8807052c12d80e1016b02d4201414b80a6052a01cc8ef04aa12a448e8a2f0b1e00e40d68233010206aa26dc495092e129a269c4ef11b1130e0d4862c875306a413a435992c210cc2af42a187520aa415982c482b30a8429f830281af056426980d68627136c4ad42b5871e0d2c1a989d509c62594189809706b215ac15a84c28a1f12bc4b9444788ae275218fc4570955076e0ed83f9063e0dca1d7c089078902f60dc80bc86b30e3c1d7430787fa12aa0c7c395138104be18383590615043609d818f025e111c08644c188161344254449187220d0417c832305120aac14e8078890b1d8c32c80f31085) (ReplayFast.packedGroup 6 0x3bc318860f0cda0b441ff85f7120e18f20a1c14313f50c3600c83c3052311bc00c815f01aa03bc19c8481127203e4148405f80be0e82152c94b1436025a148c3770c1e19b416883a70ab2237c2b784190cb20c3431e425384b60aca0afc01902be03e4129843904aa111a129c0f913ea10e20afc01901f211bc03680ef0672057c14880ef07860dfc30d860705a20ffc2fb82530c11057e237806d11f60c1c1bf83770c360b441d3855911be15bc20c860d0c12094409d83b7121e018a061c467063100661bb846f0186057c1b7848110f6220419c82d1074e156c2ae852d09ee0f3c1cc805b120e283c40380430fce0ffc1fc84150182006415243cf8186057c243836f840e11bc4f1852306ee0dbc16883e106720e9c2ad8555079e03bc021874707fe04e40bd8149047224ec3b043e181de1e6a1b7c0ef0f41057e061837708de0dfc1b7815f093e129416883e106720e9c2ac88df083215bc24b43e187c20b4420c84170af213dc1fc80430fc112962e888790ade119c1b6809f0aee209c27a809511f221ca24fc37f06ee127c16884a5067203bc1d38763061e15620afc36f018611bc115837f06ee127c16884a5067203bc1d3855911be10643a6805d0e62043e0c98113021e057a256c193023e008409644a581de1dd224fc0ef0ef10dbe06180ef129e081c1bf837708de0dbc16884a506720e9c2ac88df0832127a252c46f06de12944f18750894b0b4420c84170af213dc1fc80430e810dbe2e887990ade119c1b6809f0aee0dbc27a80950fb61e5224fc56f13c61d2a24bc9070ff1030e24680c301de10740d38730883b0bb4270810107da0a3e20e8448818703bc23781a909de0a3c47782770ae6030c39b833909b6231404f872e816b052c05a448d941e13844ba89e71295015e0e087728047015c011448781de1dea241c1a9051d11ee227866c88eb11d426684c70e0511d639384cb0e0111c62f680fd0d79066611b82350c5d05360cc814c88df02e41e94023804601f2235c967012d11a630e84cb0c1d116e30e84c70c35102e4f3840a832b065420f89f0889f132c266869084a7094c223c5e50c7e15fa21dc43b02011106077843680ef066c08084e1083e0fb4090816d00ee112221fc20f0326044c0168a06887b066c08084e10877107c1f682ed089110de21b84cb099a1e8221bc779098e1dea219c3ff084f0b441a6850713bd036606c80f301f21a820e3c39d07ca071a1a6c3770a9e15041a643e78bda03cc34a41f1849a12840f8407f8a7a01fa116c22d02690f3e077875487970b44169860080731e8c01c43b587ce01bc1e543b386560ed2004c17b00110a461038596814f029c1e74249898e0a420f0c24903c104364a9810c82b713440ad43a1827611ea1a3c2590765065e107819683c3027c0f042fb8a7a25ca13dc34704f60e82120c23f048609043aa4283850603bc1ac877105a21de2141c6f905a21c0213dc2f907220a0c172895d05f609ec2ca828111b51046267846e881f0ddc1ba870c880b05dc36343f987fe101214dc23711f9089e1c880b90952129c494809712960f3422c82fd12ce0a6c1fc8595044d102e494857e809f0e54046803b009e040c071440582f610d21f5c86b098e21b21f3c3e7100a061c3e743e7830205e43f243cb8312158c0c187d4876b0ed421343278912125c19343b7918e047c1e5436f8dca03bc3af432d8a26127a192c32d090e0c921a8c4c512510a4616d8350816702cc1f98290857b04ec2c24279868e0e44141827905790d0622e858c86530b6c169886a836b11d40da841a8647184419d8614817b081405e41d983b21bd40fe86e685d306c417e82bb08210a361438475065106d6235847d036907661008203103506d617484aa835702c40ec418d807e003203fc37500fd039e0de823281cb0e5412f80e701ca02dc0d5407f86ee222a033c067036a01fc1d8818d04a618b20ecc0a70019071e30d80ef0c0103662fc80ef0c2501fe0ec893b03b2019c146839109ca179404b89c50952129c06c82770ada106c26d83d5128e0bf403f84830646071a146c9db03b3019c1d881b58126011c1e9411d88e20a344ce4067872a019c12f81d880cf16240ae836f00ce131408e80fb099624fc301411d898a047449f866e823b131c49c866c80cf0dbc0ae806701f617bc08e81b506b2180a0dac1b50be208fc28485f3046a07f449c860102fe23b420c418f8682063a033c06706b219ba033c11d095a019a08ec3950552038a033c067036a05a449c8433012e047417e866305760d1c208436f82ba03f407c836f098a0edc49f8702876f03e407e84c712721c021b7c15d01f203f4367839506b21c0c1db80e3016e02ec1b78097007e0f1a1dbc0470df20b4c0338169036a24e421980970e020bf41a882bb07fa123c2084369811a0efc154c03f020506d604681b082bb088403083ae82a7106416888d2823b18f4337866d0cce0dfc263841905ae245c490410f88ca12c40b6406d81aa01b40a984a906d2020c4cf810f0c6611043f4873701e61f1a087c06d01aa02240498153094e116417f899f138a086c04884a9021e1df408e8049006e22d406a806d0122054c254810f133e271410d877d023a1d94129894107fa0da4041801102ba03cc0da411d84360224002811d0555054e27280d4824f)))) (q (q (q (ReplayFast.packedGroup 6 0x32c04b875d12960bf4101832700420a9412c8752821f076c0c283ff046e0a7c0b080ed0f3e1e5c264838304d21d4c0878738804308dc010425d88ae0d92128c13902ee146428a85050a6605243c0829a80fb0b9c03e42158a960c220fcc243148107960ed887e833f11b4135817f0fa5008e173802282c315ac00b413f859a0a8a09bc181001504d64e28277092a115206cc815134e0f342758049082600dc1e083f704a1005e06c801682130cac17f40d992662752062c9070d9d01d616a81e4804300844ef406580ca1014380406582fe05ec35e40218c720a6a00bc02100ca031400b40658042005c27485730d65008600b8939002e0f0c0108065002e066c21d406589c2005a010c01709c201d4010848d04ca12a417d840101010086176813500ca1aca00bc01701b2005c010819f09ca26b409f4021802e008406cc8f10bfd008600b89e30e461c4436283ff002e1b6401085ff00220b5426284d503ca1c92010c6c50db2005c0108725002e03641c380170212131449d813e82131c8c38883ff04d208e437180ab812a0f4a010c0ab1231005e00b80210615005e00b86ff0e461c4436c817f004217fc008893105aa13141ac87250566096c378813702c207ec4c481fd0dc6118408484b882c324ac10f82350dc60da4046871d13460efa09bc4170a6214d446f84f7131a10d438e83fd0552123c018c2e91299008602180178e46097416287250dfe1c4436283ff120e24c42ff805d0d4e090c26481370de20c7c0b0874f052200844c4846d0a62237c382856f082a1c740b6803107220a2400b83251251008610a81f9022a00841e4813282c31bfc1ff824309921b8c0fe81b708da28e4299871d0a5a0e4405c8717012e259c14b82a6826f0e1c2648237030a1acc087c05d021e05842ba813713f10c7e0c986b2861717fc4838930858b23d412ec6ff0d8a08dc39181850e221b6409c82c511be097439284c9082e1c240e581dd0d4e17fc11586f0858b1bfc11b872307fe13fc4ef425d8d8a1bfc391871107fe1b6411b8623099e12a425386e306a625ec22b89df121e140c12e85170b4a1bc2150c6cd08ce1b5a0dfc2590226083c08281be850704f402441cb87fe072c1344251871626d41b983ad058a12bc4a1867705fd08b61bc83fd063e0c2a0f2c9e903970d5c4f040e78276096407340d9840e1a9a000c263073625840098001078d02d605a8960818701fc1ac807f003203ec07780c70ee101fe00c807f018603ec43640c3803201fc07780f90f22081c33f407f80fe0064237837f01b2072c0f280fb10ce20fc19c836d0186207c17b809510c9079600c80d901f603bc12987708397132c1f540d9860e01fc00c846f129e072c06c84c701de1e3a06cc37f003203bc06c41cb81de1e2a06cc7670ade0db404f84670aee1d6c27a809511f21e2203fc1cb00fe03620e5c0d9073e0942061c56f013e030a06cc01905060a84262801908de132c07784a703ca26bc22b80d9125214f4116840b103e219402c81c1071a20fa06cc0190542132c07784c5135e11bc0f280d903960d9c3b8438d83c2149c2a842a180320944141c0fb01de03e44368791098619fa128c97504a1072e06c81cb0ee10946237801901f603bc0f2825109c224e42058059098620fc1b6881e84a303bc07d801901b21dc43ad81a906da1fac128876683cb07943c5422d91f60e820f2c06d0986219a0b4c57709ea23e2070c7a908c2254c109863f127a08b200cc0fb003213141bb846f02d203fc07081230952129c1c682a11252279c1fe845701f2252c0f284c7105221d433782f7060a010c506854d0fce201c282823913bd0796507866c81c303fc0b48019098a095447789cb145e12a425383cd108e104c07083fb046607940e640ff82d20064262837708de03fc25484a708ae0f3406380ef07621dd4021873d08260fdc31189e7097a1d5c3b98763047207040ff81b7134903fe0b480190506110400c84c501de03fc2b9873a850700640b48441003211bc1418377098e1314253845701de24ec2f2875f0f2a07042a3851f133607841d4428381de0a0a1c6c339067a0a842f2838c87531dac263876c85071e64263879a82d3056c141816907850c6604f846711f105a6246831880b304041dd825b00b2020417d405980b2100a0a5c14b02d2100a1d0c25507520f0a1b7c57111f10c664ba828306320064262837708de03bc1d887750ef61d5c1b2853d08ae1dcc0e085470a3e07843b182ed00ca1cc218cc01906ee11bc18c83c303960d9e262899b06ce03bc19c81a9075215cc13b823b03f617941b284570e761cb4394872b0e5e1cd42508239036e04e428d4319898a01b42b980ef0e6d059e176806587e6069c10784490896019420381050932116437b8a16826b11843d482050372101c2008135020a059a161c22d13b10a0e00c84c5135d03fe07c843880eb1344210858f05da12a428e844d01fe0f641f1844900ea0b0202bc3b50a89006607d801906b20c6423780ef0eea0ce41be801906ee0b0c14183a70ab6152402b4319818e006202bc4cf13ce129c22b80ef00ad0b0e0ad801981f60062148c03b078d08c64ba846104621d3a0afc22b00b6253404782c2803300640af8291061b03e43374231906208141fd890d04610a46186829108de00640af848101f2) (ReplayFast.packedGroup 6 0x1b3c00c87fe807b1b3c07c863c8057135c009802b09a61b2c310807e8057004c00086cf12e201fa009c01302a20182009c061040e00ac03080130002209c41481e1033a00f402187d6807b093405a803d103d067600980010dbe01fc02280608057018401588c300260004030802b00b60bb421287ae8057018410380610026000436f802b00fd018600981bd00c206b40008649033a187a0dec1ad00c2004c00081bd03da131449c81e10436272a0dec1ad03da01840d680010026019c3d1882910461204023809308fe011c049881f10420b4c19883a710c215641878816835b018400981bd037e06b20f0c827098e20a20d6c4c5000206b441384c706b220a20dfc061037a131429e897106ca24dc044894308b200dc11082ff129106f61ac81bc835b09540d641bd80c21e8c0308013000220a43eb81bf037a209a0dfc24d016a14ec40f41bd873201841b28089075e0efc0ae829d06220dca030c00100260184051c5e5007309c401c40618c9203e436f401381460e6c131855f002601841e3417b898e02d60bd80b48147024400081bd040e028c0df80a3008a1be4381804312ea070635e824d0e02019405a41bf92ea11d20dec00106a223cc0de85f50e061d3c4ba83fd04921c020dec30d018625c447f874f01f20ff402b837f0cda18c420b81390bee002c164804b07320a42051c0c300b60e6405182a2833f15bc374416186720cc438d400182c2067c00080fb0d9506a62668832833f067c0b0c05302c1067e0cf815102c1067e11f800102c206a403f86e70dc2132c02186b902ee02d424686e4816b0dfc20b83ff0da1000605a816103520244237800100fe1b4c36b86dd012a0ddc1be84cb033e25d436d82d1074e156446f883b04560a820d4c04502c1067e0cf8339067a203a0cfc6d506621b5a05ac16102a2067a000c0b50001067e0b0804301220d440cf89750546030c23787150d921c9c3908237012a0ffc38d8331084d067e4ba837f08c202a4061846f046212ac1fe819f046e09a4125871f0ba20c3c27f419f86fe1b0436382d10f7d02a614b84aa814707dc4f6403d941e028c054803c83370b6c169871282c303f40b0826701220d6404986570112193c265886102ba0efc32380d5013205be233856f13161f6a0b0c26702de133407d80fd02c217bc1ac874f0c060ff41bf88090f7e15d416885550bf2092c023847082df03ec07e816112ea18020b3c17d1301058607d80fd0be1051e1c380a108ce078a02cc059131610aa09fc13f067e08b2027c043009d01661c18318809f013c270892900b103360cd84231305016602780590057102427084a308b2170c20682f1050200ac222405980b2032c0b0405180a205ba02cc059009e02fe27481a904ee129c0808493017d02061c181e108ce027c1b74059809e10f4027848d009e114c200853d00b2056c1328081012d01f64a58a0e80b3013c241805900fa1eea02cc07d009e25c402c801701da1ce205fc2ed051d01f602784e102cd013e066804f017e21f403e804f017e026c43e40cd809e02fc2c8887c81571ec40db87b4809f033402780ab00fb084c31f8461058500b602e802d00f903362c8804e8157013c04dc4e50ae5013e02780cb033d013e04d8907017e051c41280cd108602ac04d86ff037a013c43b41bd941e026443f8803082e0e0c233842b0aee13d447c809510e1051e04d8907017e033442181b70dfe07fc055887f0136200c20b89350b0e21da066c22b013502ae0a8809b817e1ddc02281db019a02ac37f8843013621fc1c38045104a051c2378876828f119c0f0836d0a4a13142a989e711f221c2083c17b0ce10336022810704b2051c0dc874f12c622b420980cd07a2167a0a3c0bf07ae041c01d814700f21eec10784ac828f025c4a581bd03de1eea083c0bf0eee076c43f83870fc6011443483ff100606fc41281b90e9e25ec119817b040a118449484b9098a041c3848501028d06fe43f83ff0dfe08e44ef82690a0613142a589e7094e089c438845710ee0de40e0402f837e00ba0a7c395029d02fe10f80bf008a2242151c74f052f016c1cc82e3052307a41d98956821f0e5c02e810e843f02fc10f80450fd9087e02281db030a08dc0cf80bf11261324121821f0f1a08ac428820103f211b4446853112be1714406421f81da067e0228160821f10b42c940bf817e1fc411b829f02c2032c087879d033e2154100821f098a129c49489e708ae20dc4a585a5141a0944409421f817e067c42a810f0f3a0d64451829f02c2161c44e846706da027c1c1856f106e15dc04a84f511f2226a0cfc0bf021e08ac3ce410f853e03b40b040bf817e0a7c0b0810f0fe6132414887dd040203b43a1821f120e090c26487d3033e237414b421f8402087c11a8a1d0fb2013c3f74297899226342c387ee852302fc14f816101da08ac3a1410f853e05841ac80ed0e8502fe05f81db07fe0a7c0b0810f0522241c2c384c9030a08dc14b87fb102208040fc4297899208dc010826904020e0c429429187fe215c1008a31046e008412884c5094e24a422b85a51071043e0ed80bf030a08dc14f816101da1da43cf8201099207e42378796817f0a7c05f814b07a502fe0ed83ff053e0584065810f01da1e7c264822701720e4414b81b908c2081414889f7017e04644b4429788f2)) (q (ReplayFast.packedGroup 6 0x1364355402d8376030c23782070d4a0df40f686a1033e1a5c20e86a905a20e9c2ac80c711be1064355401f8376030c028819f08de026435086a50d4607b41be815f00361aa4168801f074d006e0dd80c308de0174066842305da0b0400d802d0d25057e0dd80c308de07b434e86a103921a5c11a841d0d52052e02184330d2904a60a986a88133241c02881bb016a01f2028c5e5025214f40dd846f0186241c35086a50d521a741be82d10132010c34a818507fe025434c824303be159434d805d082a0964028816d023e01e2094c5e500cb06ec06180650d2e14f435486a10d3a010c11f869502f6026650486aa80cb06ec06181c90a7a081c0a880218376010c0f4814b08de030c01086d70d86084c37740218376010c0f4814b016a11bc061837d123e0ff445689550042283c0af8099059204a403286db0d9a06140ef40218e4e1b7436481d9004107a606180a90d9d019603287bf03be1bca094c6c90d861af409486ba839302d40008698838b24e400141bb8086000a029c53700a500ae237802a835f09e413d4053846a014a0cdc19b002d01862378060805b064c016419f881e005a009c0130fed02d60e180b480ff032c03f4019853e0062061c0cb018505d6262838e822b14f41ef4027804e239c00640038006179408a4171882a05be14e881c82c713a4310821b06aa0fc4196415987fe27fa096c0c70cad04562488002821f0bcc0dd40ff8cce03cc3b9407b8ee61dbc038c37705960cec038855b074e0d7c1ae815880e314b42a4817080a708f430240038126000c1e9401f8ab6152417b8331060500764058314800701140298003003a1cf40798630803b03d40fb400392e2000c01e8045003a03cc32482390cda0e0406d8053073a0f5c04482ab003e06bc31e807b06d612140db8543044d007e04482ab008a000c00e80f30126199c01e829901fe0f5c336838100a60f74038801f05ae045401280930cce0dd419d89210ab615742a484f7060a115c253821d026204b40ba838e80e30fd410e884e803b014c0018779008a183c16d8187007a1d5c11c809307ae1dcc04482ab003a06bc3a68139053203fc03d802506d61d8c0db8245021e229c45288af0a5601c428688b7042e058c00a839712a1043e1ba860f030e08e416e82af003e12ac19d8457060a151c2e281c503dd01ee029804507b9007604482ab0082000c02980930ee600f41eb8779008a183c0c3829900c60f7407f810f0516007400f819f06f607a403d401d8ee609cc1428775039200740f78099015e05bc3b1419f81120aac08a802501261dcc30782db041a2482087c0930ee60dd430782db05ba0abc00f84ab0676115c18285490ab60e9c47a807a81ff0bd417b837307220352001c0f501fa011402980030c1206bc01e860b073a0f5c04482ab042618341b581d08007014c07a804501fa186c0c2803d0c1608dc04983d70112010415580690006043c14583dd022a067c16b801f050a09cc00e80d5039202bc0f780ff0c19067e04482ab004a03f407a80930c2a0dd41148921074e007c197828507ea067a114c185041b157427b821d07720e3c098410f80a6011407e80890556000c034829901ea024c30a8375007a0b2416e82af003e0c8c255892108ae0f74106855a8007043c00184fa841b045430a860b0a2a15242d283050c1a0bd410687b906e60adc231421780f6085c3bd4227838a19ba0f4c42d03d104a60db81fd025104ae095800080a7024c02941df846a03fa029c35900a506f611c8426824f0d6c12f81d50112012409e823308a2077c093405380a614ec4a18221009200dc4f98089120e0e641df8087037a0dcc06880cf06ca22b44aa865b075625e41ed849a842704e40bb823503fa094414d85a50a66115c2aa8889095507e60bb80ff83fa07e201ec03d06ea0ddc04880ff04260254022821f843e03e40778614843f1a8c07985fa81ff030c04a870c807b070c49d8091016a00f407f410b838602d407fc907076100f64ba8091008a11bc06181c3016a00f410986a90d4a1a84168837d012a07b41d3855911be042c31180fe842702440e189070169083e3b880fd0c2507de07e860683df1dec07e861c81bb183407c869a8007000c2168063053208a204dca150ac900f631180f501de03740e1893b007a024404a80b50df21c0c23786fb0216026c3748161814205ba0a0c161028107b635183310d49078e12782470de9043e1be8523021e0352085c461095609640dc820503a6258c1e88347040a06e4230802f0215070614c8063050e0e441b082c6837f01041e3419f85ba0a52014c19f0e05007608a80290039066e1e5819b0bf106f604384aa816b004c000893b016906b6493816f0be506761be82db11a6263205ac19d076201144ba8623008611d4054823f01ea1a8435486ab016a1a520cec93b01f603bc1d8804500321dc207fc69b0ade1aaa054c6f903821c0a051c61d01f21aaa04dc0ff0df90186061870e807b011404883b08057030c37e40138002004c3a480f50fea03cc31d809b0f4d004e048800100261d2407786ca802724ec00080130d2e03d43674013818601141d880018026000401580910f461fd2015c001002600ac01e8061040e1fd2030c0a3040e0182051c4610c4602a201ec19d014600f20cec93b007b004c000803c80c3) (ReplayFast.packedGroup 6 0x7c07980f9085e1a4a00fc30700de03e407981c70d2e192c12440058002008407c806f06fe006400283b10e02007c036802b00ce0e54072804108e21b3c08184170272038c0258136803f03e4002806f0762031407c80050e02092400f83fd06ea12ac22f86fa803f0c5c00c839d033a09242148334800b03cc037837f0032000c0498089008e019c01f832900da008c23f801903b61dc407f807b06620d541d3855911be14bc1088026800300840028019003601e400d81db0002007c01e80390be900f600c827f0005000600d800100a2020a000c01b003e000400c803d0cb20db40e285f4807b094c00fc01b003207141d84005804201c4183807d0036071c03f808300ce253c00f800508dd007e00c803d00360dfc00f860b0c1217ac06e8607083207fc0db823904d215d41fe8515019212aa00fc019007a0dfc06d80ef003e17c42f785f30472284203fc07d0036006403f8047007a253c04380ef0be605842f2821e810f006430585eb06da037203fc3170032030c2f2894f035a17ea038c01b03b6021c1d885f500fe042c0478083072a01c414c846a811f006c00c80870bea042c32483b106da094c32c4087803619b41bf80190006024c02380670cce11cc332806d06620b441d3855911be10642b7863d00ca196203cc8fb09d2000c003402180f2021c07980f903b601f4010408781e603e40ed870300461dea03cc01b03b619bc03e860300f201fa03ec01913b6000a03cc0ef0726187203bc299128900161c88299000a13942068967077a0702038c1db00fe053c041406989c2001a010c0210d55019600c800300c30d0401f813b04b2039c48a8233001a0d8408f806908c50176170839912de0a2414c8967055501464b8846e807325c403f4021860e076c00c80210e0500b60c181890e89008e00c8021897e000a00dc0190035007e00c800307cd0066262801f00320084011892903520782011c021005a007c2628023099a048c311875e804700b400c801f098a048c3118756804325d401180fd003e056c00c80390002043401080510186049c36f4051803e056c0958039805a006400f876109961d5a016c0f3007200b400c8021089e19b4263866e807303cc01686230032007c0108655099a1922016c0f30047056c4ba8019003e008432484cb0cad006649d8023003200842f280c7005a1e8c01c402d803e1d7c2638760804703cc010801f00321954263812c80331314070801909ba188403f801f00461a640a681c88047006400f87a30c661cb200cc4c501c2188401180f30031008e079801f004218cc30f4019803e00842f880190c99007e0ed801f004600840288475005a1334263830c805b007c0ed802300a211d407c802c80a3076c011801f00a210dc26284a713ce016e0448399077e0ebc0ae8037010d01460ed80230042014426684c701e619ba028c0f30059010e1f7821d0236041401d81f501a604c2016c023003e076c010847a8047010c07c8043005a007c0ed8021098a0e74011891d01e60f9426380a2804700b40114043898a00b400f81db0042010c028891d01de116a011c01f03b6008a028c01f03b6008431484c70c55010e00f81db004218042638602805b024c248401f804213140038051038600842628885020224e44a1802d01fa03cc00f8127032a1cc200fc02d01e603f401084c5126e00d425483fd094e1164442809300a2076c021801e80ab08e40bc8384803f115c1d2839f0746008426280ff003e083a016c101038624e42628021110a250c028839d005a049c0ca81d0805b076c0288021012600b42628937006a12a41fe84a708b222140218457074a0e7c1d18021098a11a407a8665003f007c1328a00803f02cc00f80d480a300842628051000f001c49b4051812618841e94045842204144164043873224dc044803702ba23da003c00705f500ee1088105093900b6010866709961a12014c02901ea03cc31e40298c1203f43a640238d6a131c35b4021898a129c0228932803f0bdc182848b0a99006e022801f018e007c4f18021003e006c0dd846f0186008c01484e50bca15cc021802d0e2a1bb40b0870c805b00b40f180b509520ff401d86e70e4e1b240a081bc807700ec0bd86ac80771bcc0b08718805b1b7436681610da900a60dd801b0186008c0f1802108de1b5c03087210e3e010c0bd86c28047253c00f4021817e007e0ed801b01ea06ec061802b0e061be400f802300421bec0b080710dd2027421f86ae8047064c357402180360e740dd808f007601e407a80c30df2008438080430d7a0ffc38182d1003e00ac0118055066e0d342bd802902d61c12010c01f0376030c00d80f50e0606ec00d80f50056030c03b84e113ce1ba40b086fa803f06ec061801b01ea1b3c02185830151006e06181bb0036007c0d182070d25007e00f89070036007c0c980c303761a4a00fc01f037611bc06181c9004201940a886a10d3a07b434b86a9046a052a010c1bb0186007c2378021033e00b435081ed0d2e1aac2918128805b06ec05a846f07aa016c0608a0e804306ec06181c9003e010c0f480210d421a5434b86ab0d5209040bd401f8376030c00d81a70a7a1a4c0dd81a1007a01f200dc1bb08de030c028819f003e081c35086a503da0df4016801b13261aa416883a70ab2237c105869b0ade))) (q (q (ReplayFast.packedGroup 6 0xac2be80530cbd003e0078001000601b44658971003a0042007c001001e000c0368349002600544a18223004e012443f802500021ddc1c3824f10d21f8c008887d098a0b540c383ff02e21592013c00300da250c110400f800601b41a482230002004c001806d0126003c110801502ca009400884c5003a03c402487430f3e1e4c3ce802d0f1a05bc16a83ff06f210542b340258692162c08080cf05190056208811d099e029c1778342801f0004044800300da0d244a189710556004400784890029008614683b9003b029c049834907220a64146815708fa007200fc2ad04f9006600c800110910066000866b0c6e05dc3214013800601b40da800300da00fc0d5899d0512004a00ac0b1002a2672009c0890319003600080188007024400189a909c6000e0008003001a004c0f988251272049c01040138002003432980030022241c01084e51049003600689fd0005003600080250026000c0068027024e0f5c00f8029020206cc1f681168053000400f8011098a00a401681df0ed100a6078801f8002186432f801f0142119c1b2853908ae148428a85a4804f000400680250026000c13f810d003e004426280270f3a1da40c481de804f000c0868013004a003413f80f1003f000430c865f0d1a06dc0fe80a1141500360008013004a090c1c1800303aa0964108802907ae00d40158011098a03c43a1879d005a00dc05281130f6e1e0c16c801f001a0aac09e8033004e1e3201bc0010e7100d610882590a7a13841b284530202117422c8401083e04841f68477008a00ec23181f507d20c7415d402b800218dc121868d0992061431380010422096405281130f6e19cc015804105561604057819711d100ae00086370cfa250c14183ff059a026a014c0610005009600180290002004c0018777005600941eb8035098a00144428101128606543dd40358002210c23380a1036e0e0c2b781d7028e15dc0fd8125022213d404987b710e20ccc42f4025800200ac42181b70eee19ac0098003021a011c008887d10d2131416a856f03ae051c2bc857b03f6049408884f709fa062c06f8089031a01cc0128175026500ae0008013000601841eb802b09c20d94229810108ba100402187ba80570004001877700c21f8c335824f070602243dd800100c621f40c38011098a084412c8113003e1edc00682ab088604f443482d9004f05640b940138006004c0018027005309fc09340278002000c47a868f01e21e7a00cc9af0021004e00088f510fd000e4e98003003202440094019800600ac00c87a3128224ec000865310321d7441c804d0a52105c41b89bd034a1ec200cc02706b20c5c04984bf003200a2015c94f10c2009e001809100022094010c00103ce194a001c003039e008400180930032000c18b8027005314ec0248037128609844f9808901260e6402d83bf06e612ac48880d10cb60bfc456849b06560a4c0874027897e000a010c3590005006602d836480070454001801913a600043a980f10c8500664e980010006006401086190f3a00440be84c903be1da4049879301121ce400f818d05561d0c2ab878c804300041c184a1047e08d406d80f10d1a13240bf880903be15d42be865f0a6e0224108892b0c4e008431b818d015e046400f81f508ee106a00fc211015e046401284b48033000400180190f3e14fc30c4019800203c40ed868e8007000c00c801f0c66009c27980010f59009e2748209094e0734254897b046608ec279800109d212a41fe862111f6070c31982090126128401181630f8a1f0c05587a50f7a0de4167805480470004313401f803226cc00c80010386164200cc003070600644b8801e804315540a1401f808e232c00080570eee19ac40187e3000a21f4026813904dd006600c809309da0004434866b100621c417b837909c2129c25489af08ae0ff43f1823902f204e40a482150a05006600189d300020e0c3bb88690cd6200c002887d049e024c00c84c503020b544388575136e0bdc1bc854907fa09d200cc001000a21f426287088007000c00f89410112024c18b86210042006200fc00100060c5c00f887f0126010404482b5000221fc010c29907160b7c1b981090e65007e13680d70037133c002c001002219aa001c0050036000c27486330092129c1048035039a08cc12b84f300021f32001c001000613b443f40038626000a00dc8fb00022734260887e800b00144a089b300330004478868e800b0014000809310e2064443a400586020f4a001c1e50003006c001800101f603f407a85eb000a01b400c80e50bdd006600080fb01fa000c00c8267000a01b4237810b0be203d42f585090be607f4033819908e2076c301816702720a6c29885c503ba180420a805c800b000407e800301f603d42f58907000203ec00180f5039208d407e85ef03b6180c2f582670032001423881f904a617ca002c001000603f407d81db0c060dfc02389390bf218040cd8377000a1efc19883fd123e17ea001c00101fa00640dd800300ce020c07a802104fe024c30a833103b618741338047041e11cc1be801f0c360b441d3855911be15bc032860c8043008c00080fd003206ec001806701060df407a826703b600a430e8093008e11cc30a820f0662001430d801f80320712002c01902a5000608a80050002008403e801f120e) (ReplayFast.packedGroup 5 0x8d41ac8025048602e402a801b01d20194003801904d614c429988df0012016c01d8021067e007a01dc1af1016005c23282248013057400a802b001600fc183805d04060d6400d80e9000e00941218235062e006413585310a16019402389710066005c00485c5009612cc0334019802a019402e817f003224e403e401f8a5a152409f812f04ba01f2003c01500ba131400380728037002c0ae80b91295002e117801511e6241c0ae8395017a002c04a808d077e06c405d8103037e0a7400080f706e6016419082bf00860b9400f400b82ba00ac05e806700ba0804012835100ca01741ca8509011a0da403383bf0362040c00c8033053a08dc09c829b0a620dcc0ee83210789001612980570862005402e801b004e002c0248005098a016401d823906da035407280810052072c03b804480b310c400a805d004e0014262874f012a02341fe8907077e00a420b807500a6011406a80410205002e005801b802a10c400d400b802a01740c38431000a13140138059015a088428480290096015c09c84170012002c286836303e2022c01d4059802a000c06a405380ae009c02c8052802f018400b81eb0c3501f603e8082802f005c030807f1366180200bc66d00fe180400b81c30025020617c82fd012d01fe03f80ed0cd901fe03e8083002e179403084eb0eb21a4434180811336198203ec84500c1005e00b896500c101ee27184e5008501e61c1816913b901ce2628011004a132403040398072019421780228073019c01f81b7060e013412380db0046270c01982390f96139449e821907fa018435f81070942009200ec02b00ce00fc1b68024802f00e400e81eb0ebd0006000801680230004008407180021b12033c0010cbd0196000864280c7000436c406180021a3202ec0010cd5016e000867c80af0004421405580021a02029c00110e10146000889c809f00043ce404d80021862024c0010dfd011600088688087000443e403f8002194a01ec0010dc500ee00088248073000441b403780021bc201ac0010e4500ce0008636805b00043f1402b800217fa014c0011005009e000887e804b00043474021800219ca00ec001106e00843728025106a0e241a283ad09e20072012c0210dca0094000883700421b944da80028043000441b80eb0caa0bac4ac8001106e03b4010401d904e007407686e4804b000441b84f1003900862788826803b00740078654803b000427c8836802b000402740138002003c001806d0692004c1eb82230ca600540538020802b0004001806d0692088c00a868f0c6e009434684c9030a057430c83870cfa250c02483ff02de051420a86430e0a)) (q (ReplayFast.packedGroup 4 0x2e03380130032005c00d80910862017400780250056002c233809f00f2007c02a400b8016216200fc095002500761c38020803724ec00940178c46004e00f805d0026216400b84c5003e0174091801a802f006401c8035003e017401f80130056080c11a803b004a090c00b826b02fe008c03280e50106017c00e4017807200ec0128017003e01741218035002614c446f84b700621054032800701d201ac15e808508c500ee1ac8039803e00e402e4035803e017401a80398026216201ac9070066007c02e80130056019408a803501da013201ac01f00ba00fc009802b04060a6c29888df000600c41ac8024806320243848021802e013200fc94f0071006e08a800e80330064001801b002a00ac00a86330045006e00a80190056000c00a805d09c224a400940198032000a00bc383002d006600a80cb00d1005e0038082801f0054039400b800e0352001c00b0032003c02880150005003e003804f001e010c00a80f1002d006601a80f707ca0c1c021400f802a005c008826700f5002e00a8016801301bc007400782ba002c0c7800700120e5407182b9063600c2004c0b7012d001e0c7800b02ba252c0ae800b031e09c4003806f0012063c005815d072a0c941b8846a801324dc008400782ba0054015800b007e0c5c183805d0406) (q (ReplayFast.packedGroup 3 0x14037800100110016272806f022a002c002800680171394253813500190026005800910b100060f58015060e002c0048000800f00440054005931e0362001c01500150006007800b06b2241c0098003007a00040248041000a131449b8072800b0004023807104260acc12d80368007002c483801306b203dc0138115000600440028417098a00b4023804500ea0ff400382b3123e01b412d8052802700a407b8062801f0254158874e8017004c311801b00ba00940078033046e0074009800b040a06e423081150e9e074c4fb800300e60ff41e8826900ca0d1c12c8963005d003e009800b040a06e423081550e9d) (ReplayFast.packedGroup 1 0x1c002800300020c52002c009000900061a5800080130e2c000400789c60002002c3ad0001000e1a780018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17645 : (runProg 6 (evenMask 217) (s17645,get4 s17645 0) p17645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h78 h80 h98 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s17645 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5536,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1419,(R u126 Z2762 126),Z4747⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5749,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u124 Z3081 124),Z4884⟩,⟨(R u113 (R u65 Z872 65) 113),Z2136,Z3528,Z5008⟩,⟨Z1211,(R u45 Z2386 45),Z3982,Z5271⟩⟩,⟨⟨⟨Z173,Z5601,Z173,Z173⟩,(R u29 Z1470 29),(R u103 Z2821 103),(R Z4788 u20 20)⟩,⟨⟨Z531,Z5859,Z531,Z531⟩,(R (R Z1946 u6 6) u34 34),(R u45 (R u29 Z3121 29) 45),Z4928⟩,⟨Z980,Z2230,Z3574,Z5046⟩,⟨Z1243,(R u16 Z2453 16),Z4210,Z5309⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z5657,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,(R u29 Z1556 29),Z2882,Z4820⟩,⟨⟨Z560,Z7341,Z560,Z560⟩,(R u103 Z2026 103),(R Z3261 u125 125),Z4957⟩,⟨Z1091,(R u124 Z2271 124),Z3675,Z5216⟩,⟨Z1304,(R u113 Z2515 113),Z4326,(R Z5381 u20 20)⟩⟩,⟨⟨⟨(R u103 Z341 103),Z5713,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u93 Z1594 93),(R u126 (R u124 Z2985 124) 126),Z4845⟩,⟨(R (R Z771 u77 77) u80 80),(R u103 Z2059 103),(R u126 (R u124 Z3301 124) 126),Z4982⟩,⟨Z1170,(R u45 Z2304 45),Z3763,Z5246⟩,⟨Z1383,(R u113 Z2614 113),Z4602,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5546,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1445,(R u126 Z2774 126),Z4770⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z5785,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,(R u103 Z1809 103),(R u124 Z3085 124),Z4890⟩,⟨Z920,(R (R Z2161 u10 10) u34 34),Z3534,Z5017⟩,⟨Z1221,(R u109 Z2409 109),Z3998,Z5278⟩⟩,⟨⟨⟨Z177,Z5607,Z177,Z177⟩,(R u29 Z1481 29),(R u103 Z2830 103),(R Z4795 u20 20)⟩,⟨⟨Z543,Z6485,Z543,Z543⟩,(R (R Z1950 u6 6) u34 34),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4933⟩,⟨Z985,Z2239,Z3589,(R Z5193 u20 20)⟩,⟨Z1247,Z2466,Z4250,(R Z5330 u20 20)⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z5666,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,(R u29 Z1566 29),Z2891,Z4827⟩,⟨⟨Z564,Z7393,Z564,Z564⟩,Z2030,Z3273,Z4965⟩,⟨(R Z1119 u6 6),(R u124 Z2278 124),Z3708,Z5222⟩,⟨(R Z1330 u10 10),(R u113 Z2549 113),Z4402,(R Z5404 u20 20)⟩⟩,⟨⟨⟨(R u103 Z345 103),Z5720,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u16 Z1625 16),(R u124 Z3026 124),Z4853⟩,⟨(R Z776 u77 77),(R u103 Z2064 103),(R u126 Z3305 126),Z4991⟩,⟨Z1195,(R u45 Z2310 45),Z3829,Z5253⟩,⟨Z1393,Z2626,Z4718,Z5468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5572,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u124 Z1449 124),(R u126 Z2780 126),Z4774⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z5807,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,Z1818,(R u124 Z3091 124),Z4900⟩,⟨Z936,(R u74 Z2172 74),Z3542,Z5024⟩,⟨Z1232,(R u109 (R u103 Z2419 103) 109),Z4014,Z5284⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5616,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u93 Z1493 93),Z2840,Z4802⟩,⟨⟨Z547,Z7056,Z547,Z547⟩,(R u98 (R u70 Z1969 70) 98),Z3232,(R Z4942 u20 20)⟩,⟨Z1039,Z2243,Z3614,(R Z5197 u20 20)⟩,⟨Z1252,(R (R Z2487 u80 80) u110 110),(R Z4266 u20 20),(R Z5347 u20 20)⟩⟩,⟨⟨⟨Z329,Z5675,Z329,Z329⟩,(R u93 Z1580 93),(R u113 Z2928 113),Z4832⟩,⟨⟨(R u74 Z595 74),Z7576,(R u74 Z595 74),(R u74 Z595 74)⟩,Z2044,(R u126 Z3292 126),Z4969⟩,⟨(R u70 Z1131 70),Z2286,Z3715,Z5229⟩,⟨(R u74 Z1353 74),(R u113 Z2555 113),Z4498,Z5425⟩⟩,⟨⟨⟨(R u16 Z358 16),Z5733,(R u16 Z358 16),(R u16 Z358 16)⟩,(R Z1654 u94 94),(R u124 Z3031 124),Z4862⟩,⟨(R u16 Z785 16),Z2072,(R u124 Z3309 124),Z4997⟩,⟨Z1199,(R u109 Z2322 109),Z3880,Z5259⟩,⟨Z1408,(R u124 Z2671 124),Z4738,Z5499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z5593,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u124 Z1457 124),(R u103 Z2816 103),Z4779⟩,⟨⟨Z512,Z5842,Z512,Z512⟩,(R u109 (R u103 Z1899 103) 109),(R u124 Z3100 124),Z4924⟩,⟨Z970,Z2212,Z3568,Z5038⟩,⟨Z1236,(R u109 (R u103 Z2423 103) 109),(R Z4058 u20 20),Z5299⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5646,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1505 29),Z2867,Z4809⟩,⟨⟨Z555,Z7114,Z555,Z555⟩,(R u103 Z2016 103),Z3237,Z4953⟩,⟨(R u29 Z1044 29),Z2249,Z3620,(R Z5203 u20 20)⟩,⟨(R u93 Z1281 93),(R u113 Z2510 113),(R Z4294 u20 20),(R Z5363 u20 20)⟩⟩,⟨⟨⟨Z334,Z5708,Z334,Z334⟩,(R u93 Z1590 93),(R u126 (R u124 Z2973 124) 126),Z4838⟩,⟨⟨(R Z616 u80 80),Z7684,(R Z616 u80 80),(R Z616 u80 80)⟩,Z2049,(R u124 Z3297 124),Z4974⟩,⟨Z1148,(R u45 Z2298 45),Z3758,Z5237⟩,⟨Z1369,(R u113 Z2603 113),Z4534,Z5438⟩⟩,⟨⟨⟨(R u70 Z391 70),Z5739,(R u70 Z391 70),(R u70 Z391 70)⟩,(R u98 Z1750 98),(R u124 Z3035 124),Z4869⟩,⟨(R u16 Z795 16),(R u109 Z2110 109),Z3339,Z5003⟩,⟨Z1204,(R u45 Z2334 45),Z3884,Z5264⟩,⟨Z1412,(R u113 Z2713 113),Z4742,Z5521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5537,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1425,(R u126 Z2768 126),Z4750⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5756,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u103 Z1796 103),(R u124 Z3082 124),Z4885⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2158 u10 10) u34 34),Z3530,Z5011⟩,⟨Z1215,(R u45 Z2394 45),(R Z3986 u20 20),Z5272⟩⟩,⟨⟨⟨Z174,Z5602,Z174,Z174⟩,(R u29 Z1473 29),(R u103 Z2823 103),(R Z4789 u20 20)⟩,⟨⟨Z539,Z5865,Z539,Z539⟩,(R (R Z1947 u6 6) u34 34),(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4930⟩,⟨Z981,Z2236,Z3575,Z5047⟩,⟨Z1244,(R u16 Z2454 16),Z4214,(R Z5317 u20 20)⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z5658,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,(R u29 Z1557 29),Z2886,Z4821⟩,⟨⟨Z561,Z7375,Z561,Z561⟩,(R u103 Z2027 103),(R Z3263 u125 125),Z4960⟩,⟨(R Z1116 u6 6),(R u124 Z2274 124),Z3677,Z5217⟩,⟨Z1307,(R u113 Z2517 113),Z4350,(R Z5385 u20 20)⟩⟩,⟨⟨⟨(R u103 Z342 103),Z5716,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1595 93),(R u126 Z2990 126),Z4849⟩,⟨(R (R Z772 u77 77) u80 80),(R u103 Z2060 103),(R u126 (R u124 Z3302 124) 126),Z4986⟩,⟨Z1172,(R u45 Z2305 45),Z3764,Z5247⟩,⟨Z1386,(R u113 Z2615 113),Z4674,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5547,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u124 Z1446 124),(R u126 Z2775 126),Z4771⟩,⟨⟨(R u74 Z488 74),Z5801,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u103 Z1810 103),(R u124 Z3086 124),Z4893⟩,⟨(R Z932 u66 66),(R (R Z2162 u10 10) u34 34),Z3536,Z5020⟩,⟨Z1228,(R u109 (R u103 Z2410 103) 109),Z4002,Z5279⟩⟩,⟨⟨⟨Z184,Z5608,Z184,Z184⟩,(R u29 Z1483 29),(R u103 Z2832 103),(R Z4798 u20 20)⟩,⟨⟨Z544,Z6489,Z544,Z544⟩,(R u98 (R u70 Z1957 70) 98),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z4936⟩,⟨Z988,Z2240,Z3591,(R Z5194 u20 20)⟩,⟨Z1249,(R (R Z2483 u80 80) u110 110),(R Z4254 u20 20),(R Z5334 u20 20)⟩⟩,⟨⟨⟨Z300,Z5667,Z300,Z300⟩,(R u29 Z1567 29),Z2892,Z4828⟩,⟨⟨Z565,Z7397,Z565,Z565⟩,Z2041,Z3274,Z4966⟩,⟨(R Z1121 u6 6),(R u124 Z2280 124),Z3710,Z5223⟩,⟨(R u74 Z1336 74),(R u113 (R u98 Z2551 98) 113),Z4426,(R Z5408 u20 20)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z5721,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1628,(R u124 Z3028 124),Z4854⟩,⟨(R u16 Z782 16),(R u103 Z2065 103),(R u126 Z3306 126),Z4992⟩,⟨Z1196,(R u45 Z2312 45),Z3830,Z5254⟩,⟨Z1400,Z2628,Z4734,Z5469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5577,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u124 Z1452 124),Z2783,Z4775⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z5810,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,Z1850,(R u124 Z3093 124),(R Z4921 u20 20)⟩,⟨Z967,(R u74 Z2178 74),Z3563,Z5025⟩,⟨Z1233,(R u109 Z2420 109),Z4030,Z5293⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5638,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z2845,Z4803⟩,⟨⟨Z548,Z7095,Z548,Z548⟩,(R u103 Z2006 103),Z3233,(R Z4947 u20 20)⟩,⟨Z1040,Z2244,Z3615,(R Z5198 u20 20)⟩,⟨Z1253,(R u113 Z2506 113),(R Z4270 u20 20),(R Z5357 u20 20)⟩⟩,⟨⟨⟨Z331,Z5693,Z331,Z331⟩,(R u93 Z1581 93),(R u113 Z2933 113),Z4833⟩,⟨⟨Z600,Z7635,Z600,Z600⟩,Z2045,(R u126 Z3293 126),Z4970⟩,⟨(R u70 Z1137 70),(R u124 Z2287 124),Z3719,Z5230⟩,⟨(R Z1355 u94 94),(R u113 (R u98 Z2556 98) 113),Z4514,Z5426⟩⟩,⟨⟨⟨(R u16 Z361 16),Z5734,(R u16 Z361 16),(R u16 Z361 16)⟩,(R (R Z1655 u80 80) u94 94),(R u124 Z3032 124),Z4863⟩,⟨(R u16 Z786 16),Z2082,Z3310,Z4998⟩,⟨Z1200,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3881,Z5261⟩,⟨Z1409,(R u124 Z2672 124),Z4739,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5597,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u124 Z1458 124),Z2817,Z4780⟩,⟨⟨Z518,Z5843,Z518,Z518⟩,(R u109 (R u103 Z1911 103) 109),(R u124 Z3102 124),Z4925⟩,⟨Z971,Z2217,Z3569,Z5041⟩,⟨Z1237,(R u109 Z2424 109),Z4102,Z5302⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z5649,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,Z1553,Z2868,Z4813⟩,⟨⟨Z556,Z7116,Z556,Z556⟩,(R u103 Z2021 103),(R Z3258 u125 125),Z4954⟩,⟨(R u93 Z1070 93),Z2253,Z3671,(R Z5207 u20 20)⟩,⟨(R u93 Z1286 93),(R u113 Z2511 113),(R Z4298 u20 20),(R Z5368 u20 20)⟩⟩,⟨⟨⟨(R u103 Z335 103),Z5710,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u93 Z1591 93),(R u126 Z2979 126),Z4839⟩,⟨(R u45 (R u29 Z634 29) 45),Z2050,Z3298,Z4975⟩,⟨Z1160,(R u45 Z2299 45),Z3759,Z5238⟩,⟨Z1370,(R u113 Z2604 113),Z4538,Z5444⟩⟩,⟨⟨⟨(R u70 Z395 70),Z5742,(R u70 Z395 70),(R u70 Z395 70)⟩,(R u98 Z1752 98),Z3051,Z4870⟩,⟨(R u16 Z796 16),(R u109 Z2121 109),Z3460,Z5005⟩,⟨Z1205,Z2382,Z3885,Z5267⟩,⟨Z1413,(R u113 Z2714 113),Z4744,Z5527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z5538,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u124 Z1443 124),(R u126 Z2769 126),(R Z4768 u20 20)⟩,⟨⟨(R u65 Z446 65),Z5779,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u103 Z1798 103),(R u124 Z3083 124),Z4888⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z2159 u10 10),Z3531,Z5015⟩,⟨Z1216,(R u45 Z2395 45),Z3990,Z5273⟩⟩,⟨⟨⟨Z175,Z5603,Z175,Z175⟩,(R u29 Z1474 29),(R u103 Z2827 103),(R Z4793 u20 20)⟩,⟨⟨Z541,Z6461,Z541,Z541⟩,(R Z1948 u6 6),(R u126 (R (R Z3206 u94 94) u125 125) 126),Z4931⟩,⟨Z982,Z2237,Z3578,Z5050⟩,⟨Z1245,(R u16 Z2455 16),Z4234,(R Z5322 u20 20)⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),Z5659,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,(R u29 Z1564 29),Z2887,Z4822⟩,⟨⟨Z562,Z7382,Z562,Z562⟩,(R u103 Z2028 103),Z3264,Z4961⟩,⟨Z1117,Z2275,Z3679,Z5218⟩,⟨Z1309,(R u113 Z2519 113),Z4354,(R Z5398 u20 20)⟩⟩,⟨⟨⟨Z343,Z5718,Z343,Z343⟩,Z1604,Z2999,Z4850⟩,⟨(R (R Z773 u77 77) u80 80),(R u103 Z2062 103),(R u126 (R u124 Z3303 124) 126),Z4987⟩,⟨Z1177,(R u45 Z2306 45),Z3826,Z5248⟩,⟨Z1389,(R u113 Z2616 113),Z4694,Z5460⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z5554,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1447,(R u126 Z2777 126),Z4772⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z5802,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,Z1811,(R u124 Z3089 124),Z4894⟩,⟨(R Z933 u66 66),(R u74 Z2166 74),Z3538,Z5022⟩,⟨Z1229,(R u109 Z2411 109),Z4006,Z5280⟩⟩,⟨⟨⟨Z186,Z5612,Z186,Z186⟩,(R u93 Z1489 93),(R u103 Z2833 103),Z4799⟩,⟨⟨Z545,Z6491,Z545,Z545⟩,(R u98 (R u70 Z1963 70) 98),Z3211,(R Z4937 u20 20)⟩,⟨Z1036,Z2241,Z3594,(R Z5195 u20 20)⟩,⟨Z1250,(R (R Z2484 u80 80) u110 110),(R Z4258 u20 20),(R Z5335 u20 20)⟩⟩,⟨⟨⟨Z308,Z5668,Z308,Z308⟩,(R u29 Z1568 29),(R u113 Z2921 113),Z4829⟩,⟨⟨(R u74 Z593 74),Z7511,(R u74 Z593 74),(R u74 Z593 74)⟩,Z2042,Z3284,Z4967⟩,⟨(R u70 Z1124 70),(R u124 Z2284 124),Z3712,Z5224⟩,⟨(R u74 Z1343 74),(R u113 Z2553 113),Z4450,(R Z5411 u20 20)⟩⟩,⟨⟨⟨Z347,Z5724,Z347,Z347⟩,Z1641,(R u124 Z3029 124),Z4855⟩,⟨(R u16 Z783 16),(R u103 Z2066 103),(R u124 Z3307 124),Z4993⟩,⟨Z1197,(R u109 Z2318 109),Z3861,Z5257⟩,⟨Z1406,(R u124 Z2659 124),Z4736,Z5476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5580,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u124 Z1454 124),Z2787,Z4777⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z5838,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,Z1869,(R u124 Z3094 124),Z4922⟩,⟨Z968,(R u98 (R u74 Z2182 74) 98),Z3564,Z5028⟩,⟨Z1234,(R u109 Z2421 109),Z4034,Z5294⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5639,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u29 Z1501 29),Z2864,Z4807⟩,⟨⟨Z550,Z7107,Z550,Z550⟩,(R u103 Z2007 103),Z3234,(R Z4948 u20 20)⟩,⟨Z1041,Z2246,Z3617,(R Z5201 u20 20)⟩,⟨Z1254,(R u113 Z2507 113),(R Z4278 u20 20),(R Z5358 u20 20)⟩⟩,⟨⟨⟨Z332,Z5698,Z332,Z332⟩,(R u93 Z1582 93),(R u113 Z2934 113),Z4834⟩,⟨⟨Z601,Z7641,Z601,Z601⟩,Z2046,(R u126 Z3294 126),Z4972⟩,⟨(R u70 Z1140 70),(R u124 Z2288 124),Z3722,Z5234⟩,⟨Z1362,(R u113 Z2557 113),Z4518,Z5427⟩⟩,⟨⟨⟨(R u70 Z382 70),Z5737,(R u70 Z382 70),(R u70 Z382 70)⟩,(R (R Z1656 u80 80) u94 94),(R u124 Z3033 124),Z4864⟩,⟨(R u16 Z787 16),Z2083,Z3333,Z5001⟩,⟨Z1201,(R u45 Z2330 45),Z3882,Z5262⟩,⟨Z1410,(R u124 Z2674 124),Z4740,Z5510⟩⟩⟩,⟨⟨⟨⟨Z139,Z5598,Z139,Z139⟩,(R u124 Z1459 124),(R u103 Z2819 103),Z4783⟩,⟨⟨Z519,Z5853,Z519,Z519⟩,(R u109 (R u103 Z1912 103) 109),(R u124 Z3103 124),Z4926⟩,⟨Z972,Z2219,Z3570,Z5042⟩,⟨Z1238,Z2435,(R Z4190 u20 20),Z5303⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5653,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u29 Z1554 29),Z2875,Z4815⟩,⟨⟨Z557,Z7320,Z557,Z557⟩,(R u103 Z2024 103),(R Z3259 u125 125),Z4955⟩,⟨(R u93 Z1082 93),Z2255,Z3672,Z5211⟩,⟨(R u93 Z1292 93),(R u113 Z2512 113),(R Z4310 u20 20),(R Z5377 u20 20)⟩⟩,⟨⟨⟨(R u103 Z336 103),Z5711,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u93 Z1592 93),(R u126 (R u124 Z2983 124) 126),Z4843⟩,⟨Z724,(R u103 Z2057 103),Z3299,Z4978⟩,⟨Z1167,(R u45 Z2302 45),Z3761,Z5242⟩,⟨Z1375,(R u113 Z2612 113),Z4550,Z5449⟩⟩,⟨⟨⟨(R Z404 u80 80),Z5743,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u124 Z3079 124),Z4871⟩,⟨(R u16 Z797 16),(R u109 Z2122 109),Z3465,Z5006⟩,⟨Z1209,(R u45 Z2383 45),Z3886,Z5268⟩,⟨Z1414,Z2734,Z4745,Z5532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5541,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1444,(R u126 Z2771 126),Z4769⟩,⟨⟨(R u65 Z447 65),Z5782,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u103 Z1808 103),(R u124 Z3084 124),Z4889⟩,⟨Z883,(R (R Z2160 u10 10) u34 34),Z3533,Z5016⟩,⟨Z1217,(R u45 Z2398 45),Z3994,Z5276⟩⟩,⟨⟨⟨Z176,Z5604,Z176,Z176⟩,(R u29 Z1477 29),(R u103 Z2829 103),(R Z4794 u20 20)⟩,⟨⟨Z542,Z6463,Z542,Z542⟩,(R (R Z1949 u6 6) u34 34),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4932⟩,⟨Z983,Z2238,Z3579,Z5053⟩,⟨Z1246,Z2456,Z4238,(R Z5327 u20 20)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z5663,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,(R u29 Z1565 29),Z2888,Z4826⟩,⟨⟨Z563,Z7386,Z563,Z563⟩,(R u103 Z2029 103),Z3272,Z4962⟩,⟨(R Z1118 u6 6),(R u124 Z2276 124),Z3707,Z5221⟩,⟨Z1322,(R u113 (R Z2521 u97 97) 113),Z4378,(R Z5403 u20 20)⟩⟩,⟨⟨⟨(R u103 Z344 103),Z5719,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1606,Z3018,Z4852⟩,⟨(R (R Z774 u77 77) u80 80),(R u103 Z2063 103),(R u126 Z3304 126),Z4990⟩,⟨Z1186,(R u45 Z2308 45),Z3827,Z5249⟩,⟨Z1390,(R u113 Z2617 113),Z4706,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5566,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u124 Z1448 124),(R u126 Z2778 126),Z4773⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z5803,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,(R Z1815 u97 97),(R u124 Z3090 124),Z4897⟩,⟨(R Z934 u66 66),(R u98 (R u74 Z2171 74) 98),Z3540,Z5023⟩,⟨Z1231,(R u109 Z2412 109),Z4010,Z5281⟩⟩,⟨⟨⟨Z187,Z5613,Z187,Z187⟩,(R u93 Z1490 93),Z2835,Z4800⟩,⟨⟨Z546,Z6821,Z546,Z546⟩,(R u70 Z1966 70),Z3216,(R Z4941 u20 20)⟩,⟨Z1037,Z2242,Z3596,(R Z5196 u20 20)⟩,⟨Z1251,(R (R Z2485 u80 80) u110 110),(R Z4262 u20 20),(R Z5341 u20 20)⟩⟩,⟨⟨⟨Z328,Z5671,Z328,Z328⟩,(R u29 Z1569 29),(R u113 Z2927 113),Z4831⟩,⟨⟨(R u74 Z594 74),Z7567,(R u74 Z594 74),(R u74 Z594 74)⟩,Z2043,(R u126 (R u124 Z3291 124) 126),Z4968⟩,⟨Z1125,(R u124 Z2285 124),Z3713,Z5225⟩,⟨(R u74 Z1349 74),(R u113 (R u98 Z2554 98) 113),Z4494,Z5420⟩⟩,⟨⟨⟨Z353,Z5732,Z353,Z353⟩,(R (R Z1653 u80 80) u94 94),(R u124 Z3030 124),Z4858⟩,⟨(R u16 Z784 16),Z2070,(R u124 Z3308 124),Z4996⟩,⟨Z1198,(R u109 Z2319 109),Z3875,Z5258⟩,⟨Z1407,(R u124 Z2663 124),Z4737,Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z5587,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1456,Z2796,Z4778⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5839,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,Z1871,(R u124 Z3097 124),Z4923⟩,⟨Z969,Z2189,Z3566,Z5037⟩,⟨Z1235,(R u109 (R u103 Z2422 103) 109),Z4046,Z5298⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5643,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R u29 Z1502 29),Z2866,Z4808⟩,⟨⟨Z551,Z7110,Z551,Z551⟩,(R u103 Z2011 103),Z3235,(R Z4951 u20 20)⟩,⟨Z1042,Z2247,Z3619,(R Z5202 u20 20)⟩,⟨(R u29 Z1255 29),(R u113 Z2508 113),(R Z4290 u20 20),(R Z5359 u20 20)⟩⟩,⟨⟨⟨(R u103 Z333 103),Z5701,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u93 Z1583 93),Z2946,Z4837⟩,⟨⟨(R u74 Z607 74),Z7678,(R u74 Z607 74),(R u74 Z607 74)⟩,Z2047,(R u124 Z3295 124),Z4973⟩,⟨(R Z1143 u94 94),(R u45 Z2297 45),Z3733,Z5236⟩,⟨Z1368,(R u113 (R u98 Z2558 98) 113),Z4526,Z5432⟩⟩,⟨⟨⟨(R u70 Z383 70),Z5738,(R u70 Z383 70),(R u70 Z383 70)⟩,(R (R Z1658 u80 80) u94 94),(R u124 Z3034 124),Z4867⟩,⟨(R u16 Z794 16),(R u45 Z2084 45),Z3335,Z5002⟩,⟨Z1203,(R u45 Z2331 45),Z3883,Z5263⟩,⟨Z1411,(R u113 Z2708 113),Z4741,Z5516⟩⟩⟩,⟨⟨⟨⟨Z172,Z5599,Z172,Z172⟩,(R u29 Z1469 29),Z2820,(R Z4786 u20 20)⟩,⟨⟨Z522,Z5856,Z522,Z522⟩,Z1924,(R u124 Z3104 124),Z4927⟩,⟨Z979,Z2220,Z3572,Z5043⟩,⟨Z1241,(R u16 Z2451 16),Z4198,Z5306⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z5654,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,(R u29 Z1555 29),Z2881,Z4816⟩,⟨⟨Z558,Z7332,Z558,Z558⟩,(R u103 Z2025 103),(R Z3260 u125 125),Z4956⟩,⟨(R u93 Z1083 93),Z2257,Z3674,Z5212⟩,⟨(R u93 Z1293 93),(R u113 Z2514 113),Z4318,(R Z5378 u20 20)⟩⟩,⟨⟨⟨Z340,Z5712,Z340,Z340⟩,(R u93 Z1593 93),(R u126 (R u124 Z2984 124) 126),Z4844⟩,⟨Z750,(R u103 Z2058 103),Z3300,Z4980⟩,⟨Z1169,(R u45 Z2303 45),Z3762,Z5243⟩,⟨Z1380,(R u113 Z2613 113),Z4570,Z5454⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z5746,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u124 Z3080 124),Z4875⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2133 u97 97),Z3527,Z5007⟩,⟨Z1210,(R u45 Z2385 45),Z3974,Z5270⟩,⟨Z1416,Z2750,Z4746,Z5533⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17645 ok17645)
