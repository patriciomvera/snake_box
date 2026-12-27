import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s31888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 1071947978161913894) (lf 57349)) (node (lf 34637770711055) (lf 14362894422) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044953874296258756) (lf 139650191573046) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274567) (lf 138003205521488) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 3211591) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 954873082366558280) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 16844980251) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135037413930598572) (lf 747680004065902600) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 109961766567966) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136903762043081) (lf 127553751547918) (lf 136903762043081) (lf 136903762043081)) (node (lf 113039213253971786519593014) (lf 828752495148040204) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8412526037914533249156) (lf 864785697394393132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 98967589650476) (lf 680003) (lf 680003)) (node (lf 8523604047) (lf 882796796832153638) (lf 8523604047) (lf 8523604047)) (node (lf 2089211) (lf 8781478922788425629716) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3522847) (lf 1098979471933440056) (lf 1335435)) (node (lf 12953444525) (lf 17047249022) (lf 12953444525) (lf 12953444525)) (node (lf 59928551661581) (lf 918844280381472840) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1130538760896692312) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 15033630816) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 138001863180296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144045712696983726) (lf 1044926379994693640) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 34636696838159) (lf 92369916723240) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150015983770) (lf 7379508369780556333096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778333) (lf 1130512368053829652) (lf 778333) (lf 778333)) (node (lf 140204310323415) (lf 1071984262045827084) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8486322021408760414342) (lf 864791188510081078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 98967723868206) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 1107976778201088038) (lf 942181) (lf 942181)) (node (lf 69826975227999) (lf 7305739397988488773654) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 9076861041537218084932) (lf 13221798021)) (node (lf 16308953267) (lf 963862689435271208) (lf 16308953267) (lf 16308953267)) (node (lf 52232238784527) (lf 116561923440716) (lf 52232238784527) (lf 52232238784527)) (node (lf 136904835899561) (lf 1130538762238869612) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957683957892) (lf 3391835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 98966515908636) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 138005219033096) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 1044942872669356040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1843357) (lf 1597592) (lf 1843357) (lf 1843357)) (node (lf 16980091061) (lf 7896107275837910876200) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 1130494776001740822) (lf 2056403) (lf 2056403)) (node (lf 66528440295513) (lf 891803990382395406) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 128104447402149) (lf 12885426211) (lf 128104447402149) (lf 128104447402149)) (node (lf 963880284776317062) (lf 136351119769646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892547) (lf 1107986673805738040) (lf 1892547) (lf 1892547)) (node (lf 8389599329) (lf 9002839860469435924516) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 108862792450183) (lf 3506491) (lf 9076861052532334362712) (lf 108862792450183)) (node (lf 99517816152213) (lf 900818891721736244) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 9371909876321398472788) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 91262015356936) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 3342697) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614297257) (lf 116558702215196) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526426882133) (lf 138005084798988) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664461493) (lf 1098997064119549960) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29140078338053) (lf 107212987547678) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575599) (lf 1116985074618318888) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1130538756467507222) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456441) (lf 1107994367903711246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8633859947400709554314) (lf 13691805772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 7896071254737473241142) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1107993268728021060) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1107975676206120996) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3326231) (lf 9076870032243798425638) (lf 90119)) (node (lf 11142328850567594852390) (lf 15033172003) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 9298059838636526469184) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 138004547862608) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593097067773902854) (lf 3342663) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 65424767508519) (lf 13691453516) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307530437) (lf 16844439560) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135037413527748780) (lf 828752495148040200) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1302683) (lf 3449251) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 10603839518) (lf 1548443) (lf 1548443)) (node (lf 136904298930389) (lf 138004682096654) (lf 136904298930389) (lf 136904298930389)) (node (lf 113039213249465437307715638) (lf 1062939679260966924) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 88858040197222780681601030) (lf 1116987273641484332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 9298023798844391161900) (lf 1728707) (lf 1728707)) (node (lf 17114603743) (lf 91269867634726) (lf 17114603743) (lf 17114603743)) (node (lf 8389566573) (lf 7969885233938512265236) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 872488965) (lf 3260709) (lf 9003074058645175894072) (lf 872488965)) (node (lf 1417385) (lf 774704908015599644) (lf 1417385) (lf 1417385)) (node (lf 130305886871749) (lf 13422411848) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500738633) (lf 1130534363923857512) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190675) (lf 3359063) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418967) (lf 1144050654995529848) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 16844980232) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144045712696983726) (lf 882806686598234120) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86441664369572064459407374) (lf 100065759223862) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 819747496393097256) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1044920335634071572) (lf 680011) (lf 680011)) (node (lf 9372063017957968363702) (lf 738672804676943886) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 22542605918217) (lf 963870381587324982) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 105564793733166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843843) (lf 891813891691561016) (lf 843843) (lf 843843)) (node (lf 140204310388927) (lf 6789149506826970382372) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 8707836089169320017990) (lf 1543577607)) (node (lf 31339638579237) (lf 1144006674530418728) (lf 31339638579237) (lf 31339638579237)) (node (lf 100948774286038799349235726) (lf 136353133035596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1049465172316979368) (lf 1130538762373087342) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47830836371475) (lf 3318163) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542185) (lf 7822284264148849655836) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068487) (lf 137999849668620) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028083) (lf 972886377069330440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1008911880251736216) (lf 756694358065217564) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 9298023808193998979228) (lf 9298059825442386935848) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9224371956932425629850) (lf 891797948437413910) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121131065) (lf 1107976775717404686) (lf 8121131065) (lf 8121131065))) (node (node (lf 12416524453) (lf 1116998271643877440) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 105565196386356) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 138001863278660) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8707745998485074772004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859493557) (lf 864791194214334518) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 139652204838996) (lf 14430150867) (lf 14430150867)) (node (lf 68726792233005) (lf 5368823816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026205551422750854) (lf 3244399) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136901614280873) (lf 138548935098396) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769429) (lf 82471626653710) (lf 66526963769429) (lf 66526963769429)) (node (lf 9150688575524852891828) (lf 1099008059235991560) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88255274378863047984037892) (lf 13087522846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 117659019165736) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 891802896575283236) (lf 16980353237) (lf 16980353237)) (node (lf 136905641107641) (lf 1044953867785797646) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11068316684945203691532) (lf 639043) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 9298059833138968330294) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1130522267014070342) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 9076770951952484466724) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 8707746009480191049784) (lf 1138821)) (node (lf 11745452199) (lf 16644333688) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921925) (lf 1144019866924728384) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927463) (lf 1044953871208480856) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3539277) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 136349643374670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771093) (lf 137998775795720) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438291503) (lf 1044925280483049480) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 33537050976269) (lf 3391869) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564827) (lf 117658348077086) (lf 1564827) (lf 1564827)) (node (lf 136904298930377) (lf 138005219033102) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204444672231) (lf 1044926379994693644) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100617059377319) (lf 864790095440904244) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412128261) (lf 954857684640317484) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338137) (lf 1044926383417786406) (lf 6510338137) (lf 6510338137)) (node (lf 139104664527037) (lf 9076861015148939018260) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 7969885260326791331908) (lf 1409392645)) (node (lf 1466419) (lf 774711505085366312) (lf 1466419) (lf 1466419)) (node (lf 129756131049668) (lf 123158724870216) (lf 129756131049668) (lf 129756131049668)) (node (lf 13282196222757368004648) (lf 1130538761970434152) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 117108257235077) (lf 3490135) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 7084306414808068325404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907479) (lf 138004279394312) (lf 65427317907479) (lf 65427317907479)) (node (lf 16443662515) (lf 1044936275599491080) (lf 16443662515) (lf 16443662515))) (node (node (lf 12953313437) (lf 109964250251336) (lf 12953313437) (lf 12953313437)) (node (lf 8389107765) (lf 9150404808059149271080) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 1071941933398343700) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 1044917583901540366) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 57727112241161) (lf 1135014320695902262) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 918829986730311726) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1130522266074546232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555359906676926) (lf 8560036937906308562980) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 9076861042636729712710) (lf 2617368583)) (node (lf 31339638464533) (lf 11543969836) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 14227767374) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925227) (lf 90162369495048) (lf 1925227) (lf 1925227))) (node (node (lf 10256777044238822162438) (lf 3162467) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308769138242404392) (lf 109961632350236) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8191327264458147414166) (lf 138001863180300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 1107994367903711240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 417827) (lf 89620667285532) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 7896125290236420390952) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 1044920335768289302) (lf 8389402717) (lf 8389402717)) (node (lf 8121032793) (lf 107757508788238) (lf 8121032793) (lf 8121032793))) (node (node (lf 1044936279962468516) (lf 109964249645128) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 12080234548) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1130531062973005892) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 8560181053094384680996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 111062084173963) (lf 3547567) (lf 111062084173963) (lf 111062084173963)) (node (lf 103915996881045) (lf 12215058486) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 139652339056726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127639757) (lf 134148203331592) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12416393367) (lf 3482023) (lf 12416393367) (lf 12416393367)) (node (lf 9150449853405433594008) (lf 94568603549726) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12691900407449987498056) (lf 101165472088078) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69827109511255) (lf 108856348885004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125905692598437) (lf 900827139132686376) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 9298167911833444024360) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353181) (lf 972867689868099620) (lf 16980353181) (lf 16980353181)) (node (lf 1121531563521802424) (lf 1108015258624950286) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15906218155) (lf 963886874261880867) (lf 15906218155) (lf 15906218155)) (node (lf 57730333745161) (lf 963870381587415094) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 1062958374113345606) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 7305739406784581795878) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 8781541992974418231352) (lf 1204359)) (node (lf 16040583343) (lf 16912449603) (lf 16040583343) (lf 16040583343)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 1071975468972752984) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1117009266021957716) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 137999849668616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 110621361574202983892762670) (lf 828753594659684360) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85837127663780156267462668) (lf 3383707) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 139648580960286) (lf 2056371) (lf 2056371)) (node (lf 9150593986187843240088) (lf 747682760227078164) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905775440055) (lf 1044943972181000204) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 127005875364007) (lf 12080144436) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 1071947981182058534) (lf 15101321433) (lf 15101321433)) (node (lf 1139548160517701820) (lf 7969732112650693017622) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 8560262135479863541828) (lf 4630683653)) (node (lf 3691405331) (lf 900812294651969576) (lf 3691405331) (lf 3691405331)) (node (lf 44535523139655) (lf 9298276015816687157320) (lf 44535523139655) (lf 44535523139655)) (node (lf 13282196222757233557544) (lf 1130537662727225452) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 6641530511650192507012) (lf 3277145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 94568469331996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 138004682096648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1107986671322202120) (lf 2007157) (lf 2007157))) (node (node (lf 1581215) (lf 117658684162134) (lf 1581215) (lf 1581215)) (node (lf 12953559221) (lf 9371810772940340330536) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1107970730417373204) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 891802890870751246) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 57728185999369) (lf 107215269249088) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 1144009971320078382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 1130533261190987832) (lf 1876163) (lf 1876163)) (node (lf 8523849793) (lf 828752496758816804) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 1099005860212703312) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 954858788715397166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396644407632502292552) (lf 16643981390) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906726059) (lf 127550328242184) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834823) (lf 3178857) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 9298077833243826683932) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 138004279394316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205973) (lf 135247849717768) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1466531) (lf 10469531676) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 9298077839840896450600) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1130534358420930582) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554793) (lf 972886377069330446) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11611234443) (lf 112155421147171) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 123157382692916) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 1130534361507938372) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1044925280483409956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9887797112474035109892) (lf 3260741) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002857885867424759956) (lf 963875883574804544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 139653010145376) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590573) (lf 81369229328392) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14563877013) (lf 3277173) (lf 14563877013) (lf 14563877013)) (node (lf 516147) (lf 7896026205547059920926) (lf 516147) (lf 516147)) (node (lf 136903762043093) (lf 108862053597198) (lf 136903762043093) (lf 136903762043093)) (node (lf 65428660084791) (lf 738671705165299724) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125906229502117) (lf 963877533915988008) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581241) (lf 139649252048936) (lf 1581241) (lf 1581241)) (node (lf 8523620447) (lf 1098968479434702884) (lf 8523620447) (lf 8523620447)) (node (lf 2056315) (lf 738671708118220820) (lf 2056315) (lf 2056315))) (node (node (lf 1062952877763674276) (lf 14228676692) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 9371909859828724056118) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1130537660177088582) (lf 15369543845) (lf 15369543845)) (node (lf 3244303) (lf 9076626837863919976486) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3162391) (lf 8560262118987189125158) (lf 90117)) (node (lf 61027123585063) (lf 1117010363385823299) (lf 61027123585063) (lf 61027123585063)) (node (lf 127557845983430) (lf 9298276005921082507318) (lf 127557845983430) (lf 127557845983430)) (node (lf 7047274535) (lf 127553751547984) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 3227975) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772796967) (lf 963880281621315656) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 10401972232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1067481769849749676) (lf 828744798566531080) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 237595) (lf 3277175) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 9150485867354883948574) (lf 1564861) (lf 1564861)) (node (lf 119311441666201) (lf 138004279394318) (lf 119311441666201) (lf 119311441666201)) (node (lf 113039213253971786519461942) (lf 882795691481792524) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 8412526040113556504708) (lf 963864884028997667) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 100067101294636) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 1130511269750145062) (lf 6375989279) (lf 6375989279)) (node (lf 2056435) (lf 7305793440084505690132) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8707836081472738623544) (lf 1335443)) (node (lf 1433773) (lf 1135043453861691459) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114947140) (lf 112163608428616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 1062977065811017832) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 3391829) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 16644243576) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 108862053597192) (lf 1761367) (lf 1761367)) (node (lf 131407344877742) (lf 1071947978161569800) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10551816850382935736334) (lf 95667712712750) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 7527082322370501181480) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 137998642053140) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 1108015258624950284) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8486322024707295297670) (lf 878307492667850806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 7527091332868290822190) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 1130538757541249062) (lf 827459) (lf 827459)) (node (lf 69826975227967) (lf 8781478923887937257494) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 107763146588293) (lf 3457327) (lf 972886377069412422) (lf 107763146588293)) (node (lf 16308920467) (lf 11275534376) (lf 16308920467) (lf 16308920467)) (node (lf 61028331806735) (lf 9298113888429124780108) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835670185) (lf 1099009161364930670) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7822230220957885309060) (lf 3473755) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558569) (lf 7084369465202851627036) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 85222083428364) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676557187077582389332) (lf 1062957271447273480) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1581209) (lf 136349643374659) (lf 1581209) (lf 1581209)) (node (lf 12684992669) (lf 8265042157312772997160) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 1130504671606538262) (lf 1728667) (lf 1728667)) (node (lf 66528440295481) (lf 91264834125838) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416524455) (lf 12886237248) (lf 12416524455) (lf 12416524455)) (node (lf 1035937878814244998) (lf 138550143057966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892515) (lf 1130538758749208632) (lf 1892515) (lf 1892515)) (node (lf 8389599297) (lf 7305793448880598712356) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1188972292462395396) (lf 3522875) (lf 9076861061328427384936) (lf 1188972292462395396)) (node (lf 134702322573477) (lf 954862087250280500) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 68726792478797) (lf 101158827966472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7896026205551489900690) (lf 3195245) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 136901614297241) (lf 117658213859356) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287348809) (lf 135250333057036) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664330421) (lf 1062977062656868360) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 55528894341157) (lf 963857187447529502) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 1144006672785195048) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 747687708499165220) (lf 15101305037) (lf 15101305037)) (node (lf 136905775325369) (lf 118753162035214) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1417261) (lf 1117004865827602499) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 105565330604086) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1130538759554515012) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 8560262117887677497380) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3375389) (lf 7305793459875714990136) (lf 155655)) (node (lf 11142328842320922066958) (lf 15033720928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 7822338327135587500096) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 138004682096720) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593105863866925062) (lf 3375437) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424767508503) (lf 116558433779790) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 85222083428360) (lf 117112149942421) (lf 117112149942421)) (node (lf 1957999) (lf 891802890870751240) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3187075) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 1144001175227056158) (lf 2056381) (lf 2056381)) (node (lf 136903762026697) (lf 134150821412878) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204444672243) (lf 1071946878649925644) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88859811084653856798556166) (lf 11677491246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 137999850012710) (lf 17114587351) (lf 17114587351)) (node (lf 68727329366077) (lf 972858889278717972) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 9076861034940148318264) (lf 1409359877)) (node (lf 1581229) (lf 10470227996) (lf 1581229) (lf 1581229)) (node (lf 130306960629957) (lf 116561655005256) (lf 130306960629957) (lf 130306960629957)) (node (lf 57731139051561) (lf 1099005862830047336) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108257235091) (lf 3408215) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 7084261378811794538524) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 118757658394632) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 891813885987192840) (lf 1990771) (lf 1990771))) (node (node (lf 12819095703) (lf 105564056256576) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 7822239234749645635624) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 1130531059751780372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957968232630) (lf 747680004065902606) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 57727112241189) (lf 12215148598) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9298023799943902789678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843811) (lf 1130512370469748792) (lf 843811) (lf 843811)) (node (lf 1148555360443678942) (lf 7305658340891777351716) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 8707908146763358076998) (lf 2617319431)) (node (lf 31339638579221) (lf 94568201175084) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465358) (lf 138552156323916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150634525732254580904) (lf 1130538762775740532) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 47832447049751) (lf 3375457) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023605) (lf 7896071240443822080028) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609976533143) (lf 101165472088076) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320661) (lf 1044943972181000200) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 878301993364799516) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130512368188047382) (lf 1810525) (lf 1810525)) (node (lf 66528306077785) (lf 972878680487821326) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15637749925) (lf 1144019866924638272) (lf 15637749925) (lf 15637749925)) (node (lf 44535120453701) (lf 109963242962996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 972885282054144068) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 9002893903664964468772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989886728839174) (lf 3440961) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 101716973625493) (lf 100065759313974) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 123159664394326) (lf 16309199059) (lf 16309199059)) (node (lf 13429788191944845590604) (lf 118753161494536) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268893333) (lf 3285391) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 139648446742556) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769417) (lf 137998775795726) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298262528114529304756) (lf 1108015258624950280) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274414891845003001860) (lf 810740302842593320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 9150548923247225389096) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1130512369127571492) (lf 14832803997) (lf 14832803997)) (node (lf 136904835801273) (lf 1071975465952673806) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11068532865973856059428) (lf 1597518) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 9371846809433940754486) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 1044943975603830854) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 8781695104366632828964) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 9002893914660080746552) (lf 1204357)) (node (lf 16040452267) (lf 16643981379) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921869) (lf 116561118134336) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577798375) (lf 1130531064315183192) (lf 16577798375) (lf 16577798375))) (node (node (lf 5570207763) (lf 3359055) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 139648178307150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 90170355646472) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438094895) (lf 1062939679260966920) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10478020865789331144716) (lf 3416479) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 123155906297886) (lf 2056383) (lf 2056383)) (node (lf 136904298930329) (lf 698140415546802196) (lf 136904298930329) (lf 136904298930329)) (node (lf 140204444672215) (lf 1062950674377408524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96218610196615) (lf 98966985883700) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943860034904130) (lf 11543363628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321745) (lf 1130531060959739942) (lf 6510321745) (lf 6510321745)) (node (lf 1139548161054703836) (lf 9076870022348193775636) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 3691421747) (lf 810740302104395816) (lf 3691421747) (lf 3691421747)) (node (lf 129757137707210) (lf 136352864600136) (lf 129757137707210) (lf 129757137707210)) (node (lf 13282128667113555558440) (lf 1071986464089030764) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136316053) (lf 3539287) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 7527028272577902870556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 129752774836232) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1062950674377408520) (lf 16577880275) (lf 16577880275))) (node (node (lf 15100797085) (lf 10939990094) (lf 15100797085) (lf 15100797085)) (node (lf 4094009373) (lf 8265006128515753967656) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 1130534358286712852) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 1071939182068416526) (lf 2039929) (lf 2039929))) (node (node (lf 31338833158153) (lf 900827140743299136) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834058006599) (lf 112161863598126) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 1044936279022436408) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 8781397866791225835556) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3178809) (lf 1044953867785797712) (lf 4764852231)) (node (lf 64325255864357) (lf 819750799894036526) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412361) (lf 14362001486) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976939) (lf 91262015340552) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834835) (lf 3195235) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511308769138242388008) (lf 918820091125661724) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9076798002144061571222) (lf 138001997414412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028069) (lf 118753162035208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351843) (lf 954870333855924252) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 8265060171711282511912) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 1130531059885998102) (lf 6510321693) (lf 6510321693)) (node (lf 8121032761) (lf 1044942872669356046) (lf 8121032761) (lf 8121032761))) (node (node (lf 1400875) (lf 963880284506996808) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1144013269854961716) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 1062957274601717828) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 8781541981979301953572) (lf 3285391) (lf 3285391)))) (node (node (node (lf 24740957888523) (lf 3178821) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322458773) (lf 1116992773347541046) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 9372062999808240975958) (lf 1744981) (lf 1744981)) (node (lf 139104127639725) (lf 135247849177096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14563877015) (lf 3178869) (lf 14563877015) (lf 14563877015)) (node (lf 9150418326558640242840) (lf 95668115193886) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12691900407449987481672) (lf 138001057775630) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69827109511223) (lf 5368823820) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99517145063557) (lf 918841537642201128) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581247) (lf 9371954888128416448552) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 1044925283906158628) (lf 1826911) (lf 1826911)) (node (lf 9187586568371679461560) (lf 1108016358136594446) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12684992677) (lf 963886874261880899) (lf 12684992677) (lf 12684992677)) (node (lf 119310502125765) (lf 12214452278) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 1130533262130511942) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 828753596270444582) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 9076689898154307928120) (lf 1335431)) (node (lf 131403384971431) (lf 16913031292) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132727140365) (lf 136352327729216) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911047) (lf 1098997066737025112) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3211601) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 14362542166) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 101165472088072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773485231) (lf 891803990382395400) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12684861589) (lf 3473791) (lf 12684861589) (lf 12684861589)) (node (lf 1400987) (lf 774711500119310376) (lf 1400987) (lf 1400987)) (node (lf 9150562459341049888920) (lf 1130494775867523092) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775308983) (lf 1071965570347876364) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6715398561535624495238) (lf 13087703092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747322053) (lf 136350985551916) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305049) (lf 1130534359494672422) (lf 15101305049) (lf 15101305049)) (node (lf 9335178535360133824700) (lf 9076536757075279380502) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 8707836088069808390212) (lf 4630814725)) (node (lf 12282405043) (lf 918826693161484328) (lf 12282405043) (lf 12282405043)) (node (lf 44535523139599) (lf 13690847308) (lf 44535523139599) (lf 44535523139599)) (node (lf 136904835915977) (lf 1108015258624950299) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822122132367603810436) (lf 3293529) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 6715398554930970476572) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 134150821412872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867123) (lf 891820483057057800) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1843359) (lf 1245219) (lf 1843359) (lf 1843359)) (node (lf 16980123837) (lf 7527172394363048755240) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 1130538756333289492) (lf 2056415) (lf 2056415)) (node (lf 8121147497) (lf 90165322481678) (lf 8121147497) (lf 8121147497))) (node (node (lf 10920940896786378424328) (lf 954868685058244672) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 98531217821735768159698950) (lf 116559910174766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 1071957876786708536) (lf 1876131) (lf 1876131)) (node (lf 8523817057) (lf 7969822192339821985828) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 1108013059601662032) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 963865987970154542) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513254010252525640) (lf 16912449614) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040943819) (lf 129749619933192) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879239) (lf 3211625) (lf 118207768879239) (lf 118207768879239)) (node (lf 136901614297269) (lf 9371864809538799108124) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777753) (lf 129752774836236) (lf 1777753) (lf 1777753)) (node (lf 136905641205941) (lf 1044953867785797640) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351717) (lf 13087506460) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9371864816135868874792) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1098963531296833558) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554777) (lf 1044943972181000206) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15772000427) (lf 112163272900684) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 136351522422836) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 1098986071620747332) (lf 7852630117) (lf 7852630117)) (node (lf 3449251) (lf 1062939679261327396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9887797121270128132100) (lf 3293509) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002839869819446395028) (lf 1008911879848591424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 138555109113976) (lf 48933972254741) (lf 48933972254741)) (node (lf 130307497500845) (lf 972858889278226440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007061) (lf 3309941) (lf 119309428007061) (lf 119309428007061)) (node (lf 516139) (lf 100066161770526) (lf 516139) (lf 516139)) (node (lf 119311441764505) (lf 10402529294) (lf 119311441764505) (lf 119311441764505)) (node (lf 69826975162423) (lf 747678904554258444) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6641602578041397330052) (lf 11275624488) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 9372080988917983051816) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 1107975678689460260) (lf 6510338079) (lf 6510338079)) (node (lf 1024123) (lf 8781388850795878055956) (lf 1024123) (lf 1024123))) (node (node (lf 1433647) (lf 1117009263874179139) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 123157516910646) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1892455) (lf 1107994370387132486) (lf 1892455) (lf 1892455)) (node (lf 3424531) (lf 891803991053746214) (lf 3424531) (lf 3424531)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 8781695105466144456742) (lf 155653)) (node (lf 61026049777679) (lf 1135024766928781398) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557845983428) (lf 9372062982216054931510) (lf 127557845983428) (lf 127557845983428)) (node (lf 7986864231) (lf 138004279394384) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750407) (lf 3260743) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424767508531) (lf 13423018056) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632852) (lf 16844423176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135037413930401964) (lf 891795194289242120) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 253979) (lf 3309943) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 112160789856286) (lf 1548467) (lf 1548467)) (node (lf 136903762043033) (lf 129752774836238) (lf 136903762043033) (lf 136903762043033)) (node (lf 113038991888536552793096246) (lf 891802890870751244) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1368103) (lf 11543273516) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9150404810258172526636) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 891803996086911014) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 882786896194338836) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 8781623057767711047736) (lf 7158066364012550996100)) (node (lf 1433769) (lf 1144050653250650179) (lf 1433769) (lf 1433769)) (node (lf 100344237589254090412032012) (lf 9298077857433082495048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 1130533264412213352) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 16912679036) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 138001997414408) (lf 48934106587207) (lf 48934106587207)) (node (lf 139654017663150) (lf 1098969576328445960) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10551960982613777399830) (lf 98966986489908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 98967321215016) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 972862741596012564) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 828743699054886926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1384489) (lf 100066497511478) (lf 1384489) (lf 1384489)) (node (lf 125907840311429) (lf 7822239238048180518958) (lf 125907840311429) (lf 125907840311429)) (node (lf 827427) (lf 882806692436803640) (lf 827427) (lf 827427)) (node (lf 115457101795695841518534718) (lf 1044917583902015510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3506479) (lf 1044943972181082182) (lf 1105927)) (node (lf 8929043885775664726162) (lf 1116985076766146600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 117661435084876) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117020816129425608) (lf 1130537662861443182) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237015) (lf 3490139) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 7896026204447548293148) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 137998641561612) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389300) (lf 1098986069003108360) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1843353) (lf 138549405089916) (lf 1843353) (lf 1843353)) (node (lf 16980091053) (lf 109962437656616) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 882790749182656534) (lf 2056395) (lf 2056395)) (node (lf 66528440164409) (lf 1044926379994693646) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 15637749927) (lf 12885450816) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 139649654702126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891)) (node (lf 8389402689) (lf 882795692287361060) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1188989884648439812) (lf 3350935) (lf 9076870070726705397868) (lf 1188989884648439812)) (node (lf 103916265447589) (lf 963869286505037876) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718215763) (lf 136353669906516) (lf 7718215763) (lf 7718215763)) (node (lf 68726792478765) (lf 107756703039496) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7896026202252887867526) (lf 3244397) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 123155772080156) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526963769431) (lf 85222083428366) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298276040563618513108) (lf 1071984262045827080) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88253503491431971867082756) (lf 10940039198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 116559507521576) (lf 12819292335) (lf 12819292335)) (node (lf 16980386013) (lf 828752501791981604) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238745) (lf 127550328799246) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 24741897609229) (lf 116559171977294) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 9298023804341949300790) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 138001997496390) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 8707836070477622345764) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 7969876246530466807864) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 15033172035) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1053954476615417994) (lf 112163071557696) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 138005084799056) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961593105864873598982) (lf 3440973) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424633159703) (lf 117657945423950) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 137998641561608) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826438324271) (lf 90165322481672) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 7896161313535881281566) (lf 1564851) (lf 1564851)) (node (lf 119311307448473) (lf 138005084798990) (lf 119311307448473) (lf 119311307448473)) (node (lf 136905775538391) (lf 891803990382395404) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88859811120682653817520134) (lf 819754099167117364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 972868789379727398) (lf 17114587295) (lf 17114587295)) (node (lf 114852565098911132447113276) (lf 1107966880113098772) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 9076870042139403075640) (lf 2483101701)) (node (lf 1581225) (lf 864778000074801182) (lf 1581225) (lf 1581225)) (node (lf 1062970472097464516) (lf 117661166649416) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66527500509225) (lf 1130537662458789992) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 138003205521416) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 101160438923272) (lf 7986913395) (lf 7986913395))) (node (node (lf 999903581552459926) (lf 109961363914787) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 8264961092519480180776) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1062934734143586324) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 891795194289242126) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31338833174537) (lf 12214362166) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 109962840309806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876611) (lf 101165472284728) (lf 876611) (lf 876611)) (node (lf 1148555360443678910) (lf 747687703466000420) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 8781695123058330501190) (lf 4764803079)) (node (lf 64324987412517) (lf 954857689203769388) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644899552838074382) (lf 139651667968076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1117020816129196200) (lf 939622408) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10256632915856606773254) (lf 3408225) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524816023593) (lf 105563585773596) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116066455) (lf 138001057775628) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320629) (lf 1071965570347876360) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 864780749122306076) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 918826688195428392) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 972862741730230294) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 1044936275599491086) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128105521160357) (lf 918844280247222307) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 112162266251316) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 1130522266879852612) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 891802891542118436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188989886728839172) (lf 3473729) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 134702591025317) (lf 954863186761908278) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 136353804124246) (lf 16309215443) (lf 16309215443)) (node (lf 13429788191944845590572) (lf 127550328258568) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101715094462613) (lf 3309935) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614182553) (lf 6715371534432717832222) (lf 136901614182553) (lf 136901614182553)) (node (lf 12691792317210438565960) (lf 90170355646478) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023543) (lf 90162369511436) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044026257412) (lf 819747502097350696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588483047582) (lf 123156577386536) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16980353229) (lf 90170356006948) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933528) (lf 1071984262045827086) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11068532865973856059404) (lf 136347495546947) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 7822338321638029361206) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 1044943973456347206) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 9076861023945032040484) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 7969885253729721565240) (lf 1335429)) (node (lf 12819226791) (lf 16644595832) (lf 12819226791) (lf 12819226791)) (node (lf 59928551710789) (lf 117660629778496) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 1062968269717995608) (lf 15638257863) (lf 15638257863))) (node (node (lf 82814444134824463330082835) (lf 3408207) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104703966975552176150) (lf 963886878691082324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 137999715434504) (lf 134704470204565) (lf 134704470204565)) (node (lf 13503584176538450182190) (lf 1071946878649925640) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10478164998020038606868) (lf 3539325) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 136350046027806) (lf 1466539) (lf 1466539)) (node (lf 136903761928345) (lf 1130485979774369812) (lf 136903761928345) (lf 136903761928345)) (node (lf 140204444672183) (lf 972885277557686284) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100616656707719) (lf 963877534721294388) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926090784102505085681668) (lf 116559775957036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288977) (lf 1062940781927301158) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703804) (lf 7305649325995941199894) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 972885277557784644) (lf 4630618117)) (node (lf 3557187603) (lf 819747501359153192) (lf 3557187603) (lf 3557187603)) (node (lf 1062970472097464516) (lf 138551887888456) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 108807751456828358694338600) (lf 1130534364192292972) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117110136348821) (lf 3178841) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 756690504540028956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 138004547862536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 1071957873766367240) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302681) (lf 10201186371) (lf 1302681) (lf 1302681)) (node (lf 8389107757) (lf 105564391079976) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 1098963531162615828) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 747687700647411726) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57728185999397) (lf 918839888039215168) (lf 57728185999397) (lf 57728185999397)) (node (lf 98530627489893313900199942) (lf 954858784151945262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925349) (lf 1130531062167699512) (lf 1925349) (lf 1925349)) (node (lf 8523849849) (lf 7231952429390097743908) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 1098997064119550032) (lf 2617434119)) (node (lf 64325255864341) (lf 900815593186852910) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 1144031961552699470) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 108856348868616) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879251) (lf 3309923) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 7822338307344378200092) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 16844980236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104933028053) (lf 127550328799240) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368227) (lf 963856087935901724) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 112161460944936) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 1062934734277804054) (lf 6241820749) (lf 6241820749)) (node (lf 8120901689) (lf 1071964470836232206) (lf 8120901689) (lf 8120901689))) (node (node (lf 3154485291) (lf 13423108168) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 116560312827956) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1130533261996294212) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 9076689887159191650340) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42334217805837) (lf 3195205) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 105563317452864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 136354475212896) (lf 48933972369477) (lf 48933972369477)) (node (lf 130307900154029) (lf 882786895388639240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119309428007063) (lf 3195253) (lf 119309428007063) (lf 119309428007063)) (node (lf 9150449853405433495704) (lf 98966650126366) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 123709622509781) (lf 107762541953038) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528440148023) (lf 127550328258572) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125906229469349) (lf 954855490918711336) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559225) (lf 136350717116456) (lf 12953559225) (lf 12953559225)) (node (lf 6510338135) (lf 1062939682415673380) (lf 6510338135) (lf 6510338135)) (node (lf 1121531562716496056) (lf 675621313334919188) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15906218149) (lf 963886881576763476) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147973) (lf 116560447045686) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1071965573368102982) (lf 16443547845) (lf 16443547845)) (node (lf 3162383) (lf 7969822193439333613606) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 972878680488017976) (lf 1597575)) (node (lf 1071961176664260774) (lf 17046986878) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 138551351017536) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 1130537661385048152) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3244369) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1117010365533585494) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 138001057775624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773452463) (lf 91264834125832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990895282651873428) (lf 89620667891740) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 94569274638376) (lf 2056363) (lf 2056363)) (node (lf 9150593986187843141784) (lf 1130504671472320532) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204310421719) (lf 118753162035212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8486322024707362447522) (lf 1116991671687995444) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 138550008840236) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095064) (lf 1098969578946330662) (lf 123709958095064) (lf 123709958095064)) (node (lf 2089087) (lf 6789149499130388987926) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 9002983993249698086980) (lf 11074183301)) (node (lf 16308936883) (lf 92369177919528) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 1135019264605536332) (lf 61028331806791) (lf 61028331806791)) (node (lf 136904835915945) (lf 1108015261108060268) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822230220957885309074) (lf 3342681) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 7084333436405832597532) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415315) (lf 138005084798984) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867093) (lf 107757508788232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286297) (lf 1335448) (lf 1286297) (lf 1286297)) (node (lf 12685058221) (lf 900812289685913640) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 738675561106538518) (lf 1826971) (lf 1826971)) (node (lf 8121147481) (lf 1044925280483049486) (lf 8121147481) (lf 8121147481))) (node (node (lf 11342766245) (lf 963875884313002048) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 117659421818926) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 1130534360702631992) (lf 1925351) (lf 1925351)) (node (lf 8523817025) (lf 8560118002699601379364) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 1108015258624950352) (lf 13355901063)) (node (lf 93091568025196665124454420) (lf 11678187566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1513262256791076936) (lf 17046683726) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040943787) (lf 81365202747400) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 3260777) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 963856087936253980) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348821) (lf 138004547862540) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641074869) (lf 1062968266563715080) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29140078370853) (lf 864780749256523806) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 963862685006020648) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 1130537656955863062) (lf 6241755165) (lf 6241755165)) (node (lf 136905775554745) (lf 1062958370958917646) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745452171) (lf 954875276826345507) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 138550545711156) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1130537660042870852) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 1071946878650286116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9887797121271134789642) (lf 3342661) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 9002857884217955877012) (lf 12886147136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 139654620758136) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127393965) (lf 1071938082556772360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14564139161) (lf 3162487) (lf 14564139161) (lf 14564139161)) (node (lf 1007679) (lf 105563719991326) (lf 1007679) (lf 1007679)) (node (lf 123709622509769) (lf 16844980238) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 891794094777597964) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113757855906) (lf 13087604776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 828753601303609382) (lf 6376054863) (lf 6376054863)) (node (lf 1040507) (lf 7305739396888977145876) (lf 1040507) (lf 1040507))) (node (node (lf 25841409253391) (lf 14362632278) (lf 25841409253391) (lf 25841409253391)) (node (lf 118760746303684) (lf 136351656640566) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449944167) (lf 1107994368239648838) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 8781541983078813581350) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 9076861025044543668262) (lf 286725)) (node (lf 11142112669538808283150) (lf 1144031961552699427) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5302231115) (lf 109964048269376) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 129752774836304) (lf 7449927751) (lf 7449927751))) (node (node (lf 43433863667727) (lf 3293511) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 1117002668952191048) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 10401988616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298226494919463764140) (lf 747687700647411720) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286299) (lf 3342711) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 9298077834343338311710) (lf 1548459) (lf 1548459)) (node (lf 123709622493385) (lf 130852286480398) (lf 123709622493385) (lf 123709622493385)) (node (lf 113039213253971785714155574) (lf 90165322481676) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 30239724216359) (lf 13087637548) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 1130512369261789222) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 891794095449096212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3227941) (lf 9002983986652628320312) (lf 1089541)) (node (lf 1581231) (lf 756690509506084892) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947084) (lf 963880277192065096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 1071984265065775208) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645083369476) (lf 3539285) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 17046896766) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 10402529288) (lf 52232775720983) (lf 52232775720983)) (node (lf 139654017630382) (lf 1107976775717404680) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10551960982613777399822) (lf 100066498117686) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7527091329569755938856) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 1130522263658627092) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968363734) (lf 1044916484389896206) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 31338833174565) (lf 954870335600754742) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 100067235512366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 1130511270958104632) (lf 942183) (lf 942183)) (node (lf 140204310388959) (lf 9076861016248450646038) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 8560262136579375169606) (lf 1006706695)) (node (lf 1482805) (lf 1134999475275661352) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 123158993305676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117020816129425576) (lf 1108016360619688046) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 30238650327059) (lf 3539291) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136297) (lf 100066027552796) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 90170355646476) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 108857020432392) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1843393) (lf 139648916717694) (lf 1843393) (lf 1843393)) (node (lf 16980091037) (lf 9150485872852442087464) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 1130511268676403222) (lf 1663131) (lf 1663131)) (node (lf 8121131113) (lf 1071947978161569806) (lf 8121131113) (lf 8121131113))) (node (node (lf 128105521160359) (lf 13087801408) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 100067638165556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 107762542051396) (lf 1925315) (lf 1925315)) (node (lf 8120967233) (lf 7969876235535350530084) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 9740205152082650513412) (lf 3375425) (lf 9076897092324469669996) (lf 9740205152082650513412)) (node (lf 103916265447573) (lf 12080840756) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 138552693194836) (lf 5704933395) (lf 5704933395)) (node (lf 59930162339885) (lf 108856348885000) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7896026205551489900678) (lf 3309933) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 136902151184565) (lf 136349911810076) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287332425) (lf 85222217662478) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298276040563618513076) (lf 1099005860212703240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88255274414894044227608610) (lf 10603749406) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 8265105207707556298792) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 882795697320525860) (lf 14832804045) (lf 14832804045)) (node (lf 136905641238713) (lf 135247849717774) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 59926403915789) (lf 117658683621454) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 109963377180726) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 972886381565771846) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 9002983975657512042532) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 8560172056890246201400) (lf 1106053)) (node (lf 11142328850567594819598) (lf 15033983072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679437) (lf 12885540928) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 138005219033168) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3457357) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1245262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307415701) (lf 85222217662472) (lf 119311307415701) (lf 119311307415701)) (node (lf 61030076637231) (lf 972867685371379720) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 116558836432926) (lf 1564843) (lf 1564843)) (node (lf 136903762026649) (lf 135250333057038) (lf 136903762026649) (lf 136903762026649)) (node (lf 136905775538359) (lf 91264834125836) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88859811120685952352403462) (lf 878301994975412276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336097181701) (lf 112161729380396) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 8781623037976501747732) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 891820483728162884) (lf 4630585349)) (node (lf 105564794618024) (lf 10604445726) (lf 105564794618024) (lf 105564794618024)) (node (lf 120960038027460) (lf 9150548940839411433544) (lf 120960038027460) (lf 120960038027460)) (node (lf 13282196222757368004680) (lf 1108013062084804712) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516071190661) (lf 3473751) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 86871887822876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 127553751547912) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896691) (lf 972878680487821320) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302685) (lf 109962102767688) (lf 1302685) (lf 1302685)) (node (lf 4094074909) (lf 100066832859176) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 1130533258775068692) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 82468740972558) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 57728185999399) (lf 13087719478) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 9150485876150976970798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942147) (lf 138001057972280) (lf 942147) (lf 942147)) (node (lf 1148555360443547838) (lf 7969741127546529169444) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 9003056051943247773766) (lf 1543626759)) (node (lf 33538930286629) (lf 963864888458526764) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535523156041) (lf 9372062994310682837068) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117020815994978472) (lf 81365202731016) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10256777031044682629126) (lf 3514795) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11511308765289750364200) (lf 9150449837458353291292) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798002144061571270) (lf 107762541953036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576213) (lf 1098987168514752520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 352291) (lf 918841536836894748) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 7822338313941447966760) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1130522263792844822) (lf 6510321741) (lf 6510321741)) (node (lf 66528305946681) (lf 891820483057057806) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15637881001) (lf 918844288233209928) (lf 15637881001) (lf 15637881001)) (node (lf 57729259987013) (lf 963869282075787316) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1044942876092203076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 7969885242734605287460) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 963870386016665654) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 138552827412566) (lf 14430134419) (lf 14430134419)) (node (lf 13429720636300764741676) (lf 130849265795080) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119307280507029) (lf 3342703) (lf 119307280507029) (lf 119307280507029)) (node (lf 7084382990303170461848) (lf 92369580261406) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12691900403601495457864) (lf 137999849668622) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528440377431) (lf 91262015356940) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 99517413531813) (lf 864783498371137576) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 137999715794980) (lf 14832738461) (lf 14832738461)) (node (lf 1121531563521933496) (lf 1108013059601661966) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11611234469) (lf 138546787237955) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874249) (lf 112162400469046) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1130531063107223622) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 7231952430489609371686) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 8560181064089500958776) (lf 1597573)) (node (lf 16040452263) (lf 16912769148) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162629) (lf 9298122889031309770816) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3457359) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 14228324436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 91269867290632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13503516619794991923246) (lf 1098968476816801800) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10478164998020038606860) (lf 3359103) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 138549069316126) (lf 1466523) (lf 1466523)) (node (lf 9150593986187843240136) (lf 738675560972320788) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 136905775440087) (lf 108857020432396) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100617059360903) (lf 12080930868) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 117659287601196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1130533259983028262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 738672807629848598) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 1044942872669454404) (lf 2483200005)) (node (lf 7717953587) (lf 864783497632940072) (lf 7717953587) (lf 7717953587)) (node (lf 129757137707204) (lf 139651399532616) (lf 129757137707204) (lf 129757137707204)) (node (lf 13282196222757367775272) (lf 1099008061853302892) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117110136283269) (lf 3211609) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 92369446043676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 130852286480392) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 1098979471933243400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953313433) (lf 116559172534356) (lf 12953313433) (lf 12953313433)) (node (lf 8389107741) (lf 9298023796645367906344) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 1130537656821645332) (lf 1827027) (lf 1827027)) (node (lf 66528440393817) (lf 828752495148040206) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57727112224777) (lf 105564055650368) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 11677581358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 1062950677531951160) (lf 1990885) (lf 1990885)) (node (lf 8523849825) (lf 7305739405685070168100) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4764917767) (lf 3309881) (lf 1071984262045827152) (lf 4764917767)) (node (lf 64324987297813) (lf 95667712802862) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632502292552) (lf 15033172046) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906726091) (lf 5368807432) (lf 15906726091) (lf 15906726091))) (node (node (lf 87421443301511) (lf 3342691) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974313) (lf 112160655638556) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 127553751547916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028021) (lf 130849266335752) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1400995) (lf 963877533110681628) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 9150503887250951602216) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1130533258909286422) (lf 8389369941) (lf 8389369941)) (node (lf 66527500640313) (lf 108857020432398) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745468587) (lf 13423370312) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 117659824472116) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 1071964473856475204) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 972867685371740196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887652997285959254020) (lf 3227973) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424759972) (lf 954868684320047168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610195) (lf 138553498501216) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104127590605) (lf 891794094777597960) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12416393365) (lf 3228021) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405299277976) (lf 9150395795362336374814) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 119311441764553) (lf 138001863180302) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260759) (lf 130849265795084) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125905424130181) (lf 954870334661230632) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581245) (lf 138549740404776) (lf 1581245) (lf 1581245)) (node (lf 6510338127) (lf 1071946881670430756) (lf 6510338127) (lf 6510338127)) (node (lf 1121530463204868280) (lf 7305649324896429572116) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15906349229) (lf 14227767363) (lf 15906349229) (lf 15906349229)) (node (lf 128107668906183) (lf 117659958689846) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813)) (node (lf 3211535) (lf 8560118003799113007142) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1044936275599687736) (lf 1204363)) (node (lf 11745468585) (lf 17046683715) (lf 11745468585) (lf 11745468585)) (node (lf 59929625468997) (lf 139650862661696) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781959) (lf 1108004263844298840) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 1144031963297857622) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 107762541953032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654017663206) (lf 972868784883023880) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1302559) (lf 89620802109470) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 95668786282536) (lf 2056347) (lf 2056347)) (node (lf 9150593986187708924056) (lf 882790749048438804) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 140204310421687) (lf 127550328799244) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486285992611741450374) (lf 864791194952532022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 139649520484396) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1130537658029604902) (lf 843877) (lf 843877)) (node (lf 8523800687) (lf 7305658333195195957270) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 9003074065242245660740) (lf 13221666949)) (node (lf 12282388627) (lf 954855490180513832) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 1144026463994495052) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835899593) (lf 1108015258960576620) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230218758660702340) (lf 3359067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813353) (lf 95667980976156) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 135250333057032) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305913909) (lf 972885277557686280) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1581213) (lf 1245251) (lf 1581213) (lf 1581213)) (node (lf 12685058205) (lf 7822320299542938452008) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 747682760361295894) (lf 1728715) (lf 1728715)) (node (lf 8121147449) (lf 1071946878649925646) (lf 8121147449) (lf 8121147449))) (node (node (lf 101716168335525) (lf 963877535526600768) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575462789314) (lf 123156980039726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990887) (lf 1130537659237564472) (lf 1990887) (lf 1990887)) (node (lf 8523620417) (lf 8707691955289546227748) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 9003074076237361938520) (lf 13356032135)) (node (lf 101716973740181) (lf 1116988375301029934) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256791060552) (lf 117661971955796) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9224444023324234301610) (lf 90162369511432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6715326495144419672198) (lf 3309929) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184567) (lf 10469621788) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603593) (lf 134150821412876) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664461525) (lf 1071975465952673800) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139809902597) (lf 89620801503262) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575607) (lf 11274928168) (lf 12953575607) (lf 12953575607)) (node (lf 8389369885) (lf 1107970730551590934) (lf 8389369885) (lf 8389369885)) (node (lf 136905775456473) (lf 1071965570347876366) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15772016811) (lf 13690830915) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852101) (lf 139650057355316) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 1107993270875504708) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 1098968476817162276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9887797121271134789636) (lf 3162439) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9002857885867424645268) (lf 109961363963976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 139654889193596) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135037413930598604) (lf 1107966880112607240) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 972878684850667668) (lf 3211639) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 417835) (lf 9371810767442782191646) (lf 417835) (lf 417835)) (node (lf 136904298930391) (lf 118757658394638) (lf 136904298930391) (lf 136904298930391)) (node (lf 113039213253971786519593046) (lf 747687700647411724) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 8412490009117514285188) (lf 1116985077504344104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 95669054717996) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 1130504672680280102) (lf 6376054815) (lf 6376054815)) (node (lf 2072827) (lf 828743700665794580) (lf 2072827) (lf 2072827))) (node (node (lf 61026049810471) (lf 14362001475) (lf 61026049810471) (lf 61026049810471)) (node (lf 127556839325892) (lf 138550679928886) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079)) (node (lf 3195157) (lf 1044926379995037734) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p31888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3404780e9026a03928efc5c50d561a8c2d886531fb947765b582e31481475e7e6804d1fae01ac3f48865111247647f0861702aa475c7cb82ad23b707140d051d986fa182c25483b8a3af3f340268fd700d61fa4432888906fa475625583b923a7181c8e78fdca3a300bc1cbc39708423c1a8e7c21721e147363568704a3971d4431a5199a33220da8e4c2870e9a0954429917aa38f003c00e85f5238b12341d651c38c321d1c8bc8fdea383003c00c849104de02fa8dfc37905e946f64648834a37714e421651b98e763f828dbd19500cd291e7468fcd1fae0f6c8db8761148e06b47dc51b79d1a3f347eb83db08062a12523cfdb1ade1d647ef8789150a190c52381390f2a0d1411751b58ba618d28d9c6190e62171435451b1a25223628d7c37b0bc246b623c8398a35745641dc51a98c0e01343f491a790ca22248a884d7888a3cea26ac4d50a6e135a857c05f215d469623484d2a3471abc2fa85cea34311ec1cc519f808e3cea468c38311a1467602480d1000a01a28cdc28d22f5466643288e10c61465e1e483f30c6a175c7e25195805a00a4783519389562a0a8c8c60b09660ee28c7d16b009a463646f8069056f23243f342b5856a0c3415b518b8bd21d9432551898bd21d9c325511f8296447a8bdc14d22f5461e0a68289035e06348a08636906320c48c2c9010ff1460e26083c4a303004c00780dea2ff05340d6818b22fb451c034517b8c0601540c651798d5e1d743965177870a0efa8bac14d01220a1c0c680d1106609fe475880684f709fc182827a9163017c4585173897e0efa47fc5b10dfe234c48688fe96e32dc43e287bf16f52dc65b887b916e5039e299852d06ce1eba071c0e70032038a8b8c71521e945be2ff85d50d5a18bc46c890b11fa1c02344c09701711a1634485b50d0945b62b18436907f23c441f516b8c0218d28b4c5f903050a7e32a86a085370a7c14d8320a2cf0d941575165812e03828b1c86511c105a60a5803303ce05a28b0c097017d1cbe35786e88e571cac2df872e834718840d14863860221c4431484f9212213a8afc46b0d6d4576440915b921a23d28acd13900d5455e65d8737195544f6026913ca2ab0a240c651538c1e45461be83b6a29f0df402c83b891f323ac47c514d84760c828a5c1550c3a173a8a4c18d228f1a9c3ef514580ce20964129143921a1f828a0c6a711b1227e464889ea27f44a444c513d86fa0edc89dc067227321fc48587dea26f0fbc1ea8ca4914b242445251358b9e1e0c3598548a2670df40a6882d10fe063437a83b882db052c01985d902d944c61fc8644a25f00fc1d6512d8c22191a895c37b072d44a6485887ea24f14d42a3842ea24b052c0b4512386f6175c1f08396a2431fbc413511f84a2176401b816aa23b175c1f2863490a70b3c416890b10a5446e3718796a233101c2a784248f6316341b587b0a22f159c1cd842e8e4b1e042c587250f5d44560828359010e049a889c6df0d9e173a888c78106c61ec2887c4b9221b1f6c40d510b98ea1ed463c5109983231e43dc8c768f3315b43cc51078efe1e5c3cc86af0bde173a05ec0bd0026030a3e7c00d0f9e1f32881c05d220544163c0870b0f5e14dc35b5103870a133430f83c6a2030da43d943a78bd60e9a87fc1550542071c0d050fda18a1f9287dc5d902d143e60aa81c30542068287bc2e30ee943d61b39092a1e714143ba46958f3e1a52878c1550c2e07140cf50ef88e60eb2876c5fd0c6d43ae38285a10c6943a6152872ca1cf159c21950e58dba1dca871c23b0561438601f80bea1bf00fc24a80be8fa71f4c45c84eea1bb025c07247b38f021eca42ac8eb10a9436e1c181530082009286cc4690a91435e1fa90c8a1ab17c421583aea133002c000909891f724343ff47d78fae23ea683cd091a0e1522869d0cd11b543462fc80410755433e464887aa133029c84c84eea19b243441250cb894613ba864c615216901c60868070a18f08541088320a18b23ac45c50c3870a0f0285ac385078542be1c290b4902f42bc40b50c1889242fe3ee881ca17b162c85dc7810f6142e632a869ea16f1e040d1861d0c421eca85ac623078542ce31081a0a163025c06f50af9232232a055c0ab01620092856c567093142ae1c283c6a1530e1431183c6a14f055431181a28fdf24043f748939232224a852c879100323ac40048e592022392851c563085d426684c87fea1431dfc3cc509f921a21d2458c623034122b6472890110ed22a648c88a8912f203446647dd8fba225a41ec91310791f6e3ed88ac90a322c44678850a13b21ec464882aa13721d484cc90d116d425e4258909101d41c62d8907110e542563218774a1271e043d6509190ea243446d464f8caa1a02326c64d0b66193a847c5b30b6a1a7a846c15702b20c82845c77f068a19f43cd5079869a41e2844c869101b244c406508790d221264898848a10b0e1c1c48548a107118c25c508180ba0f0a83fc23b20fb075c19e8320a0f7040c2af8114a0f308cc14948d18bea0eb2411c8230d4f242c41646a58d4a16f435347cb8f9623442d8491b841a246c421c8f11085210648c8840a0ef11a424d49119226244283ac86720e7246440b481f919e207a48bc919122d41c648588d0a0df040c2a98329022941b6082857b06a20492835c409085941a6624845118b1) (ReplayFast.packedGroup 6 0x43d45544397834a0e5c7eb81a5009a47cc8d68fad0c1e488402691d723d3465403251d786fa1fa4432888923ae47a41dc5221850201345248f97054a47ce7f091d910fe242c3ef8065005e3f142f58646949301341be84ab14920ee21cbcfdb23de46b47d6860f009a0df403287e10fd21f9c3ef890d10ca232448588d310ea1f3444488351006454c1dc84a3072e475c3968fe1232246fe7cb80f5237d475e2db8646872f0534140818f03f60e5c7cb82a51fc2191c2da85e90d463f7c7ee86ad0ca616c21cbc4a323e602447bc80fb23ee146c1fc83971f8946b6026837d02aa185c87f81a11f2e0a041518fe1232212cc524c87f110a242c47587df100e23b6032800501a11c067e6804d06fa06940d68fad02aa185c0cf91cf09ae07ec7ee86530c0e0edc34bc887119223b434b46a99fb21aa42f3870123a63f5c8eb873324423ee43b38fdf14923eb402591b70fc21fa4486886510ea22f48d6429f853e3f72524c7611fc218540aa90ff038e3e5c0d084ad053a0b8c520872521722922910d1d70e66474c7eb85e700021f843f487e7121a21944648875117a20d49108fad029a012c8d68fdf0eb201b47f051ad8c2a488c1fa8fc506f600bc8d65223870a0f1489790caa443475c30a838502aa48840d08643078544be239912ea443474c7eb91d723b6055430a81c5033e0d943d6cfe11ade473c7ee87ad0f3e2de28edc15500021f8448688750c2a47fc8ed521f8caa3f728ebd1d7243b3ee4906c6150bce47e60e78646a3af475c7f080010fce232441a91f91f5a482e0a6804b00db18348aa406b8caa1a0a000c06b000201b28fcc61523f1475e8e98fd70c2a0e148eb8fad009646dc3f087e7121a232443a883510ae482c7dc920d2401482e90587550096053430a85e7059e063412385a90e5e3f1490dc3f50c89475e30a815523ae3ee40e39205854606828ebd1d31fae475c000804900da3e5c3f084cd055a243443a9202a3af474c7eb81550eaa48147eb91b70fbe242c40187e71192215c3f48865117a1f84486887505760a041568f97059e091c8eb8fc506f61cba8eac37b005e0e62380c6a91fb23f3402687011f5a053430791d5242a479c309806b0fce232441a818b235307ec90c91a91fb9486632a86a2a42b01348f7875f0ed6019c7f08fb90fce0a24464883523f947567e6919523a9437607690dca3ab183c0a6804d06fa019c89e87e10fd21f9c48688651192234c4448835077247f40c581fb23aa3f8437c85b10ca21a3c7ee92118c221a8a8eac60f029a062c0fd837d24291c063548fd92422185c0aa8fcd009a1c047eb806b0fd221944449159a3b647647f0837d055a47547cb47018c2e05548ac8fcd009a47bc3af876500ce3f847ef87e90c161ab443289072172484c38050b98f3a1e7c85c8fdca42f01ac3f488651112476c8ec8fe10c2e0df42f382ad1f2e12ac1dc86071fba195489681910d4548467ec86a90c2e47e62f3920ea3db0e0c8f651599f9a47e47dc91591f5a4654307814d009a48440c581fb0e660df4033913d0fc21fa43ef890d10ca242c469888922663f8490ac61323d6171435585b10d1e1a8c7ee5211809a48444165159809a0df40aa861721fe071c7cb81a105463f848ac9190a423242c3ef806aa3f31ccc02687551fae47bc03387e90fce1f7c43288c91216222441a92111f5a183c8998fe10c2647e48f552138502476a908c5e70e66185c907c1c50c8d450e39682ad1f2d1aa67ec91430d5145860769160a41b0dec0178399235e11ec3978fdf04de3de2905c281050e480c904c4cd1f2d450e8a18fdaa25f11e423e8fc5225e3de2903c80d103148160e288b0a40718541c283c50e5a0fd43578fc523be3f7a8a1c615070a450c900cfc523a30fd41e15143805e47440368707a28621d2381c7070b4e1c0a8ffc615070a1c6c3ac83c51fbe0fd47e291df805e46ba8e8c37b23a1475e0628615070a0fd41e28a87094603fc27780d1027a00fc239808f01811cbe0178399235e11cc7ef85e90e5d474e30a838507ee0f0a354cfdb1fb23f348eb8fd9009a47bc03387e7119220d4354828123fa3eb48e9804d1fb247bc03387e7119220d4354828123fa3eb426b913c8a3b146428e847307f2477a26bd1cf09ae3f728f6c03f23d947f60a6860f031947ee30b90fea3f31abc3a48fdea3ef11cc24791df87323f12354c6a923be3eb28fac8cd0b2d47ce06691f1801a020c79d51df8c2e05548ed46a9809a47bc03387e7119220d43f4886511120df40a6860f23be3f848c8818d1f2e0a0414486a901ea3ee28f7c027005e00ac8f746a99fc2183c0a6837d1ade1f843f487e7121a219446488d3111220d41dc818d0316128c37c81fb01c616c432886531fba1844354836b0b1a1eba8f7cf791f8a123c1c185eb23db0fe41d651e3829a0a1c8a4d14900d5477e307814d009a477c140818d23c620b28efc75f009a01ac30991dea3d70df40a6860f031a0ee414091e989461cb28efc60f029a0df43f087e90fce243443288c911a6222441a83b90316128c0fd91df0e59479e7e68fd7009a3f848ec91e590fe478e48587df236d478644391bd0315475e7e691d71f5a183c0a68fd7009a0df403587e10fd21f9c486886511921f3444488350772063425184ab05023e5c7e6804d06fa3c1c8ca8f3b00de)) (q (ReplayFast.packedGroup 6 0x450c8f98fdd1fc21e7c38491bea28716942cf82812442063c8d388368e173f8402585d10b42167c6b78fdb0bb617747ef8fc50c8e16fc3858fd723b212a4443887f1192242c48287df22863f840258281051a3e5c032802b1ef209bc07682f2a2873f5c39e87048e170e0c1fc848d0dd20e9c37283410f311ace4438aa90dfd1a3e10a81a50ba21c0214fc215034a174430b8646842b16942d0859f0d1e1ccc3598fdb0e163f8410a8fad0096450c7dc876b0ece479c7ef83850c2a46dc2f087e90fce3f1443288c907ea241c41a83c50316128c0fd86ff0f3a1e7c14f514380960a248a450ff905a242c3ef80008f5b071c87f42158e1643c40e282150f5944ce2f08fdea26310a42a4470b8d1e1ccc2e886130ebe1d647eb8fdf0bc200047e287e910ca22f43858fcd07ea488a385c68f00021f9c46488350b3e1acc7ed870b1f5a012c2d2818b0c2646a2385c75f1fae00043f488651112184c0aa91db1f9a01348ac46c58e16173a359c68f0e6616942d0859f0bb617747ef8fc50eca1d643b383831fae3f847dc80010fd21f9c43288c91112241c41a86a91f9a0fd43598fad00964552359c1550c2e0f1425192130e091aa602691d88d1f16942cf868f0d521b147f086b31f5a012c8db87e7119220d40c6828924392a1e35883208d8b167c34786a923a63f5c2d286b31f5a012c8db87e10fce24344648875106a0634140920d24063ee426691e31f2d1ace35486150d891aa62cf8fcd009a1aa430b86131f5a3f848f391ef00ce1f9c3ef88c9121620d489991fd05123ee40e78b748d533f3435491e71fc201342e891ef00ce1f9c46488350d8a3eb48fe82890d651aa67e6868f0ba22a1c89886a90d6747e47dc46a99f5a2a1c7eb804d0d1e17442d1859f0eaa00043f487e70d52219446485c50d5e1acc44488351fbe0ee48fe85e109460a047e2872b0c8e3f5c6b78d6d04521914341839b085610a4632854909ba162463a513182aa3f5c7e6804d242d2a1e02685d123de019c3f487e710ca232444488350d8a3eb48f586af1fbe17848988fc48d8b1744907468f9fb617747e283830d1e18548e8468f9fb617747e285a30b3e3f34026868f0c2e184c7d68fe123ce47bc1fc80670fd21f7c432890b111244cc8c88f9701e62a1a347c04d1fb617747e285db1fbe17442d1859f0d1e3f5c8db87e910ca22248ec8fe10d5e1aa62d1859f0fd21f9c43288c9111220d41dc91eb094612ac8a18fac8d1f01341c191ef07f2123403383ad074e1fa400a886511120ee4251851b0a2e158c219840923463f848c880f31f2d0e5e7ec86a9034a0e5c2f3868f23fe48a47dc876b0ece3f5c7ef90ff1f5a012c3628fc524023f3430a922d87ea1922900c3970d1e47fc7f081a524523ee487f8fad0c1a012c3b38fdf0d5a1dac7eb873323b212a490088870c2223247ee89050f3e1bfa900c397034a1a3c8ff92291f7243fc7d68fe10c1a012c3b38fdf0d5a1dac7eb87332173476425488871192241485c86fea1ff1d9c7ef876b1fae3f840aa8617034243fc1408f9714923f341c29201245701243624a498c162922914d1ff1fc21ccc2f381a5035a3eb40aa86170342473c1408fdd0c923cec02383b71f9a0e141fa8fc5005e01943f48865120e1e7c38184a3078d47fe2f381a50c261d7c3b08fd71f7206b41db8fad1f9a05540d082ad23fe3e5c324887500920fd44868fc50fc200bc032468f872e179c0d2868f244f1854323487b90ca241a347c39710f63f847e6804d11de185c3088fad0d1e48967eb91d9235b21fc48587df23d11a3e0d281ad1f723f848d6868f23e70a348df51ad85021a3a469c90d11a616c2384c60b06fa464425988870e122aa646489048d1f47bc0a68fdd1fc2182c0268aa900ca1fa43f388651192222441a91530d1e063a477c5e7034a191a43dc5e7034a1c06309864689af05540d043979fb60e5c1c2861509ae1ccc3808fe111de3eb40d68fb90ed61d9c7eb8fdf0d5a1e24900802f08f246bc36187d78fae21ea47ec90b11f923be1cb84d70e023f6c34ac61502aa06940cf81fb1fc2473c7ee8f3b008e1a5486b8fc48d2b1814329802f00ca1fa443288ef0d291c0630a8385034a1d847dc81ad1f5a05540d0871b078d135e1cb84d71fae185438051618fc2019247fc61507ea17ac3254701834a3cec02386470bd617a47e28fdf0d8b00bc8d786978e0e019226bd1d3072f3f6c7e6837d072e1ccc26b85fb0c2e18443098fad1fba3f840a681ad0ca63ee43b587671fae3f7c254879f0d5a23fa26bc733009a069434b8fd7076e3ee43b08767235a3f847ef8fad0c16476425486ad0f122204443890d119223d448286c30d8a1c14239847908fa091c1468fc51ef23e5c01f9160876f01341be81a5035a3eb40aa819f239e07ec26b8fdd1e76181c1db887f1106242c48087df0ff20194001808a8d2f01341be81a50ebe1dac7f08fb90c1606b47d68155033e473c0fd84d71fba0edc3298696872f3f347ed81a50e023ee48d68fad072e16fc2d986110c263f7432991f2a443081479d51f39fc2183c0a6804d06fa2aa47eb91d9110221fc486890b11a61f7c2d880650d5a00bc0158fdf1f8a3de48ebc49504de1ba2554cfe10c1e0534026837d23de01943f087e9121a219446988890b620ee48c886f90dee1bbc7cb80f514e6) (ReplayFast.packedGroup 6 0x3f34307837d1fae12ac1dc887f12161f7c032802b01ad064e74680051f9a011402d8f970326145c7eb84ab06c21d8426a8a9a86c3016c7cb85171fae3cec00281c70c2e3f34022801b095635bc6b68503019e000c7bc851f05e60bd40ce825f04ce0d840fd832104363f743e6c445237e065228fc281054629247f04517800a1dac8f78f3b00b63e5c0e386171f9a011400d850386fa35bc6b680650fd221944449191032a3f847ee82a305e60bd40ce833906c2086c190825f047a3de439684a3019d064e7e68f971d1a3cec07e8fd70956033c06bc0f71ef1033e0158091019e0192002cfb91f9a011474680d703263f5c0028fad035a450c7f085171f2e140c79d86131f9a183c0a68e8d06fa011400087e90fce21944648889106a06541dc91fd03163f74251828103f6038c90c8a468a2f12ac28b45039f723a340c98fd71f5a06b48a18fe10c2601143aa8001148a1fa43f3822510ca232479d8a5f111220d410291eb11723f72002cfb91d1a3f3406b8193008a006c00e805b1f2e140c3998fcd1fae185c74691d1116e3f843ac8fdf000a190c8ca88b71fc212ac03287e910ca222490045039f9a3a3406b8193038a44ba0c9cfb9008a064c02d8fad1e7606b490a91ef0c1e06b41be917f00d207ec10287e90fce3f7443288c90c22222441a83b900da47f42518fe105021a8c2e2872c832747bc7dc837d008a3e5c47a8fad03261ccc3af87651fc23f7c30584b3051646443568aa883273cec7cb8045001e00640c991ef06fa01943f087e9121a219443a87ed111206547ee85030176043c783806f00ee01e40f1840f0a3e0fe47e284211fb61d3e2f3806a8a3f050428f4503a26647da0c9d1ef008a064c03241958c0e11148a841939ef2024479d86171f720df4022801b003a1f843f487df121a219448588750f9a1ffc444880323223f840c983f91f8a033c2518baf08e60e6405382550b3e17442ee8fdf22a23f6c3578445243e173a067c7df1216200c3f4886511121f8448687cd06fa0ee406783b50b56020c00641939ef2024479d8617008a24b4530800d23161abc0ca81930e5a29542518081019d035e7468fb91f9a0114281805b01ae036c06c8fad1e7606b40798fd722863f843a7875901d63f7c3078fb9035a3de413d802b04aa45fc03487e910ca22248a988bd810e2bd23a7cfb91d1a06b479d80f31fae450c7f086130e5a1abc7ef874f01d63f7c3078fb9035a3de413d802b04aa2bdc8bf8087227922e62e286a28a2f0df458145039f9a145c45c8f971d1a3ee4022801b117a3eb430b85031fae12ac45b8fe123fe46b4900c37d0772181c7ee8217033a1c5435251ff9f9a3a3445e8fad225f185c3d64503808a3ee47468f97117a3eb430b837d23de0fe428a85030a1a01947e287e10fd224344328875111246447f080f9175f3de45d78fdf0bc211fc1cc4baf8bd21abc37486e50e5a08ec1a0827491733e5c7468fb9008a22f40e28fac8a2f3a347dc8fcd0a2e22e2581c1ad160523d60d68069228e47c245ccf97008a007445e8fad0c2e2ebc7eb91d10c961ccc0028fdf0eb23f8445bc28b14910016255837d225e13bc45b88b9116a2434475890b11ea22143f2880307720004032859f0b4e001436382bf01a147462f585e91f8a48ac7ef4baf808a3e5c45e8fad0c2e0df48f7918b00ca3f7c3f087e9121a219443a888923223f843af864b0ba217ac7e2839908fe0a7a45ec1ad0c1e478a28bcf971d1a3ee428b88bd1fad2c0e30791d123e122f625581a506fa011400e80010eaa1fa43f388651192222445e88350d520ed427791f11fc23eb40c98f3b160619043ac912f1fbd2c0e5d78135010e2c0a28bc0f90a2d47c614391fc8a2f01147cb837d034a3a348f780690fd2219444491911fc21d7c3ef890b10061f8448687ff0f9a3ee47bc809123fe029c239851707720ed406785ab23e1145e25181450a2d47fe3af861304aa3f7c2f4864491770dec45d4215842a3a328fcc155116121ee03686ad0e0a21ec41b44a18e360ad224ec49d0a5e128245dc47b007213bc45b88bb121a232443a890507321684382514380b2450a8f9c7d70d8d479e06884ef1012219445e4a619ef23ee47ef827b04aa29828edc71b09a9474e1c183aca3a31a541dc51bf8116461444151bd8b6a1a8a8d4c53f0a72133a8d3c90b100516962d2859f22b30a1c0c64aa9910e2aa43825133891e12448998fc4a2ab130c15280e2a29309bc24886e8a287476434a806ca17335bc3d8872a80db053403647038f3e1c0a838c289050e48247f04c738ca619ba39ec73d18e523be32990708f5b191c32685eb07f91cbe251872a84d3091c13382691ef23f7c23f8091014d1c2e30a838507ee460a359c5c10b86009234ad1bd110d1a3e025814d0c26063416785a9048e1cbc7e283b78bd6486a1cbc06900563de214fc0f91ef108567ec83970b3e16842e88215053e1ccc3478fe1076e3f6c9148fb90ed61d9c3d68fd71fbe3eb42f0804b1f8a1a5430a86111f9a3f748ec84a90f3e1aca34ac04b034a19241fa90b91f990ede347829f042a176c7ef87671f7206b47d686170d2a0edc7e6468f853e08543ac91ff1fbe176c7ed429f842a06942e892270d1e3f8410a829f1f5a06b47dc804b034a3f3438588ef0c2248947ee81a5035a3ee47f0804b0b42))) (q (q (ReplayFast.packedGroup 6 0x147e6837d0c0201348f5882ca3570014300837d1d1a01348d550b986820c8247ac0050c0223b63f4886523d920b64168fcd1d1a01348f7482d905a2bdc7f0482d9f9a23b4746804d000a18043b188f5054a42e430c91c30e5a45e42e28fdf0baa45ac46c890b105a47fc7d6814d031607ec35151ff842e477285cc8ed0f5a1d8c15290b8a3c305340ca820523c123d67e688ed1f2e47fc7d688f52407000474648f5829a23b4746804d000a18043f487e710ca2324470883522f6062c14092010c32470c8bc88f522d548069108fdca387470c00251ff8ec635bc6b68155038647de15186210e5a067435a90c706ea03f417a48ed9f7223b4746804d236d23b600286010fd2219447088eca3df478c002860123db238431b51eb894647a68f283b8a3c721943f491b6a3bb016c0aa82ad0345475e10b8f3b032a3f72875c8e1120e43aa8b1c00507e205544588a610502458c7cb91d190ca1fa4404919ca37f1d440025163920e2384002828105463f842ff874121d5064e02488e3032623a28aac5d50e9645aa86fd11d0c6a3f142ea8fdf04de437a530c15514c144be002815511620a8c7f08741095a4772581c61f070a2c0a874cfad0c06478a840c4ab07713f6602e83c49e0f0e140028a3907d23f14247803f075a16cc1df4c3980ba0f025d7cfb9070a00147cb8b29078a187c3118fe1056a1d0c1458b309653001402f91c71f5a47247ef4a73809629cc0aa8fac9607017c1e34af78e760012576c3f3216929ce02580491f5a3e5c530c2a11161297e3a9800494ab237c524c8c90fce0002523c5d50e8e45aa496c6af0bea475a482c621240923d62ea8fde91db00143a9863691c700ac03348b780be42a2264d09122d50a7e3f491630c6508668b187e8800b086400283c91fb218541c288b71d1a0a7c7ec88e30ec23f84264828d0c1a053402a87671fbe1ab4399876b1fae12b4382890311d620cc0c681a50432185400283c907ce3f142f5864891d3024406848e39fb200141e488e30c991c2e02e870a91c73f640e7829e87870e141e148b7a1023e5a3aac38500ba13341e244c99fb2086430a8385000a0f2445b8fac898b01548ba429f91c63eb47dc8219070a00141e48fd91d1a012c0d6829f11d2003c02e8f97050e13147f082b50c1a13247eb84ad07ce21ec8ba8fc51fbe3de42f585b7892a0eb2264c04b0eca3f7c37f8f7901f229c2262c8e90036003c14f8e8d1fb2086430a8385000a0f246b78d6d0ebe3f5c1f38fc50bd60eb41d585670b6e1314264870d0a9210242e745b784320e147ec8005079216da1e1c3c907850a7e4718fad1f723a340258219000a3f64474805d1f2e0a1c3aa85eb0bd23f147ef83e71fae23b47f082b50e721bfc14f8a7291db00147ec85eb1f8a0f9c7eb82190c2a0e141e491728eab08647ec86150eaa001243dc1ad0096183439c887a91d3086400283c921923f62471cfd9043218541c28005079222de02f83c28dff095439c88528d1f243447142199f9a00147ec82190d1e1dac37f468f9f9a001437f82190e663f347ec875f0eca1a3c74648598f3e2f4a42bc5e108fe1b1a347cfdf1fc23ee40028fd9009a0f447e285eb06c23de412a88531f5a185c3474853835a0a24429806c8d1f00141e48fd9038a192210cc2190d1d1fd648587f484333f6400283c90431200e48088e88f5b03d48aa468f9f9a001434786ff8dfe3f5a347c68f1d191ea6246851a86c317ac1b0468f9f9a1a3c7d68fd91f7206b48f780590f52184c7f0874900d91ea67e68fd9000a0f447e285eb0eab0f243224749905a242c3ef80628dff0f6c746468f9fb200141e481c50c990d8624791ec842b246442c83008327201c47587e4800b3f6410a8045000a017c02e8fad1f2e3a340c983610e661dac3b087671fae3f847ef828d0c1a12b435687051206241c47588650fca2024476436183263a3402e8f970c2a0d847eb81cf23a2191a1b0c3f70433073c326419380be3eb40a68e8d00ba3e5c0228fb9035a0a1c0c9805d00be3eb47468fb9035a011479d82191f2e00741b0860d1fc20a1c3048fdd1ada07ec35287130e2a1e9c3d4812d0b6e190c594808715d916de30a83be86c30a1c0d6814d0c2a06344168833121623ac3ef880700d2467401784a31f8a0fd41df42199f5a3ee40d68f97050e08642cf860d1fc20d847eb83b71f8a00bc03487e10fce24344648875106a215c3aa868e876f18541db43619f7218546b783f7097e19142db85e90bce1c9c3968fdf1fb60d9c15783050e921e243ca8c38843306b48f141938002451c0c440d7812211ec01c80a6800b3f6410a80051f9a35bc6b68e8d03263eb430780d706c21ccc3b587610ece3f5c7f08fdf0d5212a4356888710fe23244858905116a1c1437f82810f3a1e7c7ee8611039e147c7bc837905de097c13387ad0432084c19047ad8d4208bc32e865503f1147e23e84ee86c33f641b082148a3b16f4323436186c23cec06b81931f5a3a3400280450a3a073c28f887f12161f7c8f48e8c8a3f3f5c7e691d91fc2184c3d6451d9f9a47bc03291ef0c1e0df46b787e10fd224344328875111206541dc8fdd094618440e786470ba216dc2da908f0a3a1a8c2c4821921d21eba28bc7890cd9140e357872686c3064c03040d7800a03c40c98fad000a01147cb80fd1d1a) (ReplayFast.packedGroup 6 0x128c25f8fe1051621ec7d684b180be42d2240ce8d000a064c1f48fc507060fc47eb8397091e0f2401f83ad0b660f747e68627078a017c0e880f91e0d0e5e0c983c91d1a00141f48fc507ba3f341f88fd707060e5c2608c38872f3ee47468f7903260f2400283e91f8a0f747e683f11fae0e5c7cb80910902128c25f8fe10bfe0a2c0688807101223ac43288dd120e1c142d086308903064c1e480051d1a0f747e68fb91ef20fa47e283f11fae3e5c59483830c4e0f142fd861f0c463f8415a8fad03a20a2c37f9175175e28d425784b10a26143c5968b2b0a9a165c24083c7919a244c4514397870600143a687431fbe3f848e384bf0c3e0f120c9ce8d11ea3eb4025800511ea3eb430185b7070a0f1c1cb8fd71d1a46fc4768f7903263e5c26384cb1112001445a911c832723b47bc8e8d072e3f5c0c988f51f5a46fc002860322663f1441686350baa3f7c8ca80690fce232441a919b1fc21d7449648ed9d1a0e5c7eb88f51f5a46fc002860311da238a47ac5b703260f1c25183971fae3a340e19162916f0dec2eb91a0834700bc03441939d1a467c7dc85b7070a0e5c7eb8e8d000a1d5c1e381930346131c26684cb1fc217fc89988899f8a222445ac8df11921f9c8db4889807e00146b78d6d0c6a46d42e885d51fb63f7c24a83af21aa44c20d1c3c7000a0e5c7eb8fb90eae16dc7468f9714be3f840d1861f070a20b4444859f0c712226002913316063f12416ca551d19068e7dc80050c4e05547d681d120e225fc38d896c83273ee42db83971fae3a340028757078e3de447187e910ca23840c984cd1fc217fc31b4193878e128c1cb8fd71d1a3ee40028f7911c61f9c46488350b6e3e5c52f915903263f847d6828102aa47e402f8225034516de7468005078e128c7e6837d0c0201348f443c7872e3f5c7468005105a22dc44488f51fc217fc1e380ed012e16dc02e90ef21ba3eb4140814d0096063441b886511c2437a2dbc3c7000a23d47f085ff111222dc41683971fae3a343138fcd080601348ec84a9110e274c6178b4111920b8446f90dd223a18d48aa800f1f8a17442db8fde878f23d47f08889105a0e5c7eb8e8d1ef242047e690ef1f5a012c4448e8d072e3f5c47a8fe11ef242047e6805d070a001445b88e30fd2219447083c70c3622d2877c1c314c1420602691d92272238a47ac889116e20b474682a511ea3de486e804500ba47bc7e648f5905a222415288b71d1a001447a8fcd0c3e01748bc90f91fbe3eb42ea8603009618d410c88e291eb013447a88e291133e5c41690811f5a22dc74683971fae01244448000a1d342241b84889800a180c3f487e710ca232447088350c6a466c2ea8fe111123f7a840c3971fae20b40028627038644bc7e6840309562d0245bc397237e3f5a444c005116e3eb430187e90fce21944648889106a45ec14091790c3e3f34490c37d210122de31082a322f120b61cb8fd71d1a00143138fb90eae20b41c290e9116e3eb40e88603009643bc8cb8fe10c3e24828cbce8d009643fc0364921800a3f5c8998fc514aa2c0c0758920a26700bc8c6911ca1df3a3445b8fad00960014301814d0c4e074441690e900ba0e141cb8fd71f721d5c7bc88e30fd21f9c43288c911c220d488e818d00da3f141408fe10c3e43bc0118921026a03a2874ce8d1f7200147cb8049116e43a252fc4ad14bd22de45b882ca1df1fa443288e11607001431a91b50baa3f6c7ef91a30caa22d68768fdc905b0e5c7eb8e8d1f7200143ab86271f9a100c026882d1f2e22d47f08b0303a228e447a88e301d63de245ac04d000a18043ab91d90952221c43f89d31192242c46f87df116a18d488e806909de17447e2802721dd2c0e7468fcd009a47748f291d6905b3f341cb8fd7095646aa3d6cfdd088a309a1cbce8d000a20b41cb84a3097e13047f08f970092297c7dc8b0321d6478c3d650eb85020a347d681c323f12c0e0028397105a12fc8dc4a5f8e860a2c8e887ad8bfe43aa1cbc82d1d1a297c1cb804b14e6070c7d6439794be20b4746800523da3e5c58187ad23863f842ff839700ba03d400290dd05020a847d6814d031a20dc43288e10c6a465c2ea91331fbe1da428d51c38f5a20b48f68f9700ba297c74680050c3e0a948bc90f921ba3f7c7d68f790baa180c01586352122480a3d6c00523721ccc8f68f9714be35bc3d682a50e56470c3d84b03905a47b47cb805d14be03d41c28e8d000a1f843f487e71606243443288c91f5a21d44708835029a180c0c6828121ba03947bc80130056480c7f08af70c6a465c2e885d50bae3f7c8e28fc4a407017486e8f79000a187c3aa917907e63f7c7e285d5240311fc8ffc37b07311ea63b487a8a3db480c52f882d000a1fa43f388651192238441a8b031f5a0534301919b031645ec7f082810c3e45e47ef85d50c6a470c9004b038fd221944708a5f105a0e14002815500be188c0e183c511620fcc1518fc51fc2175c2ff863294bf3a348cf8fb914be46dc7464a5f9d1a467c4168385000a1fa43f388651192238441a8b0300ba297c7f085ff0e8601b48cb8fad0c460f1252fc0050c3e1d5452f91970bfa180c7ee91ff1f5947ae0a6818c96071f9c46488350fd22194470882d070a00147cb8a5f22b23eb402f862316060f147f085ff232d45660a6860322b12c0e581882d9d1a)) (q (ReplayFast.packedGroup 6 0x5960a5816482d7052c0b541178206045a08cc1030231044e081811287270dec1c9439586f60e52432c2bd20f104a60828128824b0414092418f829a063a0c4c14d03110ee61be83b8831705340c547a58efa1e921dac37d07690eee1be83ba87870f941e1482190e2208240ac87110291f6643287d88fe721943f947e990ca1fa23eac8c90fa9221e46488868fe323243f8488f91e2223a41cc8f110710256484809490972424425485d922621723e8c9130fa1217e48c885e909b246442648b791d6240a44ec90111391fb648687ec8f93242c3e445b191ae16c245ac8d50b6114ae463852a90c3230c295485f917e14aa42ec8c10a550c06430830090b7217418047fb90be0c023e8c85b060102563fd8094801b1f4400647c98f9200323eac7d500191f663ec800c9163183c02c88a3887e4542444c61b22ed0656029819490ff01648fe46a987b61aa243ac15322d120de3c1915e82d3177c0b4482d80b2454a3ccc77f0f31204e2c19114901306d488f43a787060e9a403c05b21f1027e085809e8d6f1e0c35b41e182ae07823d5c7810f551ebe3c087ae833f05540cf419d82aa0672206c38708190476083811c8307054c0c1418182a606020bec15302f905fe0a9817e833705540cd43a987060ea21d7c383075d197e3c2865e8f2f1dfc3cb47958efe1e523c9c77f0f250f161c283c4848b05641224471871211c20bdc15302f504b6084812c8f371dfc3cd43ab87060eaa047c05b011d1d5630f87548fff016c8fd472586ce1c923d8c7810f611fe602f90a68fcf0e0c86847ad8ada422a381c315061e0ac20c6c469099d030e301814d018606322fad09b09e509a6295830104d22312265c73523990f061c284a307810f0e01c88b6877f186c85a43ad86ca41fa1ccc813060209a6467886084cf219441b425f835e45620d0c58b2201047e30c86550b9d046e0d791c881eb06bc3a1806d0187450431a408f82aa0ab4859408da36218ca002c0051d1a03d40d281b91f7202340268a731f9902360028e8d01ea06c47d6815503723ee40d286271ade35b40468a6100be188c4588f970326131c1408fe1023e3f5c1f884ad0e8206847bc825f011e00fc20290b4811f099c08d80c3017211cc04791e684bf06847bc80f51d1a00140dc80f71f71068607a81a51d1a00140dc8fb903623eb4046805f03263f8408f8fd70e8229847cb84ad02aa188c0cf82171fba22c414088e9101221944838702823f001474680f503623eb40d28155011a017c311819f042e3f740dc8fb91ada35bc263837503263f84458811f04ce03ec17b91710f3e2a9a08fc0051d1a03d40d88fad011a017c3118f7907863a3400280f503723ee40d88fad011a017c31180fd0342243408f8aed1f8906860159160823f00142eb837b1d1a00ac07a81b91f7235b46b781a503623eb402f8623098e0dd45308f9710ea1ffc1cc826908fe0bdc3b48fde811b00147e6860106fa3a341ee808d094646b41dc40cf8f3e2a4a046c0051d1a3f341ee80f503623eb40aa81b91f72069406782a100b606840cd861d23ae3f7479d8883088a24043fc80f1000a3a3407a81b11f5a069402d815503723ee4150819b1e7607ec071811f0119033e0028e8d1f9a0f7407a81b91f72189c7cb80cf1ef2132c0028f97019e3de474680f503723ee41df80fb23823f7c2ea80191f9a0f74300837d03623eb40d28d6f1ada0eb424790e104be099c86385b71fc2464439a88871192237c31745b782aa0a8c310819c875b3a3400280f503723ee47cb80cf1ef203ec7e683dd0c4e0ffc54183ad09663f821dfcf97019e3de40028e8d1f9a0f7407a81b91f72189c1df84cb9fae100c07b9192898f05540d0819f0532431a061c2670236030a1dfce8d000a03d40dc8fb9019e3de407d8fcd06fa0f740d281b11f5a064c7f09191110a23ac40384b302aa189c54183ff091e00fc1df819b0502034404780bf05b62bdc54e43bf9f9a001474680f503623eb410b8f3b1fba111454640cf800a3a347e683dd01ea06c47d6815503723ee40d286271e76033c7f082a30c420eb40ce8fd70806085c25587ac819f00147468f3b07ba12cc06743ad800a3a3407a81b11f5a05540dc8fb9034a35bc6b6876323ed0e5e43f890b0fbe01920c9c155120903d6746800503260f241f483dd07e23f147e68fd7070603d4022804b00923eb47cb8623230503d6746800503260fa47e2838307e23f5c1ee8fcd07920e5c07a848f007e0eb42e885b30bea3f7c1df84a3097e13047f08f970bfe43ac39a86ad0e0a240c47588dd0c6103d61cb8e8d000a064c1f48fc507060fc47eb83dd1f9a0f2426380f50982017487783c51f5a17ec30f8fe1099620dc43288e10f523f7c2ea87350c61132e1c1805d078a186c7ee814d0bf648840c544c79d1a3de40158397000a064c1f88fd707ba3f341e48f970122131c25184bf1fc243ac068880711d620cc8bd90af1f59131e0028e8d03260fc47eb83dd1f9a0fa47e283c9098e3f84265805f1f5a1d248cd44cb800a3a340c983dd1f9a0f241f48fc507060f02263c3830903187c8b943979d1a00140c983e91f8a0e0c1f88fd707ba3f341e48397091e00fc1d685b309023e5c2608fd889033a34002819307d23f141c183f11fae0e5c24783c9007e0eb42fa8fdf0b660f747e68fb90902) (ReplayFast.packedGroup 6 0x3c8c85b8f70837f44f415b88df22de419426390630bfa004448686330c6e41042e885d50eae0104833902b04da06fc0c0513d9dd644f48b78eeb1e4600a40088066a2f307241368180a2eb01048e95173805217f414fc29f00cd45be263906322d33bac8b1c3ef20b910de1028436811b17f421e808ca2bf00fc46850d7a1ae41021d6c1c10759454e44e87e2a23307342f6911584d606023a4c25322d1131e00890651dd6454c7918029098e071480386091ee208143a4818aa16f18240149118898f3c8c00890651dd64174263906107da457c0089163216e17ac8aa44c78022458c85b8f231dd641742638fed0052454c1b08f91222a23fc1eb902b20a2094430a806323161f8483390cd22d3178c0b551158022458c85b83611f2241742f58f231dd6131c7f68029222a414430a864b231640ac13d8251164142de82e8f231dd6410421883e3216d458e2638fed20ba0f247758f230052454c008906500ce1f8484f911f22c6410288fc5e514bd131e82e84c720823c8c008841908622d52263c4c70bda3c8c00890651dd6447c82e864922c70fd48afd0512293181c132511f898e454c00890650c2a185c828900711ae3dc2132c02904c9131e26381ef03e617b40a98eeb079223fc8a49061226241041c1804106c21f9c0c091d3091a09e411e865f0b9e185488f465f8812197a8aac6150c91131e2f68eeb1e4600a4832817f001e01048209155200e44c4263515990fa1fa40335155a0ca18247919153002245543ef86a7031608147b85131a2623baa8aaceeb0052018a8a9ceeb227b011c7b851338c2a0fd48c4512f8bd6410288dc609009644661028067228e062a88ac01120ca3bac86fc60704cb10f489e4011a0ca445413290630022437c7914011801e004c0088eeb2266069477590db11fe3fb40d9902aa1d70f9c83050df84ca418c013800f1dd6131c80381a91fda010401e90411f2243ac86f9050a1d73bac02590eb00c9192e30a876b07ee192a875c7e1213e432482e83f7083230bc83044c79dd643c47b881fb008e01bc03287df0fea4462132c027001e3bac0db8fed008200f48208f911e460fa413290eb20a109962eb8eeb07d206dc7f681b9205606c480381a51c8238f43118f71098e011c0f9826500ca05f43f085f7213e48048335115834a41947758e411c7a3c8c88a912f1fda454c83181b103720f74803902b223641428a9d12f1fda06947758e411c7a454c81581ad200e0eb402f911ea2a7069447fceeb229241843b588ff223f447c82851499dd60fb482e512f9dd60f240db81a920c6401c897905100be432247fceeb11fe44ce820913187c64172897ceeb223f0f5c82e51159dd600a40d28e411c7a43ac8288f71008e01943f087df0fda1fd488a9063036206e40db900720563fb488dc05f0c46131c0f9826502f54456775806f008e44547f681a9200e017c87881fb2233022c221905ca22b3bac01481a50bda05fc0f1807b081e0eac82090fb883241721d5c3f5075543e6311819ea1d73bac86fd0d120b943760c0817f04ca07bc19050d58052431a868c607009a00a421e839722a1431e0238397032942de20c8b3a811b02348a850b380aa0a1c8f550a784760d94159509b8a5a134a845c5ed02fd420623d91fe875b185c2f684d7033e06041d6817ea0ff17e40c050798bf205fa3e9c7d3110941c60b58fec9fd300e41bd8091001a035a7cdc3c907e6243482044378c0606c40c54431886214c421b4c2f80723e6a264c5d7099224125d7cbaf095630ba496c92d1209033604880cc9243015c4904fe18d92173a45dc74511753ee635691af0e0a22dc43c4a3588f616547dc4899806a106444c489b907e1fea44cc45b1136226484f912914693f7e11d82749fbb077c2e74fdba27e4542581cb031f293f6655184e515353f5e2c781489f9b18442f386469f8b105c8914af7a2462bdc22d4fb989e6426c1ca4fad905a44fc22c4f9b88f60e527ccc6130eb2191a7cbc5630b393de61b383209e771da417a48a1a3b212a44504f078ba618ba450c885218a13c212fc05504bd09be13784968fe71fcc4504e8d90be202a064c0c90f9d227e44f86389adf44fc22d4d6d8baa1d3431a4905806a24126b5c5e123fd30e624791d2985f12cc7f44baf9f3212a47cd4b2d887e2cf2595c287120d2ca629b859c8a07184c3ac8502960712ac2568fd495ef227443b46398c72167c31b4aed80de1f3a468c49511a123a63a188e8952716340964a838b121672038c40b00e129ce6b48d6b0a91297e20c912a946b44ac2cf915093a7179c324497f8eca127a496d0911219246648685d70072236c84f91fe922718048a8489f913e237a486c5d70c65242e30d83c4921344fc22e4907905a1a5634a887e920b106489149038be20eaa480c43f087a3cfa418c08b1062062a47ac20508862eda478c2170c3a067a006c801001923b631183c491d702043e744c78386131a474c603230d2386025917e91bb0f748c740f58c0603d246bc60723c1214e02588528e13015c38448d587b6464a467c73522dd23260aa90b690f70a2443d46ff80961bfa2d2c0550b49231e1c191a2918b1da48a448c386fa4642460c05923e1052e0a590fa917f1dfc88d487188a2446208ac1030229048e0828122824f0414093478d8ef61e320b3c14b02cd)))) (q (q (q (ReplayFast.packedGroup 6 0x427c0df83a9200d106e81580cd1dd63dc40238011208200bc03387df0d4e1f8484f81bf200e03ac209cfa70753169410cd12b21f63c8a075c0eb00ed073603b8097019a3bac7b880470022410401780670fbe44a40df900701be038c02e84a320a2183c1dc40fb821e03347758f71008e0044820802f00ce1f848668077048e03ea087c011208201dc2f285d71fda418c0e58e40812b216c04a87ce81f705ac1398fec819b0044898904080230044791409380ee06fc8038eeb035206b40d88fed20564464831401180ee00fc0df90071ee23bac00890630362180c04988d120ce1754066906107e21d2c13282190c690336008906300ee00fc04988d120ce17540df90071dd606c47b8806f0052011c24791d3075217e42078fed019a1f848b18066819b3bac01487ed219a01e43a4816b021e40ac12380fb0179024e0df90071dd6004483181b11ee20f2413287df2252024c83083f321d5024e0df90071dd6004483186031ee206c41e482650fbe1a9c02391eb056e237c0668093205504462df88b8819b06fc80386031dd606c403b803f050e1d5c7d38635012e17642ea8fed20ce09cc24a80eb017d024e0df90071dd63dc400890630c0606c413282b711be23fc8e5401180ee0d848308eeb002241441ed8f71005206fc803804720ba0e5c45840118bd601dc1b080110c2200fc1fa91d30916024c29c90c922ee0174269409380ee17ac01f83f523a6124c21983aa80ef06fc8038eeb1ee2011c7c8802b039a40ac0d680630fc2033484f8fa700ee167c307860320a2418c02e870b20c2435c044c02b07ce420203bcf711dd6011c0df90071f2200ac0e6902b035a018c0668fa70fbe44a43f0909f00ee418c044904120ba0f8c45890510e16418461784191e45022682e8f91037e401c0a68eeb00563dc40e6902b035a011c03187df0d4e47ac03b906302223fb43f090cd04a205ac2d18011082644bc193818b03fa38fc1418e3b04021fec41f81ed00de1f24049885b0fb60b143a490670bd618443f290c50fea44a406688a30c8a1d94830859507da13c445884bb0afa15fc044441384a217ac00886110fca21543ef912905a641743998412822317ac00886111dd600ac02380630fbe44a40e586491146417203bc1bf200e07348158eeb1ee2011c7c8802b035a018c3ef86a723d60a0c0c5820103fa0adc46f87e510aa44a43f090cd10123fb420d9041008217e482e83ef11624144220811105a618d412385a300ee060a220cf711f22073481581bf200e3bac0d680470056018c3ef86a723d6417415b88df07de0b1431c441ba0ba07348158eeb1f2200ac0df9007035a3dc402380630fc2427c4828f228827228c32240cd8fbe469c35387e1029a42cc14380910b52062447580cc82231d343ab906720c212341f991d280ef3bac7c8802b037e401c0e6902b035a3dc402380630fca43143ef87f522521f843f6814d1c7638fc0f18f2300de01ec03b87cf081e1064209841b0222024c051904110c61f9c29583c9088222c404490510afe15ec1f984ed20c144be1288164839b3e440e69063037e401c3018eeb036200ac7b8804722d2019c15b88df121a410431988ff8ba217642ea8fed20ce01048bc44f38bf245d20e6c1bf200e3bac0e68fed035200ac7b8804700c6073c47f87df22521f8484f81bf200e3dc427990eba0a24376458905c89e713cc830876b07ee1932279ceeb005613cc2e885eb21b913ce0088611225a19243b383f520ce46bc82041cd80223bac0158f71008e17b40e688ff225a1ccc3b5876720c2419c23e80650fca4314279859520b943768409040a16f00f488c44919dd600bc239849121d647fa451ceeb008e0f241fa88a320a1419602d82a109ad390601e85f704e6060261cca8f08a22a82520c8ab09691fe61f98c388b5717e402083ae876b176414f41bf876a06fa258c65d03c10ed600882170c3a46f400882170c3a06940cf805b00be003c0ce8eeb1c8238f41da9063037206dc8158fed053a0a6486e43b5834a3bac0088e411c7a44b4258902b03663fb40bf818103e607bc11d832106ce1a92064d151076a02242d580c889633e9c828876b05c6418426a84ab153506fe00882170c3a3dc40df9063239e0714007805f00b606748288fa709621fe43f288551f3644b439986a30d4a19741b3906520561dac171906109aa12ac520506585020aec15982d1060a08ec1b7818103f208ba7cdd1bd002112c677583c907a244bc32441bf802218747b88eeb037e1fe41e483dd096241423fcceeb04ca3c8a0dfc011042e18747758f71008e1f7c89481bf1fda06f40cf805f20a20f743009151087e41720dfc011042e3bac30e85d9005a1f84866816b048e06fc815874920ce20247c88f9b20a21fe402f801121561c943524f9b856e237c0088eeb07ba45ac399875720c21a8c24883758b8a16d437441bf8fc24334775802d0296078c00882170c3a390471e81c3033a0a7414c86a3045e19741ba8320802306fc8b78f2300223bac46f82b704ca3dc231bc2b7098f00a403341bfa0ca00448b784c720c606fc7f685d90bfa18ca132c029008e019a0dfc1bf20c244f415b88df22de3c8c83284c720c617f40088eeb121a18cc82085d10baa4174020906704ca12348288f9b23a506fe7759065002206fc803804b22de) (ReplayFast.packedGroup 6 0x18347118e3d0eaa0fd452f8dd28e170f5c1f783ed1be2388c3858e1481bf1f7c8948047021604244588df100ba03a406f84cd002201b40788db6906308143048443106128d66ca8029008e01bc18d8311034a06b48f181a91b6e35d485b85ed1a5a28d48f4808b230a1f8c8f6821d01e2295a8f6c6110c920f2403251e9834a0c2429e83110a6a0814719912d0ec21dac850859d0f5e38542ca915386f2442251ac029088610fc7198df10c3644b43858649039a1ccc70a83c91ba6106451a445d808e0f5c21f806522a611728f3c3e30d2e44aa1dac1a907de180c1da51e58b0a049a8f1cd950362388a8f0c5d3036218ca8eec53d23af0c4485d51d187d20fc46e54cf999f2110c21f8df4a1f3017c87c51cd8a2216728e5c86906e145ce1f785d9036e45ca8e4c53d0a86017c31190ef215642d41f9819309a533ee6bb81b71c4d33e62a3853d0a6a150c67d8d07087a33e28e2c7690f2d470e1eb9148a323006c00e86112321470665183d5194d003600680a6a37f186c90c41c78caa187418883170bce071c7e6914b0e1e0aca8dcc713099d46de25581fca30f187432a853d0622461c7e651ad85c6037438d82b2a357195490851a385d63f328d0c7ed00f5467e6eb91971b7601dc86e8e42a32f35dc6dd90b71a61028e84f87cf01460e528c9c6c90d6d071e0aa81c72323179c18b85430caa3f342e787670ec21ada8c7c6c90f2d349603b91df1a49462e3b381c70c8d4486890807aa1d70c2418b841321d600f413c41c186120c5c30b81c10c8e104c87584d70dae00f416d8278a31300b40148cc6a30f3e6c34f50b9807a42e289dc04d22761aa28c1c7af22ff184434f4dc7a2fe0fa41f78dc6a2ff329c1f08c9ea2eb1f840314689807e1a228b7c655229509be08581070a6a150c05d826f017145a626990aaa2c706b403451598daa1e5a359c10b021a1aca44cc43d113144f63cb8684a27310841f4912aa26345648955119993e010464950fb85424602875c10b021a05fc0a985b9004922fe2b48341117d1f4e25487d323b14376136817c892301d408b442788a2153c03a81170922109a435c5f10bde125a427c84f10d5435e3c290c98cb6152285cc27320c5109e2a78426a1671b4437085ce8dd316fc2d986e895ff15e42bd8afea0e340dc76a83d1208915ae2b586d520cf0d1c3cb4f098ae23c22056c0ad04f53c8e1938f22a0c717dc0c1506186d2417638990518b161eba206c0250b921032820c3692175246e349891b0f4940ae310819ca00f0cec8504fed8be605fa04cc6b501313e9e10a883b03d53e4636b8276841b3e441064f9f8be605f27cdc7150f5d3e4640f88449ee317dc2f9879a9e4707540f64f138cd2156c3c64f09868e4282213c407084d3bae23184e10971396e36b879680d717bc0354e3f832e459a451c565068a16241b390a10f5e42ec33988a29c7712a42234d6b8a7210ca481c5f123a523fe1a285650f2d23ae059849a91a3213c40d48b98c3a0672451c619220d218e40a88a690b7061c14847fb861a09e23f2c0b304f1169602e90b0889742fc22545a38c3e45da278c463096913b6196855500ea029408c44b18c221922249c617033912464478810891717dc0be44418936125c01f890282f700f40bd441b9cb63c240d98f12882717b40be42f1972630ec03a8ade84d3021c58f424f8c5a316210cc05d21850806100821900b2015c740421984023a6c02a8e8484030124025804d1f3d07f602583db0c1e01a489c83b8839b17ac91641898bd217ac81f412b8dd21b9411d90b8821f118c13440998132091207dc4b1064103ae10688430ff503361b5858d0f5d02562c487ae81271d2c28f407788fe35aa008ceeb037e401c03b80110352024c01e8fec802301dc04a80f7012a03347758f71008e0044820802f00ce0adc46f87df0d4e06fc80380eb23d60a0407d90630bae18d4399810f06f20bc2087c095019a3bac7b880470022410401780670fc2433403b824704d641c207dc1bf200e3bac7b88047019a0044820802f00ce1f7c35380eb23d60a0404a87e1219a427c03b90b701f6073c7f682f30bca091c0b540eb812a03347758f71008e0044820802f00ce1f84866909f00ee06fc803859f0c06418c85b8fed02d6091c07580fb039e0bca07dceeb005e1dac3b39061235e419a075c59f1dd60044820802f019a3dc402380670fc2433404a8077037e401c3019063216e3fb489281e30bf61f7c3538281031207ec0e7822f1f360b7c3234095819a3bac7b880470022410401780670fbe1a9c3f090cd213e0dec03b80a1037e401c0a68e3b1c7e40ac09580fb05020ad4158823f23d621fc0c480eb018a08c411d859f0c0641440fe820123fe418c239870b017e418401e84751e463fb4037816b049e025207dc2190836073403b8097019a3bac7b880470022410401780670fc2427c209905100ba03942609061235e419c08780fb092204bc05e4413819a3bac7b880470022410401780670fbe06fc803912921b90ea630187572239086681580cd1dd63dc40238011208200bc03387df0d4e1f8484f81bf0826401a095c41b205603347758f71008e0044820802f00ce1f7c35387e1213e06fc803812b050247ac2cf821882570ea47d3812b03990ea60668eeb1ee2011c0089041005e019c3ef86a70fc2)) (q (ReplayFast.packedGroup 6 0x110c051464b9a0206e467840a38a8e14d42178107008e192c66b8dcf1a5201bc20c837b07c62764569806501461f82325c1b91996369420c85d723cd146e0138ca72232321c6418cb70832110c6578dc715ed07060fa85f303821a121fbc043034a0c2429e8311062e02dc28d8ca71926321c64d8823195e179c403861707ee191c651875f0eca10fc68287b3197e09dc65d8cb70f3e094c5e9451b834a010c05b853d0622146c55a8cf11b5a179c403861707ee191c6d4875f1a0a10fc6e087b305e236ea28dc1a5008602dc2a3853d062214d42a181b3101200142f388070c2e0fdc3238a730ebe341448087b31af635dc178c79f18b902de58d8c93192e069c64d4043834a010c00783a7008a14f418882f1045602dc2f3864b23221dac38087b30c9a191c1e483f90c2e146c6538cb71946320c44c8c9e8a37117467c8c0f18ba1ef462c40b785e208ac11181a50086003c1d381070212274c02f805b0b6e341407e8149016e163c67d8d2d196611143e983d712120652178c1a50086003c1d382f1081e146c4e9805f1a0a1acc67d8d2d19661ea43e9c005036e380a3d4c44507ae16a2359cca7190e32bc65b8ca3238233e42d4cd6f0329146e17881a50a8e14d43b5864d07f210ba26ccd99035235da22ec00503523622178c1a50086003c1d3868508ba274c2f382f088bb0c2429a837901fa08bc3cb81971e75010e0d2810b061214d408687d3008607d486d90dd224e44f2178c76b0a3a1fd2021c7d3034a0c2429a80430ed6193432383f90b7e16f43599127118a19fa021c1a513a623c40c982f1033e066c359802713a60a8414081a521f2041c084837901fa05242c7845d05ee010c1e487a9016f14f42a184d906221ecc65b8cbf191e328c259879f18e1010e29e854309b2009c28d80b7008511762c7802713a60a8414081070a220b6c28480bd0087117402142f1834a274c3e983090a6a089c11182f10b7a066434080fd238a0bd2178c9d3034a135c14090650446089c478819302aa042c083810d021216a41c191c9004a009c07e81490b1e11741e4839f05e21ea667d8cb3218e34b2178c107194e320c67c82f088bb14f42a184d90f5211746538caf197632dc65f8ca307aa1e7c467445d99f632cc696844514be11747014a5f87ba30a22d4c2230fa6151c29a8a5f0b5210bc3414a5f84461f4c1848535224e1a0c34285c5118b1e5c46280428fa706942d985b50be2179c2f9912713a6067c11187d293a7297c4e98cae8faf1f5c42b4d2d9a0206dc6764d058c3a085c90c4cdb9aa206dc69e4cb39bd606dc6b44a3583ea1a02485c90b14692c6e58d81b3035a358a58dcd7d0352359255acdb3036e3592404c1b91011297e52f8d91035235ca52fc1b1036e358a51acdb3036235f24e9cc970356324a485c1b9035a3642411c1b50372324a404ccaf036635ca403c61713a51fde2228bce8e031d8438047f58bce1a0a3f7c5e722a91f4e18485350d0a1a0c2f787968b53042c08685c70b9200921dac6190d450e9e0fa8fec80f301e470341c38e8a1f4a0dfc5f722f106263f787e282d7208c892407980f2336a06fc10b021a055402f802481934514892407980f23412045c1a900cd01e665980df0052011c03785470a6a10cc0c48db7019238cc221816b0116427c3f681bf038606e471183a71ba60dec20c83e313b244ac03c807b0bc2028c0f18e37217234b21d3c7e707920fd48638df08387151c29a8433021604345a684191ba61f9c86d83c900be45246f841bf86360c2408381f91aea06cc5a68ab500ea2c6a0b5c1bd038a35d48b98e22819306246db80df005201bc0858107074e03240d281bd038a09946ba8e230fc2176484f90cd02d6447c3a48809048e374c71b8d2d007e125406040c9842e011c47890f900b637c46aa837d087e01943f087df22521fd4064418981be00a40e181891aea06fc06f8029008e38cc8b98e23076a167e3ff86170a7a150c02f8193216a42ac1fb84d2831301bc06f8189213e070c01485470a6a10cc29e8543037e38cc1da90ef146a017c3118dd3032642d4855890509a60fdc71143b59be20f5c86343ab80b60a840cd41bf8386011c1d3861d042e201c87c85b71aaa37c40df8397118506260e180471102022c71983a70c3a085c40390f90b6e35546f888c3037d022e44087f7008e110c04581fb21f237c41eb819481bf00a4023806f0a8e14d42198d95029a037c6aa8189034a06b48f181a91b6e35d485b85ed1a5a47a404883ab0f9e1f843fb91ed0116110c71943ab86fa0dec6f88a351ba506266ca804700de20c471983a704ca451c0c443a78a8e14d421983c907ae0fbc1f183ed1be2388c6e98e150bd60eac1d3800f121613e41db418980de011c6ca88311c66037c6aa814d0052151c29a843306220c5c13287e10fbe427c8669129116237c430d83b523d645ec2d4860d1c461f3c00880910b3e34b46db82af031235d40e581cd164e10646e941898a8e14d4219911f0e92374c0c4803f07550ed601485470a6a10cc143828d1b6e00442cf8e23120a374c51a83b51ae928d629a854303921f9c02085f90b560fcc385d179030209ac24d459f8c36073c3b081cd0c8e374c2e88a5e81bf36540148047146a1c2c13287e10fbe427c89488b11be2167c35391eb0502037a2cfc59f0c06) (ReplayFast.packedGroup 6 0x327c6538443190610bc20c879f187d031e64386172156328c25491cf196e328c222879f18a9024e64d85e7034a024430b8647190e010c65583090a7a0c5c2a180c501260a0415f828b23f2135c0ce8cbf1946134400782170eb212ac1d38cb704ee1fda049c0c50bce069404886170c8e321c0218cab0a7a150c04980c723f2067465184d1042e12ac65b844517e1031e0d280ed1926031464d85e70122185c32380431956042c184810706220c5c15987590e3632ec13b8253018e030401f8c9f08f22f52063c1a50122201c0218cab0a6a150c24b83f5230e328c6538cb7095610f45e74093993632ac0628309062214d418b8543191603fc04982b30eb232ec24d827908fa09545314093818a32ac29e854323f2328c26884ab14dd02460218cab0bce06941888535062e150c64b8093191e031c6458091193602dc15780ff034e0a1c1d380d72232126423d8a6c8123323c64580911956325c02a814d0c4e0694083853d06220c5c2a1810905761c0426982b9197e0a342568ac501a226a457c880506f22f84194835106e221b441c81bb190e320c01b8aec818f024c6478c97008632ac2f381a50a7a0c4418b854301da02dc38084d3057232fc14684ad17ed024e64b81a5018e024c05b80ed807a0e9a049c0431956179c0d2810b0a7a150c0848701216e03b465f8c930c1a040414080f7193e09bc049803b001e038425184cf0c2a191c39987671f7232ea07bc281034a179c3808cbf0c1a42dc6498cab0216041c01f80f7017602e465d915708e6091c2f186ad0d8e23cc47e82db0e0a0edc2548ca2820314f42a181092162038c02e84ce818f010c65581a5061214d418b85431916031c06b80b7192603dc13e8cbb093611f412b8bd481ef06942f38701197e32ac29e85430ece44cc7e68ca3099e32dc2548ca7087a314a06bc041074d031e64580431956179c0d285350a86126464f847b0126031c06b80b7074e003c7cc8c9b192e042c188831702120ac465f80e90512183425188ba81af32ac2f381a50a7a0c442a187010ece32fc3238fcd0c2a32dc3d98ca3099e12a43cf8c60818f024c0218cab191611ec01c837b192e05342f381a5197617848d7887310f223e40518701197e18348ab86ad10ae1b0c3e582570f0e194451a8c92814706941848317016e09e40fa84128127010c65581a507920f343f78ca2811301e402181a50216042405180f702b617cc1d381f5007a43740078027008205f41238093011244646578cab191632ec2eb83e5210211ec3a588791002431447c80d710ae323c3568cbf054a432c07440898202031c0908d911a5238ac6e7804b0bc20f9c34b80888243042c08481b123a234646ce8d3f1b02477c3a58879218a147c25180f101c1040670881b11b19031e0638d291c56373c2f08100818f06c48e88d191b3a031c6c0409380f203dc2f981a503ea05f412380a321ba010c1d38041007a1274013800f02b614f418885430542064c47887b309a60f0c09080931a0233fc6728d0b19ea4744063c0c723bd04866a88d451a2635346af8d5b0e82175c044847b0d5a47ca049c047012638446e58e1b23a21a5c6924093812612b47178ddf1a72175c080c089018f429406b40938202041c0848093029e05444c1895512c6281c19981210efa3e9a049c0c71a72024c67140c7808e127408483f71a5234d468f8cc323a217fc3a091df08f23ee41bd806f10fa2c3406387d887ef024c66b8cdf199e47443a091df0d5a1f5a049c04700de3fa46e78ddb23a2024c87e8064878714f42a184d3004e44646558c8b1906323c6438cbf06f6035c23d809100de013c25687fd13e21f2207bc0a30086069429e854313a60a8407b8c8f1956321c1e1819311e232fc2698cb7095a329c2218c528787028c4e980f7195e06940218cab0542323c29e854300be328c8e084d10956328c6438ca7080610fc61340f7834a010c05189d30542336c07b8e110786017c6f583db1a5a35cc01690c71a0a33ea1e1c1a50086028c4e982a119b603dc6b9802d1c22012429e8543032638bc26983c30fbe01941e483db11da37aa1e1d1290d5242a46f542a1821614f42a1810900b6023c1508a61099e03a207bc043036e35c44e980a301ee0fc40d283c3001e23c46638cfb07ee47246b443f7a1a200121e1c049008606dc6b889d3014603dc1e18d1700560e0c1f885470a7a14d42a180df14e618041cb892087870e0c6b883f102aa151c085853d0a6a150c086803f01be0094539805b0c0234f42558921110a43141e1840312050f0e239849509de1d2c6bc40f7836e35c44e981a50a7a150c6b383c31a2e03dc02f862321de064c8b440f79ae2151c29e85350a860424539840101ee09bc87d84d111aa34f21e1c3f1036e06942a3853d0a6a150c1e1847b10e621e489490c507ee35ec0c985b700be085c5398d2d032a33ea1fbc3f10d521d046b484ef21de12b469e40a381460fdc4048ab487ef326c4118cae814706940ad83a7007a010432581a5001e23c401380a2808706942a383090a6a0c5c02183f70be60e9c0fa803d008205f421782790a3a146c325451d8fea1d9428e464b921632bc64b81af1935146e2a3853507ee06941d38041085e009c007803d02b6010c47881c10147146c32580a31b5a06e4701464b9b7606e471340a38c96))) (q (q (ReplayFast.packedGroup 6 0x235638a80e70f2d23263459170918b1b5c1f248c38db605d413d48bba10a441a456c30f03f1226632187768d6714bc35948858a2a03fa43cc52d1ad521d63c281db064105e619e81790db609da436c0f904f521061ee901e833f213442081870586067a42dc63f0db61dca42bcf23107320fc408419f90b60bfc103405b80b6067a418c6e504f12096456866e9047219c404d0731026315a403c5b323792016464805b0259200e11e86b68faf1f5c03b417f84ee09e401e817e9003283c50585ce8fff08f4366910483431c4c0d047fd8db61dba3fcc33d20fa423411e85ce8fef159c1cd87238d66125a106c81306b208322b7c56f02391c66391871883c3102420581e08feb42347ee83208247032c09147d991ca209a3e9c321211a076c2e747cda0ea0dc23e4c0cd076a1ec23d4c7c318e91cf634e85ce8e331c7c2e7470983b6197a362c69b0cbd1b0e065857f02491ace29f842c8d5302cc24e46998b9e192c0cc82b08d2f0c540fc464b8e1e1c642e740cf87aa033a2cfc0511061150e30191e0881b0e1c20644278666109a28fc04b22c514761ed913a8a37014c3e6408d87aa0232264c3d5099113be1f0892c85f315d417c44d98bfa3c1a068c5d501a10ea60d783a889af00dc897449187ae434221bc04b086d0e5e1998396854b143c15242a186820a8214bc337052d07160e28806890317dc86e41cd8c2a073223ec3e723bd01de01c807688bb0cd4789442b807e1fe2214c38509010fde02b88c281bf0e1406f43f5808241e21f2c57120cd0f0e02f88ec876f010443a411f86c6444408f87ae872f1574248431b8aba43a424843178b120d9c3d74301a21e0492006c06f0062003217cc4dd21050bc620385550a550a9629685370dba23aa150c6d70f290a5e2af8116852b1c4c3b8426f8cfa1e620e3c5830f5e1eac1a5868b0896049a0e0c7110d8906ee1b58a9283270d340ea8371060204861418206820310a4215854881ef0a5c17c829481a317fc39a8634819f016404640c7839209e205bc2870185024e0e787008077179401d80928147016446b4093a25642748924091904a052a044d0d30295010e1f9859c803b01e40d285470a7a0c4429a8543008602242f38091003a031c049868b0f66028c05b80cf01a21d9c3238615099e04040d48a7301ee35ea080c3110a7a1a2c3d98da11b0a03de254879f0e7903460218091003a028c05b83110a7a031c049868b0f660c2429a879708ba033c29e85350b2a16748a940cf9b1a06a46b840a38622031c049868b003a179c0d2831b074e07d401e817d019e028c068864705ce087411740d18bce0c2429a85bd0f2e1a02067c5e703ea035c06785bd224e1a0a067c5e703ea05f406b86470dae449c34240c7803a179c0d286130e02191c05b8759074e00f405140938a7a0c4404986552305024e00e80910bce010c0d28d9909b2386472381a9035a0e9c0fa80d71b76465c013817d1bae437412383e71c86467c35687370fad007604881a50a8e14d44038093003a031c067805f07ea167c6dd81b31aee10bc0e040c7834a007404985e70c2e191c04886ed0e021d6406383a703ea003c87540cf8126069400e8df50086201c70c85470a6a14f42a18d0707920244067918901a1007630b88f1042e007402d81c7033903460238e47072e4762067c5e70c2e191c40383c90a8e14f429a8543074e07d401e80d7001e05f48e784d705b6341c70c8df51c8e34c46eb8dbb008e11ec0e14093834a024c1d380d7001e449c0e040938bce069430b8647100e02440498701019e017c8fc871b2155033e1e485470a7a14d42a180f68127069402185470a7a14d42a180931ae233b46bd80cf099e29cc254844518a5033e6bd8ced062214f434587b30c2e150c02f91f92156001426980dd0886033a049c3110a7a1a2c3d981a50c2e02440218543021206cc049838500be47e485580df09a6037487d8dc119e236b422182f0812702440d981a5100e0f2404987ff01a1024e02181a5100e150c29e84cf012206cc188868b0f66024c2f386170c8e0f2406881011bce37ec6a484ad0f3e2fe41718a9e8203179c0d286170122201c1e481b301a2462c04981011a1e339c685879f0d5a1c22080c02d0792431a049c1a5100e0f2430b80910bce0a048fc84d7033a003c10b83a70126031c0808d7b1a1e37ec01690c68203179c0488617034a0a040ce821709ae003c1d38093018e14f42a191f9100e0f242a385350e0203de06881b319da29cc86a8cc681a333c46d490d51995031e0d28d771c8e06cc3808dba8127069429e828123f2185c0ce821709ae003c1d38045100e0f24048804306221bb43d980931c3235dc6fa86a9005a0e5a049c617034a0a0426b805b23f21e7c29e854309a2031c0498de7095a31c2063c53d0a8613446a68ce71a9212a42228c54812712cc63840918bce069418b8543012205544038617190e0f2404987010ffe462c65f8c8f0d6e013c063828123f2135c0ce8ca3003a46440fd860b1186173c65b88830ca21e7c22288030d31031e0d285e701261c0465f80910c2e462c65d86ad062214f43d787ff191e010c2a184d3100e0f2465580c700be46446518cb70f3e1c22049c1a50122201c64380431956151c29e83110a6a150c0498c8f00b6023c8e78cbf0f6632dc06384cf07ea) (ReplayFast.packedGroup 6 0x24b66eb8ddb034e24b26edc7891d2d375e3c48ec51d4a0f341e18ece9ba71c545f345318a7e14c424b441b85a617ac2f385ed0ec2106a6e7c5611652125a20dc4310456050c09f841b1b972a245288075145536ee54b8aa109ce2a12414c567092d1d261c78749036637023a4c7891fcd0e3e3c4902685a71d7c3ac87610c7e17b42f385eb0c8236ec2188147168a2db416984e316d21c4c3db8b7885a72d546e38b45071e2db422a82d30f124152169c36f0e66417c7f290230e92094c414885505a5371e81e87892075370676e87891dc136ee32087590bce36ea391c5670e45225e44b85969b7736cc5bb4db78ac646ec2ce4db386761e523f2c23b05b21f92676c12d019a19c46764dad86d2424a6d4c63b07f53696338865e9a73021c2254d35865e04524b1c9631a71242e16d890a897315fc25c489985da2262475c7bf11d52e261948b88908b0d1469a412386ae048a362c1df0d89064e42281928487042c1214da184ee457c13a4d9d86060aca5c4c333171102ce17580b29b33123413c4d9586da0c826c8c6230b9d36360db81a91ffd362675483cf1d55361680783d1202d35d66b98ebf1aea3b6a6c0c53f0a62126a3cdc333022902ee1a0879a8137026c05d4d7d8ae21e6a6bdc50b080535e628a840297130cdc5c44d778652045a6b9cd7320720f448234d75879e3b226b9c3dd07d240c2605c54f0a9a302a6b8c5f30d0d35ae27984309acf29dc26e8a7895ab154c2a7854d15a90c6e199831a9acb0d04859879a9ac70a243a18b309abf1b0c4de4d5b84760d9c1574ad98aa2154c2a78ad88fa70cf43e94d5597ca1b0c60b4d51a086414c1ee8ed299f70d9c38f8cfa9533205c0924a95953213942748a949a9b1e0411d8f7895a735346aa8d51035606dc5694d559a9a06e40d78ad29aa33a240d88fa89a9b35346a881a703662b4a6a8cff703523ac26a6cfbd1f6206b47484a9d953a35340d581b71d3d353674781b11f5d2a767f18edb0352400a54cca9d09ba2a62418c5bf0b661b92357c2790d5e246c4184d498aea12d26a2ccdb196f481c3614bf18d9632da125c36b17e104b62b4824a813b042404e812c80d70f940358f089a7f17bc3414ce78a6a339c00e4d3d8ad2444c3cb4cc3814a330c66d4ce38d7e32ea0cbc2331079036606c819705691b9e2f385ef0edd03ee2fb86e6813b0274190401f803e08fc07d48c385d2230a5fcc36b020e1e041a38bf885530dac476905d01c90276154809c909f0d34427496392c606e46714d399e6e3d340db896281c30564011801b01c20ae269ac6790da61e525f8c1090f0242345f8495586c60cec4aa85e90bce1e5204ec09d0d6a0912094c2b3018a04a2556c23311a30d5c46842498206041455641e9820609240f481189a631ae43c94d2d83563b52694cb6d02ba2e62245c48b1f3e1e52692c2331975347e19d8cf49a330c9412d4d178c3e44d241ec1d5065a1f420f5c83d0fa209340f54bcf903220743e8884304622f3c1034d1398ee324e6498b989a1f2fec3618c6a9a170d148c74d07857a1f32427c2bd109d34062f9867e99770cbc65d8cda99ff19cc33c871894db0dac3c08109211a29b48504cf18e2633c2536c67314d933ee12082b084871e0c121832084df0d141374cf9a112336a67ac56922b132ee0528cba99e313e48d24ced8382226e2b6889a99af1b5466b4ce78cc2401a672c33b0f2d226e33b86d30f2520fe2b687990f2e19c433b8fe085ff18542e7424b8daa1e4a0f4c2510496226c0f44249865a202c4088215107e09220c2c1850411092617f824903d1084612086cb106d083e10887028417083c17d820a99c706cc79e4c87990e14fc88b48658f1a1ae43b8484f909e219236cc6d90d961cf2427c84f06e1337e36c877699b70cbc2ac80a502291b0e1ab86c299af143c3b84ccf8e221922665c04120fd330e407884b04b12346065857f052623440924cbf9096206a65dd09704b532de36c85ce99670c9c0f540c7818e09f239ec69b0e7905fe1a0817f0f3532ae13c803d04ed328e0bf8794993f16141ae812499370d748f24c97997a1e2465a4c938cd2311a647c1dd00e1322e2f685e904f517162e285bd0e59321e1cd90ac851f23441474c838be61a0234cc23b0db61b3434c4c6188d213dc2b3839b092d31561a08e5a8f531ea460c4c3f8ace43625fcd08d0ae2041c7848a6d0caa1ec25f8c56d0f3219c45364be18d761f2a5e9c3671f35246e13a85f704f120e602e80e482ff09dc2f9817e8b03160448d41e183c20c820f6c83903d92f3e0c282b0963713e483b4b0d8e2a0aca57bcab5183110b62b3842c89731bd423184e1019612e2576c83903d1048640c881d0fa2210c0904ad39d323a1c0da8ea0958b15042998498956b23ac63c49838c22260a549c6f514e7118c180c57f060129be06c8e3e94db1dfc06687b10b1a186445d4a638b82171c34f4a618c3a1a8252fc33d0dc219e43ca4a35866e41ea505c46d0e1a1b344014a078b1641024f8c50509a926a61e78ec69307184c3d949639cbe398c0da8e6c92ab191c8968613212524b63c48eb684c30984190490b84761c5415848f9917240ac84947f986d21fe2476c71501991ea63d48c76900b16341b5880491d71ef463a40b38dba02cc13d48998a2a226246bc69d22011fe634e869b0ff1)) (q (ReplayFast.packedGroup 6 0x1d043ab8dc28bb7187c26687308afb30c46148451184513c66c580591bc9129e3c2878302a60e0c2fc85ce8727176c23c84170725106e30086031b0d0f0e3a9838c877737bc6e883d119610e3e4488815072d0e362eb83cf22d50cc6301863480af015c25983ba85a709543eb42938ca6079c33742918f021fe2129c3410aca396a126c33d20fa21d4351415f850221fa08cc96d12de0af44b5408b805a022a05ac60f229d02b616986410bd6179c2f6863f0ec21d643af83c3083602d40568b45180e0b0c5f387150f7230da056c0b502be1d7c3ac87610c7e17b42f385eb0c820b4c1e1841b015a371c08c8b35049a2da426f8a4301662d9208ccddf1f9206cc76140ad816a1d842f687590ebe18fc2f385eb0c820b4c1e1841b023202b412983cd07ce11e47678ee91d2e24b40d3871b23f23a92129c2d30ebe184c3ac87610c7e17b42f385eb0c820f0c20d80b5023202b4129838d181a0a4414987131c210a4e8bb874920910a463ac87610bda0b4c3af863f0bce17ac32083c308360f446e0425388e6094c38a87c50f7244246db8df084a70b0c2398dd70f8a36dc5fd40ad82320e3405a87590ec217b40af827b01421d7c31f85e70bd6190416983c308361bb459a8b5504a637041e88291015a2adc3dc8b79146a1c4c4058b5f16d222a42be84f0852305e453887151b6e2dc2129c4df16d209363898e1482331d7c3ac87610c7e17b42f385eb0c820b4c1e1841b02be02d408c824d01662d941618bf50e2a1ee4634424d8ebe1d643b0863f0bda179c2f5864105a60f0c20d815f016a04640bc8a710e2a1ee455341798586290a08ccc13016629f205ac24d0eb21d842f385eb0ebe18fc2f6864105a60f0c20d8dfb071e057c3768c07016a30ac6f387b91862376c61b8dd3071e2a140568ad1069a118c2ab832b04f6028423c9029023236dc611411982061dec334841508422e2c08c8179101608c4426885f094e0a4a126c7590ec217ac7118e06816b1d7c2f5815f0eb21d842f6827b016a179c31f864105a60f0c20d838f0142093480987b9163a0cac5688c370e2a28d45f3880d069a472a126c15f0bda02cc31f8e231509057e3af87590ec218fc2f685e70bd6190416983c30836057c5e48b2504a6093431f815f1c462f2a129c2c3178e1c543dc8bde849b18fc0af8e1b1795057e3af87590ec218fc2f685e70bd6190416983c308361744376833104a62d1460382c9071e057c61586c120263f0423d87b9186e1c545f3834d0466096c423884d052206a4701415f85920e3c3998473049a404c7e0815f0f8a17d48ff424d8f120b243768fbf0f8a1ee41268c31186e376c38a8be711a204ec58042538ebe1d643b0863f0bda179c2f5864105a60f0c20d8e191c5634a46fa8e2f1c4e094c7f283e71d25389e713838e9c5f1d842f685e70bd61d7c3ac863f0c820b4c1e18789083537d66fa82530f123f22694cd29057e2f8c38d8e331c5e377c81f4e338e92417a717c3e7125a3ba2715ce190eb21d842f582c91c0e38641648e238ebe1d643b085e70c7e17b42f5864105a60f0c715841a9c331d7c3ac85eb0ec218fc2f685e70c820b4c1e1841b166a388c70c8b2f057a38ae1c787892022389e1f38eb29c3319041698b350ebe1d643b0863f0bda179c2f583c31c32106a711c64105a62cd43af85eb0eb21d8431f85ed0bce0f0c20d8e1b057a38645974e1b8bd61d843ac8e07a0261d7c3ac87610bce18fc2f685eb0c820b4c1e1841b071e0f9c7034e198e2a38563dc8b789c23307c3db8db71831381e3ac87611d6d37ee8098df58f1240421c7c38f204534a68139013163b0f7c81043c39e120a8409688450f2a226c3c98565078630646068bc9170e301c59a8c13071a05742738fc687870f0c5a28ad117962e2c61182c902ba01d478043c387862adc5b28b1d16aa2db42738075071a3c521e1c3c305920b0c5ec8bc70e2a1c8e3df8bde87870f0c1a68df51bf61c8c69484e717a937ee7e08fb508f22b845ca831b188137d68068fbb1bea05745ca838d171d37d65ea838d17990f0e1e1900d1f76375c38a8df10f7e34a66948bd89be331341c68c689baf2fd41c68bee87870f0c5fa84e717f50f0e38d83c31be21c8c5eb84e317b11c8e0ae8d2909ce2e521e1c303060a1d541e182ae88370b4c32085eb0bda18fc3b08c1d186a2a9420d8dfb18ce02cc5ee872317fe1c6c63784e31be91c8e5bb82c9186a0a046eb87231d1247e40ae8e99173a061c1118bc29baf375c1f391f91f6a06a47f74dfb9bf630d2701cea908f23ada6fdc4e71beb051463b4cf999f20dc220dc75f0ec218fc2f385eb0c820b4c60e8aa5186a2ddc2f6841b05922f740598c6716ee10c4625838d1d7e06cc7e3441b986a403475783e320390b4e2f3875905a6106a6f8cfb5079a3eda649c1a71d391c8e75483cd1d55106e6d9814315490b4e16985eb0bce17b431f87610eb21d7c20d8c930e45379e26e87b71bb5377e3c48ec51f9606cc8094c938e9208ac6f381471926139c6ef4de78e9211cc6db81431b751c8e20d82d30bd6179c2f6863f0ec21d643af872302862a5a391c22b1b661c8c6f381471a25379e391822b0e921edc6f386691846313427187131889379e5c58b9f09c61c4c5cb4ddf984619a45c54ddb986e1c4c6164dd787ce0f6c80581b31f85) (q (ReplayFast.packedGroup 6 0x292214fc4a70bf638841f885f514aa46d2000c5d3034a046c31384a70bf6009c6c3804b04fe37fc14f88db11b2237c34786a7056e47ac14082af1bd20fc400042af894e18646fb86530f02130c395875b1bf21e24335840f0fce35ec2d5429f894e17ec2a182cf07920fc43a684f31bd212346fc427f8e86466490542039a5e1bfc71c416f87e2147a08dc1a5193a35fc08d8da7040636ac253861b1b7a18546da816f11b21a9c21b8cf284bf13041f990c282df129c30a8db502de0fbc6d742038406072c6da42038236369c64e8d7f034a0f746d7816f11b244a44588cf282df129c2fd877f0c6618e42ea87331b7e20c424687511b61046e6bf811b1b56072c6da85d7193a0f44307802f0096069414f411b8f0a1e0c0a98385023636d42f682fe823735fc0a98027193a012c08d8dc30c1a06941f4827f1219046e1c281a50f0a15143c1831f0a7614cc3c08755099a187c68b83c90e621c9c2e8864105021ccc0618db4804f06940e58027193a35fc6da8d430096180c08d8dc3040605bc6d3825f121909fe025825f91be0adc0d1416f993a072c6da8203034a295425386191b7a14ec0a983830a661e142a2831f0bf2345c6d58c9d039636d41018603034a1e0c3bf827f1b7e097c0b781f501f636e439991b484ff17540678dae84bf0edc29d8153070614cc3c28545063e17e468b8dab06161dfc18c90b91a3a00ac8db8db10eb61234357420387d20f746d38dab0c3e129a08dc027193a35fc0258d43039636d40d2830b0632466c41a86a7056e236408d820307920fc41f483dd1b62369c6d5842b076e3664279420381a236fc85c88e31a39046e0e580271b6a35fc0d28d4323361a9c46c882f213e180c64e81f51b72333408d8da704060f241f884f31b6212346df8735059d080e2e98d7f1a86466c35388d90c0618ca08dc0290ba644e202ac4212255009e0e581a5004e015408d8d931aa6012c306920b106a0adc1018dd1005e01a41e483bb04be091c13f822920c6060c71685b310f6128c8bb427f801e00f469583c10989097e39f88528407072c6c987830efe17e411483b7048e214c39987390e8a38b4709848d0dc9046e013805506320c4c15781a50e8602dc1018d411b2e0a2c2e9811b17fa29c41e483f107d2363c6c1850f09e5080e05b87430bfe01540d2804b241620d435382b711b20b3c42982470406068c6ea420384520eda100c24710a5046e2ff87430c62046c02580f48237237c15b88d9234e35041458bfd17ce467453884ad0a2a363a05bc7850efe02da02ac1cb1962326464881a523361a9c46c8833116e015414487430c0623a431883c90b42175c2ea8705194232f425684f3091a32b205bc1f51905009e0e5831906260abc0d287830f02009c05b8cb119323244660860304be187c35384a70e621ca446c8ca1097e1ccc88e8cac816f0e143c285450f060c7c29d85330f02054c05b8d931a82368c024861f1a2e129c39885f71b0612fc6cf81a31b1e080c3f040b7809602dc30f8e311ac2097c41a82b70346378c00083c907e213cc710848f091a046a0d1c3e9034502de02583850f0a1e0c3c08153094e173c2e885f7040209fc05b8731097e0b4205bcd611c961d3405b42d18c06012c3c1853b0f02150426987290e6602dc31a8d471aba353c10188da84ff08043c187811c6237447168731005e01a425f87e11c26080e84f847c84031e0c3c082011c62374439883e7097e384a100c7830f020fc41f48de31b9a07fe25f8730804f072c18c8313055e06943c18781004e129c0ff87610e920eec3a087310836128c10083dd07d23712100c203194907fe10087830f020b440ff8cb11932330465082870e52175c39980c283ff0b4413f81fe85a31e0c3c08d531ac2352c6a3841b0e621ca42518733077246c41c6427f850e09fc460825f1bdd09fe3c18781106620d413f82b7233a01a4251802f0e62378a0ffc7830f02364c6c38da31b061ca42eb802f0e662372013c20103960c6418982af034a1e042fd80271b2632646a08d871b460f740ff87df056e44a446f83b9124235b42518d8f1b3e1d6c39541ff87ba0002013c1cb034a009c30c8e31198235846ff83dd21fe097a013c20103960c6418982af034a189401382871922354c6a58d5907ba028c67540278bf6072c0d2853b0a8247ac419883504fe0adc4438027094613441688def1a9632942628d21233a0f241f481ff1b890b460d283b90792080c1ee8d5307761314279848f1a55080e1e481a5196232441e784c5194232340ffc48f09e5009e0d285fb23d61a9c46c883310aa16cc0e587850efe1e043958733040607fc0fd821f0d02009c1688cb1196a0b3e2e98630804f17ec0d28027196246d465a40278b6617ec4708027059d080e39981a51bde37dc87691371bc907fe3c0872b034a17ec8f586a711b220cc42a81cb03fe080a168c1a507ba0b3c1dd8247076d009e12380270305080e3998c911aa635641ee90ec83ff1e0439581ff07922cac5d383c90e661e0460086930c7238a20ffc7810e561ccc3bf8ba703fe32e471483dd05a22fa43dc8bea83ff1e0410281ff040630042c08bf28ec333046ff83d11bc51d2664c8d8707a2360a3a0c741195a37a41e88dcc8e831d0465083db1b891d061e683e71949046e69d811b1c9510ae2fc842a8beb) (ReplayFast.packedGroup 6 0x33c0348e2d002605cc0bb83e70dd6384c28784f901c9025e04b90b90ee613040778838819f1bfc4298e2d048e418a031c1a5023600040e58d93011a009c07a80b71c62482c41a82b70096033c6e8802f00c5033e0e58001011a009c08d8d9301ea02dc1d88781094e1894067821f0d49033e7188733019d02de0d287850a8a0c7c29d853302a605c405b8dd10706129c68b816e816f05c41c5802f03fa02dc3ad8e130a3e1f8484f818b1c4a17740ba418b8f0a1dfc0fa86872172103c6178d2a816f0e2c0fe818b016e38920fec3c90eaa0eea0c5ce2d0bc205d601781a519b21084895887d0fd209946814171809606943c187810b6617dc0bb85f902ea3744017818b1bde0eec307817123d60a0439884a3098607f4709418b9ba238b4399804b034a1e0c3c08755099a0f24398828102e247ac2d382d31a56025c20288990a1602fa0b8c02f22f903d60e5808d0002046c01381a50f0a1e0c3c081530316129c6e8837b01ea0e142e785d10be617dc0b88e251c5a080426687268403364c0a683130efe0c641588e310c1a0a2490587390d5a099c6018b850cca16c207ac1cb0002062c2538d93034a37bc1dd80f501871e0c3c087270e52128c14080c28317023400081cb034a03d430f816f8c3237bc7148cd923863812031c1a500c503d600081cb1b26046c1898319056238c4144873f17f9030e34a80b4811b00040e58cb080db1e143c1838505fd000608d80270002023464c8ca100da0144644406d8186329430181a50f061e0407a88d90d4e01b48f58cc10502176a07ac0c3194a175c30181a5075232b426080f519821d0c31840f58f061e0430f87550e4e0f243998634818706941e185d7079e016407a8cc10c061e0446c86a72252062c8f583b903f60a0425191b3053d0236000811b034a080c046804d07ba030c01780c7a31a0e32061c3dd0c02360c0638de301860f7402686010f0223643539129031647ac1dc81fb0502128c8d98dd9014633da063d20b228205ba046c2030002046c01381a502a6031c6c1804b011a482c35388d902de0fbc6e4416f8c06030e8da80b71ba902366e287830f02378c04684cd0c3e1d542e8873107920a0406140c78406046c01381a50bae0fa40b78201018e427c46d86350662106c8818da2818f0694013811b040605bc10083e90bae475423980c7056e237c31a83310b4e367c12a82d31a35031e0d2811b040605bc1f482af018e367c03b8d1a855f175c1f491d508e60694013811b040605bc10080c704ab025c01e87850a8a1e0c18f853b0a661e040a98d871b3e368c1c2847d099a187c3aa8d171b1e1c9c28a8175017d08061f485d706260c6437685ff056218d446d88d9213e1a9c9058d871b3e017423e80771b1e346c260809701de03920b7c3e90bae06940b785ff14aa18d20b7c5f707d2175c3c285450f060c7c29d853302a605bc1c285cf1a2e17ec31a88df056e08020b7c3e90bae00bc3c1877f1b0e37fc19888db11be427c15b91d502de11cc1688de884071d4c08d42019b46031e02581a2811b1e142a2831f0a7614cc6f18dc5070a345a000c11b0002031c046820304021d5c3a68e1c8403046c00080c7011a080c0d2820104aa174c2ea8273816e38e212ac02911b9080e101849504a9080610085d519c108060d2811b0002031c046820304020f7452a8330840308040148cc88403080446e81f50baa42e46cf4203834a080c6c78d1b0eae00ac05b820084070f7402684a70bf606943c082030e661d5c3a18d271c4200ac03487df0d4e44a443f83b905021cba101c3dd009a0694167820284ab0ec4313840309e508066cb85d311b9023600080c707ba013425385f9023606943c1877f0402023430c8da30e860abc6cf848d0dd609cc12a8d1a855f129c2fd8d6d11b244a48a88d8b087e33ba046c04d0762129c2fc86270c4a366c1578d9f0baa02346c542af8f061dfc1db4201818e000425385f902361e0c3bf82010c320abc1dbc48d05a31d6c37242af834a0aba167c02900563312157c3dd094e17ec1578e0b014633f2157c3dd055e23646b68e4523863382157d129105a22c421e8d088403000406383dd009a0ec425385fb0c4e046c0d287810c4a08041578e4b1ada2364353818b03f61a92157c5f90f061dfc24686e50dd61ccc1398d3b04ab00ac10142018f021d0c352821f019f08041db40c7800217e408d87830efe326402c82af018e123427986e507921d6c4748cc0818f129c0d2830b063232f42ea80cf09e6123c64680c704aa0edc0fa8cb50efe1e245ee40cf80b20f2407a8ca91982033c30c8cb8855f129c0d28cad07b2450c6608619053f32e40518c88800317e41c1862702361e142a2831f0a760c4c299831902a6000464c8ca51a2e0ac466087430512129c30d8cb90a7617e40a983830a661e142a2831f1a2e33043c0879f180a1dbc3ba848d07e613ca000c11b034a00046c3804b1bca334c1f787530052080e8c686388003000408d85f907061e142a2831f0a7614cc0a98d17040602dc12fcd970022385c02583f111d1080e29d85f902a60e0c29987850a8a0c7c68b830b063210ac1f984f3091a031c1db81f51b2e080c0084001834a046c013800100ba097c253853b0bf2054c1c185330f0a151418f8d170ba617ec14f874304fe18c46c788df07e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c063c1f50d0d030e3c08e250a06004205bc4730c02246202cc1fd012e000429987810a82016472080c308e6125c06380b7006a106459d897316b60e5428584f710e6427c5ab8b510d4e236c37880ed02be03d430084ee82bf1e143c1877f02a617b42e786130cfe0042076c0011c82025c15680f5216e03b207ac7811c6203d4395815f1b2502de0638059018607f405b42ad8c02243205bc0011c8233841568473012e321405b8cd8855b000472090b705fe03b6000877f082e2d643c48180818f000402c8e411c1a07f40768e0919aa1dfc210878916b102de05b8a468187000402c8e4103fa0ec404b877f01863834654804d005e33541568e0507fe2cfc5a486bd018d0ab60008e411c1a00f404b87850f061dfc0a985ed07223824210838d05590e4600083a6871b2d644b98b4f0b9e1af431d8b56855b1dfc3c48b4880ab00d402a40ed800203b2061c05903fa030c20b8419055a0bfe2f682d38f0a1dfc33f8cdc855b106420b80011c82025c15682d1167e0e446668ce119b232143a6804d018d0b461d883fe855b000412a85f319b9030e02c81fd0762025c0008b3b169e030c85b83fe8187030c0fe878100022d6c3bf8b59012e2cec15686bd16ae14443db8b52855b016400081fd012e2cec72083b103020ffa14fce45087a2d320c0cdbf000225cc3c2878306260c640a985ed0b9e185c30982b11b3e392c1448b26818700040fe877f16b21e045ad8973012e2cec1d887850f06054c1fd85ed0b9e18ec3da8b5680b307f41d880970002348c1568b3b018601645a783fd00021dfc5ac809716761e040468d370d7a1b045ab8b230a220b9c14f40c39a460ab40fe8097000214cc2a0849f158a06040618d2a855b106466241818eca1e0459d8b5716b613dc5a885030de234ea061c60109de331202cc1fd1a46030c02c8d270f061dfc0c086e50e661d9469584c91989060669183b1012e00043c2878306161dfc18c81531a6e09e41568181002e173c64683ff198a470c3088d328187000418585330efe0c642a085f30bee246c6978d37093e105c5a78b590d822c8a02ccd1d0762025c000830b0efe0c640a984db158a01642fb85ed123634dc1fd82ac80b3136c1d887850f0614ec2a08059099e34ec254874512f22d045b5808f9b52173a02cc0c30956016468a860f011e346a061c4db158a0ec43c287830a76150416884d1011e346c06180b51a56221c46f83a881871e143c186130b9e030c4bb875908f234da168c9791682173c30983fa80b31e0c3c084a3095634540478d1b00b20b448a88907110e0a0446f87310752184c69542d19a461e143c0843d1a66186434f42018bee0802167c26d158a1baa157c4a92132070a14fcb71053d0ab65a48b3f0d822c8214fcb3916661edc59b42679b261bb418983191b6a0ac40d68289165d099610b8a6084ab00f488a421f9b7206e465a4203835a482a100c0010f061dfc7208ac50dc907fe6148693186d05de31d85ce812f0f240bb87e7012e07fc1eb83d11b9107fe65483cb1941025e1e481770fce025c6528dc507c637920bbc3c902ee13cc0fec5450a6610ba0bbc5450a6610bc0fe8177012e0d840ff8ca51bca0fb46f441ff83fe32a41e98cac83ff0f5c1ed8e0083fb05dc00083c90c9a05dc04b80010a6615040fe8ccb12fe1d020fec30b0a660c642a086dd09361dac13c417782ee025c0e4ccb11bde0f5c7024177812e05d689b8ca907ba379204bc17702ea01b41e480971ba206f63f381a38002151429980d70865025e0ba83c907de0fc404b81bd034606c40e490af1b0507260a985f90236362a0dec0cf09e61cec29d838502a614cc3c28545063e17e468b8e21091a1d1c72540cf8e661e0c3c08dcd037a033c6f141bd8e661d0c39a8da7004e37720d1cdc9094e186c70584a70bf618c43f3840f00020fd40f188db0d1e31cc000818b81ae382204bc175070a0f243c28545063e14ec29981530ba218ac314811b1a2e362c6e4800106260c6466584f3012e09b436e848d056236c47108289166105de0ba806d079200046588ca1199613cc0bb862b0baa18a465e86dd16e905de0ba8ca10a760e140a985330f0a151418f85f91a2e33041e484f308e61f9c20780011996091c1fa81e300da32c40c585ad0b5e32a41f58cad091a32f439a86c711ee239433781768317054c0ba8ca10bf2046c64c84a70c3632e429d83850a661e142a2831f1a2e33040368cb1195205341e484f308e6129c2fd80011996091c1f58cad091a32f439a86ad0d8e23cc3e5865302ef035c65a417582ea0f841f48ca882eb01b40ba8cb080db054c2f6806c82eb0f8c70241718f061e0430f81fe809301240d1416f805e3f1208dc7850f060e146c84001837a000207dc4c301f502de84880b681f71e0c3c08621055a1cc207ac7830f021884393400183920002072c7830f021d8c06740278f061dfc01340cf8c3e12fc39340b78bae0fa48ea40978baa3832046c7830efe09b43b480fa80c74244198402784da03ea000c3130632009c08d8001011a072c6c980f5016e0ac40318def012e0694718920b106a0adc66c8029019e13cc3ba848d0edd033e1e4851e812f02dc71882890a8a14cc6e8809703ea389421a8cd908422fba04bc02f00ba0694718920b106a0adc399804b0f061dfc04b8d2b0dfe) (ReplayFast.packedGroup 6 0x9b46d54063806a018c0368ca4811b1e143c1861113c2173a031c035194a07f403180f5196901de1c9874b213e236c78340559b3e14cc3bf8541092e01546c7406380c60e14003809700021e143c18153196232e4650861b0b9e17dc65e8077190a174c482909f11b618bc3018c9900be23c203bc7350e961d346608cad01ca3272031c007012e32c46508c85120a21dc44e8c890886031a02ac4790f12310a029c5fb0c22184c30b8df71bfe361c32986ad029a1f2a024c0010f061dfc2fb8e41011900e60248d56800f07f400380f51c11001e6e480351bca01b470285d7012e02d47068039000e382c05b84d8800f001c6d780351bca01b470280b51c1a00e46e485d7012e1e143c0861b01861a8410b8cd51b16018c02a4007806a37940368e05016a383401c805303c63724640809700021de403b8d8b23f2017c14082a31c1e001c4788e0a800f17fc35685d706f6194c26c88cf11b623643d187a10d1e427c46988fd18e619b40a7800702a21c1420a841f0f16043c8ff4077806a37940368e05016a383401c805303c637242eb809700ee16cc0af8e0b0ca6136446d868f0a2d02de46d909f016d057e3c2878104461a8203bc06d1c0a180c0a685d706f60e1404b80010f0a15143c1831f0a7614cc0a98d1704aa173c7078d230c361ab403b88ef1c1502d601a8de500da38141c28dc900021e142a28783063e14ec299877f02a617dc720811b1a2e173c2fd80b5011b023416740b59c1e362c2eb8daf035e09fc65440539b9200d46f2806d1c0a175c0fe80970002054c66a80b51c12015484f88db00a638342fb811b1b16150c65440539b9210840298daf0f121dfc0618b58816b1e143bf8d7080a700e46e485d70842015484f88db0f12014c0728e0f0bfe18ba029c6b91b9214cc3bf85411c02125c23c8c4280731cd43a6874b1c1e36bc0728e00806b00d466a81fd0072014c01a80b51c0a05dc70680f502be38242eb860106fa025c00087850f02015484f88db030205ec1358daf035e1d346c584d904ca382a0c0c5d700aa427c46d90cf08423834299877f0a82348c24f847f171a27746218665116a1aec317415f83c6014c01a80b51c0a175c04b8e090302382c329815e830300d405a8e0500721e143c0818082ef175c04b87850f0203d47048cd50842015443b88e502ee078c6398e0b030309946c581b1195105de00084811b5e030e0dc8ca8816b07f407a85ed006a014c0fe83b1012e1e143c181531c12030c70586070ca605dc2e786130c2e383c6c584f119aa05342ee837d0f02108402a887322521f2c05a91d90d5a1bbc37b8e011c1a1d946274177806a38240618e0b0ca6014c2ee80970002005c84581e302bf3354210882500a9030e3c286110f021a7a01ac7850f0200d48bf80530186105c20c81fd01ea3372061c1fd0762025c06140ed83fa03d2013c7331b261d1c3a98d9f004e35fa01ac03500a607f407a8e35082e342421f8c3a81870ffc611403583fa014c1d88035087a025c1ff8c28806b10f43c2878302a617b401a85cf13b6105c20c82d2806b17b421e80970f0a1e0c3bf86170cfe030c6cb882d1102427c66e803508320e54610912b0c7611cc2f086e51c71030e20b8c3a80a707f43c2877f018637442f680530cfe3752029cdc9012e33dc21f805311062274076405380a61e143c09151032a17ec34f8dd8818737240fe8097018633dc02c8883113a03d46ea80ed99a2031e20e845a8187372421f8cf680b3014c21f8912807300e40fe87850efe01646808dd480b300e46e481fd012e000402c808f1675016602c82d080d344a4353837d029a21fc05a86f90dfa1f2c5bd866316b5016601c80970002054c2f680591b921e143c189710b9e18446ec843d167901662f680010f0a1e0c0a98069000200e46e481fd00b2023e20e8cd080d325f40bb8b7480b31dfc3c08b590f6a2d6a01cc1fd0002023c06380c30bda023c2ee80590072025c00080ed02be11cc8ff887d0fd232a4026806882bf1e0c3bf86e50dd61ccc3b287590ece091c7008e0f1b5e11ec15740ed814214cc2a0849f1c1a11fc5b240c3811e07f400080c31c0a031e20b8b548187023c02c8039012e1774300863311b6427c7e280b780aa3352047c1fd0f0a1dfc0478d011c11023e02c80a103fa0ec404b80010f0a1e0c0a980b7158a030c2fb8201018e11ec59f8977011d031e3c2877f0cfe385a061c059014202dc56283b1012e0004061862707f62cfc23d847f1c39030e02c80a1016e2b140fe83b1012e00040768ce108fe0ff459f40b780b207f405b80c3018e03b407a82ff1c4903d63c2877f1a0103b60508001061614cc20c811d169e2acc23f80a51c720a7c7168b231476468c0c040c783fa02dc06180590002031c20c8b4f08fe09ca063c05903fa02dc06186270762025c0008ce108fe0ffc59f40c38f061dfc2fb86e50e661d9406184c919ba1e143bf80c681871e143bf80c71c4902de02c80a103fa025c00085330a82127c05b80ed018603d459d850b16ad03d6000809701da030c0af845101e9057e0af8b470a122d0a0afc50b0a0e2dba07acb610a162cf2076c4f709ea2cec5a184511679030e04b80010f02030c07680f51682141c5b3845116b903d63c086f11696141c5b9845116c503b65ad86f116a1030e2fb87850efe)) (q (ReplayFast.packedGroup 6 0x261a061c565016f161c2ce40578c16015a05ac9c70f7e2882053cd7307b60fc41f39032812f0f341ec8ec0811f0ecc4dc408d8b8e17042dc85cb100228843db8a1a80db15b43cb40658b16019202ac055070a0e0c0368ebf1d920f2c769406d870a0e0c03683d707c640c2036c385070640d41e8904280ab01541c2838300d901de1f489a880db01a475d83d31d7901a61ef83cd1d8d01561f3805480cb0e141c491b880c71e042c4908480ab0e141c183ed07b640ba029c5891f2d01261f785d7005e44ac3838038808316cc2de86828073011c1f78066806b0134013c02d0191005e37187e4801711542298c3a800f42847848565029100060038049002e01046d780351c02001c25380970002381403686130c2e002a000c017008236bc01a8e01000e129c04b80011c16186c30e86190017379427881c31c1d000600b8001004e39046918039000e332c123809701ae3354704803109b2236c46f88fb056e029c00580651951009e00b8039006a380400384a70002332c12380971c1a17540138e0b00a613640c54053802e001c25380011996091c01a80391c1a175431388db22b61b1c3568e0f0c3e100c0de4041806a00040038ccb0bf214cc2a0826d04aa126c02040278c36187430c8de509e2009c7074039806a005c7008007094e000466580531b5e09b4706874b0e6e00e2029c7450eae00e670786131c0900d600b8039006a383201cc007091a010201ac035000e0004665830b06321ae413c848f008100d600b8001000e332c1368e0d0072129c01a86211c1e1cd42ea86ad0bf6091c04b862f11b6456c363804988e601060d185aa8073001c25380350c2e00e201ac0350002001c665826d008200e4000800701ae005c25385fb1996091c04b877f0f0238346c581bd0346382470785d50d5a0fcc2d587351952379423981b10d8e01a44794041800e0fe40de4039802e381201ac007002e129c3098e050002001c00b877f0f02362c0de81a30b5632a428381b10069009e35691d922ba1b1a00bc001000e009c00b803901ae37ca01cc041000e06f40d183f3007216aa020c027002e001c2fc838300021e142a2831f0a7614cc0a981bd01ae37cc65a8db900da046c68b83f304be3892013c017000e129c00083b1037a068c06b85ab196a33740138db9008238d48e1821f035a389430b8d96808336e465a83130632184430e86191c4a35ec6cb82b1002206e46b14027802e001c00080d7034616ac0de84a7008206fc01c8e3907f2142c71280271c6a187430c8d97002206c439a8b74804f000400380d7002e124466e4017802e001c25381a3004e01b43088ca5190a32e420e843d1875009e00381a30b5606f429d8533004e141c2ce40278002001c66581a30b56005c0248039004e1b743bb4027800e068c01340498cc21dfc2468c85083a325c6254017802e001c0d185ab007200040de8049094e17e41c1853b0a66054c029863b0b3a009a029c7850a8a0c7c29d85330806046c68b82671c61012600b853b0a66014c2ce804880a706f400340498a76001c1c181530bf214cc3c28545063e189c00b84031a2e19840008ccb086616ac01c90e5004d00e600385f90082000429985410e1500d65bc8b770f6e2db200bc007002e0fcc1fc81a30b5635ec28380278efe1e040138c7b18fe1eec63b4027a2161f0483440178cc2001c2a2853308661f9a003c0970002054c00381fd00c6005c0368035004e188c8fc805f02360a042e885f711e242bc8558405094612fc28084db007201246ec8cf7019e110c62c4049882e05bc4398877213e23f444e88db08b6012472284431a19012602484431c9217fc26540499a12344439a84d8807337447168e291a0638c41bd802f082e44ac329860508861ab486789d91169009e01a801700da001c0fe8153004e374420b8039070a1e143c187810c36423c2e740399a06364c18e83131c52087410284431761009e01a8063000e025c0138d830c0606c4025854311b21a9c8f5808f0502005c03681fd012e00043c08b3b16b6101426d8171019e378c5ab86fd0a022d42013c007006a005c03181fd012e105c0b7909f11b6150c01381b91afe01246cf80391e0e01dc39a8d8f01ca368a01cc5ff1b46039402a4027812e018c01a800702de427c46d8543002e01b40138638806b001c01a80ed1baa106466e403583fa00d407a8dd4806b005c03681fd006a03d4712403580c600bc00b806d000e00d420281fd00021e042eb912310e621f484f86a70fd2236c0298b5b01da175c029801700c6025c01c8d970c06012c19891eb05021bcc0b880108073175c029801700c6025c0a9811b0bee38e4068801101f600e2029c01700c607f404b81b901ea36e402480e51c7200442ff87350c5d00d600b806d00c607f404b8001167603d471281b1215e365a00bc1fd006a005c07a8df2802f00d46e280171bde175c003806307fe0dec0fe809700021e143bf8781082e05bc61289cd167621cc84f81b90362236c6d58d87009209946fc8df70ca617f45f084d8802f018c01a8dc5005e001c0fe809702a617b40768df30bba105c895887711ca005c0f18c73011a37da00bc0351b8a001c0768df3082e018c01780970bba44ac43986a70bda0dec00087850f06054c209908b002e173c309861700a637fc6c38df90406) (ReplayFast.packedGroup 6 0x11fe065847e816f13d405b45038f7e287227bc7c7142105462b8815089e325ac0528948878b0f1450b44c18b92170c3d784c10f55131637e88d089830da435143c58f72287205cc1450282051c1e28145028e02e449b85610a122a0c260892a816f158405b44c38ac212ae284859c878b02e44928945123a24ac36084810f72249c1dc89468173170c2dd80150036008c05c85130a1213fc28880bf23a60f14255892f124a050448e80a5098613147c383e31f0513161e883d71f09130e73b8e75079639e2255c0b90a12144c49b40b98282131400a8023028a02e427884f70956130c49b44ab8a06159400d80a50b86051c66d892b10160d4483989170b3a03242b98587128e04940938939215624cc25584ad1f0e110c3d24503814a15942e1801b028e336c495880b06a241cc2ce8f8b0ae6161c0938933215610fc7c444f7828a2472261c565098513c60a284f089871b5426144f18276247a277c5c90b7633d409683450d0513365d78b031f9d132e15f82c9133d12866af899e81bb037425044c98daa2c6a262c1451249130e594849a8983251c3dc8944897f162c67844a7820e1dfc1a3908c893f0af45564495861643d2248c7210855120615e8d24814f064487140978b1e30e45444069814e35d403480971d7511fe2708a92883f2f8c3e2841e8833106440541df83be369223ec13d14e111ee3e6881288f31c4434e8dac833b0674569445b855a1eba22bc7210e3a0a8a21cc13514e10f1e26e84630b2e0f1c2424437810e2e9a215c58b0f5510862b88f0907ca0eec69f441f97f60514538441b974e10668398812882f16242b287af055a42ea20acd39102506062ac80a5030105ae01681a9009605ac8f544138ac2373c2ce85370d12126a1fdcb3516f21ee45bb43f78c261ad415143f58b121a921f4c9a513ca279c4af89511a8a264a1f3c7970a5a14d43d7908d03810f7e38d80dd13e10f3e1ea8457227e244a017c02f07c6012c89843cd96da2cd43e28b7687870d041e0c6d719450eee1a28d0b108a428433982a2855b1864850865505590ee638a8316876f195430d82a287531c5487b400d946a003414b43a788c615d425b418d8b0e06321cac57b1532165a1c9c3f709662aa202ac05519d90e4602a87d2871b01546b2438980aa34f21c3c05517e10e1602a8cfe8707015441f431f80aa1a6218ec0550e790c6602a86d885230154148431380aa1fd2185c0550e31070602a81c0860f01548b742ff80aa192a08fc055023d02ae02a80aa85a7015485942d180aa228a167c05522950abe02a9112855b015488342a380aa173a012c05500490a7e2c587130f5501661ea890900b109fe02683db1141022e025808a839320f4434417582ea0722139cc53177a1a4c63841ff83fe2eb2136c315060e09d2133c64d0c2602b4324426580de146a10fc6850be210ba079ceab1d620f5475640cf946e29141658a32816b359c53d400b8016308a032c05519f61cf2031c45508a230a202ac05500c6283a02ac055144201943de80f280cb28544a08513019d018e0328063016906fe452888c81e701944e34055819e166c2cc805480c70194079405580aa475c03140fd8b121eaa068c367217501961158064818f1634888408d85aa438a03cc363212501960328387070610bc063843080cb051c507806500f201942e085b9011a08b4324408d80ca087c4eb4065870a0e0c1ff80d1028e283c07e8065011903f62e385b90d0617046d98765045a191a07ac3d507de3aea03cc07913b611544e8407988a2114c4e7405581ea06fc531805501fa01e42b282670612428207ec27304ca298a07ac1bf018e171c2dc80f50d05031e2e385b901fa1a0a03cc7810b12166c2e385b90d020e1c1c19085086a01e40638a1a80cb019413642738b8e170411386a284db286c3e08a1484cf15940314265941e03ce03280f2837f171c2e082230d4503f62b6868081e7271c3e38a1480cb25040328054811f225c66d4065827a023c09a85150a1e136c03280fd01e606fc50089f913ae25a44ad89e10aea11542cb88cb119a41cc40686c319b626bc08d899a84bf0d5c100c0cb14e5023e09e81350a2a023c4eb845313d5023e287825f09b601941008597119a203404789f512ae336c4ca8143137e1f140a78a04811f136c287825f0402165c4659073119a20344b486c304ca256c26d8597119a203446588a920e6143c4fc846319b6266c171851509b6046c0a180c520da12dc04789b284cb143c4a589a719b6263c0a189a30f8a053c4d8425f8aa615344a9421f870a0e0c10f9071079e09561ee8ebc843f0e141c1902f00ee411210ec43910b901962828064841b0dac82e420383fa204a100c5770af625820fec8170b2d070e4098407010e114422541bf8aa6153c4a741bd8dba143c35441af869e0dc20d1d08706e1062e7bf8f7d087e3c920c0ccdb10c61212087c10f1b0a3ac20bdc1d502ef021c1064171817e04720b7c125240e336a0afc36320b905461a3811c829f15b462a414d868209e208dc23b06ce2c32087cd8907ba0fa480540fb84660b0437a88d081eb0e1c1c1842e81db0d9c48540cf870a0e0c1fe80ce81cb0d4418d40d781ae111421e8f4281af400421f8f4680ab01544eb80d1870a0e0c1fe40cf80aa051449840c98aca2a0a063c9e10cd2))) (q (q (ReplayFast.packedGroup 6 0x198409644f5894e040c1c0837f09e9172669884808b87010490c45bb8ad21e5c3c983050cee19c40c9831f106e0a6a2d6c5ad114e205466d42c188da200a0c5c78121764774181818b0a92195c850426384660b0467141f984c607e22d6c4a706f60e0405284868b570bac3b843438142054208ec3430239169e85f844c8977032c361910d097516863df89c486170d1c14f82a90caa0c2a2c0c61b0d4500fe01f81508aff0e6c298842e8ac3158450184e913e5158627284dd13f5156e3dd8a1287c30dec1c0854d090500fe01f915f12060f822aaca190f8a10862108a0c8a6727a428dc37d06fe15dc2234513828624fa253c959027a24fa1c3c9c50f8e284a16dc569070d053616d814c81ef061c07b41bf86f60e041bf81be884b0e041be84a6837f155421281bf0905140e85f844689ef102407044f5946a157c746446b87020df423544ef89820492055c0ab004a0e8c24c44cb8dc61eb2206c57f0819130688684b6896b1bb425a44a7878a2902250c2c5063510b6043842c892f0da417f44958d7e0602235c3c5115612da22bc34705fd10b61be837f0b0643040934421828a24fa20bc38106fa103606584b71166208436143e986724532146c3410dae23520b5c28d02d5053611d814c878b0dfc1c0885c8787159c36a8531092e10b423583bb8ce2038211fc363067615b411f43b7895a12a47d043af99961b7427943ad875a3abc0d48fba875b069c0d68e8e871b3ebc0d98ff4871317bc32b80e0802b00541d6423f802a08fa1c3c0150b410e1600a85a6870700542d54377802a16b218fc01509290c7600a83b68633005422b42ad802a0ab218bc01507750c2e00a842085ff005420b4065802a019202ac01500a90b4e00a838c85a300541c442b1802a0e1a157c01507090aa600a83828547005418f429b802a0c720e0c0150631064e00a830a831700540c94159802a07020abc01505fd047e00a811e815700540554155802a0b4a0a9c01505a1046600a88c681d3005415740e1802a0a8a012c01500490326543879681830c143c886b681731a4c0bd40938bb2174a010c3d7005a437a00dcea3036e401200ac0150036270c11680210676132c4bd4021802a051c2ad401b86de146c28180b9078900562e485c302b216041bb80150d4608941118369094e024c06480c10172417400d81350042008e17583c28037006c01182a902910306060897a81931e042e185bb02aa055c0a980c909ee191c070897a812717242e180150d460da4112858106ee1e042dd815502ae054c4b780930192175c32380e1828a0c5c56989d305360d0417b40c98e4a1c5447680e0812716042e485c3002a1a8c1b484a706ee25341118981044a25bc00d8023018241740498135055103062eb81450a65024e4ae899f136e170c00d802302a642ac4de80e90942032c40c880d072e26d42b6809302ba264445f8c551376018c4e44093800a3e5421f8f28802b16041bb87b1002a14b42c4858b0bae45c462a8021938627f44cb89ab12ca00761928560802b1ec42c083770b9216ec0aa8153098242ec1818367002a08a400e81d10042175c3ac87950f2e15b434140218b8616ec2e680b901921cb427e8644803b16041bb85130bae0bb43ae83e50291005685d8303208213042c083770b8616ec00a81570036054c11781f904de198400e85d7004213bc14f80930ec60ebc85583ff00d22752010c01b002a008c010840d21760d9c26091dd0f621e042e181550b9a054c2eb84ef053e13d423890ab01d204642a48571029203041f480ff03161d7c56982b086ef1e042e485c306ed16063c085c90b8616041bbc2270d46444429e83768b03144c2c0437786e60ddc84645038b92170c2dd85cd0a0620022ebc4f71385173e164831a89ef13dc2e7455b8ab6173e2e485c30b76173440045818b92170c2dd85cd0b9d00760a280b91386146c4bd801d0b0214ca2e7c5cf1001175603a8857072d174e037859a8a6706942e185bb02aa054c32385328ba3028424d42a9855206ea2e7ca170f8a270a2c0c78106ce42322adca170f6e287229dc33d1a99132e3bf853a875b0cec1c142ab917240ac3d542a785560a9c190405f80be0eb20c4c18900f502b60568cde88ff156c203852a87c30d1c6be4169883a177c0b487d905250c7e16d831e833f0d540cf43a789ba0e9a031c35708fd002e031800a80ef0f8403b4119899604621d6c001075913d61a0858087ef05641fb40dd85c60372264c5690991063627a818c811b0d7c046411b85b6046a00bc341002d172e23e8ac68b8f19d438445c1800232520f5c32d03d507a619981e882430d5409041938efe22ea085c86f0325007e085801e863f0d9418f45b983ea35aa2d8c325109d16be1a28a6c8b5b162c88081df08ad16ae2c584570f5d169e2c585a186760d8c11f445b84821ada11fc45b222103860ac815501c1034e11f80d322cd0f161e289c28b3700cc89091248b0305640a98f90805f1794017456186a2341c3614543857a08cc68c4541857a0c6a281c503138514ee1b98ce72119132e265899105862632299c2f515a5147e1b282b88173094c05c451b943a1ef450845179e8e06a479f44f18652157408a42b189e225d2070c0e105c60ac202cc43f00b1144e0a2893c85af118c0c040a785ae029a0bbc68b02ed) (ReplayFast.packedGroup 6 0x29f41ba84cf8f7e2a9a1baca7d0f8e083455141f9819a1c7439087b106d6083408483450b5e0e0c3ca84cf0ad219741ba81f910e917161a086e10f29060e50586db01c100f60c1803d02a116b62ec803482d718340b545ab954e1eec55145a798b22f043498c7c8b4b2a8c3e08aa48b4303142cac4db0729133e35283b520a105c626a84cf230211a40b8459194ce28ac538856184c62a5a2add02b0336471c3b744878f2a121c3b843ad871a165400283ad1d5a06a47f943ad8366324a1c6c55b075a0e322adc3ad1d3d15562eb87748a6714bc23785a5099d14ae20c8cda89cf154c273808e838f101c04381c68a3f147c3e387c518f5146e28d87bf0f8a31fa28fcc1b0f82307228dcc1f0f6e3072289cc1f0f76306a281cc1b09d2304a27ac3830541017623484cf00ba4692169c56d05a511262bb840708a211221c9c60b072513be14d837689a7162c5e944bb89a6133c06d83be81e303c43ba44a7876a42ea242c7c5189511be297909a84c31af424240018002098212ad07100ee095481741718a5e11bc0b84401a1c2100224cc63b0c7e0382243c70d070511c686b85c688d70e84414442b81b610aa225ca9109d22a2a215c0d5004902fe55387b71549003e00c800f017d10960cc851e884704b466b867102ad10860ab8770882f1a2c0bd43e1868a33d21e2c84502b10e3e0ac8dac82c705840b182dc832306446ad4387908a0c5c685829b0e2236b21c1c6790ce603821c0cc150f7e31c21bfcc150f8e31b2105c18704150df635c848685bb0df41bf40ad86a20b72009c01323a50036056800c86ff02b445a437d815a1f521bdc0ad0f9d0c562b182fd8a222a0a172c7c518290b761a68af8844319842ea421f851632ea0dfc57908a2062e2038813010e1a4c2254013802611c20c0c6190efe48641da824d054208ec2e24137885612440c5412b855a0c7426741198b160c0c18490bb21ae0e0a064c58b08d215a43bf879321421b7c18183090706432485d40c78dba3182056c3c5037e04dc09c8967026e0d8c063868b023202b41c1869b13d206044c540ad93fe10842bd84e5082e02b4376873b135a031c25d813706c61ebc29690070caa339429e842109ca15ec19d877f0232129c2a98103025611ac062821f01920b3c14d82210569087e0638137062a0b72095c4bb026e401c21084e5018e0cec3bf811906fa0bf409580c90d62087c06282dd85720acc10d822185ba031c3458923030224d210fc4210af60e041be84ee82571954070831d0c2237b2056c4210af6139420b813706c6031c25d833b0efe046405684a70aa6040c21285a7043e1e9c0c9871f055a0b6c08f865d0a6a04ac6d9421f86f60df470f8de11bfa186c1f99176818f046409b821f037e0d8c063807907060c7c376896713fe08844d6421f897604dc05681bf222201e4296858b0b8a401c15786610ce2108425389df13d2109c4c241bf943e02b42ad8420830310842bb837d06fe155208cc1370b6616d408c84bb06760b4208cc421037e046427489f6823310840df85950b6a16cc09b80ad094e154c1bd837f02320cec16889fb043e36cc33086790cee26240c089e2843f129c21085530d7205542d6899c823310840df85950b22136c2da85b3026e02b4253855302060e041be837f14460e3c3bd87b709ea218451280a10fba111c345911100f214dc296858b0ac2126408c849a837f16d42d98137015a12ec19d82d1043e27ec0df8db302aa0f844ce41bf8b6a12ec2d9813706760b44056821f13f60e1c25386790be619dc2f7898913c601d40df80a1014a250c4ce82e504f5087e25d8137070e129c210855306f60dfc3dd8a1f043e140c6728db30a5a198488884230d16222c44985328a0716d425d85b3026e0cec16889f702aa0f844cc44bb88420f143e08a18878b02b45094387870e27a21c7c9ef015a10843e089ec870f1084228821f826e02b42108a1313be1f0450c833b0ada19dc8504137815a0e1c21040e98ad203a43c940ad8a2604dc05684210b42272a0c0c38f084504de0c080ad138a057c4ff821f0dda08844b38137127d0886210857507020df425d421f884202b44e2815f13fe15d40c0837d06fe033403c89670d16105c36189e90b2a140a0c0c0ad094e10842a9810307020dfc0c0877b0f0e16ac38a8bd311da45c407385390ae61a2c29583c5104222544e2896713d2204c28d84511316277c1108879043e193a2d5c0ad1342169e0a18928830326b40c08a188aab204c04385a683031c5407387250842129c1c0828d13fe27144cc8ce51a3e1ae44fb84dd030109061209192815b10843df80ad069a0d4450f89ad11da259a056c4210f7e02b450f442d8e2e1dc2056c0ad0aaa1c4c49f8505085a266436b85aa885b02b421087c50f7e176c82e8369131608344b383e10b2a10b44f440ad88421f1450c80ad08421efc253838106fa27fc4fb8a1f0aea13741f0899918aa0a84146856d135a277c20b8967019a1ec437686551a9205644558845101a0e5c4c243e18842129c66d80a5101e22941f040ad88421efc50f8421094e155467a88bf025a0d1449f89ff133219844c2850f0bba335c05681590ce227a421389de8bbb33d41a28985094e0aec17189ad0636277c00e805512cd176e50f905d0606286467a89f68baf1c5c38680e08b9b)) (q (ReplayFast.packedGroup 6 0x7043b840118322039409a813d04922b940088c79162613d462b8583080e31dc3bd83290aba204c40c9073101a217443384f108c218141668bfb0aca0a446358b6d0b161c4c14f850509760bb484a42cd902620644888583080e0d9c82e91710e2a0b8c635868b08c61054631841d0a1e2192008c55d0d0a344c63c84c506d22e645898c7718ae0e5c1a8877b080e160c405860520e6217c82e812518d61b0c257841f0e2a00420c8cc1901ca164463c80e5026a06445898c57059a0f8413c8c6317b2336c4059073102613d61118bbe859b04d41118c7516260d4462b8329177e204c839886709ea0b341b844a185960dc213cc34505420dd436b82eb0ce60c3413c83c501f21dc21c3c369070e14b482087af0d360f120c8c0e5026a2e645898c57072e202c8398813177e064463a906101be343a0c8c397101641cc4098bbf0b060d4409280c5032212845fd40c989f611a4064419186360aec16582cd17b206445b645af853641022c8c13d15c9037e5e9871522e20b8c29b852d0d3a1a6c06f80e10da61b9c3c9456586521b0c8398867052213d61148b6c898b2e642ea8bbe897b141450586d705d610b427a44978e9e1db21c1c52f0ce60e0c3c783c50d6d125603180fb18c622fc5ec43b5996e0e5a19bc46309c21252198c337066a28a2130c46304c10c2e85d87af022218641da872d097a435a17fc34105fd067e0cf886705230d3c161837084fb08cc26241f999b60b2487441e980ea2bb41cb41c9869e0af411981c9035d06062ae807503d20c6a003c345000d05e620c839681cb0394550410986d61ec4066810914be0a440fc818082a708ec13e40e5828e0392099cd45145d03960bc8153151229f4528833101ca094c1dc8a6714e20d3415e8133063628aa099c0e5077229c41298a6702663c2451780410616007454d40e594a22a242b28aa301ca29741a781411456175418d8661059642841a08a6681cb2944544849706820d1c5338a2b05960394334433194a229f45448aa70efa0d4c198825314ce050451586311b96157440688690b2229740ea81e9035d16461298a6706a60c6c1648225148513c62ae8d7682a705e4111822914fa290c52e834f02a6094c47f86d514ce2a5c164832506e221a44068cdb0cd5054e5448141148629f455182cd14ba0d3c515832906e221a440684f1014219bc5218a7d15460b3452e834f14560ca41b8886720e60d142b290a102a60bfc2d78a7105ea0c3451786c3153607d405b82750b2119be3de8aa686632a9c53e87bd154502262ec833100660222332c0051dae06dc82b43fd880a18541fe41799542051c3328aa102f22a92336c4df14e505e653e87c3154605e4334c13b145d05e6544817914a219a452883b90cda418452e85d50cd519b65388a9b0d86206440681410c6105e61dc8a710656088c52e866d069a41cc4338371045205e2336c813151d19ae0a08a2a8ccb2a9c331ca7d0f722a92242c867035d0b562428c0c841f0b5438a9171041e197404646578f7e3032329cba70baa2e0a325d075035f0c9c0d7464584520f32310c42718a50b961728c168c0345c40768621023514862288202811b0ed4351861d01190f9e2288ade86eb0cf43c086d70542211433983e683bb07741b2414d8dae0532098c52106ea04c42bc90610c021efc62646018a420dd460645798c0230321c2c4510be21efc62e4375870a15e41ba4641954e1efc53e463f848208343024639959a1f1c5734635981e1f1c62c4633970e1f1c5cd40c98ad221ac064457982720e122bbc5770af230421c2c385145d134605f905d0b490e160988633070a4184225ca7d0f8e2a8a1c2c0970262162c2bd854f02be16943928a07027e088c1c282db0d1614bc318880b101a41cc44988cd0b2e136c2258407088e0ec426880c5024a0d5c5384633954e04c43df822714f918c65288397145511b623691928c572e7c3df8b8686cb0d948a6462588a22c222f0cafd0f7e2c622c9cb150f8e2bf22bfcbe30f8e2ff2289c58f0a2623ac3e38c7c8a43089c098418b88a247d2098ca5d0bc215fc292854b0a42153c2a8859303161e742c59111070a18ac3458131160e105461e457f951215fc2f08139145d15fe2f0818b0c4a0e142b88a2b0bc2062c31280970af6162c16d815f045615fc2cb88cd101a0e5c528418b83162a9a312c18b0bc21894626815f18961f0462446258bc216940af818b045631fc5cf81d50cd20cd431281ed872e01d40f6462f88a2225a0e1c57b0385062e54485e1027215e42c78a8f1872062c517435b86b61df40cb46298c522b62315c5530a962b641c28ada8b8b19842e246299a3e2b52312c13f15d5188e2bb8579161500d62ec83dd0069188630e805a8c3f1b5c17387708c1f163c6dd445588aa30da306caf1072e2aba2bfca9709d22a8a23fc5670afd0f1e3bd847e805f06a401742718aea0f1a000c27100010fa61af83e88527107414946058a3e1ea2120c51b2211037e387824080bf037c02f40a786ca029a085c32702150f1e2a683c68527177c14946018f8e31222ffc34f06a22bca21cc34d087117f63e28c5a8bc3025c2f045f7868205543cb45f5981a17c62288c0e8bc329741ba8a7d0f8e178426745ed8baa2baa2f0ca2f15461c4c2c58a89038e2a3a2eec7c71781176e45f8bc886eb) (ReplayFast.packedGroup 6 0x2b9c14a857906521f1c289863520d2021c0bc81c70c661bb4114819f16e90a9e09e8aa28407163c30288bf1826306c2a684e9052a15ec31a85f504050a562c786050a260d042b6826f0f3219c431a86330bee105c248428f8aa615345704237a3422202107cb0108a62c2206ec0dd174106ee37e820081bb03740a18a5c825f046c5e980ed041e14f415340dd81ba1f145d440dd94ba08dc06e812f05d6092c0dd8ba884971b5c62a837505422114296830d0ce60e0c0ac876f0c221eaa06eca5d046e04241258af3025e0a8433083410dae1e5c2b682eb175206ec5bf8abf17660a3413e83970ca632dc5de405f8a0a1b5c1a082eb04760f7c38d80dd195609dc02f877284fb141414a424b827a2972097c12f175508de52e81430bba2ea211acbdf0f6e2f7210bc5010aa9042609a81088027004c080421584720032084c109027229f2046c08d0cba0fa2109c631151108463498c0e83b3146c2b681d883c315140f04109826a042453341d998aa146a084c7c703b204d4108810904222a8c1a086d70f2a1ec412585c2842304d406341e786de1812063c7c51549017661f80c709f201741df91a883b304d4267407183b201c20e9c62f072d06ee3df8bc4825f1f145e140f98e1e0842075c7c517b9036613e8240810316143be835903aa0cb41cb880b20e6245c10a8c9f046208dc11a80c505661bb43d286910d1a0202055c5670155034e1a881d2813b06c479a401183ce0042032c233030e1b0c065828e802330645ec80170c0a0904032801718ee00441128229064a005c30282410ef62e645898bbf0bfe04140ea809d05c20d9c075409d802208a41128b13020a1dec07c4011802e1814120801100cb06ec06688ed018a1bb42d88bfa8023004400b83cd05920c945cc8b1304460d445df882306e1004600b82410f02078c1178369002216343d880cd025e084c04e401185ba005c120860503c608bc830801116260b2c5e991710a5a14e410b821315421c5417180d301b2019421a8071074a009216ec017048218140f1822f20c2005c302824116260b2c38a91710c9e1b9c1718aa0859731ac00e8bfa858310c487383a109ed02761a4809c84fb23b430241cf839e0bda132ced51aa20f6476341ed840a09920e4c5350a7a07248ee4161868a1dfc1b5858d019a0f140ed809c802f005c137801181ca050c008408183aa0cb40f681e91936199c0b0808501020b72110c1d5066607b200bc0171832079e0a18aa0833313ec23481990b160ddc277871d0d9e079a0fcc50d0fed05fe173823b02ef0cec11683c082ab1bb46d641138a4612da00bc177002e2fec0bf8c790442311c2b68b99154204f45728155020a0d4c19382bd046609f463587bd18ea0dc4434880d19b6318c26480a10225005e0bf8221188e15b41608221188e2a8400b817f18f22e645ec81f9059208945b641f9827a2b941a983270f7a31d412c8cf918c505fe00b8221188e05fc5fd8177071e31d41b48aa1027a2b9424a8c6b0b16079485e87af17b21a6c18c82630192318a0bfc1770442311c00b8351071e31d45cc8327154204f40538ae517b20b2c1b88869101a336c63180bb86fa16ec33886770d9e0a6c18f4017954208846238b99177e005c5fd80bb026a2c4a05dc56d01760af41628bd918aa31d200bc01702ef2c4c09a8aa0802f2e645df801703f231e20aac2c117b1005e00b8aa08177208c0d7401797322efc0ea83270442311c2b6813d15ca02ec1a0801705b2318c2ac8155101620ec08a80a11fbe42840ad838a82ab20245df40bb977e2e640ea815518ea0d3c1938bd9017612820aac17718ad02ee4118bbe814f15b416c823b02aa02ec0bf82c7014d05561a083690dc205521d8d1ab0edd0e2e3308cb286fb1b142dd80e90dbe1a7418f42d3913633d428786d5025a0c1418191050ce2056407090930c221db2160cc5515690966171889b084507ae2b6867120d61e4c1c5837c83cf318425d41e583ca19c433b84ef06321b4416041e58ada02ec36282d30dc21a741bb41998dbe11aa089c849101a0454089825904b6149c0f381e503d5055636883b10536438c0ef819902a90ec62b682ad03be064a1c7c36911360e3c154830507620a6c0ef80e087631b24882438f8b7a1a741c742c78ce219dc0c942498cee0b4a110c36f081e00420fcc0b918ad072615687ae807b0d1c2b88f710079067611082a08047192c4094011988e00443ce80230481060628a877081f32efc5cc8bd903922fea011cc1901ca04f4008879d06a6067407c8ae515ee088c5b68b990636173c1618bd917f608ec01140f986a604d409e8181068a2c4c5728bbf16da0ca43de8c75108a0f8463181d317b21b5c150867301f20bac5fd829110ce41cc361841d18d503e636b82e3029a03e421041d3865207e20cec22501ca04d400888eb16262efc62b858310261a4c2038087103a10543ee844f0afa113432183b11af106063ce8af706a61df45cc8ae5177e07542ea81810cc209220c2c5b30be6179c0ce40f78dea0b1c06584b910a203da094c1d3030a1c0a075c71522e22f4c62b868b0ae6021c0758bcf046204a220ec505085a121a166c4d508de0c74850424985422f620bbc8ed22e205dc58940af86f645d2054c0a9015e0092008c01118310706287849c832345c438a82e30a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f145ce4177883e2ffa0accacd0f8a2ba20a8c6c314d6204c529406586b2019208fc01d17da05e45d2411d8d860af46a29073176a12145c8411395aa15d42cb8395119623340659073101a204c5d180dd15762e942768b7c816b138c089409988c605ec035c68b087a12d48494069887a0e9a00fc3c7094a1122007c13f027a190409e844b07120d1c035856f014209bc04c813d00f23c241f285ef0d721dfc251856b0d9229f403480b508fa0d9c8b8800f003e46ac18e84db0802047a05ac15114cd01a65fc8a2e801f2fe41a3856f0ad6003c8b28f090ce20f942f781590d9209bc01e85710efe0d9c8b8801f23560c7418390e1056a05dc17091c5153a01a2035c38917f2026409e80791e120f942f786b9068e15c4251844b0ad61b2405a85ff14ce28bc192827100d60ab4183811d0142003c0a8916508fa092415a82310576068c12d427197f228bc03c8a6707ca1ae48b8847d0686054205ac13d089617d41c48bf9027a0f9435c85710aea128c2c7856b181602d42cb88cb20e60b2c8b8806b023a02841388c128627137408341518a8632fc36141138aea114c1d981130729041e2a7852081330dfc1c4813d027e02641c7844a813304f409f844b1e120f942f7834706d21e0408388c508f20e1c364831300d636b48b8809902a10e2609f813d018d0ac688b839b0a16102415885308707303c28f8afd0aea0cc41c48551180e0e542cb83b306ae232c1c1841e871315d42518c0907660e242928523096e22bc45987dd1042111c4648d54871315d41ca859706ae232c5f28383912622a48b884b70d1614a4223437f827e04f4320437d83b22f221bbc17314ce29c45158d45152d020654481051276299c0408a5086eb304c2738bc886630cc4607436f9826137460a410d8a1e0432164cbdf05922de21b5cc67014a2f721a9cc5b0693114c61a433984522dda199c45317590cc62298c06821b0e6c23f911708620ff4365838881cf11d443840db8a2a1c541d480e70c760c5a06ac7130a0a12ec14f40ab8a1e1e042c58469097e035406d810d015507660ec8512865b0cbc661432786a2173a0f4c33303d109862ab8260863f11546264311818e2a8204bc09701c90c262898af683930c240e442e78e1a11b203cc24700f10176123805c825704ac850407f8a5a14ca03ec07f000601f20c3c39b030d085e19d801511361e64338863b042d05be2bd816e85bb13742728c648383071c5d4410d821a07020fcc1f918da13ac61641f989ca07e215cc50d190d092e1128b7884930d9c15c41c18ace152420580aa816302c41d181c084431ec43e48655025907e62718c3283c31b5428781f907360ff433b83c2811b091c04641a18a8e0782046c1430119053658784dd162102a617583410efe02a40a6419f85361d3c2f9886d0eed060e1758a0b0a0a1c4c0d0869d0d360a6c0c18c8b0ee502a611d8a6f033e02a20eec57b0c45067e08681dc811b01e4111808c82e705cc046c08d033e031a046c08d06821b5c0a7879507ca19845448a511456109c547421586a20d5c534419f848e089c03c418787fa101432385e90bce1fda034c069147106162d985b5049105de218831d07fd05ce123822300f105261a08cf4825f0f5c823411f89ba138c540408d848e01e4113844a80f3017406e81090292023403c80bf025e01e405f8a2f033e231431482a106b20b9c251822b02ee05cc020823d0e62187c04b8594811b042406e814900ba01e408f84a3011a038c1b182e7145e04141ac813f045a08ac47c818508e62a943bd8331127628ac5388a5114861b0c06581d5030e206474087d11e5620340238214830b05fc1ac8105154a1dec1988a71152e294452186c3019607540c3881914e61f441428f9c82ff137454b411f811a047a03cc5ab0946163c2d288bf027e146454a817f00f208ac04b8dcb1e3905fe5178aa314e2018c54b412f845605fa08fc363045608b409f87ff05ce053c62a82a10a5a198408f8185144e28c41108a3a811b0ce43c0812e80f30d8c3c083390ada0724803808d058e01e20a4c0c70212163c1258148859728b43618a68849715c462a844a818f031c53e4173819629c202ec05d02862a6c0b9814300b908fe0438ade82e705cc02e41fd8af6204c22981fc82e704c40b9819f817e053c2d5417382620d8c2c5823f09a103fe0908f4a80bf35e43ba910301fd017606e8109033e01741c08c150f8a31bc0a782a1118a31143308ae30baa2e5c12582eb1535017602e813102e6017c28d82d5053e1a2c10587c5052b070c62d420b8386303a02fc05d026205cc1ac850505d6282c3bf83410dae315415084bd00be09f41f287770a6a152c330804106da18ac2f380e103aa1964190823104161efc2f68c4c841704146068c1f159a01d43be83330732045a0b9c2eb0bc20a54153405d8b1e07640a787810e26162c392905d053e0c34181831100ba0a9c10587c517fe0b2c5748329154a0bac282827d0eea1b6c308921918b6204c40c9073101a219c837829101420f3413a81730c86474c35984ba859704f4552420b83b2053c153829f0d161c942c78be3181e021c409881d108605ec1058b86854f2bf43e28b16852b1b5c13e420b8452082c1e6420387ce2b5a0e3c813181d067e06e810906fe144c2c587250b26080c3e38bfd054e) (ReplayFast.packedGroup 6 0x7c03c8a6680ab007c52e801f00aa002c1168a711486019451740558272002a00fc1430017002c00f800f00be28ac225864100aa23b48b8868b14ba01ac1378a2f013329440bd8a8e80d728bc54781c31511015603583e11fae042421c805514e229442a08a8880d701ac1bb8a2e80d7154c2ba8109019a1ec43888a9709ba336c0a6880d0d7223342cb92190f2615b404b405f94fa002e00f80990f7e002c5e2806b00bd036e23184dd0aa6163c18487bf1a8a032c3918301072a076436b82eb0dda060418f406b801e1efc575858f061222fc1f0812d0e4618ac33085d5189a0964600801d026a178202fc00b01321efc62e800f15d62f142ba8c6909ba04d42f08813020e2064626880d03b2336c391400b801618d404c87c70016017c5fe8135162a003c573855317820d3c00f84a31026206440e881b20e6203442187db119641bc050806b18ca15a406d82b90af205e40e186330d160d1487a82af2141036e0fc81fd186501ae1b381c90aa62f043bf857509ba118c66d81070b2e2f6c2bc806b05b208ec1a08799058e04a4190405f801618d404c87c7001e2b9c1948bc1026a2c54361907310ce0a445ba834f003e017c63288bf003a2f6a02fc6c310361f6c0658553178213741d38395087a08a40bd8b9a80832f345e383b51701002e04c801f001e010409a917105c62f4c38a828d0bfe1a2c2968cd700be0a3c35c8069023a002c11080dd029a2eea005cbd30a5a1c54171917104de036c18b800b0c3a184415a85a1075108860cb814d17a206760bd8b80832f31440bd8b94829b137416b411d89462c3c0a682d715e901a655f8adf155e070c56b826f02f62ae2020c099003e003c2ba80690ad222fc16983e10daa04b467a850f0442010418183230bfe486485d90930a6e1bb4220849b11320284089906f101620348398869023a1b0c093843717e5047657d8af305222bba089c5cb155e127c56040698132007c007857509460a3c09a8197022601a413c826f011e04745e68bd106262f5208ec575033a13746a28bf3020e2fba047cb0f029a2c1457a8625011d044e5798ba701ba35145dd40698bfe0a3c089814f023e01a45f9811d17a101a64098819103620343ed82bb178e2e045ea80cb02f6137403483948577336c0cec01d17e9047e19485ff15f62c3c57a82bd19f1044e2ff8575094609c408f811317a22e4c0ce8c3a822715d4409881b0fb60aec26e810702262fbc5c780cb00d205ea15dcb9502f2310208fc11f023a2fca08fc8131032203466d811f172909c6147814d160a189444b860c832f15d42e58abf15be2b8455784dd020e2b5c0a7801d1581036660f877d0b1e0c242a981030aea128c609836f08c6336c0b782d7014a202c407880d018a1ae442f88a5119a120c2cb84110cae15b444d81eb0f2e055c1828d9c8133026460f858f0612065c5f18ba9001e2b3400f8c0f026a2bf40df88130cae206412c80d906f902665d4800f159a007c2ba84a3026a2bf41388635094615d400f800f159a2ea40cb8be3026a2bf41388c1b09ca0d9c2a9881303fa041c40c881b20e6301c2bc880d0fb6232c1378597170e1e6c05082b90132304a138c0ff038d065e0078acd02062ea400f857509460d5409a8afd0d86032c40c881b0fb6092407f8c1f0efa1bf417c8c13117e0f845e48197170d0926361881b0fb6032c2ba8c1b0dea3bac07d85db182503fe83988cb103220342a980ff0bea30342cb839706de0f845c340ff85a6053c6098cdb179103664068cdb1825017e1d88792803f031c28f858f0482007c06c9171054e1a2c07f8bc318b6070c16a805f09c61374156405f8492003c0ac858f003e036415380ff0482316c5e188131032203483780a10a3e45c434581c305aa41cc465811117a614e429682e30aa615d42cb805f069210bc43c83cd0c0214541ce8ccb060e0e32124cc1d01ff147c2c78241003e45c434580d9054e0b8c3e28ba9181e204c0e18819103641cc16a87db119603fc27184dd04e103fe0078159101a28d405087c50aa6147c2ba8597043a0cc40628884803f03fc00781590b1e04d415381770d8641cc433801f04920ca45e182910c89092660e801f8492138c09a82a702ee1b0c40e87dd1042003c0ac81030a3e128c3e28ba906de301c08682d5181e15d4043801e849304d415381770d8641cc43380ff001e05641248c1d06522f0c1488338849304d415381770196003c0ac855306ae0e54361881b0fb6087440c4065857e019210ec00f02b21f143bd85530206163c12085750706303c2fa83c904e2118c10e83a681ff068c2c78241026a0a9c28f80ff22e21a2c1248c5b02f62f0a124c7c5175205ec60740ff801e056409a81a3045e092416a851f01fe138c26e8271055b319c0868c3484e3147c3e28c07021a304a07fc00f026a08bc0bb827101ba0a9c0ac8b890aa61b0c40c880d022a028483988cb0a3e0bb408185750b2e03fc02fc2ed06a61454321805e81ff068c0ea87c50ef60a9c06586c30a3e163c1208c0f0706021c28a80fe84e3003c15381590196068c12482d50a3e163c1208d45003a304c086825b980e138c1c142498a3e0bb415385530b1e09042ba83971016203440a9073119a245436181770e2a09242cb84db09c61dc41d486b90c86117461a424988a217f42f841a3970e)) (q (ReplayFast.packedGroup 6 0x1b405581df03d602a4345852908ca1e941c984468157226c2eb89f1077a0aa4070830505cd02a61198cdb101e22944058917014a077c0f5868b08ee087c3d2404f809e336c4058917018a1df42bb8553020609bc315889b066210ec221885f0f4a119423386ed13e20ef4154830506060b9c8d680e117c6194411986fb0516058c19640a7820609bc3158c1f1752070440c880d06b6336c5f18259182501d603a82230132303409a85e1183e2ea40df8c0e80eb026409e8acd181a017c31581350bc22bfc082800f872e20344668811111e205403a854f070a165c607800f084e1734609400f983e303c3be800e813329f403c805f0a0a0204062905d060633d41a5820d027a2b34047cafd02de304a040d05d061a0b9c1818713053e0b3423786d30f2d01e602f800b00f22f5c02e88c50542053c1118ae30cc231143108b9680f3002c1c0805f00f202046228a9b04de2e5c629838f177a04f41698ae318be336c405880d20e621a440981af16220af44768bf681032a6c09e8ae301022ef41c3813501be2e5c056854117ed020609e8ae3048e02045cb816107c22c44629852b18bd020609a8b1102f2314a03cc00b1829017e005858f048201e4830805f00ba023a02fc0c70132163c120800b00f2418404087c517860c943928177015604f402f81590902336c35c880d04fa21a41768291079902662c78241001601e483080810f8a2f0c31f82a7053e1a2c14a82d48103031c040858f0482002c03c9061175218fc15380ab182604f40ac8cdb101641cc0e340818b1e0904005807920c22ea431f82a7053e1a2c10582d480f30b943e28c6e803f114c273401d8b9e057417d81e8801f039c178400b8b1e002c00f800f044e0c22007c00b044e007c320801f0a36002c00e8079015222fc007801f0082146c09a85e101021efc1a88c6901b63002040c4a3183e0dbc6098be306ba06ea03cc72317910076007801f0082146c03c86d50a1e04d42f0808103c2096404c87bf003a300204cc51b0ad2154c60f8c0717c60d7427186c301961bf440c8301101a11842e88d348103007c03c851b07c204b4330862b001e010404087bf189a025e2138c5c8103007c03c851b07c204b4330862b001e01046068427181d01e6007801f00820cbc123800b026a178403c87bf06a231a466d880d10d20894164837080f3146c60f8c1306ba35145f182e301b101b61ba8c0680832bac3df8acc803f002c1138041003e163c302806502e622fc020806d05ba002c2c78605003e019411186330682003c31c86350aea04d42c9806b0af206142b680a70f2e15fc368835701960a6c0aa8a7280cb2f243e38bda8083002c113801f001601e4040813500ca064404b808f15ea0e3c1c38040812f0da40de80b30ffe0a942fc85ae810305cc533406580f2007c0058369001e15d4251813500ca0e3c1c380df04e2010462a82a10dae1ffc175852d033e4102032c01f00160da402f84dd08c6020403291710e2a0b8c34d808f01da429c3ff82a3059e1dbc3b880ef1915023e0758bc88103002c09a82a700f2154c23c801f06d21b0c1ab80cb1032206c1ca83010fb61bb410e8dad17ba0d4c34d87ff05d6145442d80e080f3007c0058369001e2b040ac8acd18aa0524146852d15c2172c3d78a2b09ba0d34376813504022aba00fc00b044e007a02acaa3066e2a5a00fc01f0896007c00581350b26163c302800f0aea18d431c80550afe088c3198079017615e403584e518360c9c1128b7480f318d42c7860506d215d416e806b0af215b403682d70d721e4c3cb8677058e43d43d7829b0a6e0302036cc130f8e3192035c55303a50156007801f0c720cbc2a9858f0c0a002c1b482490d86127c02a88190dda20346d687af0446045c34d869d0a6e18cc03a82d101d215e433b80c10535015607d8d4518c9007e005822700aa007c2a9800b001e15d4035838f070e2a2404b8a5104262a3c213880d0cc22334096817f0b2d01ae02a80c680cb2f8c3e28bfe80ab050c0058135003e154c1238575094601541c780df070e01ac047806509ba336c6a2880d17e6062c5f7406b870e037c1c786d5025a143c330806b00da1bb403c8b8317e6109c5f740798aea128c361849f01fd01b61c3838f092e36b2035caf11612109c58240658aa615d42518bf5011e2e541da8c4080ab002c00f85530aea01540bb917117a61c54171869b0a6e064402f84dd05ae336c35c86c1101a116c3b788cd09320d4c2cb405f98261f146334055826a0a9c00f8553048e35141ab80cb0d86206440d880d0fb634d402a805f05aa043412d87c518b602d4156405f8d862064406800b072e088c0d1405598261f141b5401f848e003c515800b001e04d40a18aaf15be15d40ac8acd071e037c089835115ae080c2e586ed0a9e101c36180cb1b5a20741ca868b0fba38ea005c01f00aa16ac00f807914ce002c02f8d1f0676015400f800f00ca0d7c16f8139045628ac03c8a5d154e05fc54b8a2f05ae020435c806c80cb002c02f8d1f001e007c515800b14e22a5c09c813280bf015400f80be80ab007c03c8a670016007c02a805f094604e40078a2b145e3f642a985751546297419b8a9705b614e4547810703fa2a2488b8a8480bf015400f85a480ab002c00f8055045645c434588ed145e026452e405580aa) (ReplayFast.packedGroup 6 0x3cc09485810f6504a618c85a281e703cc0a6812907de405a0aac507030d054e115867d0452046400f8a44829f08ac08c800b062105361328d5107e20f6c82240e587ae03920a4c06d199e03f209fc807027344b403684b0826f10fc064413383563a5200cc019183d04c619e815282570bd429d82f682530f5c4204127824e3a2c0dc8fd0824f06d40d98eca823f0edc80d40f7895209ca07ac303115901de07b825500ee03d208ec77104ce1dda08cc1450452088c115800b002202fc0568097014a026409a832b0f8602c40208813048241cc30088670522020a08bc1a907f504565bb87c316e9044e72c83d71e3103de12a80f707c60f2c76540f79d820f5c819403d807a2aac5648ac315962b3c55e80f71561043e214888901f9030e27f80c2811f01d40a2808e821b162418781d703b6129c04a41098616064c04a410786521ccc54b805500c613842ac801714e204541b3880f05fe22941308aa4817f002c05f40ff801623b409c860481e30ba43ba40ef94a2051405340eb917e005a073c43d0191039621f80c681bf28d404640dd812e204c04c40ab8c0e01348a8401781560514533400b8016005a06dc00b079d0366005827e80b3002c02c40cd8016344a064c00b1f59031e00584588183002c50440bf801631da05ac00b08bd02ce0058c6a8163002c58940ad80163062055c00b17b102a60058aa0814f002c5cc40a580162db204cc00b18ad025e0058bbe811f002c623408d80162b92041c00b17f501060058c74807b2ba43e18ae6803b010401e801c81031c8446b40798f061e14070407580160392036c00b062a0514072406986d20252032c00b113e117a02ec1450023002c008404f8e1e116a020cc7b18361ee463e403d8f861ed460f401f96ee1f0c59a401d98fe1ef460e401984222ea200acf671e5e12cc7ab400f8e2643ca005c00f011a002c0a18a668017003c1168015003a16ac00e8a43001e005400f89550676091c00c822b0916089c1b1801d001623e4569401f802a00742d24019848e005400e82f3002a16ac005c72500162a6a00ac00f045a007c007803d003a04c400c8041001608ac113805d0212037411a8b250676347c00a856d042e122c3cb860f009e1d944b188bd17a1013e38b87750c2e0e3200fc379001d00660078139009e0cec01e801d026215b43cb80150e2e091c137889b02fa04fc68f8041044e0dcc1bc821700322c7c55b8aef0aa6017c69a880b20e6204c5af401983ba1ae42df824700ca1d944b18ad300d2154c00f820f003201b41998bb680db0cbc043835900d634d4405880f20e6212c09280c5056608c412e815d149501ae0528a8a8033066c2ad8019085e09140d0401f8d4a0014332815d03fe292c00f8a4c80d32afc11f8aae80cb1dd430b83ac80bf029451f404f8082007405f4041801e057c01ec00b153600760a1800f8b1e003c184800f0016163c302803d0f8e31b400e8041009e0192020c00f089600f400780410c72002c3e38c6d003a04d42c987250afe0af42c7860504de18cc2b6858b0f8e18d40118bc106d206643d78c65007e1722020c00f027a112a00ec03d001e002c3e38c6d0b16163c3028579089604f431c801d00ca01741118a0706d21a6c31a86330f5e0c642e28426803b00f4007844b027a18e4194800b0f8e31b409a85930af21c942bf834d057a18d400e8bc104460c6c319403d8b1e003c302800b182a00f40208bc9009f079402e4041807a002c007858f0c0a15e42258135027a164c2bd863900ca017411188bf0c6a18cc281806a807f19dc3388318807b002c0078c150e4a162c2c78605089604f401e86390afe098c609856908d2032427d81190f2e1b3c0958136807b003c60d401d869e11ea007c05f00f2003c3df803d003a1c8c46281d9054205cc25e8041189a198404b862a803b00f4320805f003a00f400787bf00f204f409a80410bc2317401f8c69099201b40508bc5083241ba01fc3510af615b40b780c5003e30dc05585bd0ce20aa43c9830506061ae48d684811801007600787bf007a017c6268641026a178462e813d008200fc5e2801d044618aa00ecc4d003a092a01fc7bf102605e440c862b101a0f8466d8c68807b01e402f800b20c20a7c106805d0d1600f406e8af517a2070c5e6826f033900f602f807920ba0c0c67a829f0d1608342699061001e013c137856d0f2e1ae403a803d145e00fc66d84811016106c5f9403f832e2eea01ec07500be003c03c820d009e0a7c82e83030552184430e861b0ada09bc67a868b0016418402e87130b16134c03485cb007a0af40b88501238a00fc0e88ad3021e2d1203ac05f00f2013c14f905d06060aa4308861b0e26141407889f0809f017c03c905d060633d40079061041a17fc14f868b001601742698131027a141404080c500d2013c0b78c411776070c628404f99ea047a007c07500be013c5e488c5159a040c03c837d0c8212f43158c0d0aee003a03ac04f00f2002c830805d1791013e04c86410132017c03a813d159a01e409a85e1014e013c036cc8f1136141436a812d03c202c4338842b0bae08944f887ef0ed9013e04c81350bc2307c1ae8c0f1382017c03a813d159a029c2bb8553048e01e43998c13011e029466d80c51016203c4069073122e224c45288cd024e020c02784e70b2e))) (q (q (ReplayFast.packedGroup 6 0x103c0f1802d0076022c3f090cd029600d47a9839b1689007e72f8e4d011239b2003c40f029e0464114822b03c6024c0ac83c900ae007c0038e691cc2397c726803300420274736802702950086734840f0452026c8968e6701ce39ba003c01f045608a408c814f0282001c04981590792103c0f18021000a46547a18ef30352022c3f087ed219a01f40b2814b048e017c7b281cf017a033c7bf4021803e053c115822902320504003809302b2015c1e4840f03c600e404d8647225a184c010802903523d047a380d7008735bc05540299e6a3ce448080c8804300840148f3923863cfa014c0290792103c0f1803b00863d547af8f7307f214747b54043a38605a47ae867d022900867768ef100423bda01cc09d006a00e47778eed011600b40484039806e3cd40258171098d00de01485d90296166c41580090c6d00d67a28ef51e7a022c01487e10fda433403e816500be091c05e8f26803f053c1158223045204640a080070126056402b83c9081e078c01b801f007200d4021826f025e05bc51e843f1e31010e323912d0bf60394023802d008605bc786911b1e35011e7e988f51f55010e01681a91e1a3ff4037844300f61fcc0634035808e00148ca80350c8e44b402181a91ff63c3c800806f046e0652021c0670fc2433489281650bc6091c0e780cf0dd2408201cc01f008e08ac11182290232053c0a080070126056401b83c9081e078c04d8039006b03cc01a40398ac600e41e4840f03c6010c33e805111ea0122028c1e31e2204bc0b740438ac645b443c804280933c847f581a902dd007e1158223045204640a78141000e024c0ac8037081e078c05a8049003e026c76a8e591d4201bc2e9859f0bbe3b948df8ee2803f015c1e4840f00a204c4323912d02ce05ac33e8137003e110c76640519d3a3b54763912d01463b5a024c14f045608a408c809302b2015c1e4804901e63a7472b809b225a3b1c0f68ed6809308ac11182290232053c0a080070126056401b80b500ae0f2420781e302a604c46588e591d4232bc569806f0066014417b82f500f60a0402487eb1dca1a9c304816082a708ac11182290232053c049815900ae0f24207809b225a054c0b5ce9b1d4610fc2d441678c260f242b1840f22da21e421980f507f2260c8d481531d3e3a6c75180f71d4d054e09b88f51d99015e33d8056813708a404d40b5845608a408c814f012605641e4840f000a3a440a9809b8c2a0734323867b086100de1e48563081e078c3138003006e2b4c4e980f305ee0bd4123816d1d0e17040a988f51d2a201c024c23b0d4a044430d8367072100de2078037000a3a1c728815300de167c74a8039900e04448df861b09ee10ca01bc5d90ba6395c013912502ce00dc12380bd1c9d009e05a882680070f2420781e3008e05ac00185d9004d000e1e4840f03c60014024816f1e063bfc1ce839f0c06000c0728f048007078c207816f198e158c01c80030056167c77c8f0b01360fd4088861b08e2038201cc03902e31f8c05ac89d016905be023806f00520624263416b808e06dc0d8816b1dfd05b60d58e5300de00cc890816c82d701bc014807b0fda458204ec09d1cda3d140d48f3c813b027473081ab1cbd02760db809c82c70fb41f58e6c82c308140c7412982522d7a0aece691eca0fc47b141598c9a09bc0978114829b3d0c7b28f2f1ece17640b54115822a2cd200fc01f16c104a61348aee8127053c2b18229044608ac09381290b12024a094c26f0039049e682861d0d46196c219409381a20aaa02bc39d22d900d68ca8f1f1eca019c0378188800f103c0a781190452088c11581e302aa193400390f902b2015c5a28077006a043404981139cd20f54736409381263b5472c8e9107a6174c76d85e3091a3b9a049c3d5000a024c72b410d9d96395473380931d1500d603b8035020204a41f78113091a3f447ad85d30bc6413a080c005208a3d5c0498f16806b00d41eb83dd1ec900d601a83d7165900d600280351e3e415c2e984450bca178c59e903720b212340a6405782b2171c87c864d081e078c0808665000a043401681b703663c7c80f90451eca01bc2db83ab088a01ec82d8fa50fd644a402b410da1f219342b18ca71d8e39a476a8445036a30a47568077029a18b417a829d0742166408485a68203056487c864d021a04044b185b7075606340938e6f1cda399c21e83d51851049e0db8f6f1eda3cc47ad84b3087a0f5c613410182b243e4326840f03c6040401681b70366049c78c8def202e37ac826806f05ee0bd414c829d00f60cf419087f103e2239c149904a8203057421f8c2902ea01dc1e983d51db632bc2cc848904de040400e80f5217505767658ecd0886093c61441598222341430e82c0821b43e4326810d1d16397c02c8e90821b43e4326826f02ba0434093c3d702b104366b48127021a3eda0aec9630b6e0bd414e80950039056621f8a7e81cb011c21f8fdb01c9001e114814f02aa193408c822b000e2b4c17b84cb025d054e7438e8b026e397a098ce6d1d4204dc76540f3800a3634079412f93a62b4c086c01d021a04aa079cd2d1d39001e114814f02aa158c09d8119044608ac0a98879086210cc1d085470812001c5a280f305ee0bd42ce848d091e04c2094c3ef07da04ba079c0f50c9a03cc067833d0d2e3682079c01d0212) (ReplayFast.packedGroup 6 0x37a00cc1430151005683980dc8027002c120400981520b6402e400784361c0a002c001045d000e33b83ba8003046403a814f000607d443c80010ac6167405b84fd0b7100060038005029e158c00181f5086610242a3853f086217e41148ccb10f207bc038813b02820464111822b04de1674000801d0a760424155830d145e2a6c5518a7d150a038c00e815507e600f403090db013e028408340018a220002003c14f0ac6000c0fa8431045221e4003864d07f21672003d1cd095613ca002c229000607d42188ccb079213cc265814f0ac610cc204887903e607bc09d8119044608ac00283c909e6158c255864c800b0f2427985470bf2332c000801d02561674246848f0ff60422000c4f30a8e17e466583af0a123604541826b00021dcc0ab836c8007053c2b1813b023208a4111822b000e09bc004801500060f2400287810b120ee454182ab09fe1424087807702522b4c4e9876301fa02544038111002603d2002c3fb0d4a001400c801f00b20fbc7668e9521f206ac00d40198032110c62d87b918b90016352800501e6199487c8025036e00847634025a08a00862228a8e803f3fac77281a907ae006c87c904c80070054004814f000e04ec0a081190452088c115800318522eb40438b00800709bc2b1840f03c60bf428886a50806101487c839b07f603cc01580210006007a010cee50092401200fc1331d450056004814f000e09bc08c8229044608ac00f83c90029007e013840f04ce007c01280fd00420fec07e8029005a00bc0d48a8f01ae110c7fd402f80563b1c74e8ed9088a08143cf8bb8805b0014015c443151d00a601480051d2a0f5c7e9402980523b347518ed707a6069c76f876b1d6900a60d48ffd07ae4002010c0211689009e09f86a4804303f40ff8020804b185c0e286490bd610c2010c021004a06a47fe9001004e4022012c0351d99008674a80371fa50056003863b056204640a78141044601b435285c7093208ac11485630a22015c010802f017a0024137840f03c600ac01287590b3a14e42c390a3039a00a401c80330076016c00a8f7b1f1e3e4c01681b30a39005600a82731eea3e342568f8a80731a9401c403b8d4a00cc01b8117036605bc77d40399cfa39ec07b8e7e80673dfc00a8f8080533ddc73b8f7d00523bf2017c33d047a1b3413b402b845608a408c814f0ac6001c2888057044601b435285c709320084355863b056201e4004826f0e66103c09d814103c600943ac86b10b3a14e429e858710f2428c0f881f7039a0c841b682810d9a00ac02d8033005e3a6c7458eab034e0fea017c02f1f563edc0d683fa805f045c0178ff080671a940198037022e00bc7fa803909523fe201bc005026e00547d940338d4a00d41398037095200cc74740379d4e04dc76c40359d4604dc76b4033832a09cc44084a9219a3abc1c684d680571a940158035006600da01ac6a51d923b4476680351d0900ce0198251002d00ce75c83931d0500ae352802b006600dc01790c7205a0e4c7d140398d4a09cc81680d9204900de0028baf12022b740358a6480671a94019802f099a3f547e9879f153d00ce35290152032047c139402f836609445194025845608a408c814f0ac6001c2888057044601b435285c70932008431d807902760092014c1b302dd009e30580e4804b158c2ce87710a7a21e41fb815703e207dc6ca40218ece1c042ce85371006013c17740158c0e0392004c14f000e158c0a081190452088c1158009002a073400f90a30a2214e42ce40158456088c1148119029e0504003800904de158c00a8431214619ec29c802f00421d7c2ce4021886246ac0128511038a00847348e671cde39941e581fe8043103c01040258a723e5a010c021005100561158223045204640a78141000e0024399840f0bd600bc35285c7004a39a47338e6f087a009c0ff80c90a2218ec24c8e610d56124c878805b0502055c02291db0029009e21e8e5f07920f4c1338e6b1ce60d843b587651cba09ec738825710b100961118229029e001c1158119028204ec00485eb005e1a942e3826f00e2158c20780270066144431d839f09321aac01b870f0bae124c1b680e30b3a018443c802503e207dc12140378d4a1ccc014849321e2016c140804523b600547b08f5f1eb23cb401ac4ad04e5005635280151ee60e4c79940158c0e09cc00a843d006900a63528037022e00a400240379e863d247a080d70c16013401acfdb018d00ce3528b450c9207fc30b8516805f04e40a440278bd60f240138267027203f2013c3c90bd6192430b80271e72045c7a04027879217ac324861707ae001408b8f4280430f242078431038a00841eb83d11ea1008679c8f411eae00bc7a7401f839a1fbc2184009881e078c00f80051cd23bcc7b2802d036e17642cd9125001220ac15b8067079205741ee84ff020208642d190f90299007e2b1840f03c6007c87c81270042009c7338e6f087a30a42888402804f00cc0138f6d087a010a013c04d004e06dc48080da804f16b401340339eb63ce477881b7006d008601083ef07ae3d6a010c1131ccd007e20781e3013a007c1e481630066044c7358021021900ce1e483ef07ae3da47ad802189fe09bc08783fa803f027420781e3004e007c7308f45006e3bba00fc09d0e66078c010801e804f1ccc0328f3c8043)) (q (ReplayFast.packedGroup 5 0x115c008868b1456005c0bd805501762972001c00b1546006c5178a8f00ea198c137800314a202e41128a5c8017006c3de8a7c80132a9453e879d00021f0c5514001954e0014003800100d21bb403a85890772158c0048a830986136c5388a2f1536097c54b4001800200241dc80e3145e0ee403a8147042a158c54184db0b12130c18a800914e2002c0068a8d1496295c53a8a8b02a2032c539907305121212006c015010e003400e8a79002629da00ec813103e021c082802302160a1c674400b877201d40a382150ac62a0c26d858909860c54004800b151a292c52b8a8b02a2032c0ea881d14e6210c37682090d1603f2005c00b002b296c52c80150039002e0438813103a210c005400d949e004c526400b840e075407740058276001a001c00d002e290c00d807500160034002813b028229f401082ef003e226c006812d19ea142436a841301f219c4182800302ae1092010c00b00ea04ec0a0801f0a121b5423f811c803f28bc51580d3152d0076231840c8027160c00984630196005426081228037051c003401389be004a00cc58b0101004617f800a801b094c005400980120044003858b0e260ee427f820d003201b42ce800d01aa01fa00cc71302be13fc830905d061a0c0c00282e901e2072c13a40158766004a004c4ff0011004e542800f828a001a006c52f165100260a2805300e9001e0548143015a02fc003805d0f860bac0204007828602b400380830012025c11280a50586004c09a80b1069a02fc00080a7066a0044005813d06e2023400d8604801304d40588009020600640a1800103f608bc0d280a703aa001c04180ad069a02fc19a8011048e1dec005801301820074162804100420054405883b146a0a5c0188073003e056c0e58cb3001e02cc06586c31032207409087d11086021411c828505060824006837b015e19b446d84d91d41007e0038083058a010405f81fb002a202c51a80a11186074431e801e8043029c04780cd0ba9007e0038083058a010405f855f03f60cd400a880b121e28d4050826d04f61ae4366878d01c2198432f868b02f6026200ec0230131006600381fb0026201405880dd0286001c0098805000208bc09e808d0162020c056834d017e029c19a881f10de00641b8401b800e020c433886920e620343618a35016602840c14019800e020c04b8103017e0cac3bd8229014e075404c80dd010e0482009c1430025002609e808c800f0044004823b001602fc00c80ad0482079c07f917117a61e041b3811b01da1c5404c80b10d16187429e8573049a1ffc0628351014e04940bd8819012e2034003829b06ca1ff419f8c8b0142) (q (ReplayFast.packedGroup 2 0x2455186630186001a004ca8f145e000c0058001803629f40038075154e00040048aa304de29443928a71058a008c52e83690032281c034869b03ca115c01f80e9002e15845154003945e2a3c00d8a9b00062a9c000800915460034538806301f603ac54b400d80ea001c00d800904de29442c4836701a2) (ReplayFast.packedGroup 0 0x78005151e28bc00180010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31888 : (runProg 6 (evenMask 217) (s31888,get4 s31888 0) p31888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h56 h64 h72 h80 h88 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7608 u104 104),(R u1 Z3 1)⟩,⟨Z1165,(R (R Z4680 u56 56) u120 120),Z1165,Z1165⟩,⟨(R Z1868 u68 68),(R (R Z5704 u56 56) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2578 49),(R Z6604 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z3644,Z314,Z314⟩,⟨Z1360,(R Z5014 u12 12),Z1360,Z1360⟩,⟨Z2157,(R Z5922 u104 104),Z2157,Z2157⟩,⟨(R Z2782 u120 120),(R Z6766 u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨(R u29 Z1483 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2276,(R Z6146 u71 71),Z2276,Z2276⟩,⟨Z3021,(R Z6948 u70 70),Z3021,Z3021⟩⟩,⟨⟨Z933,Z4326,Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5439 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2396 45),Z6410,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7244,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R Z7709 u104 104),(R u65 Z29 65)⟩,⟨(R u88 Z1229 88),(R (R Z4720 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1943,(R Z5753 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6648,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3696,Z459,Z459⟩,⟨Z1394,(R (R (R Z5047 u12 12) u56 56) u120 120),Z1394,Z1394⟩,⟨Z2188,(R Z5992 u68 68),Z2188,Z2188⟩,⟨(R Z2835 u120 120),(R Z6812 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z741,(R Z4058 u12 12),Z741,Z741⟩,⟨(R u93 Z1499 93),Z5342,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2297 45),Z6200,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3042,(R Z7023 u70 70),Z3042,Z3042⟩⟩,⟨⟨Z986,Z4471,Z986,Z986⟩,⟨Z1755,(R (R Z5517 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6442,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3228,Z7344,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7761,(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),(R Z4946 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1986,(R (R Z5798 u56 56) u120 120),Z1986,Z1986⟩,⟨Z2669,Z6684,Z2669,Z2669⟩⟩,⟨⟨Z510,Z3735,Z510,Z510⟩,⟨Z1417,(R (R Z5123 u56 56) u120 120),Z1417,Z1417⟩,⟨Z2224,(R Z6024 u68 68),Z2224,Z2224⟩,⟨Z2965,(R Z6842 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R (R Z4108 u12 12) u56 56) u120 120),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1533 93),Z5376,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),Z6244,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3060,(R Z7098 u71 71),Z3060,Z3060⟩⟩,⟨⟨Z1019,(R (R Z4537 u56 56) u120 120),Z1019,Z1019⟩,⟨(R Z1813 u103 103),(R (R Z5581 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2513 113),Z6526,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3276 64),Z7519,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3595,Z7825,(R (R Z139 u68 68) u71 71)⟩,⟨Z1341,(R Z4981 u12 12),Z1341,Z1341⟩,⟨Z2083,Z5842,Z2083,Z2083⟩,⟨Z2734,(R (R Z6735 u68 68) u71 71),Z2734,Z2734⟩⟩,⟨⟨Z560,Z3800,Z560,Z560⟩,⟨Z1448,(R (R Z5174 u56 56) u120 120),Z1448,Z1448⟩,⟨Z2245,(R Z6092 u70 70),Z2245,Z2245⟩,⟨Z2990,(R Z6866 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z900,(R Z4224 u103 103),Z900,Z900⟩,⟨(R u93 Z1581 93),(R Z5394 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6288,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3087,(R Z7143 u71 71),Z3087,Z3087⟩⟩,⟨⟨Z1091,(R (R Z4608 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1830,Z5657,Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6563,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,(R Z7544 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3430,Z7628,(R u1 Z8 1)⟩,⟨(R Z1170 u24 24),(R (R Z4693 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),Z5715,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),(R Z6612 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3651,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1369,(R (R (R Z5025 u12 12) u56 56) u120 120),Z1369,Z1369⟩,⟨Z2164,(R (R Z5960 u68 68) u71 71),Z2164,Z2164⟩,⟨(R Z2786 u120 120),(R Z6795 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3861,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2280,(R Z6156 u71 71),Z2280,Z2280⟩,⟨Z3025,(R Z6954 u70 70),Z3025,Z3025⟩⟩,⟨⟨Z957,Z4359,Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2411 109),(R Z6418 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3169 64),Z7258,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7724,(R u1 Z36 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z4906 u12 12),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1956,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1956,Z1956⟩,⟨Z2642,Z6660,Z2642,Z2642⟩⟩,⟨⟨Z488,Z3716,Z488,Z488⟩,⟨Z1402,(R Z5055 u12 12),Z1402,Z1402⟩,⟨Z2197,(R (R Z6000 u68 68) u104 104),Z2197,Z2197⟩,⟨(R Z2839 u103 103),(R Z6829 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z750,(R Z4075 u12 12),Z750,Z750⟩,⟨(R u29 Z1503 29),(R Z5355 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z6210,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3047,(R Z7054 u71 71),Z3047,Z3047⟩⟩,⟨⟨Z992,Z4491,Z992,Z992⟩,⟨Z1760,(R (R Z5538 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u49 Z2497 49),Z6498,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3255,Z7490,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,Z7777,(R u1 Z90 1)⟩,⟨Z1309,(R Z4951 u12 12),Z1309,Z1309⟩,⟨Z1999,(R (R Z5811 u56 56) u120 120),Z1999,Z1999⟩,⟨(R Z2677 u120 120),Z6696,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z525,Z3756,Z525,Z525⟩,⟨Z1424,Z5141,Z1424,Z1424⟩,⟨Z2232,(R Z6052 u70 70),Z2232,Z2232⟩,⟨Z2973,(R Z6849 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z826 80),Z4126,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1552,Z5380,Z1552,Z1552⟩,⟨(R u109 Z2328 109),Z6258,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3065 64),(R Z7105 u71 71),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u88 Z1026 88),Z4542,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1818,(R (R Z5604 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R Z6540 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7526,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3615,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1346,(R Z4991 u12 12),Z1346,Z1346⟩,⟨(R u109 Z2110 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2754,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z564,Z3821,Z564,Z564⟩,⟨Z1454,(R (R Z5188 u56 56) u120 120),Z1454,Z1454⟩,⟨Z2254,(R Z6107 u71 71),Z2254,Z2254⟩,⟨Z2996,(R Z6875 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z906,(R (R Z4240 u56 56) u120 120),Z906,Z906⟩,⟨(R u93 Z1594 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),Z6366,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3094,(R Z7152 u71 71),Z3094,Z3094⟩⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6576,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,Z7550,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,Z7692,(R u65 Z20 65)⟩,⟨(R u88 Z1175 88),(R (R Z4710 u56 56) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1925,(R Z5731 u103 103),Z1925,Z1925⟩,⟨(R u113 Z2602 113),Z6630,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3679,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z5033 u12 12) u103 103),Z1382,Z1382⟩,⟨Z2178,(R Z5968 u68 68),Z2178,Z2178⟩,⟨Z2805,(R Z6800 u68 68),Z2805,Z2805⟩⟩,⟨⟨Z688,Z3874,Z688,Z688⟩,⟨(R u93 Z1491 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2285,(R Z6164 u71 71),Z2285,Z2285⟩,⟨Z3030,(R Z6965 u70 70),Z3030,Z3030⟩⟩,⟨⟨Z967,Z4426,Z967,Z967⟩,⟨Z1730,(R Z5481 u103 103),Z1730,Z1730⟩,⟨(R u64 Z2441 64),Z6426,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3202,Z7285,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,Z7734,(R u1 Z40 1)⟩,⟨Z1254,(R Z4937 u12 12),Z1254,Z1254⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5779 u56 56) u120 120),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R Z2650 u56 56),Z6668,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z500,Z3722,Z500,Z500⟩,⟨Z1408,Z5077,Z1408,Z1408⟩,⟨Z2208,(R Z6008 u68 68),Z2208,Z2208⟩,⟨(R u113 Z2928 113),(R Z6833 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4084 u12 12),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),Z5360,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,(R Z7062 u71 71),Z3051,Z3051⟩⟩,⟨⟨Z999,Z4508,Z999,Z999⟩,⟨Z1765,(R Z5551 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6508,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u128 128),Z7495,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,Z7789,(R u1 Z100 1)⟩,⟨Z1321,(R (R (R Z4962 u12 12) u56 56) u120 120),Z1321,Z1321⟩,⟨Z2032,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2032,Z2032⟩,⟨Z2681,(R (R Z6717 u68 68) u70 70),Z2681,Z2681⟩⟩,⟨⟨(R Z536 u12 12),Z3765,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1438 u12 12),(R (R Z5153 u56 56) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2237,(R Z6064 u70 70),Z2237,Z2237⟩,⟨Z2979,(R Z6854 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4158 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z5384,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),Z6270,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3069 64),(R (R Z7129 u71 71) u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4560 u103 103),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1822,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1822,Z1822⟩,⟨Z2522,Z6548,Z2522,Z2522⟩,⟨Z3323,Z7533,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3620,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1350,(R (R (R Z4998 u12 12) u56 56) u120 120),Z1350,Z1350⟩,⟨Z2133,(R (R Z5859 u56 56) u120 120),Z2133,Z2133⟩,⟨Z2768,(R (R Z6745 u68 68) u71 71),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z597 80),Z3830,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1462,(R (R Z5218 u56 56) u120 120),Z1462,Z1462⟩,⟨(R Z2267 u12 12),(R Z6126 u71 71),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3005,(R (R Z6892 u70 70) u71 71),Z3005,Z3005⟩⟩,⟨⟨Z922,Z4276,Z922,Z922⟩,⟨(R (R Z1627 u16 16) u24 24),Z5410,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2365 109),Z6374,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3101 u128 128),(R Z7165 u71 71),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u88 Z1125 88),Z4649,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1838,(R Z5681 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z6582,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3378,Z7579,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7701,(R u65 Z25 65)⟩,⟨(R u88 Z1183 88),(R (R Z4715 u56 56) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1937,(R (R Z5743 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z6638,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3689,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5039 u12 12),Z1388,Z1388⟩,⟨Z2184,(R Z5980 u68 68),Z2184,Z2184⟩,⟨Z2813,(R Z6807 u68 68),Z2813,Z2813⟩⟩,⟨⟨Z696,Z3881,Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2291,Z6182,Z2291,Z2291⟩,⟨Z3034,(R Z7003 u70 70),Z3034,Z3034⟩⟩,⟨⟨Z980,(R (R Z4455 u56 56) u120 120),Z980,Z980⟩,⟨Z1736,(R (R Z5499 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u80 Z2468 80),Z6434,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3208 u128 128),Z7313,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,Z7748,(R u1 Z44 1)⟩,⟨(R u29 Z1266 29),(R Z4942 u12 12),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1978,Z5786,Z1978,Z1978⟩,⟨(R Z2654 u56 56),Z6680,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z506,Z3729,Z506,Z506⟩,⟨Z1412,(R (R Z5098 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2212,(R Z6016 u68 68),Z2212,Z2212⟩,⟨Z2946,(R Z6837 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4098 u12 12),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1527 93),Z5372,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6226,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,(R Z7086 u71 71),Z3056,Z3056⟩⟩,⟨⟨Z1009,(R Z4524 u103 103),Z1009,Z1009⟩,⟨Z1789,(R Z5565 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z6516,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3268 64),(R Z7514 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R Z7805 u104 104),(R u1 Z104 1)⟩,⟨Z1328,(R Z4972 u12 12),Z1328,Z1328⟩,⟨(R Z2052 u8 8),(R (R (R Z5832 u56 56) u103 103) u120 120),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2714 113),(R (R Z6725 u68 68) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z546,Z3793,Z546,Z546⟩,⟨Z1442,Z5163,Z1442,Z1442⟩,⟨Z2241,(R Z6080 u70 70),Z2241,Z2241⟩,⟨Z2986,(R (R Z6861 u68 68) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4175 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z5388,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),Z6280,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3080,(R Z7138 u71 71),Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4589 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,(R (R Z5643 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z6556,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3327,(R Z7540 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3637,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1356,(R Z5006 u12 12),Z1356,Z1356⟩,⟨Z2150,(R (R Z5865 u56 56) u120 120),Z2150,Z2150⟩,⟨Z2778,(R (R Z6756 u68 68) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z604 80),Z3847,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u29 Z1473 29),Z5252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2271,(R Z6134 u71 71),Z2271,Z2271⟩,⟨Z3015,(R Z6903 u70 70),Z3015,Z3015⟩⟩,⟨⟨Z927,Z4292,Z927,Z927⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z5414 u56 56) u120 120),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2385 45),Z6390,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3105,(R Z7207 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z4660 u56 56) u120 120),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3385,Z7586,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,Z7612,(R u1 Z4 1)⟩,⟨Z1166,Z4683,Z1166,Z1166⟩,⟨(R (R Z1869 u68 68) u104 104),Z5705,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2579 49),(R Z6606 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨Z1362,(R Z5015 u12 12),Z1362,Z1362⟩,⟨Z2158,(R (R Z5954 u68 68) u70 70),Z2158,Z2158⟩,⟨(R Z2783 u120 120),(R Z6768 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3855,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5274,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2277,(R Z6148 u71 71),Z2277,Z2277⟩,⟨Z3022,(R Z6949 u70 70),Z3022,Z3022⟩⟩,⟨⟨Z934,Z4345,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5450 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2397 45),Z6412,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7248,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7713,(R u65 Z31 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4723,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1945,(R (R Z5757 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6654,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨Z1395,(R (R (R Z5051 u12 12) u56 56) u120 120),Z1395,Z1395⟩,⟨Z2189,(R Z5994 u68 68),Z2189,Z2189⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6814 u68 68),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4067 u12 12),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,Z5343,Z1500,Z1500⟩,⟨(R u45 Z2298 45),(R Z6204 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,(R Z7029 u70 70),Z3043,Z3043⟩⟩,⟨⟨Z988,Z4472,Z988,Z988⟩,⟨Z1756,Z5523,Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z6444,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3229,Z7349,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3540,(R Z7769 u104 104),(R (R Z87 u68 68) u70 70)⟩,⟨(R u93 Z1299 93),(R (R (R Z4948 u12 12) u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1987,Z5800,Z1987,Z1987⟩,⟨Z2674,Z6690,Z2674,Z2674⟩⟩,⟨⟨Z511,Z3738,Z511,Z511⟩,⟨Z1418,Z5127,Z1418,Z1418⟩,⟨Z2225,(R Z6034 u70 70),Z2225,Z2225⟩,⟨Z2967,(R Z6843 u68 68),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4111 u12 12),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u93 Z1534 93),Z5377,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6252,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3061,(R (R Z7099 u71 71) u104 104),Z3061,Z3061⟩⟩,⟨⟨(R u88 Z1020 88),(R (R Z4538 u56 56) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1814 u103 103),(R (R Z5582 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2514 113),Z6528,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3277 64),Z7522,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3596,Z7835,(R (R Z162 u8 8) u12 12)⟩,⟨Z1342,(R Z4984 u12 12),Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2742,(R (R Z6737 u68 68) u71 71),Z2742,Z2742⟩⟩,⟨⟨Z561,Z3811,Z561,Z561⟩,⟨Z1449,(R (R Z5179 u56 56) u120 120),Z1449,Z1449⟩,⟨Z2247,(R Z6094 u70 70),Z2247,Z2247⟩,⟨Z2991,(R Z6869 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z901,Z4229,Z901,Z901⟩,⟨(R u93 Z1583 93),(R Z5396 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),Z6350,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3088,(R (R Z7145 u71 71) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z1095,Z4611,Z1095,Z1095⟩,⟨Z1831,(R (R Z5659 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2531 49),Z6564,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3353,Z7546,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3451,Z7688,(R u1 Z9 1)⟩,⟨(R Z1171 u24 24),(R (R Z4694 u56 56) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1906 109),Z5718,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R Z6616 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3671,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1370,(R (R Z5029 u12 12) u103 103),Z1370,Z1370⟩,⟨Z2171,(R Z5962 u68 68),Z2171,Z2171⟩,⟨Z2787,(R Z6797 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3866,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5291 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2282,(R Z6158 u71 71),Z2282,Z2282⟩,⟨Z3026,(R Z6955 u70 70),Z3026,Z3026⟩⟩,⟨⟨Z959,(R (R Z4407 u56 56) u120 120),Z959,Z959⟩,⟨Z1712,(R (R Z5469 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u109 Z2420 109),(R Z6420 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3176,(R Z7265 u104 104),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7725,(R u1 Z37 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R (R Z4917 u12 12) u56 56) u120 120),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1967,(R (R Z5770 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2644,Z6662,Z2644,Z2644⟩⟩,⟨⟨Z489,Z3718,Z489,Z489⟩,⟨Z1403,Z5062,Z1403,Z1403⟩,⟨Z2198,(R Z6002 u68 68),Z2198,Z2198⟩,⟨Z2893,(R Z6830 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z756 80),(R Z4078 u12 12),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),Z5356,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z6212,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3048,(R Z7055 u71 71),Z3048,Z3048⟩⟩,⟨⟨Z993,(R (R Z4498 u56 56) u120 120),Z993,Z993⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨(R u49 Z2498 49),Z6500,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3258 u128 128),Z7492,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z7782,(R u1 Z91 1)⟩,⟨Z1310,(R (R Z4958 u12 12) u103 103),Z1310,Z1310⟩,⟨Z2001,(R (R Z5812 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2678,Z6704,Z2678,Z2678⟩⟩,⟨⟨Z531,Z3758,Z531,Z531⟩,⟨Z1426,Z5142,Z1426,Z1426⟩,⟨Z2233,(R Z6058 u70 70),Z2233,Z2233⟩,⟨Z2975,(R Z6850 u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4144,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5381,Z1553,Z1553⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨Z3066,(R Z7121 u71 71),Z3066,Z3066⟩⟩,⟨⟨(R u88 Z1028 88),Z4551,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1819,(R (R Z5613 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6542,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,Z7528,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3616,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1347,(R (R Z4994 u12 12) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2755 u56 56),(R (R Z6741 u68 68) u71 71),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u80 Z592 80),Z3823,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1455,(R (R Z5189 u56 56) u120 120),Z1455,Z1455⟩,⟨Z2259,(R Z6108 u71 71),Z2259,Z2259⟩,⟨Z2997,(R Z6876 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z907,Z4262,Z907,Z907⟩,⟨(R u93 Z1595 93),Z5405,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2362 109),Z6368,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3098,(R Z7154 u71 71),Z3098,Z3098⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,Z5671,Z1835,Z1835⟩,⟨(R u113 Z2551 113),Z6578,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3372,Z7553,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7694,(R u65 Z21 65)⟩,⟨(R u88 Z1178 88),(R (R Z4711 u56 56) u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1928,(R (R Z5734 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u113 Z2603 113),Z6632,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3680,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,(R (R Z5035 u12 12) u103 103),Z1383,Z1383⟩,⟨Z2180,(R Z5974 u68 68),Z2180,Z2180⟩,⟨Z2807,(R Z6801 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R Z692 u16 16),Z3875,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2287,Z6170,Z2287,Z2287⟩,⟨Z3031,(R Z6987 u70 70),Z3031,Z3031⟩⟩,⟨⟨Z968,(R Z4438 u103 103),Z968,Z968⟩,⟨Z1733,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1733,Z1733⟩,⟨(R u64 Z2449 64),Z6428,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R Z3205 u128 128),Z7288,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,Z7735,(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),(R Z4939 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5783 u56 56) u120 120),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z2651 u56 56),Z6674,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z501,Z3724,Z501,Z501⟩,⟨Z1409,Z5079,Z1409,Z1409⟩,⟨Z2209,(R Z6010 u68 68),Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z6834 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4090 u12 12) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),Z5368,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z6220,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R Z7064 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z1003,Z4516,Z1003,Z1003⟩,⟨Z1770,(R (R Z5555 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z6510,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z7497,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3581,(R Z7797 u104 104),(R u1 Z101 1)⟩,⟨Z1322,(R Z4967 u12 12),Z1322,Z1322⟩,⟨Z2035,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2035,Z2035⟩,⟨(R u49 Z2682 49),(R (R Z6718 u68 68) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z541,Z3767,Z541,Z541⟩,⟨(R Z1439 u12 12),(R Z5157 u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2238,(R Z6068 u70 70),Z2238,Z2238⟩,⟨Z2983,(R (R Z6856 u68 68) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4164,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5385,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),Z6272,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3070 64),(R Z7131 u71 71),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1042,Z4568,Z1042,Z1042⟩,⟨Z1823,(R Z5631 u103 103),Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z6550,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3324,Z7535,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z255,Z3632,Z255,Z255⟩,⟨Z1353,(R Z4999 u12 12),Z1353,Z1353⟩,⟨Z2136,Z5861,Z2136,Z2136⟩,⟨Z2769,(R (R Z6746 u68 68) u71 71),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z598 80),Z3842,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨Z1463,(R (R Z5231 u56 56) u120 120),Z1463,Z1463⟩,⟨(R Z2268 u12 12),(R Z6128 u71 71),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3006,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z923,Z4280,Z923,Z923⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5411,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2382,Z6378,Z2382,Z2382⟩,⟨Z3102,(R Z7168 u71 71),Z3102,Z3102⟩⟩,⟨⟨(R u88 Z1132 88),Z4651,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1846,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1846,Z1846⟩,⟨(R u113 Z2555 113),Z6584,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3380,(R Z7580 u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z7703,(R u65 Z26 65)⟩,⟨Z1187,(R (R Z4716 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1939,(R (R Z5747 u56 56) u120 120),Z1939,Z1939⟩,⟨(R u113 Z2613 113),Z6642,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3690,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R (R (R Z5043 u12 12) u56 56) u120 120),Z1390,Z1390⟩,⟨Z2185,(R Z5986 u68 68),Z2185,Z2185⟩,⟨Z2828,(R Z6809 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z709 80),Z3884,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1496 93),(R Z5319 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2292,Z6184,Z2292,Z2292⟩,⟨Z3035,(R Z7005 u70 70),Z3035,Z3035⟩⟩,⟨⟨Z983,(R (R Z4456 u56 56) u120 120),Z983,Z983⟩,⟨Z1749,(R (R Z5503 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u80 Z2474 80),Z6436,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3209,Z7318,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,Z7749,(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),(R Z4943 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1981,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1981,Z1981⟩,⟨Z2662,Z6681,Z2662,Z2662⟩⟩,⟨⟨Z507,Z3730,Z507,Z507⟩,⟨Z1413,Z5103,Z1413,Z1413⟩,⟨Z2215,(R Z6018 u68 68),Z2215,Z2215⟩,⟨Z2947,(R Z6839 u68 68),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z4105 u12 12) u56 56) u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1530 93),Z5373,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),Z6228,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3057 64),(R (R Z7087 u71 71) u104 104),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z1015 u24 24),Z4526,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1791,(R (R Z5568 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u113 Z2510 113),Z6518,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3270 64),Z7515,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R Z7806 u104 104),(R u65 Z128 65)⟩,⟨Z1330,(R Z4973 u12 12),Z1330,Z1330⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z5833 u56 56) u103 103) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u113 Z2719 113),(R (R Z6726 u68 68) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z547,Z3794,Z547,Z547⟩,⟨Z1443,Z5164,Z1443,Z1443⟩,⟨Z2242,(R Z6082 u70 70),Z2242,Z2242⟩,⟨Z2987,(R Z6863 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z883,(R (R Z4176 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1568 29),Z5389,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z6282,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3081,(R Z7139 u71 71),Z3081,Z3081⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4592 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,(R (R Z5647 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6558,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3333,(R Z7541 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3639,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1357,(R Z5007 u12 12),Z1357,Z1357⟩,⟨Z2151,(R (R Z5869 u56 56) u120 120),Z2151,Z2151⟩,⟨Z2779,(R Z6757 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z607,Z3848,Z607,Z607⟩,⟨(R u29 Z1474 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2272,(R (R Z6138 u71 71) u104 104),Z2272,Z2272⟩,⟨Z3017,(R Z6904 u70 70),Z3017,Z3017⟩⟩,⟨⟨Z930,(R (R Z4298 u56 56) u120 120),Z930,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5417,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),Z6394,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7211,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1148,Z4663,Z1148,Z1148⟩,⟨(R Z1865 u104 104),(R (R Z5698 u56 56) u120 120),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2575,Z6594,Z2575,Z2575⟩,⟨Z3405,(R Z7597 u104 104),Z3405,Z3405⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,Z7619,(R u1 Z5 1)⟩,⟨Z1167,Z4688,Z1167,Z1167⟩,⟨(R (R Z1870 u68 68) u104 104),Z5706,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2586 49),(R Z6608 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z317,Z3647,Z317,Z317⟩,⟨Z1364,(R (R (R Z5017 u12 12) u56 56) u120 120),Z1364,Z1364⟩,⟨Z2159,(R (R Z5956 u68 68) u70 70),Z2159,Z2159⟩,⟨(R Z2784 u120 120),(R Z6770 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3856,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2278,(R Z6150 u71 71),Z2278,Z2278⟩,⟨Z3023,(R Z6950 u70 70),Z3023,Z3023⟩⟩,⟨⟨Z936,(R (R Z4355 u56 56) u120 120),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5451,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2398 45),Z6414,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7249 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7714,(R u65 Z34 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4727,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1946,Z5759,Z1946,Z1946⟩,⟨Z2626,Z6656,Z2626,Z2626⟩⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,⟨Z1396,(R (R (R Z5052 u12 12) u56 56) u120 120),Z1396,Z1396⟩,⟨Z2191,(R Z5996 u68 68),Z2191,Z2191⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6815 u68 68),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4070 u12 12),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6206,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,(R Z7042 u71 71),Z3044,Z3044⟩⟩,⟨⟨Z989,(R Z4482 u103 103),Z989,Z989⟩,⟨Z1757,Z5525,Z1757,Z1757⟩,⟨(R u49 Z2494 49),Z6494,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3237,(R Z7371 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R Z7770 u104 104),Z88⟩,⟨Z1304,(R Z4949 u12 12),Z1304,Z1304⟩,⟨Z1996,(R (R Z5803 u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2675 u120 120),Z6692,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z512,Z3739,Z512,Z512⟩,⟨Z1420,Z5132,Z1420,Z1420⟩,⟨Z2229,(R Z6036 u70 70),Z2229,Z2229⟩,⟨Z2968,(R Z6845 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4114 u12 12),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6254,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3062,(R Z7101 u71 71),Z3062,Z3062⟩⟩,⟨⟨(R u88 Z1022 88),(R (R Z4539 u56 56) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1815,(R (R Z5583 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3280 64),(R Z7523 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3613,Z7844,(R (R Z163 u8 8) u12 12)⟩,⟨Z1344,(R Z4985 u12 12),Z1344,Z1344⟩,⟨(R u45 Z2089 45),(R (R Z5847 u56 56) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2743,(R (R Z6738 u68 68) u71 71),Z2743,Z2743⟩⟩,⟨⟨Z562,Z3813,Z562,Z562⟩,⟨Z1451,(R (R Z5183 u56 56) u120 120),Z1451,Z1451⟩,⟨Z2248,(R Z6102 u71 71),Z2248,Z2248⟩,⟨Z2993,(R Z6870 u68 68),Z2993,Z2993⟩⟩,⟨⟨Z904,(R (R Z4238 u56 56) u120 120),Z904,Z904⟩,⟨(R u93 Z1590 93),(R (R Z5399 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2358 109),Z6358,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3092,(R (R Z7146 u71 71) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z1101,(R Z4622 u103 103),Z1101,Z1101⟩,⟨Z1832,Z5661,Z1832,Z1832⟩,⟨(R u49 Z2532 49),(R Z6572 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3355,Z7547,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7690,(R u1 Z18 1)⟩,⟨(R Z1172 u24 24),(R (R Z4695 u56 56) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5721 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6620 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3674,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1380,(R (R Z5030 u12 12) u103 103),Z1380,Z1380⟩,⟨Z2176,(R Z5964 u68 68),Z2176,Z2176⟩,⟨Z2802,(R (R Z6798 u68 68) u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3868,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5292,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2283,(R Z6160 u71 71),Z2283,Z2283⟩,⟨Z3028,(R Z6962 u70 70),Z3028,Z3028⟩⟩,⟨⟨Z960,Z4422,Z960,Z960⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R u109 Z2424 109),Z6422,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3183,(R Z7270 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,Z7728,(R u1 Z38 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4926 u12 12),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z1971 u104 104),(R (R Z5775 u56 56) u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2648,Z6664,Z2648,Z2648⟩⟩,⟨⟨Z497,Z3719,Z497,Z497⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨Z2199,(R Z6004 u68 68),Z2199,Z2199⟩,⟨(R u49 Z2895 49),(R (R Z6831 u68 68) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4081 u12 12),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u29 Z1505 29),Z5358,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6214,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,(R Z7059 u71 71),Z3049,Z3049⟩⟩,⟨⟨Z997,(R (R Z4499 u56 56) u120 120),Z997,Z997⟩,⟨Z1762,(R (R Z5547 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2500 49),(R Z6502 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3259 u128 128),(R Z7493 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7783,(R u1 Z92 1)⟩,⟨Z1316,(R Z4959 u12 12),Z1316,Z1316⟩,⟨Z2003,(R (R Z5813 u56 56) u120 120),Z2003,Z2003⟩,⟨(R Z2679 u120 120),(R (R (R Z6713 u68 68) u70 70) u71 71),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z533 u12 12),Z3759,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1431,(R (R Z5144 u56 56) u120 120),Z1431,Z1431⟩,⟨Z2235,(R Z6060 u70 70),Z2235,Z2235⟩,⟨Z2976,(R Z6852 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4146,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5382 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6266,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R Z7122 u71 71),Z3067,Z3067⟩⟩,⟨⟨Z1030,Z4553,Z1030,Z1030⟩,⟨Z1820,(R (R Z5621 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6544,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,(R Z7531 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3617,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1348,(R Z4995 u12 12),Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R (R Z5857 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2756 u56 56),(R (R Z6742 u68 68) u71 71),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z594,Z3824,Z594,Z594⟩,⟨Z1459,Z5196,Z1459,Z1459⟩,⟨(R Z2264 u12 12),(R Z6114 u71 71),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2999,(R (R Z6887 u70 70) u71 71),Z2999,Z2999⟩⟩,⟨⟨Z908,Z4266,Z908,Z908⟩,⟨Z1604,(R (R Z5408 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 Z2363 109),(R Z6370 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3099 u128 128),(R Z7159 u71 71),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4639 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1836,Z5673,Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z6579,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3373,Z7559,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,Z7698,(R u65 Z22 65)⟩,⟨(R u88 Z1179 88),(R (R Z4712 u56 56) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1930,(R (R Z5739 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z6634,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z429,Z3682,Z429,Z429⟩,⟨Z1384,(R Z5036 u12 12),Z1384,Z1384⟩,⟨Z2182,(R Z5976 u68 68),Z2182,Z2182⟩,⟨(R Z2809 u56 56),(R Z6802 u68 68),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z694 u16 16),Z3879,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2288,Z6172,Z2288,Z2288⟩,⟨Z3032,(R Z6994 u70 70),Z3032,Z3032⟩⟩,⟨⟨Z970,Z4448,Z970,Z970⟩,⟨Z1734,(R (R Z5490 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u64 Z2452 64),Z6430,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3206 u128 128),Z7311,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R Z7741 u104 104),(R u1 Z42 1)⟩,⟨(R u29 Z1260 29),(R Z4940 u12 12),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1975 u70 70),(R (R Z5784 u56 56) u120 120),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2652,Z6676,Z2652,Z2652⟩⟩,⟨⟨Z504,Z3725,Z504,Z504⟩,⟨Z1410,(R Z5080 u103 103),Z1410,Z1410⟩,⟨Z2210,(R Z6012 u68 68),Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R Z6835 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z4091 u12 12) u103 103),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),Z6222,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,(R Z7082 u71 71),Z3054,Z3054⟩⟩,⟨⟨Z1004,Z4518,Z1004,Z1004⟩,⟨Z1787,(R Z5559 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2507 113),Z6512,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3265 64),Z7512,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,(R Z7800 u104 104),(R u1 Z102 1)⟩,⟨Z1323,(R Z4969 u12 12),Z1323,Z1323⟩,⟨Z2041,(R Z5827 u103 103),Z2041,Z2041⟩,⟨(R u113 Z2708 113),(R (R Z6722 u68 68) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z542,Z3773,Z542,Z542⟩,⟨Z1440,Z5158,Z1440,Z1440⟩,⟨Z2239,(R (R Z6072 u70 70) u104 104),Z2239,Z2239⟩,⟨Z2984,(R (R Z6857 u68 68) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4165,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5386 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6274,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3071 64),(R Z7133 u71 71),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4574 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R (R Z5634 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6552,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z7537,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z267,Z3633,Z267,Z267⟩,⟨Z1354,(R (R Z5004 u12 12) u103 103),Z1354,Z1354⟩,⟨Z2138,(R (R Z5863 u56 56) u120 120),Z2138,Z2138⟩,⟨Z2770,(R Z6754 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z601,Z3843,Z601,Z601⟩,⟨Z1464,(R (R Z5243 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2269,(R Z6130 u71 71),Z2269,Z2269⟩,⟨Z3009,(R (R Z6895 u70 70) u71 71),Z3009,Z3009⟩⟩,⟨⟨Z924,Z4286,Z924,Z924⟩,⟨(R u88 Z1643 88),(R (R Z5412 u56 56) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2383 45),Z6382,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3103 u128 128),(R Z7180 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u88 Z1134 88),Z4652,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1847,(R (R Z5689 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R Z7705 u104 104),(R u65 Z27 65)⟩,⟨(R Z1200 u71 71),(R (R Z4718 u56 56) u120 120),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1940,(R (R Z5748 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6644,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3691,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,(R Z5044 u12 12),Z1391,Z1391⟩,⟨Z2186,(R Z5988 u68 68),Z2186,Z2186⟩,⟨Z2831,(R (R Z6810 u68 68) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z722 u70 70),(R Z4050 u12 12),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u93 Z1497 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2293,Z6192,Z2293,Z2293⟩,⟨Z3037,(R (R Z7009 u70 70) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z984,Z4459,Z984,Z984⟩,⟨Z1750,(R (R Z5504 u56 56) u120 120),Z1750,Z1750⟩,⟨(R (R Z2482 u104 104) u128 128),Z6438,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3211,Z7321,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,Z7751,(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),(R (R Z4944 u12 12) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,(R Z5794 u103 103),Z1983,Z1983⟩,⟨Z2663,Z6682,Z2663,Z2663⟩⟩,⟨⟨Z508,Z3732,Z508,Z508⟩,⟨Z1414,Z5104,Z1414,Z1414⟩,⟨Z2218,(R Z6020 u68 68),Z2218,Z2218⟩,⟨Z2958,(R (R Z6840 u68 68) u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R (R Z4106 u12 12) u56 56) u120 120),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5374 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6238,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3058 64),(R Z7089 u71 71),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u88 Z1016 88),Z4530,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1799,(R (R Z5573 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2511 113),Z6520,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3271 64),Z7516,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,(R Z7810 u104 104),(R u65 Z129 65)⟩,⟨Z1332,(R (R (R Z4975 u12 12) u56 56) u120 120),Z1332,Z1332⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z5834 u56 56) u103 103) u120 120),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u113 Z2720 113),(R (R Z6731 u68 68) u71 71),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z3797,Z548,Z548⟩,⟨Z1445,(R Z5166 u103 103),Z1445,Z1445⟩,⟨Z2243,(R Z6084 u70 70),Z2243,Z2243⟩,⟨Z2988,(R Z6864 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z894,Z4210,Z894,Z894⟩,⟨(R u29 Z1569 29),(R Z5391 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),Z6284,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3082,(R Z7140 u71 71),Z3082,Z3082⟩⟩,⟨⟨(R u93 Z1082 93),Z4593,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,(R (R Z5648 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6560,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3335,(R Z7542 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),Z3641,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1358,(R (R (R Z5008 u12 12) u56 56) u120 120),Z1358,Z1358⟩,⟨Z2152,(R (R Z5870 u56 56) u120 120),Z2152,Z2152⟩,⟨Z2780,(R Z6760 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z610 80),Z3850,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u29 Z1476 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2273,(R (R Z6140 u71 71) u104 104),Z2273,Z2273⟩,⟨Z3018,(R Z6908 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z931,(R (R Z4300 u56 56) u120 120),Z931,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2393 45),Z6406,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7239,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1160,(R (R Z4678 u56 56) u120 120),Z1160,Z1160⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5702 u56 56) u120 120),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2576 49),Z6595,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3412,Z7601,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,Z7625,(R u1 Z6 1)⟩,⟨(R Z1169 u24 24),Z4689,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z1873 45),(R (R Z5713 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),(R Z6610 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z320,Z3649,Z320,Z320⟩,⟨Z1368,(R Z5018 u12 12),Z1368,Z1368⟩,⟨Z2161,(R (R Z5958 u68 68) u71 71),Z2161,Z2161⟩,⟨Z2785,(R Z6793 u68 68),Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3857,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5283,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2279,(R Z6154 u71 71),Z2279,Z2279⟩,⟨Z3024,(R (R Z6951 u70 70) u104 104),Z3024,Z3024⟩⟩,⟨⟨Z941,(R (R Z4356 u56 56) u120 120),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5460 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),Z6416,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,(R Z7257 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7715,Z35⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4905 u12 12),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1948,(R Z5762 u103 103),Z1948,Z1948⟩,⟨Z2628,Z6658,Z2628,Z2628⟩⟩,⟨⟨(R Z483 u12 12),Z3715,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1400,(R (R (R Z5053 u12 12) u56 56) u120 120),Z1400,Z1400⟩,⟨Z2196,(R (R Z5998 u68 68) u104 104),Z2196,Z2196⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6816 u68 68),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4074 u12 12),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5354,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),Z6208,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3046,(R Z7047 u71 71),Z3046,Z3046⟩⟩,⟨⟨Z991,Z4488,Z991,Z991⟩,⟨Z1759,(R (R Z5528 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u49 Z2496 49),Z6496,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3254,Z7390,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,Z7776,(R u1 Z89 1)⟩,⟨Z1307,(R Z4950 u12 12),Z1307,Z1307⟩,⟨Z1998,(R (R Z5807 u56 56) u120 120),Z1998,Z1998⟩,⟨(R Z2676 u120 120),Z6694,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z524,Z3741,Z524,Z524⟩,⟨Z1422,(R (R Z5134 u56 56) u120 120),Z1422,Z1422⟩,⟨Z2230,(R Z6046 u70 70),Z2230,Z2230⟩,⟨Z2970,(R (R Z6848 u68 68) u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4118 u12 12),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1536 93),Z5379,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),Z6256,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3063 64),(R Z7103 u71 71),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1024,(R (R Z4540 u56 56) u120 120),Z1024,Z1024⟩,⟨(R Z1817 u103 103),(R (R Z5594 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6538 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3283 64),Z7524,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3614,Z7846,(R Z164 u8 8)⟩,⟨Z1345,(R (R (R Z4987 u12 12) u56 56) u120 120),Z1345,Z1345⟩,⟨(R u45 Z2090 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2753,(R (R Z6739 u68 68) u71 71),Z2753,Z2753⟩⟩,⟨⟨Z563,Z3816,Z563,Z563⟩,⟨Z1452,(R (R Z5187 u56 56) u120 120),Z1452,Z1452⟩,⟨Z2253,(R Z6106 u71 71),Z2253,Z2253⟩,⟨Z2994,(R Z6871 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z905,(R (R Z4239 u56 56) u120 120),Z905,Z905⟩,⟨(R u93 Z1592 93),Z5403,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),Z6362,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3093,(R (R Z7150 u71 71) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z1114,(R Z4626 u103 103),Z1114,Z1114⟩,⟨Z1833,(R (R Z5668 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6574,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,Z7549,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z7691,(R u65 Z19 65)⟩,⟨(R Z1173 u24 24),(R (R Z4696 u56 56) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1924,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1924,Z1924⟩,⟨(R u49 Z2591 49),(R Z6624 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3675,Z406,Z406⟩,⟨Z1381,(R (R (R (R Z5032 u12 12) u56 56) u103 103) u120 120),Z1381,Z1381⟩,⟨Z2177,(R Z5966 u68 68),Z2177,Z2177⟩,⟨Z2803,(R Z6799 u68 68),Z2803,Z2803⟩⟩,⟨⟨Z671,Z3873,Z671,Z671⟩,⟨(R u93 Z1490 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2284,(R Z6162 u71 71),Z2284,Z2284⟩,⟨Z3029,(R (R Z6963 u70 70) u104 104),Z3029,Z3029⟩⟩,⟨⟨Z962,Z4424,Z962,Z962⟩,⟨Z1725,(R (R Z5477 u56 56) u120 120),Z1725,Z1725⟩,⟨Z2435,Z6424,Z2435,Z2435⟩,⟨Z3201,Z7274,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R Z7733 u104 104),(R u1 Z39 1)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R (R Z4933 u12 12) u56 56) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5776,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2649 u56 56),Z6666,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z499,Z3721,Z499,Z499⟩,⟨Z1407,(R (R Z5069 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2205,(R Z6006 u68 68),Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R Z6832 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4082 u12 12),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6216,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,(R (R Z7060 u71 71) u104 104),Z3050,Z3050⟩⟩,⟨⟨Z998,(R (R Z4500 u56 56) u120 120),Z998,Z998⟩,⟨Z1763,Z5548,Z1763,Z1763⟩,⟨(R u49 Z2502 49),(R Z6504 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3260 u128 128),Z7494,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,Z7784,(R u1 Z99 1)⟩,⟨Z1318,(R Z4960 u12 12),Z1318,Z1318⟩,⟨Z2031,Z5815,Z2031,Z2031⟩,⟨(R Z2680 u120 120),(R (R Z6714 u68 68) u70 70),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z534 u12 12),Z3763,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1437 u12 12),Z5145,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2236,(R Z6062 u70 70),Z2236,Z2236⟩,⟨Z2978,(R Z6853 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4156,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5383,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6268,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3068,(R Z7128 u71 71),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z1033 88),Z4556,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1821,(R Z5626 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z6546,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,Z7532,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,(R Z4996 u12 12),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2757 u56 56),(R (R Z6744 u68 68) u71 71),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z595,Z3825,Z595,Z595⟩,⟨Z1460,(R (R Z5204 u56 56) u120 120),Z1460,Z1460⟩,⟨(R Z2266 u12 12),(R Z6120 u71 71),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3002,(R (R Z6888 u70 70) u71 71),Z3002,Z3002⟩⟩,⟨⟨Z920,Z4270,Z920,Z920⟩,⟨Z1606,Z5409,Z1606,Z1606⟩,⟨(R u109 Z2364 109),(R Z6372 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3100 u128 128),(R Z7161 u71 71),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u88 Z1122 88),(R Z4643 u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1837,(R (R Z5676 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6580,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3375,Z7578,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7699,(R u65 Z23 65)⟩,⟨(R u88 Z1181 88),(R (R Z4714 u56 56) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1936,Z5741,Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R (R Z5038 u12 12) u56 56) u120 120),Z1385,Z1385⟩,⟨Z2183,(R Z5978 u68 68),Z2183,Z2183⟩,⟨(R Z2810 u56 56),(R Z6803 u68 68),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z695 u16 16),Z3880,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2289,Z6178,Z2289,Z2289⟩,⟨Z3033,(R (R Z7001 u70 70) u104 104),Z3033,Z3033⟩⟩,⟨⟨Z979,(R (R Z4454 u56 56) u120 120),Z979,Z979⟩,⟨Z1735,(R (R Z5495 u56 56) u120 120),Z1735,Z1735⟩,⟨(R Z2457 u16 16),Z6432,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3207 u128 128),(R Z7312 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R Z7742 u104 104),(R u1 Z43 1)⟩,⟨(R u29 Z1261 29),(R Z4941 u12 12),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5785 u56 56) u120 120),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R Z2653 u56 56),Z6678,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z505,Z3726,Z505,Z505⟩,⟨Z1411,(R (R Z5084 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2211,(R Z6014 u68 68),Z2211,Z2211⟩,⟨Z2942,(R Z6836 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z809 80),(R Z4094 u12 12),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u29 Z1510 29),Z5371,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z6224,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3055,(R Z7084 u71 71),Z3055,Z3055⟩⟩,⟨⟨Z1005,(R Z4522 u103 103),Z1005,Z1005⟩,⟨Z1788,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2508 113),Z6514,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3267 64),Z7513,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3586,(R Z7804 u104 104),(R u1 Z103 1)⟩,⟨Z1327,(R (R Z4971 u12 12) u103 103),Z1327,Z1327⟩,⟨(R Z2051 u56 56),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2713 113),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z543,Z3774,Z543,Z543⟩,⟨Z1441,(R (R Z5161 u56 56) u120 120),Z1441,Z1441⟩,⟨Z2240,(R Z6078 u70 70),Z2240,Z2240⟩,⟨Z2985,(R (R Z6859 u68 68) u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4168,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5387,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),Z6276,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3072,(R (R Z7137 u71 71) u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4576 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R (R Z5639 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6554,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3326,(R Z7539 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3635,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1355,(R Z5005 u12 12),Z1355,Z1355⟩,⟨Z2139,(R (R Z5864 u56 56) u120 120),Z2139,Z2139⟩,⟨Z2777,(R Z6755 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z603 80),Z3845,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1465,Z5244,Z1465,Z1465⟩,⟨Z2270,(R Z6132 u71 71),Z2270,Z2270⟩,⟨Z3011,(R (R Z6897 u70 70) u71 71),Z3011,Z3011⟩⟩,⟨⟨Z925,Z4288,Z925,Z925⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5413 u56 56) u120 120),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2384 45),Z6386,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3104 u128 128),Z7206,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u88 Z1136 88),(R (R Z4659 u56 56) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1852,(R (R Z5694 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3384,Z7582,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R Z7706 u104 104),(R u65 Z28 65)⟩,⟨(R u88 Z1228 88),(R (R Z4719 u56 56) u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1941,(R (R Z5749 u56 56) u120 120),Z1941,Z1941⟩,⟨(R u113 Z2615 113),Z6647,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,Z3694,Z455,Z455⟩,⟨Z1393,(R Z5046 u12 12),Z1393,Z1393⟩,⟨Z2187,(R Z5990 u68 68),Z2187,Z2187⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6811 u68 68),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z724,(R Z4054 u12 12),Z724,Z724⟩,⟨(R u93 Z1498 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2294,Z6194,Z2294,Z2294⟩,⟨Z3038,(R (R Z7010 u70 70) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z985,Z4470,Z985,Z985⟩,⟨Z1751,(R (R Z5505 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6440,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3216 64),Z7323,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,Z7760,(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),(R Z4945 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,(R Z5795 u103 103),Z1984,Z1984⟩,⟨Z2668,Z6683,Z2668,Z2668⟩⟩,⟨⟨Z509,Z3733,Z509,Z509⟩,⟨Z1415,(R (R Z5111 u56 56) u120 120),Z1415,Z1415⟩,⟨Z2223,(R Z6022 u68 68),Z2223,Z2223⟩,⟨Z2962,(R Z6841 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R (R Z4107 u12 12) u56 56) u120 120),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1532 93),Z5375,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6242,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3059 64),(R Z7091 u71 71),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1017,Z4532,Z1017,Z1017⟩,⟨(R Z1812 u103 103),(R (R Z5577 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2512 113),Z6524,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3274 64),Z7517,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,Z7824,(R u65 Z130 65)⟩,⟨Z1336,(R Z4976 u12 12),Z1336,Z1336⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5839 u56 56) u120 120),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2731,(R (R Z6734 u68 68) u71 71),Z2731,Z2731⟩⟩,⟨⟨Z559,Z3799,Z559,Z559⟩,⟨Z1446,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1446,Z1446⟩,⟨Z2244,(R Z6090 u70 70),Z2244,Z2244⟩,⟨Z2989,(R Z6865 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z897,(R Z4222 u103 103),Z897,Z897⟩,⟨(R u93 Z1580 93),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2339 45),Z6286,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3086,(R Z7141 u71 71),Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4607 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1829,(R (R Z5649 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3351,(R Z7543 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z273 u8 8),Z3642,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1359,(R (R Z5013 u12 12) u103 103),Z1359,Z1359⟩,⟨Z2156,(R (R Z5871 u56 56) u120 120),Z2156,Z2156⟩,⟨(R Z2781 u120 120),(R Z6762 u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z615 u68 68),Z3852,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u29 Z1477 29),Z5267,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2274,(R Z6142 u71 71),Z2274,Z2274⟩,⟨Z3020,(R Z6946 u70 70),Z3020,Z3020⟩⟩,⟨⟨Z932,Z4302,Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5427 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),Z6408,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7240 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1161,(R (R Z4679 u56 56) u120 120),Z1161,Z1161⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5703 u56 56) u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3413,(R Z7606 u104 104),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31888 ok31888)
