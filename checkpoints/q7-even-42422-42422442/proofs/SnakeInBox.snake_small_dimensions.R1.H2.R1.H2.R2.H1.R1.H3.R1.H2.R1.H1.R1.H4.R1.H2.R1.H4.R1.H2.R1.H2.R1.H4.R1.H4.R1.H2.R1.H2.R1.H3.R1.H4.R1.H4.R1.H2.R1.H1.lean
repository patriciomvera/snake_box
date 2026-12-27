import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s34043 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 90162369511436) (lf 90117)) (node (lf 11142328842320922066958) (lf 139651063988302) (lf 9003074065242245660740) (lf 11142328842320922066958)) (node (lf 100344827939109294114947084) (lf 1116987273641852972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642341) (lf 138001863180302) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43433863536651) (lf 3514795) (lf 107757508788238) (lf 43433863536651)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 1008905279020580916) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144045712696983726) (lf 1130511269750145062) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1261056277933621256) (lf 864780749256523806) (lf 7305658333195195957270) (lf 1261056277933621256)) (node (lf 1466539) (lf 9150449838557864919070) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 7896161332227578953792) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 138005219033168) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811084653856798556166) (lf 900825483422752832) (lf 8781695104366632828964) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 7896107275837910876200) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 9150593983432754987092) (lf 843843) (lf 843843)) (node (lf 1040449) (lf 828744798566531080) (lf 1040449) (lf 1040449)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 747687700647411724) (lf 7158066364012550996100)) (node (lf 1581229) (lf 1117010366271782998) (lf 1071975465952673872) (lf 1581229)) (node (lf 100949364644900102929465414) (lf 864786791201767470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835899593) (lf 1130494775867523092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1946329107) (lf 3309935) (lf 1108015258624950286) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 9371846795140289593372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 7896071254737473241142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1990771) (lf 891813891691561016) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 918826688060915747) (lf 8560181045397803286550) (lf 10551960965571011592206)) (node (lf 499757) (lf 1144001175227056158) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 918844282663174216) (lf 2056395) (lf 2056395)) (node (lf 66528440393817) (lf 1130534364192292972) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57728185999399) (lf 107215269527616) (lf 1044926379995037734) (lf 57728185999399)) (node (lf 963880284776317062) (lf 1116985074618318888) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 85222217662472) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 1098968476816801800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3227975) (lf 108857020432396) (lf 1105927)) (node (lf 64325255864357) (lf 139646433361987) (lf 9076870070726705397868) (lf 64325255864357)) (node (lf 12396644407632502292552) (lf 1008901980485697582) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9224444023324234301610) (lf 738675561106538518) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7231952420594004721684) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 7895963155152276619294) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 1116992771199713334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205973) (lf 1130538758749208632) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1843393) (lf 963865983540813870) (lf 7231871364596804927524) (lf 1843393)) (node (lf 8523341855) (lf 9150359772062875484200) (lf 8523341855) (lf 8523341855)) (node (lf 15101304989) (lf 9150593976835685220424) (lf 15101304989) (lf 15101304989)) (node (lf 136905775554793) (lf 101158827950088) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044936279962468516) (lf 963880284506996808) (lf 9076680890955053170744) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 9150368781461153497132) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 127553751547912) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 1071957873766367240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899020807) (lf 3424597) (lf 1107967979624251406) (lf 4899020807)) (node (lf 134702322458773) (lf 9150341751067296202780) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 7084369478396991160372) (lf 64327135043605) (lf 64327135043605)) (node (lf 1067481769849749676) (lf 1130537656955863062) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870386419851398) (lf 918820090991370268) (lf 1107966880113098772) (lf 963870386419851398)) (node (lf 1116998273120780456) (lf 6715425577628246376478) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123709622509781) (lf 900825486107148352) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975031351) (lf 1044943975603830854) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692598437) (lf 864791194952532022) (lf 8560172045895129923620) (lf 125905692598437)) (node (lf 1581241) (lf 7527091329569755938856) (lf 1581241) (lf 1581241)) (node (lf 17114603743) (lf 1117009263874179150) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 135247849177096) (lf 2089211) (lf 2089211))) (node (node (lf 90673421238057828838834188) (lf 112157702848579) (lf 8707908139066776682552) (lf 90673421238057828838834188)) (node (lf 127556839325892) (lf 8265042159511796252716) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986798663) (lf 138001863180300) (lf 7986798663) (lf 7986798663)) (node (lf 3473695) (lf 127550328799240) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 127550328258572) (lf 1138821)) (node (lf 16040452267) (lf 116559172206676) (lf 1062958370958999622) (lf 16040452267)) (node (lf 1062970472097464516) (lf 8264952088618760306734) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528037642313) (lf 138003205521422) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593105863866925062) (lf 3342691) (lf 972886377069330446) (lf 9961593105863866925062)) (node (lf 101717107957911) (lf 864776895597117468) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 8265096207105371308084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144045712696983726) (lf 972868789379727398) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302683) (lf 954849988058832926) (lf 7231952421693516349462) (lf 1302683)) (node (lf 2056363) (lf 7896107270340352737310) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 9371900858127027437632) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 1130533263338471512) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 127005875314855) (lf 107215269249088) (lf 828753596270444582) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 9371846801737359360040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 1117010363386036310) (lf 1892581) (lf 1892581)) (node (lf 991345) (lf 1044917583901540360) (lf 991345) (lf 991345)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 1044925280483049484) (lf 2483101701)) (node (lf 3691421747) (lf 123156241973344) (lf 1071984262045827152) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 864786793483468846) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1117020816129425576) (lf 85222083919892) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5704491029) (lf 3195253) (lf 7969669061156398088212) (lf 5704491029)) (node (lf 1515577) (lf 85769423798300) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 7822320307239519846454) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662515) (lf 972878684984377400) (lf 16443662515) (lf 16443662515))) (node (node (lf 12819095703) (lf 1008898681950724136) (lf 1044917583902015510) (lf 12819095703)) (node (lf 12685058205) (lf 963857189192777758) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 109958679609416) (lf 6510321749) (lf 6510321749)) (node (lf 8121147449) (lf 1108015261108060268) (lf 8121147449) (lf 8121147449))) (node (node (lf 57727112224777) (lf 1116999922857476160) (lf 8707908129171172032550) (lf 57727112224777)) (node (lf 1646665) (lf 954855487496159272) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 91269867290632) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 972868784883023880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 118753162035212) (lf 4764803079)) (node (lf 93091568025198314593337380) (lf 7084261378811794538524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 8265096203806836424750) (lf 5839167571) (lf 5839167571)) (node (lf 7315742765) (lf 882790749182656534) (lf 7315742765) (lf 7315742765))) (node (node (lf 3691175955) (lf 3539325) (lf 8560117993903508357140) (lf 3691175955)) (node (lf 8120705081) (lf 7084324430306089467934) (lf 8120705081) (lf 8120705081)) (node (lf 53332287348809) (lf 963870383332311094) (lf 53332287348809) (lf 53332287348809)) (node (lf 1117027414004498612) (lf 1130522266879852612) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1351843) (lf 819754099167117364) (lf 8560036937906308562980) (lf 1351843)) (node (lf 12819292335) (lf 7895990182247599030312) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 9372062992111659581512) (lf 1826911) (lf 1826911)) (node (lf 136905775456441) (lf 127550328242184) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7181033515) (lf 109964249923656) (lf 8707755016679445807160) (lf 7181033515)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 130852286480392) (lf 15906676901) (lf 15906676901)) (node (lf 3244303) (lf 972885277557686280) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138699) (lf 3424599) (lf 90165322481678) (lf 1138699)) (node (lf 9002839869819446395028) (lf 774704905331245084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 9150404814656219037748) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856929839) (lf 828752501791981604) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5972877333) (lf 963856087936163868) (lf 8707908119275567382548) (lf 5972877333)) (node (lf 516147) (lf 7379517371482252951582) (lf 516147) (lf 516147)) (node (lf 136904298930391) (lf 7822338327135587500096) (lf 136904298930391) (lf 136904298930391)) (node (lf 113038991888536552793096246) (lf 1071965573368102982) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229502117) (lf 100060793167926) (lf 8560181053094384680996) (lf 125906229502117)) (node (lf 680003) (lf 7379562412976084877352) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1144031961552699470) (lf 1843297) (lf 1843297)) (node (lf 1711431637323710524) (lf 828743699054886920) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12684992677) (lf 1144026463994478659) (lf 9076870042139403075640) (lf 12684992677)) (node (lf 5302231115) (lf 9371864818334892130348) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 118757658394636) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 135247849717768) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 891794094777597964) (lf 1138823)) (node (lf 131403384971431) (lf 1117009263874179139) (lf 8781623065464292442182) (lf 131403384971431)) (node (lf 1062970472097464516) (lf 7527091332868290822190) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 108807751488355205487820872) (lf 130852286480398) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5570224147) (lf 3260777) (lf 118753162035214) (lf 5570224147)) (node (lf 135802102669479) (lf 864776897878818844) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 1008905280094470196) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211049) (lf 1062940781927301158) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164980977407000588) (lf 89620801781790) (lf 8560117995003019984918) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 9371846796239801221150) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 9371909865326282195008) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 1130538760896692312) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486285992611741450374) (lf 963875884313002048) (lf 9076626837863919976486) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 8265060171711282511912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 9372063005305799114848) (lf 1876131) (lf 1876131)) (node (lf 925761) (lf 828752495148040200) (lf 925761) (lf 925761)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 91264834125836) (lf 4630618117)) (node (lf 12282388627) (lf 1117015865977405536) (lf 1108015258624950352) (lf 12282388627)) (node (lf 53331750412361) (lf 8265042160611307880494) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117020815994978472) (lf 1044920335634071572) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117110136283283) (lf 3162487) (lf 7305649324896429572116) (lf 117110136283283)) (node (lf 35737953558569) (lf 963856089681149980) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 9150485880549023481910) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1062950674377408539) (lf 2007157) (lf 2007157))) (node (node (lf 12953313437) (lf 918841537910636588) (lf 8707836062781040951318) (lf 12953313437)) (node (lf 4362592311) (lf 9150593953745941037086) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 8265096218100487585864) (lf 6241820749) (lf 6241820749)) (node (lf 8121131113) (lf 1108016360619688046) (lf 8121131113) (lf 8121131113))) (node (node (lf 101716168335525) (lf 1144021520621748288) (lf 9076861025044543668262) (lf 101716168335525)) (node (lf 40136939708425) (lf 1008898683024703528) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 107762541953032) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 1098969576328445960) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 1071986461069115404) (lf 2617434119)) (node (lf 101716973740181) (lf 9150296715071022415900) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9150548926545760272430) (lf 14430134419) (lf 14430134419)) (node (lf 7315497005) (lf 1130522263792844822) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447049751) (lf 810737553593761820) (lf 882786896194338836) (lf 47832447049751)) (node (lf 136901614297269) (lf 6715398556030482104350) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901719) (lf 1116992771199991862) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511283) (lf 1071964473856475204) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351717) (lf 963869287243235380) (lf 828752496758816804) (lf 1351717)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 6510338079) (lf 1144026463994495052) (lf 6510338079) (lf 6510338079)) (node (lf 136905641107641) (lf 101158827966472) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745452171) (lf 1144024269602144328) (lf 972878680488017976) (lf 11745452171)) (node (lf 57730333745161) (lf 864785691690139692) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 135250333057032) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 108857020432392) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143932939) (lf 3391835) (lf 891803990382395406) (lf 42333143932939)) (node (lf 31339772796967) (lf 8264925057125391384604) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 864790092018352180) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438324303) (lf 137999715794980) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3825377289) (lf 85769423708188) (lf 9076870022348193775636) (lf 3825377289)) (node (lf 1564861) (lf 9150404802561591132190) (lf 1564861) (lf 1564861)) (node (lf 136903762026697) (lf 9150503900445091135552) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775538391) (lf 118757658394704) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8412526037914533249156) (lf 963877534855512118) (lf 1062939679261327396) (lf 8412526037914533249156)) (node (lf 1728707) (lf 7896071247040891846696) (lf 1728707) (lf 1728707)) (node (lf 15101321433) (lf 136347495825486) (lf 15101321433) (lf 15101321433)) (node (lf 1148555360443678942) (lf 972858889278226440) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1433647) (lf 117653516173379) (lf 9002902928456405270596) (lf 1433647)) (node (lf 1053954476615417994) (lf 8265096202707324796972) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 138004547862540) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 1098997064119549960) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 972859988789870604) (lf 1204363)) (node (lf 1433773) (lf 1008923970718318659) (lf 9076843028238220197958) (lf 1433773)) (node (lf 44535523106831) (lf 9150404811357684154414) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751488355205487591464) (lf 698140415546802196) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013723795) (lf 3244397) (lf 1071975465952673806) (lf 12013723795)) (node (lf 105015642742935) (lf 7896107269240841109532) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 1144013269855240244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695761) (lf 1130537658029604902) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 990895282651873428) (lf 1116979577060089886) (lf 7969876227838769135638) (lf 990895282651873428)) (node (lf 4094074925) (lf 963857187447881758) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 1116998268758130752) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 1130534363923857512) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31338833174565) (lf 1008911876090257472) (lf 7969885243834116915238) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 954855485617061928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 10401988616) (lf 1892515) (lf 1892515)) (node (lf 8120967233) (lf 972867685371379720) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 1044936275599491084) (lf 11074183301)) (node (lf 1482805) (lf 136350381572208) (lf 8781713156148537688168) (lf 1482805)) (node (lf 62127843418185) (lf 8265060175009817395246) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726091) (lf 1071941933398343700) (lf 15906726091) (lf 15906726091))) (node (node (lf 810733704834072708) (lf 3309943) (lf 9076536755975767752724) (lf 810733704834072708)) (node (lf 66524279136297) (lf 1144000075715706908) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191327264458147414166) (lf 9371864823832450269238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852433461) (lf 1130534360702631992) (lf 7852433461) (lf 7852433461))) (node (node (lf 15101075615) (lf 107213927350316) (lf 9076861016248450646038) (lf 15101075615)) (node (lf 4228309023) (lf 9372062969021915398174) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 963880278936961096) (lf 6241755165) (lf 6241755165)) (node (lf 8121032793) (lf 81365202731016) (lf 8121032793) (lf 8121032793))) (node (node (lf 12416524453) (lf 109964249645128) (lf 7969876246530466807864) (lf 12416524453)) (node (lf 57730333745223) (lf 1144006672785473576) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 10402529288) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 101160438923272) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 82468740972558) (lf 13355901063)) (node (lf 101716973625493) (lf 756690504540028956) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 9371954891426951331886) (lf 64327135158341) (lf 64327135158341)) (node (lf 130307833233612) (lf 1130533258909286422) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 819742003734659206) (lf 864776894858919964) (lf 1044916484390387732) (lf 819742003734659206)) (node (lf 136901614280873) (lf 8264925058224903012382) (lf 136901614280873) (lf 136901614280873)) (node (lf 8120901717) (lf 900825483825446976) (lf 8120901717) (lf 8120901717)) (node (lf 66528440148023) (lf 108862053679174) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274378863047984037892) (lf 98966986162228) (lf 9002839860469435924516) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 8264952085320225423400) (lf 12953575609) (lf 12953575609)) (node (lf 8523604047) (lf 1117004865827897420) (lf 8523604047) (lf 8523604047)) (node (lf 1121531563521802424) (lf 118753161494536) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 59926403915789) (lf 954875276826345539) (lf 1107986671322398776) (lf 59926403915789)) (node (lf 128107668906183) (lf 9150449846254446313516) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 90170355646476) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 1071965570347876360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9887797121270128132100) (lf 3539291) (lf 1107976775717404686) (lf 9887797121270128132100)) (node (lf 65424633258007) (lf 7896017197248293535772) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 900818889037381684) (lf 134705007206597) (lf 134705007206597)) (node (lf 110621361574202983892762670) (lf 1071946881670430756) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1261038683465875464) (lf 1144000075715338268) (lf 8560027923010472411158) (lf 1261038683465875464)) (node (lf 1564851) (lf 7822284265248361283614) (lf 1564851) (lf 1564851)) (node (lf 1117012018962530504) (lf 1008911876090347584) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 140204444672183) (lf 129752774836304) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25841275035655) (lf 1116992774085738550) (lf 8560262117887677497380) (lf 25841275035655)) (node (lf 97926090784102505085681668) (lf 9371810772940340330536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942181) (lf 963886876006727764) (lf 942181) (lf 942181)) (node (lf 9408965512754617893054) (lf 1098959680723648520) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 61027123585063) (lf 7516831811) (lf 8707836088069808390212) (lf 61027123585063)) (node (lf 59929625501773) (lf 9150548925446248644652) (lf 59929625501773) (lf 59929625501773)) (node (lf 15503777959) (lf 90170355646478) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 1071986461069115400) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 91262015356940) (lf 90119)) (node (lf 11142328850567594852366) (lf 963886879429279828) (lf 9076861041537218084932) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 1144008871808729132) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227529) (lf 108862053597198) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43433863667727) (lf 3162467) (lf 1044942872669356046) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 819740901605031964) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 98963563331636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 131407344877742) (lf 1130512369261789222) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 237595) (lf 864777994370547742) (lf 7969741119849947774998) (lf 237595)) (node (lf 1466523) (lf 9371810767442782191646) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 8265096213702441074752) (lf 778323) (lf 778323)) (node (lf 140204310421687) (lf 1044953871208480856) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 8781713118765142343716) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 8265042157312772997160) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 1117009263874408532) (lf 876611) (lf 876611)) (node (lf 8523817073) (lf 891795194289242120) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1089541) (lf 3473723) (lf 882795691481792524) (lf 1089541)) (node (lf 1581225) (lf 1117010363385823299) (lf 1098997064119550032) (lf 1581225)) (node (lf 100948774286038799349235726) (lf 7822284274044454305838) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835899561) (lf 1130504671472320532) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190509587) (lf 3408241) (lf 1108016358136594446) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 918820093407363100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 8265006136212335362102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913395) (lf 1130512370469748792) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399830) (lf 918841537642201128) (lf 8707754997987748134934) (lf 10551960982613777399830)) (node (lf 499741) (lf 8265096195010743402526) (lf 499741) (lf 499741)) (node (lf 1663131) (lf 9371864833728054919240) (lf 1663131) (lf 1663131)) (node (lf 66528440393785) (lf 1099008061853302892) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 57727112241161) (lf 1116998268757737507) (lf 1062940778772955174) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 1144006672785195048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 137998775795720) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 828753594659684360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 972886377069330444) (lf 1006706695)) (node (lf 64325255864341) (lf 139651063988336) (lf 9076897092324469669996) (lf 64325255864341)) (node (lf 12396716465226540220488) (lf 95665028448302) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1941613) (lf 1130494776001740822) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248516) (lf 3391869) (lf 7305739396888977145876) (lf 954862087519248516)) (node (lf 8120639541) (lf 8264898036627138740254) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 8265096208204882935862) (lf 1777753) (lf 1777753)) (node (lf 136905641205941) (lf 1130512371275055172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 123158188507292) (lf 1008901980485607470) (lf 7305658340891777351716) (lf 123158188507292)) (node (lf 12953575607) (lf 6715398561528040243240) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 9371954905720602493000) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554777) (lf 108856348868616) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1400875) (lf 1008916280780783688) (lf 891813886658396216) (lf 1400875)) (node (lf 44535120437257) (lf 7084360466799689891884) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 138004279394312) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 1098979471933243400) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751537157) (lf 3539285) (lf 747687700647411726) (lf 2751537157)) (node (lf 6936804533563976614036) (lf 7084324429206577840156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 819754093462863924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130307430383788) (lf 1107970730551590934) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7896026205551422750854) (lf 85767142006812) (lf 8707836061681529323540) (lf 7896026205551422750854)) (node (lf 1116998273120764072) (lf 8264952079822667284510) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 119311441764553) (lf 9150485886046581620800) (lf 119311441764553) (lf 119311441764553)) (node (lf 113039213253971786519593046) (lf 1130531063107223622) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 125906229469349) (lf 864791188510081078) (lf 8707745998485074772004) (lf 125906229469349)) (node (lf 565315) (lf 8264961092519480180776) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 1008923970718318670) (lf 15101321375) (lf 15101321375)) (node (lf 2056435) (lf 675621309442588680) (lf 2056435) (lf 2056435))) (node (node (lf 11068532865973856010252) (lf 112163273179212) (lf 8781695115361749106744) (lf 11068532865973856010252)) (node (lf 127557845983430) (lf 900814490990870572) (lf 127557845983430) (lf 127557845983430)) (node (lf 7986798631) (lf 138001997414412) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 129749620490248) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 130849265795084) (lf 1204357)) (node (lf 12819226791) (lf 116555749425219) (lf 1107994367903793222) (lf 12819226791)) (node (lf 120960038027460) (lf 810743597954924590) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528037642281) (lf 127553751547918) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593105864873598982) (lf 3178857) (lf 1044943972181000206) (lf 9961593105864873598982)) (node (lf 105015777091751) (lf 7822284264148849655836) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 954862084565925940) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 1130522264866586662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 963857187447791646) (lf 7305739397988488773654) (lf 1269907)) (node (lf 2056347) (lf 8265042151815214858270) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 8265105220901695832128) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 1071975468972752984) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 954868685058244672) (lf 7969822193439333613606) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 918826688195428392) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1144031961552912470) (lf 1925349) (lf 1925349)) (node (lf 991329) (lf 1062931982679457800) (lf 991329) (lf 991329)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 1062939679260966924) (lf 4630585349)) (node (lf 12282405043) (lf 123152819290179) (lf 1099005860212703312) (lf 12282405043)) (node (lf 44535523156041) (lf 9150449847353957941294) (lf 44535523156041) (lf 44535523156041)) (node (lf 1049465172316979368) (lf 137998642053140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5704687637) (lf 3228021) (lf 8707538824106122330132) (lf 5704687637)) (node (lf 35737953558581) (lf 1116978477548552220) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 7896107283534492270646) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 1130522266074546232) (lf 16577880275) (lf 16577880275))) (node (node (lf 14966579351) (lf 1008913530189774888) (lf 1062931982679932950) (lf 14966579351)) (node (lf 12684992669) (lf 9150548917749667250206) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 1117002666804363336) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295513) (lf 1130538762238869612) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57728185999369) (lf 1144019866924613667) (lf 8781695105466144456742) (lf 57728185999369)) (node (lf 44535120453701) (lf 8265105207707556298792) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 137999849668616) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 1044926379994693640) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 127550328799244) (lf 1543626759)) (node (lf 93091568025198314593337364) (lf 7379409283991684235292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 954858786031042606) (lf 14430150867) (lf 14430150867)) (node (lf 7584194637) (lf 1130511268676403222) (lf 7584194637) (lf 7584194637))) (node (node (lf 3691241495) (lf 3383707) (lf 8781478922788425629716) (lf 3691241495)) (node (lf 8120639529) (lf 8264916051025648255006) (lf 8120639529) (lf 8120639529)) (node (lf 6510288983) (lf 9150548930943806783542) (lf 6510288983) (lf 6510288983)) (node (lf 9150688575524852891828) (lf 1130531062973005892) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368227) (lf 864790095440904244) (lf 8707610890496253411364) (lf 1368227)) (node (lf 17114325175) (lf 8264925063722461151272) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 1008918473160114252) (lf 6510338135) (lf 6510338135)) (node (lf 136905775325369) (lf 81365202747400) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745468587) (lf 1117002666804314179) (lf 8781541992974418231352) (lf 11745468587)) (node (lf 57730333810761) (lf 819749697698054188) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 138004682096648) (lf 16443547845) (lf 16443547845)) (node (lf 3424531) (lf 1044942872669356040) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1006739467) (lf 3473751) (lf 1044925280483049486) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 6715398554930970476572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 7379562419573154644020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826572574799) (lf 891802896575283236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3825393673) (lf 1008892084880957468) (lf 8781695095570539806740) (lf 3825393673)) (node (lf 516139) (lf 7527091324072197799966) (lf 516139) (lf 516139)) (node (lf 136903762043081) (lf 7896125303430559924288) (lf 136903762043081) (lf 136903762043081)) (node (lf 113039213253971785714155574) (lf 1130534361642156102) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 6641602578041397330052) (lf 954863182198366262) (lf 8781541981979301953572) (lf 6641602578041397330052)) (node (lf 1614019) (lf 7527136365566029725736) (lf 1614019) (lf 1614019)) (node (lf 6510338137) (lf 123152819290190) (lf 6510338137) (lf 6510338137)) (node (lf 2089087) (lf 882786895388639240) (lf 2089087) (lf 2089087))) (node (node (lf 15906218149) (lf 1144026468625399884) (lf 891820483728162884) (lf 15906218149)) (node (lf 5302214667) (lf 1008900880974069804) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 138003205521420) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 1044953867785797640) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1044916484389896204) (lf 1204359)) (node (lf 1071961176664260774) (lf 1144030864524427348) (lf 8707908146763358076998) (lf 1071961176664260774)) (node (lf 129757137707204) (lf 819750794927980590) (lf 129757137707204) (lf 129757137707204)) (node (lf 108807751488355205487820840) (lf 138004682096654) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 127550328799246) (lf 82814444134824463330082835)) (node (lf 135802102669463) (lf 9150449837458353291292) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 9150593965840568942644) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913489) (lf 1130533259983028262) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020038606868) (lf 86868935335966) (lf 8707691947592964833302) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 918821190637289502) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1008911877164236864) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968232630) (lf 1062977065811017832) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8486322021408760414342) (lf 963875879145463872) (lf 7969876236634862157862) (lf 8486322021408760414342)) (node (lf 1630279) (lf 918826690477129768) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1144050653250650224) (lf 1925351) (lf 1925351)) (node (lf 794689) (lf 882795691481792520) (lf 794689) (lf 794689)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 1044926379994693644) (lf 2483200005)) (node (lf 16308953267) (lf 1144037461594194016) (lf 9003056061838852423768) (lf 16308953267)) (node (lf 62127843434569) (lf 900815590502498350) (lf 62127843434569) (lf 62127843434569)) (node (lf 1925227) (lf 1130531059751780372) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 3211639) (lf 738671708118220820) (lf 99516339626117)) (node (lf 4362543159) (lf 9150548916650155622428) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 9371846809433940754486) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131123) (lf 1062950677531951160) (lf 8121131123) (lf 8121131123))) (node (node (lf 15100797085) (lf 963864884029186092) (lf 8781623039076013375510) (lf 15100797085)) (node (lf 4362592303) (lf 9371954882630858309662) (lf 4362592303) (lf 4362592303)) (node (lf 761941) (lf 954873079682203720) (lf 761941) (lf 761941)) (node (lf 8121131065) (lf 1130538762373087342) (lf 8121131065) (lf 8121131065))) (node (node (lf 12416524455) (lf 918844280247222307) (lf 9076870032243798425638) (lf 12416524455)) (node (lf 48933703852103) (lf 9150593959243499175976) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 138001863180296) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 1107976775717404680) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3539279) (lf 1108015258624950284) (lf 4764917767)) (node (lf 99517816152213) (lf 6641584557038233780252) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 9371909855430677545006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110016382146554406048989228) (lf 1044920335768289302) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488007) (lf 819740898585133084) (lf 8560172037099036901396) (lf 100615985488007)) (node (lf 136902151184567) (lf 7084333437505344225310) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 1144014369366868022) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440377431) (lf 1130534361507938372) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 29140078370853) (lf 963869282075697204) (lf 7969822192339821985828) (lf 29140078370853)) (node (lf 9371810785588483047582) (lf 7379508369780556333096) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6376054863) (lf 954875278705459276) (lf 6376054863) (lf 6376054863)) (node (lf 136904835801273) (lf 107756703039496) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8633859947400709554314) (lf 112155421147171) (lf 1044936275599687736) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 7896071249239915102252) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 138005219033096) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 972886377069330440) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217805837) (lf 3440987) (lf 91264834125838) (lf 42334217805837)) (node (lf 65424767508531) (lf 783712104586002460) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771141) (lf 9150449850652492824628) (lf 134704738771141) (lf 134704738771141)) (node (lf 61030076637231) (lf 972867689868099620) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5972860937) (lf 107212853608476) (lf 6125057705276382412822) (lf 5972860937)) (node (lf 1548467) (lf 7379562407478526738462) (lf 1548467) (lf 1548467)) (node (lf 136904298930377) (lf 9371864829330008408128) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775538359) (lf 138003205521488) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8412526040113556504708) (lf 1008906378532118582) (lf 1071946878650286116) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8265006128515753967656) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 139646433361998) (lf 15101305049) (lf 15101305049)) (node (lf 1148555360443678910) (lf 1044916484389896200) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 25841409253391) (lf 123151745400899) (lf 972885277557784644) (lf 25841409253391)) (node (lf 1679437) (lf 954857686519414828) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 138004682096652) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 1062977062656868360) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 1044917583901540364) (lf 1597579)) (node (lf 1433769) (lf 1008923977362178134) (lf 9076861042636729712710) (lf 1433769)) (node (lf 61028331806735) (lf 9371765740242601426990) (lf 61028331806735) (lf 61028331806735)) (node (lf 108807751488355205353373736) (lf 1130485979774369812) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161207443) (lf 3309933) (lf 1108004263508508686) (lf 14161207443)) (node (lf 135801968320663) (lf 8265042150715703230492) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 7379562420672666271798) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584194641) (lf 1130538757541249062) (lf 7584194641) (lf 7584194641))) (node (node (lf 1302559) (lf 1144003926154002462) (lf 8707745990788493377558) (lf 1302559)) (node (lf 4094074909) (lf 1008893184392675358) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1144019866925006912) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 1130537662458789992) (lf 2039929) (lf 2039929))) (node (node (lf 22542605918217) (lf 1008913531800387648) (lf 8560181054193896308774) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 963862685006020648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 16844439560) (lf 1990891) (lf 1990891)) (node (lf 7584096321) (lf 1044925280483049480) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 1062950674377408524) (lf 13221666949)) (node (lf 64324987412517) (lf 136347495825475) (lf 9003074085033454960744) (lf 64324987412517)) (node (lf 62128917192781) (lf 918829989012013102) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 1130534358286712852) (lf 15906726059) (lf 15906726059))) (node (node (lf 954848892909928580) (lf 3342711) (lf 8560036929110215540756) (lf 954848892909928580)) (node (lf 8120639543) (lf 6715371534432717832222) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 963870381587415094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434528969722038816768052) (lf 1098979474550980664) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1581213) (lf 1144008874291871788) (lf 9003083047152732979222) (lf 1581213)) (node (lf 8523341879) (lf 774711500119310376) (lf 8523341879) (lf 8523341879)) (node (lf 761885) (lf 9150548940839411433544) (lf 761885) (lf 761885)) (node (lf 8121032761) (lf 82464848576520) (lf 8121032761) (lf 8121032761))) (node (node (lf 15637749925) (lf 954873077803057219) (lf 8560172056890246201400) (lf 15637749925)) (node (lf 48933166964745) (lf 9372062974519473537064) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 16844980232) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 972878680487821320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 972859988789870606) (lf 13356032135)) (node (lf 134702591025317) (lf 7822176177757792567324) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 1116988373153480750) (lf 64327403610181) (lf 64327403610181)) (node (lf 130307833233580) (lf 1071941933532561430) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 963857191810515078) (lf 878307490923020316) (lf 1062930883168305172) (lf 963857191810515078)) (node (lf 864792845495992488) (lf 783713204097630238) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288969) (lf 7822320312737077985344) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260759) (lf 138001997496390) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414891845003001860) (lf 1116991674574110772) (lf 7305793448880598712356) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 810740299420041256) (lf 1581247) (lf 1581247)) (node (lf 6375989279) (lf 1144026463994773580) (lf 6375989279) (lf 6375989279)) (node (lf 9187586568371679461560) (lf 127550328258568) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11068532865973856059428) (lf 963882476215304259) (lf 8707836081472738623544) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 9371810775139363586092) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 101165472088076) (lf 7986864231) (lf 7986864231)) (node (lf 3359007) (lf 1098987168514752520) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9887797121271134789642) (lf 3318163) (lf 1044936275599491086) (lf 9887797121271134789642)) (node (lf 65424633159703) (lf 810733702350274588) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 9371846808334429126708) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773485231) (lf 1107975678689460260) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261056275651919880) (lf 1144021518205829148) (lf 8707601875600417259542) (lf 1261056275651919880)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 1117015867454570696) (lf 105560633098304) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775440087) (lf 138004547862608) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 56628003282983) (lf 1144014371850010678) (lf 8707836070477622345764) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 7527172394363048755240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 9150548947436481200212) (lf 827459) (lf 827459)) (node (lf 1040505) (lf 1107966880112607240) (lf 1040505) (lf 1040505))) (node (node (lf 61026049777679) (lf 13087146062) (lf 8781623064364780814404) (lf 61026049777679)) (node (lf 59928820162573) (lf 1008900882047959084) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 137999849668622) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457321) (lf 1099008059235991560) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 108856348885004) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 963886874261880899) (lf 972886377069412422) (lf 11142328850567594819598)) (node (lf 130305886871749) (lf 9372062976718496792620) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500738633) (lf 10402529294) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9961448981879698046982) (lf 3195235) (lf 1071964470836232206) (lf 9961448981879698046982)) (node (lf 93696104730989123407757334) (lf 7379562406379015110684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 1144013269854961716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139654017663150) (lf 91269867634726) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 253979) (lf 107212987547678) (lf 8560036930209727168534) (lf 253979)) (node (lf 2056371) (lf 900806792127774750) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 954868681635692608) (lf 680011) (lf 680011)) (node (lf 135805995245751) (lf 1130531064315183192) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811120685952352403462) (lf 918839882200670272) (lf 9076861023945032040484) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 900812291967615016) (lf 125908377247941) (lf 125908377247941)) (node (lf 942147) (lf 1144030862041284692) (lf 942147) (lf 942147)) (node (lf 8523817025) (lf 82468740972552) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 872488965) (lf 3506491) (lf 891802890870751244) (lf 872488965)) (node (lf 105564794618024) (lf 1144031964036055126) (lf 1108004263508508752) (lf 105564794618024)) (node (lf 100949364644900102929465358) (lf 7896071250339426730030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835670185) (lf 891797948303196180) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1946329093) (lf 3482023) (lf 6789077440436839301140) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 954848888547295260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 864791191529979958) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679251) (lf 101165472284728) (lf 7852679251) (lf 7852679251))) (node (node (lf 10551960982613777399822) (lf 954870334661230632) (lf 8781541974282720559126) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 954849989938020382) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 954873077803106376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147497) (lf 1130537662727225452) (lf 8121147497) (lf 8121147497))) (node (node (lf 31338833158153) (lf 1116998271643877440) (lf 1071947978161913894) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 7896161319033439420456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 90170355646472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 891803990382395400) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1044943972181000204) (lf 1543577607)) (node (lf 64324987297813) (lf 1144050655733727352) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078771784) (lf 1116988373153202222) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584194667) (lf 828747553654112278) (lf 7584194667) (lf 7584194667))) (node (node (lf 1237015) (lf 3416479) (lf 828743700665794580) (lf 1237015)) (node (lf 4362543145) (lf 756691606333358110) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348821) (lf 954863184077553718) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641074869) (lf 107762542051396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 303139) (lf 1008913530592428078) (lf 747687703466000420) (lf 303139)) (node (lf 12953575599) (lf 7084333443002902364200) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1117002666804641864) (lf 14832803997) (lf 14832803997)) (node (lf 136905775554745) (lf 5368807432) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154485291) (lf 109962102440008) (lf 7969885253729721565240) (lf 3154485291)) (node (lf 57730333745221) (lf 8264952087519248678956) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 129752774836232) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 891820483057057800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899282953) (lf 3359063) (lf 828752495148040206) (lf 4899282953)) (node (lf 9002857885867424759972) (lf 7527046286976412385308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 8264961099116549947444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1957999) (lf 1130538756467507222) (lf 1957999) (lf 1957999))) (node (node (lf 1543675913) (lf 954852741669879836) (lf 8781623037976501747732) (lf 1543675913)) (node (lf 499763) (lf 810734801861902366) (lf 499763) (lf 499763)) (node (lf 136903762043093) (lf 9371846814931498893376) (lf 136903762043093) (lf 136903762043093)) (node (lf 113039213253971786519593014) (lf 1062958374113345606) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 125905424130181) (lf 900819985864613942) (lf 9002893903664964468772) (lf 125905424130181)) (node (lf 581699) (lf 819747498674798632) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 117655261069390) (lf 17114587351) (lf 17114587351)) (node (lf 2056427) (lf 738671705165299720) (lf 2056427) (lf 2056427))) (node (node (lf 11611234469) (lf 1117004865827602499) (lf 8781713129760258621496) (lf 11611234469)) (node (lf 127557845983428) (lf 7822338316140471222316) (lf 127557845983428) (lf 127557845983428)) (node (lf 6912794663) (lf 10402529292) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 130849266335752) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 738671705165299724) (lf 1335429)) (node (lf 16040452263) (lf 116561319690324) (lf 8560262136579375169606) (lf 16040452263)) (node (lf 129756131049668) (lf 7084369475098456277038) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129453998121) (lf 138004279394318) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1204243) (lf 3211625) (lf 1071965570347876366) (lf 1204243)) (node (lf 105015777091735) (lf 7896071240443822080028) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254355) (lf 9371900851529957670964) (lf 65426915254355) (lf 65426915254355)) (node (lf 7584211053) (lf 1044926383417786406) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269899) (lf 1008893184392585246) (lf 828744800177422358) (lf 1269899)) (node (lf 9224227824150015983770) (lf 900806794409476126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 963875880890449984) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 1130534362850115672) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6715398561535624495238) (lf 954868679756505152) (lf 8560118003799113007142) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 7822338313941447966760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1117015860944175200) (lf 1990885) (lf 1990885)) (node (lf 991297) (lf 1071939182068416520) (lf 991297) (lf 991297)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1071946878649925644) (lf 1409392645)) (node (lf 12148170899) (lf 123158389456992) (lf 1108013059601662032) (lf 12148170899)) (node (lf 53331750412365) (lf 9371810776238875213870) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150634525732254580904) (lf 972862741596012564) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801187861) (lf 3277173) (lf 9002686729286012026900) (lf 46732801187861)) (node (lf 31339772813353) (lf 7896161312436369653788) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 8265042165009354391606) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 1044936279022436408) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459926) (lf 107213658914856) (lf 1107967979624726550) (lf 999903581552459926)) (node (lf 864795044384964764) (lf 9371909846634584522782) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 794717) (lf 1144024264971239496) (lf 794717) (lf 794717)) (node (lf 66528440295481) (lf 1099009161364930670) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10920940896786378424328) (lf 1144019869408149568) (lf 8781713119864653971494) (lf 10920940896786378424328)) (node (lf 48933166964805) (lf 963862686750916648) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 101165472088072) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 1062940778772611080) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 1062968266563715084) (lf 2617368583)) (node (lf 93091568025198314593222676) (lf 8264852999531353325596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 8265105211006091182126) (lf 16309199059) (lf 16309199059)) (node (lf 7584194605) (lf 1130512368188047382) (lf 7584194605) (lf 7584194605))) (node (node (lf 5838725143) (lf 3473791) (lf 9002839851673342902292) (lf 5838725143)) (node (lf 106115288719541) (lf 774706004842872862) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882121) (lf 9371909859828724056118) (lf 66526426882121) (lf 66526426882121)) (node (lf 1103514964915290292) (lf 1062957274601717828) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1400995) (lf 98966985883700) (lf 8781397866791225835556) (lf 1400995)) (node (lf 12819226783) (lf 783718701655769128) (lf 12819226783) (lf 12819226783)) (node (lf 6510338127) (lf 112157702864972) (lf 6510338127) (lf 6510338127)) (node (lf 136905641238745) (lf 90162369511432) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11611234443) (lf 1117002671837872200) (lf 9002902921859335503928) (lf 11611234443)) (node (lf 48933703852041) (lf 9150404810258172526636) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 134150821412872) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 1062957271447273480) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2885787659) (lf 3539287) (lf 1071946878649925646) (lf 2885787659)) (node (lf 9002857885867424645268) (lf 7084333436405832597532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 7822284277342989189172) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826572574767) (lf 1130512369127571492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972877321) (lf 1008913529384468508) (lf 9076843000750429503508) (lf 5972877321)) (node (lf 417835) (lf 8264961087021922041886) (lf 417835) (lf 417835)) (node (lf 123709622493385) (lf 8265060184905422045248) (lf 123709622493385) (lf 123709622493385)) (node (lf 113039213249465437307715638) (lf 1130537660177088582) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8412526040113757855906) (lf 963870386754863158) (lf 972867685371740196) (lf 8412526040113757855906)) (node (lf 1630403) (lf 864783492666884136) (lf 1630403) (lf 1630403)) (node (lf 6510288977) (lf 1117015860944044110) (lf 6510288977) (lf 6510288977)) (node (lf 8523800687) (lf 891794094777597960) (lf 8523800687) (lf 8523800687))) (node (node (lf 15906349229) (lf 116553870327875) (lf 7969885260326791331908) (lf 15906349229)) (node (lf 15772262603) (lf 94565516820524) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 138004279394316) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 1062968266563715080) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 828744798566531084) (lf 1335431)) (node (lf 11745468585) (lf 1144030862041055299) (lf 8781695123058330501190) (lf 11745468585)) (node (lf 44535523139655) (lf 8264961095818015064110) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807456308923179341512744) (lf 138005084798990) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3342697) (lf 135247849717774) (lf 10134659219)) (node (lf 100617327796375) (lf 9371810766343270563868) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 9371954894725486215220) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584211025) (lf 1071947981182058534) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606860) (lf 107212987826206) (lf 8781478923887937257494) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 8265060166213724373022) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 9150593972437638709312) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 1130533264412213352) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486322024707295297670) (lf 1008911876090232867) (lf 8560172046994641551398) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 9150503887250951602216) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 10401972232) (lf 1990887) (lf 1990887)) (node (lf 8121098337) (lf 891802890870751240) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 882806686598234124) (lf 4630683653)) (node (lf 16308920467) (lf 1144037459110920259) (lf 9003074076237361938520) (lf 16308920467)) (node (lf 62128917192783) (lf 9371846805035894243374) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449976939) (lf 1062934734143586324) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 3252619) (lf 8560027921910960783380) (lf 117110136348821)) (node (lf 66524816023607) (lf 1008892085954936860) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 8265060179407863906358) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131093) (lf 1130533261190987832) (lf 8121131093) (lf 8121131093))) (node (node (lf 1581215) (lf 1008900880973979692) (lf 8707908120375079010326) (lf 1581215)) (node (lf 4362592287) (lf 1116979577060458526) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 9371900862525073948744) (lf 6241820701) (lf 6241820701)) (node (lf 66528306077785) (lf 1130538762775740532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15637749927) (lf 918844280247222339) (lf 7305793459875714990136) (lf 15637749927)) (node (lf 57729796874311) (lf 9371954888128416448552) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 108862053597192) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 882806686598234120) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 1044916484389896206) (lf 4765048839)) (node (lf 103916265447589) (lf 7084306414808068325404) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1008901981559586862) (lf 1744981) (lf 1744981)) (node (lf 130307900154029) (lf 1130531059885998102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782210711) (lf 864776894657355804) (lf 891794095449096212) (lf 118209782210711)) (node (lf 136901614297257) (lf 783713201815928862) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288981) (lf 9372062982216054931510) (lf 6510288981) (lf 6510288981)) (node (lf 69827109511255) (lf 1130537660042870852) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88253503491431971867082756) (lf 1008905279020490804) (lf 8560118002699601379364) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 7527082322370501181480) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 963882477960216652) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521933528) (lf 108856348885000) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1417261) (lf 112163272900684) (lf 1062950674377605176) (lf 1417261)) (node (lf 119310502125765) (lf 8265006130714777223212) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 85222083428364) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 1044943972181000200) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9887652997285959254020) (lf 3473755) (lf 1044926379994693646) (lf 9887652997285959254020)) (node (lf 31339772698647) (lf 6715425576528734748700) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 9371810779537410097204) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438094895) (lf 1044925283906158628) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5973155861) (lf 1116978477548462108) (lf 6789140491931134230550) (lf 5973155861)) (node (lf 1548443) (lf 7527136360068471586846) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638600) (lf 954868679756595264) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204444672231) (lf 127553751547984) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 1098968476817162276) (lf 1368103)) (node (lf 46734412161093) (lf 864783494948585512) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 1144050653250650190) (lf 123709958095064) (lf 123709958095064)) (node (lf 1148555360443547838) (lf 1062930883167813640) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 61026049810471) (lf 123158389325902) (lf 1044942872669454404) (lf 61026049810471)) (node (lf 59928820162629) (lf 8265105209906579554348) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 138005084798988) (lf 16577781959) (lf 16577781959)) (node (lf 3260711) (lf 1071984262045827080) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1062931982679457804) (lf 1335443)) (node (lf 1581231) (lf 117658683834454) (lf 1044953867785797712) (lf 1581231)) (node (lf 43435743043599) (lf 7379562416274619760686) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835915977) (lf 738675560972320788) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 1071984262045827086) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 900805694897848348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 864791189248278582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161873) (lf 1130511270958104632) (lf 7584161873) (lf 7584161873))) (node (node (lf 34636696838159) (lf 1144001175226966046) (lf 891795194960723990) (lf 34636696838159)) (node (lf 499765) (lf 86868935426078) (lf 499765) (lf 499765)) (node (lf 2056403) (lf 9372062987713613070400) (lf 2056403) (lf 2056403)) (node (lf 8121147509) (lf 1130538761970434152) (lf 8121147509) (lf 8121147509))) (node (node (lf 57727112241189) (lf 105564055928896) (lf 8781541983078813581350) (lf 57727112241189)) (node (lf 98531217821735768159698950) (lf 1008898681950814248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 85222083428360) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 1062939679260966920) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 1107986671322202124) (lf 13221798021)) (node (lf 33538930286629) (lf 136352529055856) (lf 9076861061328427384936) (lf 33538930286629)) (node (lf 62128917192777) (lf 954858784151945262) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943819) (lf 1130537656821645332) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087519248530) (lf 3449251) (lf 8707610881700160389140) (lf 954862087519248530)) (node (lf 35737953542185) (lf 7084306415907579953182) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 1008906378532208694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641320661) (lf 1130537659237564472) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1843357) (lf 864786790463569966) (lf 9076870023447705403414) (lf 1843357)) (node (lf 4228243487) (lf 8264916056523206393896) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 9371909869724328706120) (lf 15101305045) (lf 15101305045)) (node (lf 8120901689) (lf 90162369495048) (lf 8120901689) (lf 8120901689))) (node (node (lf 128105521160357) (lf 954873085252239432) (lf 8707746009480191049784) (lf 128105521160357)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 118757658394632) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 1044936275599491080) (lf 3178765) (lf 3178765)))) (node (node (node (lf 108862792450183) (lf 3342673) (lf 1044917583901540366) (lf 108862792450183)) (node (lf 134702591025301) (lf 8264898035527627112476) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1144009971320356910) (lf 48933972254741) (lf 48933972254741)) (node (lf 1067481769849749676) (lf 1130534358420930582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870386419851410) (lf 900805692213452828) (lf 1071938082557263892) (lf 963870386419851410)) (node (lf 1116998273120780468) (lf 9150368773764572102686) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8120967257) (lf 7896107289032050409536) (lf 8120967257) (lf 8120967257)) (node (lf 69826975260727) (lf 972886381565771846) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414894044026257412) (lf 1144013272338382900) (lf 882795692287361060) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 9150395800859894513704) (lf 12953559225) (lf 12953559225)) (node (lf 8523603999) (lf 9372062994310682837068) (lf 8523603999) (lf 8523603999)) (node (lf 1121531562716496056) (lf 130849265795080) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11068532857727317475340) (lf 1008918473160097859) (lf 8781623057767711047736) (lf 11068532857727317475340)) (node (lf 1044953874296258756) (lf 7822320301741961707564) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927751) (lf 138001057775628) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 1107994367903711240) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9887797121271134789636) (lf 3375457) (lf 1062950674377408526) (lf 9887797121271134789636)) (node (lf 93694038668630720082395158) (lf 7084369465202851627036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 8265060178308352278580) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452463) (lf 828753601303609382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261056277933637652) (lf 810737553727979550) (lf 8781388851895389683734) (lf 1261056277933637652)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1116998268757852224) (lf 778333) (lf 778333)) (node (lf 136905775440055) (lf 138004682096720) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 56628540203047) (lf 1144014369366499382) (lf 9002983975657512042532) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 900812289685913640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 9371909876321398472788) (lf 827427) (lf 827427)) (node (lf 1040497) (lf 738672804676943880) (lf 1040497) (lf 1040497))) (node (node (lf 11142112669538808283150) (lf 136347495546947) (lf 9002983993249698086980) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 9150593961442522431532) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 101165472088078) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 1108015258624950280) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 1106053) (lf 3457327) (lf 5368823820) (lf 1106053)) (node (lf 11745452199) (lf 1008922877850550356) (lf 1044943972181082182) (lf 11745452199)) (node (lf 130306960629957) (lf 810743595673223214) (lf 130306960629957) (lf 130306960629957)) (node (lf 57731139051561) (lf 16844980238) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9961593097067773902854) (lf 3309923) (lf 108857020432398) (lf 9961593097067773902854)) (node (lf 101717107957927) (lf 7527136358968959959068) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 7896161325630509187124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654017630382) (lf 137999850012710) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1286299) (lf 954852741804097566) (lf 8707610882799672016918) (lf 1286299)) (node (lf 1400987) (lf 7822320294045380313118) (lf 1400987) (lf 1400987)) (node (lf 12765570287955020955674) (lf 9150539929242110165056) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140204310323415) (lf 1062968269717995608) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100617059377319) (lf 105558351306816) (lf 7305739406784581795878) (lf 100617059377319)) (node (lf 117111747289221) (lf 9150485872852442087464) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 1008923971792142422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523751489) (lf 972859988789870600) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 90165322481676) (lf 1409359877)) (node (lf 1466419) (lf 1144031961552699459) (lf 1062977062656868432) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 8265006131814288850990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020816129425608) (lf 1130512368053829652) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3557007381) (lf 3178869) (lf 675621313334919188) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 1008892084881047580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 9150449851752004452406) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 138001057972280) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 963877533915988008) (lf 972859988790345750) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 8265105202209998159902) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 963880277192065096) (lf 1810525) (lf 1810525)) (node (lf 8121147481) (lf 1108015258624950299) (lf 8121147481) (lf 8121147481))) (node (node (lf 57728185999397) (lf 1116998268757762112) (lf 8560262118987189125158) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 8265096200508301541416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 137999715434504) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 91264834125832) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 1071965570347876364) (lf 2617319431)) (node (lf 93089501971846011145191444) (lf 1144050657881211000) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078755400) (lf 1144009971320078382) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7315742797) (lf 1130504671606538262) (lf 7315742797) (lf 7315742797))) (node (node (lf 2080563219) (lf 3441021) (lf 7969822183543728963604) (lf 2080563219)) (node (lf 66524816023593) (lf 9150341752166807830558) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973401685) (lf 8265105215404137693238) (lf 5973401685) (lf 5973401685)) (node (lf 1117027414004498644) (lf 138001863278660) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 319523) (lf 95665028358190) (lf 7969741127546529169444) (lf 319523)) (node (lf 17114341567) (lf 783718699374067752) (lf 17114341567) (lf 17114341567)) (node (lf 14832738461) (lf 1144024264971518024) (lf 14832738461) (lf 14832738461)) (node (lf 136905775456473) (lf 118753161478152) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3154468875) (lf 109958679560259) (lf 8560181064089500958776) (lf 3154468875)) (node (lf 48933166948361) (lf 810742498443296812) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 138004547862536) (lf 15906676933) (lf 15906676933)) (node (lf 3211535) (lf 107757508788232) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152082650513412) (lf 3408215) (lf 891802890870751246) (lf 9740205152082650513412)) (node (lf 9002857885867424759956) (lf 8264916049926136627228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 819754095744565300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856929871) (lf 747687708499165220) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3825393685) (lf 954848888547205148) (lf 9002983966861419020308) (lf 3825393685)) (node (lf 499755) (lf 7084369466302363254814) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 918839882334961728) (lf 123709622509769) (lf 123709622509769)) (node (lf 113039213253971786519461942) (lf 1130533262130511942) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 99517413499013) (lf 918834384642531382) (lf 891802891542118436) (lf 99517413499013)) (node (lf 614467) (lf 9150404808059149271080) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 1117010363385823310) (lf 17114587295) (lf 17114587295)) (node (lf 958573) (lf 747678904554258440) (lf 958573) (lf 958573))) (node (node (lf 15906218155) (lf 1144026466477916236) (lf 9076861034940148318264) (lf 15906218155)) (node (lf 1663051) (lf 8265060173910305767468) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 16844980236) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 134148203872264) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 747678904554258444) (lf 1597573)) (node (lf 16040583343) (lf 1117009266760155220) (lf 8707836089169320017990) (lf 16040583343)) (node (lf 129757137707210) (lf 7379517380278345973806) (lf 129757137707210) (lf 129757137707210)) (node (lf 66527500509225) (lf 129752774836238) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1543675923) (lf 3228009) (lf 1107994367903711246) (lf 1543675923)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 963869283820683316) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946257) (lf 1130531060959739942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286173) (lf 1008913529518686238) (lf 7969822184643240591382) (lf 1286173)) (node (lf 1548349) (lf 9150485867354883948574) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 9150548936441364922432) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 1130537661385048152) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8486322024707362447522) (lf 954870336271843392) (lf 8707691956389057855526) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 7896125290236420390952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1144037459111051360) (lf 1876163) (lf 1876163)) (node (lf 925793) (lf 747687700647411720) (lf 925793) (lf 925793)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 891803990382395404) (lf 2483134469)) (node (lf 16308936883) (lf 1117015860944044099) (lf 1071986461069115472) (lf 16308936883)) (node (lf 62127843434573) (lf 900815588220796974) (lf 62127843434573) (lf 62127843434573)) (node (lf 1117020816129196200) (lf 1130522263658627092) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 99516339626131) (lf 3309941) (lf 6125057704176870785044) (lf 99516339626131)) (node (lf 3825655861) (lf 954848890426392604) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 900819988549009462) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 1130531062167699512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302685) (lf 1144006675268616232) (lf 8560262110191096102934) (lf 1302685)) (node (lf 1564735) (lf 1008893185466564638) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 7896161336625625464904) (lf 6510321693) (lf 6510321693)) (node (lf 66528440164409) (lf 1130537662861443182) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11342766245) (lf 1144019866924638272) (lf 9003074048749571244070) (lf 11342766245)) (node (lf 57729259987013) (lf 9150548923247225389096) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 138001057775624) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 1071947978161569800) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 1071984262045827084) (lf 4764852231)) (node (lf 101716973740197) (lf 711654510547943452) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 963865985285799982) (lf 14295916691) (lf 14295916691)) (node (lf 62129722466349) (lf 972862741730230294) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838921751) (lf 711654507528044572) (lf 7305793440084505690132) (lf 5838921751)) (node (lf 101717107974313) (lf 9150359766565317345310) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401673) (lf 1008906379606097974) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 1130533261996294212) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 954862087988478004) (lf 7305739405685070168100) (lf 1466531)) (node (lf 17114325167) (lf 9150368779262130241576) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 1117004865827618892) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238713) (lf 91262015356936) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15772000427) (lf 1144024264971190339) (lf 9076689898154307928120) (lf 15772000427)) (node (lf 57729796874249) (lf 7527136367765052981292) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 138005084798984) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 1098986069003108360) (lf 3424537) (lf 3424537)))) (node (node (node (lf 111062084173963) (lf 3359067) (lf 828753594659684366) (lf 111062084173963)) (node (lf 1499191) (lf 783712102304301084) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 8265006135112823734324) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856700463) (lf 90170356006948) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5973155863) (lf 89620667564060) (lf 9076861015148939018260) (lf 5973155863)) (node (lf 11584834534455200006170) (lf 819742001116659742) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 136904298930389) (lf 918839884616663104) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204444672243) (lf 1130538759688732742) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412490009117514285188) (lf 963870381587324982) (lf 1044925280483409956) (lf 8412490009117514285188)) (node (lf 1663171) (lf 7822284270745919422504) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1144037459110920270) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884494345342271550) (lf 81369229328392) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1062952877763674276) (lf 117653516173347) (lf 8560181070686570725444) (lf 1062952877763674276)) (node (lf 13758980235) (lf 1116987273641574444) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 129752774836236) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 1071975465952673800) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 82468740972556) (lf 1597575)) (node (lf 12953444525) (lf 1144030866671910996) (lf 9003056051943247773766) (lf 12953444525)) (node (lf 61028331806791) (lf 819750797209681966) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807751456828358694338600) (lf 138005219033102) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161191059) (lf 3195245) (lf 1044953867785797646) (lf 14161191059)) (node (lf 135801968418967) (lf 900805692616146972) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 1116991671688364084) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194665) (lf 1130534359494672422) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684861589) (lf 1116982328389730334) (lf 9002839852772854530070) (lf 12684861589)) (node (lf 532541) (lf 918821192918990878) (lf 532541) (lf 532541)) (node (lf 2056415) (lf 9371954901322555981888) (lf 2056415) (lf 2056415)) (node (lf 9372063017957162926262) (lf 1071984265065775208) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1384489) (lf 1008911880586788928) (lf 891803991053746214) (lf 1384489)) (node (lf 56630687899719) (lf 9371864816135868874792) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892547) (lf 16844423176) (lf 1892547) (lf 1892547)) (node (lf 8121098305) (lf 90165322481672) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 101160438923276) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 1144037463741677664) (lf 9076861052532334362712) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 918829986730311726) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 1130533258775068692) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 3277175) (lf 8781388850795878055956) (lf 117110136283269)) (node (lf 3825655849) (lf 1116978477548830748) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 918834387058524214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131061) (lf 1071957876786708536) (lf 8121131061) (lf 8121131061))) (node (node (lf 1843359) (lf 1008913530458210348) (lf 8781713111068560949270) (lf 1843359)) (node (lf 4228309039) (lf 1144001175227334686) (lf 4228309039) (lf 4228309039)) (node (lf 761933) (lf 8265105225299742343240) (lf 761933) (lf 761933)) (node (lf 66528306077753) (lf 939622408) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128105521160359) (lf 918844288233209928) (lf 882806687403638840) (lf 128105521160359)) (node (lf 44535120453641) (lf 1116985074618597416) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 138001997414408) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 891813885987192840) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 891795194289242126) (lf 11208417415)) (node (lf 103916265447573) (lf 7527028272577902870556) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 9150593962542034059310) (lf 48933972369477) (lf 48933972369477)) (node (lf 130307497500845) (lf 1062934734277804054) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145159) (lf 864780749122306076) (lf 972858889278717972) (lf 118209782145159)) (node (lf 136902151184565) (lf 7895990176750040891422) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973385289) (lf 7527172407557188288576) (lf 5973385289) (lf 5973385289)) (node (lf 69827109511223) (lf 1130538759554515012) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88255274414894044227608610) (lf 1008913530995081268) (lf 8707691955289546227748) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 7822230227550390878248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 1008918474234003532) (lf 6376054815) (lf 6376054815)) (node (lf 1121531563521933496) (lf 5368823816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 24741897609229) (lf 954875276826345507) (lf 1098979471933440056) (lf 24741897609229)) (node (lf 128106595147973) (lf 864785693971841068) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 137998641561612) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 1062958370958917640) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9887797112474035109892) (lf 3490139) (lf 1071947978161569806) (lf 9887797112474035109892)) (node (lf 65424767508519) (lf 7084360458003596869660) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 8265042163909842763828) (lf 134704738771093) (lf 134704738771093)) (node (lf 110620845065368920025317422) (lf 1062939682415673380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5973155849) (lf 1144003926019784732) (lf 738672807629848598) (lf 5973155849)) (node (lf 2056381) (lf 864777995108745246) (lf 2056381) (lf 2056381)) (node (lf 1117015867454570708) (lf 963875879145553984) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204444672215) (lf 138004279394384) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30239724216359) (lf 100066497790006) (lf 1107975676206120996) (lf 30239724216359)) (node (lf 46734412128261) (lf 9150449844055423057960) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 8265105231896812109908) (lf 843877) (lf 843877)) (node (lf 1148555359906676926) (lf 1071938082556772360) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 34637770711055) (lf 10939662414) (lf 8560262135479863541828) (lf 34637770711055)) (node (lf 44535388872717) (lf 963864885774172204) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 137998775795726) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 1099005860212703240) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1071939182068416524) (lf 1597587)) (node (lf 1417385) (lf 117660831318102) (lf 1062968266563715152) (lf 1417385)) (node (lf 61028197523471) (lf 7527136368864564609070) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835915945) (lf 747682760227078164) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 3285391) (lf 1108013059601661966) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9150485866255372320796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 7822284278442500816950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510992464) (lf 891813885987192859) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551816850382935736334) (lf 900827139132686376) (lf 7969885235038023893014) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 1116979577060179998) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 918844280381472840) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 1071986464089030764) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31338833174537) (lf 105560633008192) (lf 972868784883367974) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 92366493564968) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 137998641561608) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1071946878649925640) (lf 3187075) (lf 3187075)))) (node (node (node (lf 107763146588293) (lf 3211591) (lf 972885277557686284) (lf 107763146588293)) (node (lf 31339638464533) (lf 139648916504688) (lf 9076870068527682142312) (lf 31339638464533)) (node (lf 101553901350691461298487368) (lf 963865983540903982) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16040943787) (lf 1130538756333289492) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087049461892) (lf 3187075) (lf 9076545763175022510100) (lf 954862087049461892)) (node (lf 4362543157) (lf 756691604051656734) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 100063074959414) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641320629) (lf 1107986673805738040) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15101075613) (lf 95662746656814) (lf 6789149506826970382372) (lf 15101075613)) (node (lf 8523341871) (lf 774711502401011752) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 1008916275210747976) (lf 15101305037) (lf 15101305037)) (node (lf 66527500640313) (lf 91262015340552) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15637881001) (lf 963880277192015907) (lf 9002893914660080746552) (lf 15637881001)) (node (lf 48933703852101) (lf 783720900679024684) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 138003205521416) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 1062950674377408520) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2751537159) (lf 3391829) (lf 1071939182068416526) (lf 2751537159)) (node (lf 103915996881045) (lf 756690506821730332) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 9372062977818008420398) (lf 64327403610133) (lf 64327403610133)) (node (lf 130307833036972) (lf 1098963531296833558) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 963870385950048390) (lf 900827138327379996) (lf 1098959680724140052) (lf 963870385950048390)) (node (lf 1116994424628740264) (lf 9371729702649489375262) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8120901705) (lf 8265042170506912530496) (lf 8120901705) (lf 8120901705)) (node (lf 65428660084791) (lf 1130522267014070342) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99517413531813) (lf 1144013269854871604) (lf 7969876235535350530084) (lf 99517413531813)) (node (lf 1581245) (lf 7084369471799921393704) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 116555749425230) (lf 15101321431) (lf 15101321431)) (node (lf 1121530463204868280) (lf 134148203331592) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11068532865973856059404) (lf 1008918479804039244) (lf 9002983986652628320312) (lf 11068532865973856059404)) (node (lf 118760746303684) (lf 7896107278036934131756) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449927719) (lf 107762541953036) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 118753162035208) (lf 3440927) (lf 3440927)))) (node (node (node (lf 25840603750411) (lf 3408225) (lf 891820483057057806) (lf 25840603750411)) (node (lf 93696104730989123407855654) (lf 7379517370382741323804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 918833287546896436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654017663206) (lf 1130504672680280102) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1261056277933637640) (lf 819744752982736926) (lf 6789149499130388987926) (lf 1261056277933637640)) (node (lf 2056383) (lf 864777997390446622) (lf 2056383) (lf 2056383)) (node (lf 761939) (lf 1144019866924728384) (lf 761939) (lf 761939)) (node (lf 136905775308983) (lf 138005084799056) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88858040197222780681601030) (lf 900825483422728227) (lf 8707908128071660404772) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 7822320299542938452008) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 1008922872280514644) (lf 942183) (lf 942183)) (node (lf 1040481) (lf 747680004065902600) (lf 1040481) (lf 1040481))) (node (node (lf 11142328850567594852390) (lf 139646433083459) (lf 8781713136357328388164) (lf 11142328850567594852390)) (node (lf 100344827939109294114947140) (lf 9371954890327439704108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243881) (lf 138001057775630) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391789) (lf 1099009158747635720) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p34043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee49d0887b04de1fdc0c153b380ce0394011802b275f42cc8ae847506d617049d2c3db071d02062f2814700920d9425793a50526037c04680952166009c03392f90f6a1ee4460887b0f421fdc0028181010241a29d2c5e5028e01249d7826f03064e943f753afa2a212bc07880df012a42ca9d5d3af27554ec62f6939ea75f45b49d4939d0e7a454438d8293037e4dda9d0c5e927414eb61b281470bca060c1cd826f09161c529d5d39b27521d242f493aaa74317940a383650f6a1eec3dc88c1104e21ec44288450fee0e6c0c0848b03e24e8438a53ab837e2e1c1ef85c10c514ea68b3916d009245dc9ca93a7907a4e9645f87b326dd4e8e421937503014e862cd86a10d06161c31a9172a73f4ae49cec0ed21ed4e6e8b6939981ee45429cbc1b503254e561b285e1091e0e6a9c9c5dd271a45ca9c8c02b271f0dec1fe9026a71b0834959538b841a06429c4c6a30dd14e1e39c8616a6bb4d743fc5385800e005c2e5938388e60e3a9c0d37926ff1cc48ba537d8bde1cc49bdd33f22e94de6003801308ee097405f537786c20b829bac87b0fed4dce28a8408a6e31c948bb536fa6b2019a9b6c5a90c2d4dae2f787190b361a22338d2e71115199e33386710ce631729b4c3630b6e116c1be5367904e211498684bf883e41a225ec4bd0a2612fa93fc05b24fd4d9622584baa6c71a9c2e585a4a6c3010c834524b86d6492a9afc27b26814d7641388950c254d6e1d483d50c2e16b48ae53598052009481353578bc2125c1cd535582564c92152c87b0f710a8e15182f905494d4e2df874d0c594d462df874f0c594d3e025806b00094b760a292dca683051c9a0534d828e09dc0d0818325fa18629a5c7f3269322d43e45347895a0e929a2c00b000e03629a1c00701b54d062ec805103054cfe35387450e294cf61b6839e84db1bdc37c80dc84d309b41798268a4eb016c93a533b89560e7a459c5870dc6221446088b2a6731e4c3c08bb481c3143c284834b0ee90376070801301b94cde37c8478a66b17542d586a30c22222c45f88b10dc94cce16582c518e5198e04a80b88cbf198c2c5865ea66314fc2094801914a2002997c5d70c2d4cb60e28202a657173c0b9532988e21492993c6370d014c9604a80daa647209c44a53218b8e18c298fc095017d1c5e05a82668e271c4c2ca8716a63b17dc0ca4819917a206298dc44d0d5d22a646088a8a63305340e68020a62f37343908dbca5f3012497c531584ee060a989c1f10d054c4600a85a4a61f1794986c36507314c2e1b28055073522b644f88aca61308ac1865307807602ea982c14b0be61692981c6870f654c0603387e98fd24bfe46087b4a5fb1a1c445485b90f6216a97dd2e710a94be61b2839925ef019c41e88bf0f654bd61e783b51b6d231e4638861917a2182979c5a50ec61aac29252f186ca051c3f7883d03061b641cd52ef828a00bc2d7815ca5db0f6c31352eb8bce18a2974c36306f54b9e45f883ca5cb1444291840a82b305140ac52e386c616b41e0837aa5c31f043f552df83ce0c3296ec23f0b5e00cc0ad52db8b5a0f1430b52d9812a02ea3bbc56706a21dda96bc54306fe102a96ac7610aca1c2c3ba52d3820a0ce40658122a5a3041419e808302494b3e3b086ef0ee94b363b083470eed127624e92cb8f5a1f7a964d2c71b1a1dec6c752c78efa1e246c852c5a58a345c3be8d12a58b1e443c08d8e817b02f400580c2a58700ec1c547a3800a1e8c3d052bf80b24afa960c7610dde1dd428986ae8f9f22f43e752bf86da12d42fa83a6a57b0d3c3bc52bb8b820e2295cc14b051e06dc0c952b78b5e056295ac14b03660a3c0c9447986961dca237c46f08f21492959c14b0bda06d40c852b18ba61a4430c52af8dd215e430b52ad8a86103a955c6c50eb54aa6115829ea54f00ec952c47d017d4a8e04a80de8ef31d843bc52a186d6052401e8020a53f112c292529d8b8e101c1c847a98f5222ba708ce131c22149294dd29511194a662e7803d07194a5e43d8838a52b23043f452938bd64a1a037c10d00dd082e105820706190fc61f8852487430db41d0528786da0e8a93fc36d250d1f6e93f87da8847108c948c7af0fc14a3e2b2928d8ec21dda945c6370cfd4a263b081950be617dc3bc52878bf20e8a942c5f703254a0e0a58194a503025406c527f919621f293ec36d074d49ee1b685f9074d49e60a585f903291f0645a87c0909b232c4264899916a2262409c53f08151ec63d88812a4ef230441952758bf2064a939c899116a20d2432c8cb10c921463e9887e8f5f1ebc42847ff918a1ffa3d6c7ad10d149c641c887b0fd949be31283e4a4db204445e87d48ee71d843b9526b9066230444646318c6e196a317c62f0b1218c2934c5890b1619fa933c5ef0e21499605b83870911498e0a6814f06194936198924ca4c320ac3e9c8c50fa5497e415880f918a203a92ec36f06e2149292dc4490939059e0b381eea4b30db42f8925780b20e8a92ac64d03bd494e115925183960c9c186524f820614ec0894c0f86660cc4607524d84520a02925c5cb071d220e3f38687917e1fba342c6850b261a1a405c7b110151e7e3cf88830b0d233610188cd100f229440348039196200a924c44b0905230e46288c2a48f20a4922c8cb0fb51f8e44087e29a9f353c6ac842d1ae1353e21a843b1a9d) (ReplayFast.packedGroup 6 0x1db437148af9ce239bc1b1802b26d2116c076883921ee21ec44388af0b0e1aec31982390cb607b40f3836105b60a24146830ca7af04ac33392df277245449d8914522ee178c023874f22ea1a8c3a9916d0e364a2e9ca848f108621ec45c928b0dc54ec63a993b122d94ee696f91770b7a065c0cf9145029617b40c9826f0c5641a402192ff271a45cc2ed871b07b21d348b3917506ca4ee41cc876d0d46210c9ec86e4a5bf1d1c3a4939a8ccf04ac2de81970cce4ae62f586288ccf04ac95c9177032e459c02485e12786164c2f685e7228a45cc0cf91510cce45b49ca884310f61fdc9bb814704de4f5a333c197033e45449bb862f07b645749d0814722ee178402483650b7a39c4737826f0cce07c41a481850fe21fe44608827106621141bd935707e643dc32e828903da4b7a333d17322ee11e43b6826f028e178402483650cce4f7441c883110f622fc3fb883d030a4c3c1cd866f0da6364a9eec37b07e619629edc0e521ed199e0a385e106ca19641f9837b107220c443d88bf110e20f42c38667261d1bb62f0836526ae125c42186ed27b321ec45c53c38b7a4e3e0cb8628a57316f40cb88b18bd218a2339c14b032504ae8b8812b257245140cf86728f531ea441c4677917e22c225fc0eb21ed04ae09585eb22e2065c25f88b322ba00ac33b92b9228a011c9c7819f22a2065c9bb538fa2ee178c0a3836322da09bc314858b0b7e45d439086a326d220e443d88870fee22e42c381850dca18d40f8876b0d0245ca95cc12b097e4f0a33bc19722da19dc8a2819f22a203b487b829326ed19de2f58197029619dc0c948b38bd60f5c2e0862c8cef45b41489398897f4eac095d17122ce0d9425f871b025617442f685e70bd245148b99177028e067c31a91510ea61d3c8b69175091e1db435188b2825704ac8b680f70ce745443a792b8825701241b281970e8e1d4c8bb91510bc2067c8a2814b03224e340f893b922e60e6431a812a897f459c0249171032e19cc8a88677228a4e3c9bb85e722e617940a3826f097e210c43d87f727af06149eac1fb20d14ef623986c6897f179c8b984bf261d4e7e23e825d0d954e3e0cb91710cee45142f2938f22da4ddc024826f01da03cc87b90b305260d848bb82e3272a123c12e884322ea21ec39086a311721ba29c7d37722e24e8433b91450bca051c024836504de4e7c8bb86290b1617042df915d22ea1a8c9c7883910f6221c3fb8587030a18d49de538f86ca4e3c8b853bda62645ca9cfc29321ee0394859836105c6097495cc76722e919de0248365029617b495c819321ee0a448bb9357107e23044198677114303b48b6467786ca4e8407290b3275e4e3c8ae85c10e7919ce8b3804906ca065c0cf9145029617b40c8938d277207c48b986350bba0e64095c84310f622843468676810345bc73880810ce617ac9d5916d27aa4ef48a8874922ee4e7c8a28147008e178c9b787b910f61fdc0c1818101da03cc13781f121ee42cc940812902561dd483481fb264f4c9c8b9539f8bd64e7a9ead3bd27a745449e8c5eb0b7a4f3e0df8628a79b051c02393158bc64c529e5c3d70c4d4f2614881928e670d8c015837c8ce745bc8b38733228a19cc442916d27521d249cc53a58c6e1a0a442c04927421d1c3a9806722ee45443dc827710f61fdc9db4673a2ce4d642f2814700920d9403392f90f6a1eec3dc88c1104e21ec44288450fee0e6c9db818103e24e948bb86df0b0e18cc3399173278f179c34153a58bca051c0c081f106ca4f22399c08122de17b49d2873322a21d4c95c939d22d91cce97f85ed02961ccc8b3804927421d1c3a6806722ee45d43dd85e10d464e5e41388bb25164e5c372528b8ed61db49459172a74b45bc04085ed0b7a4f1239ec36b27491a2635386888e67459c39991510e7a45149ac85e5028e01249e3818103e21c6c1b2806725f21ed43dd87b31182209c45f8885108a4bc48bb93c98bd24eb42cd86a10b0e19cc3419172a78f01241b287f90fde209c45f88450f660e6c03384d127674e848b6473d80920d940a585ed257206dc87b8193052245dc9ab8727107a45b445f87b327651cce38d80490e7a45b49d080670f761ee43d9882710f622fc42287f7278e45142f292f122ee17a439993aca72f09bc9cb53c78b7a1c6c2f693c5836a18a29c8c715053643da040d16f22e202049e29145008e4dbc3da88c110664a4c1eb9390a78b4eac9e1d16d0bd64ef49cf9150a7831f4c3ee53bf8bd60db41d2871507ae1a9c8ae93bb22e94ef69d592ff81ee45b21d1c3d707451bae97f88328dcf1bac2bf86e6a77700ac9b45391a2ba0d8c9c853ab8bd64e4e1b683d9074502068b8916f22ce4eac8b780492742019c3dc887b0fee020413793b7228a4e4c024916f2742019c3dc887b0fee020413793b7228a4be49dcd38d097e45ca9d2c03b27491a26365845508e61a229dbc1470bca060a9dac5ed25711cce353873322e94ebe22a84750d130df48ae4081810245142f6814b272d020602493a100ce1ee443d87f70f76209c4228365028e1794040917726ae060c87b826f0d114e86011802b004e4eba344d1770bca051c1b28e710f6a1eec3dc88c1104e21ec44288450fee0e6c0c1818109161b7c0f880dd0b0e18cc31a91730bce1a241a885670ee902062f2814700921d1c04090f72766)) (q (ReplayFast.packedGroup 6 0x18521a2d3230f7502061a28081075245bc2f5836d24ae3e5c40e916f110a45bc04083a927ca18ba96fc05925bd4f968b781bf1039495e92b90f6a7c70db402c84b507494f5e2a18482912f11f41c7481da2a23e5c1a2881d00b212fa40ec34501020ea4949916e8af7230444b4345a2ce02048b78345103a1d4c2bd53b98eda32129d0c5b708c21aea1a2c81d22de02041d48344913b22d444e481da2ce020440e857b8af645b240ecf9722ce02048b783b122ba083c40e537788e613e2107c5c1041d20768a8873d81e242ca2bdc3bb1f2d083e23a873c81af232c40e82ee810345bc04080d700b243dc7cb820f0af622163a988a08af7083c7cb805921ee22841ec8345837e18ba107cf9700b24f5a095c5eb0af5035e8b78081110a459c7388e6f1f2e0d148a285e501ae1c6c3a987490e9e45b48bb91750746123c351884310f622e437486e304de1dac3b691730bce06fc07990b306c20b6c12882570256083c976c209061904ae34082250c7e18dc0f740d7a2de02048b38345228a17947cb888500824ee40df80d722da4bb40798843216621ec1b088b905c60b849bb825d04de45dc8ba848f0d461c8437440d7a2de3e5c9d08081110a0d148a291670bca4ee40df9069028e0d9402080071ce239bc1b082e305c208ac137828d01ae04ac12b830d27c606143f888c110664f4c27b813d25b14f8e8b781f103f645cc2f393e18c7e1a0a095c5e5028e0d9485993e1030a1fc43fc88c1104e20cc42293d122e6179c31485a70b824574095837ca7c307c40fd91730bce18a411285bf27bf0c9c13552eda2da459c9ca91770bd24bb29ecc0cf07354ef6353870ea7730d1402e412b8b8216fc095915c868b3e5c02b90f7068a228297fc41f27724f421a2d06900ae43dc44281b70bda459c02080150ea60394859937925fe0d148ba836504de0a448bb85e126ae1a8c9de43459ce239bc16f82e1031e094412b834503e20c341089173083e4f4442088b50f924e4e044806b204d4bfe0db85ed0916125c8bb82910e2a16343144885a2a2459c7cb92ff22a2010400393d700ae45140cf888501e242cc2f2819f028e4e841b2806727261ed43dc9177118221ec25788330fee4f4c9db92d909ee09bc09980dca7af12fc8a853d3a72e4eba9e8c5dd083e4c329e7c59b0d0502060408f96a797052c93a4489a6960222242c4850a1612229b3c05526cd4f163d486baa7871bfc25e53bf86d60e3a9dec84310f622e438e86e8a77302249a48840a767162c34153b18a36145425b457d8afa15dc9d6c27503054eae42193d90dd14e5e23a8477272e45729d4c25705c54e6e257829301b94dde14982e0a6eb095c128830ca6cf4e542d89314a64f39c43bb8712a62b051c98a46e78eda1b9a978c6350ca54bb6314862f0b820f7a96fc5eb06da0f649a352b98b2e1664010528b85120c32393c36504f64d5c9db85b1a6ea210a2bdc5c1279504ae2309174810345bc04085770af2169c09585b10e361c9c8bb857b22e24ee48a887530e9e4ec48b69175228a16dc023915d251617ac2f3916722e64e54247876d264d4a2e02381970c560f5c94591668af715ec2d84727a5be16c609581970b4e4ae4978812b25da45140cf9151032e459c2d893c30bce45cc0cb819f22a2011c9bb857d0aee09bc9ea818526ce1fe22d8d177008e169c2bc857722e216c42d9917522ba18a42ca93bd22da4e54247884310f622e4393826f26ed1c9e8b687270dd14c9e42193d90dc54bc609581970b4e22c2976c12b032e169c333c5ed0c5104ae2be85790aee04ac38d866722e24bb48bb92f1228a011c9c991510ea61d3c9d4917506da17ac9b785b70f761ee48ae882710f60f5c45d87f7074a060424581f10dc61dac3b69326a727011c13b81830fde22fc3d9806701ee4eca978c12b25e24ec48a852f18bda4bc48b3939325fd4e5e2db9174a723101429252f1a5fe01242f6814b25da45dc333917102561c6c2bc85772742019c9cb87baa5db4b7c09548af8dde1692333c12b0af716c48ba874d0e9e4e6a1d1c049272904ae2be8577025615ec333917707464514023936f0f7221ec3fb818304ee4f4a333c577025615ec9d5916d0afa0e8c8a2804726de1ed43dc88c110f620cc3fb818304de4f449df9151096a12fa1d1c57b0bd60e8a2bdc57d0aee459c024857b0bda179c2f4914522e645dc9d493a125f2019c3dc87b310f622fc3fb92f1276e060413b866f22a206fc5db457ba2ce15ec9d491770092169c9d080670f7221ec3fb83a3228a4edc13b86668af7459c2d3857b0ccf4f3c8a8457ba5fe01242d393a100ce1eec3dc882710f621143fb83a3228a4eb435391750b6e4bb48ae43a38b4e4f12095d1710b6645741b5812b0bd60e8a095d1710b6645742d891750b4e459c09585950bd24ef49d4412b809245c42d9915d0b6245d42bd8577025645b49b787bb104e21149ca91770d4e15ec2bb87bb0f72209c43d88450fee0e6c9d6848b09224e448a2412b80924e841ed847300ce1eec41388450736122c27c4081a2de02040cb812b0b7a199c38d92df22ee4ee48a887530e9e45b48ba86a3276245140a385e3115e45749eb91670bd64f761eb862aa7af04ac33392df22ee4ee48a893b1228a178c023874f22ea1a8c3a9916d0e364e5424793d71086179c43d91731172) (ReplayFast.packedGroup 6 0x6cc9f741958fde0fc41d38f97052620e485992a30082016402b9167228a06549b7483980d245b40798f968fdf13dc87b4669a4c20d5a27bc06922da03b47cb43f180d24ff48b643a780d245b49cc8f96873311ec9944195828e02042eb83650f761ee4413887b108a22543fb839926da18640c0917103e25002034cf9701020654034848b095612b48bb90f7008a03ac8a883f1097e50241d344bf84de09ec8a281b327950fc60408069032a12ac9b843a78baa4aba034c1951f2e0e9c034804727e206cc8a24069874e06547cb808100d243dc25f84f707e245dc2ea866927c91aae0a381fb030119a602c8081254609bc1479145028e060c3fc8827112a185c9ad85ab272e45d43a884f887e313dc0ca806921ee01641d38f97010217d4149933f256a4a8c8ba9145216616ac2ec80270c2e49ac1f844f781024dc438d806921ee0e9c738939b05261c4c9be8776897f065403490f700b20e9c1b68f9701021ed43dd87b9107a2304413887b228a20cc44a87f7028e17640c1826f2546037c859800b004e0fc48bb93f30c2e4d6c2d385ab0b5a45d49c1915c87e3016495190b3010217d49f1933f07aa45d48ae85ab08c203261b1837c80d30e9c0ca808122de45142ec806922ee4d7c3fc8827112a032430b935b0b5616b48ba915d06f71d449bb40c9a7b201a68b791451f2e0e9c0ca874b01ca42cc25f806922ba0f549fa406981ca42cc2fa80810bb2051c1b68e711cde0d8c2d6802b0c2e223444588c1117e20cc3d087ef06f64ebc9a083f309ee09bc06485730ae21c54002859b0d5601a41f844bf8bea02042ec925707aa45741b185ad005612fc30a888b117e1fbc9a0873104de4dea25fc74b010217640a384bf107221ec44387f703024d04137871526fa1a848b986690b0d12fe3a580810e6245d412e84bea4af0db40409381074945be7cb83a7032a0db47388e6f0296016c2fc81b3074a49d40c883d501ca0a44143820b22ba42cc8bb802b022e495c12b80bc907b1eec4138895074e06541b680810296016c2fc81b3074a49d40c883d5052208348ae917722e616b42ea86e58d2218521d3cf9726c245441d3936f1f2d0e9e7cb9361032a0db404087bb0f72209c43d88950fee0e9c02c86e522ee1754396931526b645142fc83a48dcb02042fa93e327da4d6c2e985d922e64c9c8a24689828e060a1d3c7b910f61fdc3dd8827112a06541b6808121ee4fb42b1914500b617e41d383a522ee17549ad4563828e17649d643a7874e065225fc0810d12171434b9170832b3e5c040916706ca175c02484bf22ce50143729145028e4ffc8b3819522de43dc41e91771f2e012404085d706ca17f473887bb0f72209c43d8845112a1fdc1cc93e90c32060c0c0917504de07c43378751274e03748b985630d0a0d443ba46e5a7fe459c0ca916f21ee20f48bb8f97009206cc02b86e4a7ff20f49ecd3f322ed4e9e27d84f708e60f829d1c1b3051e0b828b7c83d22ee459c0ca8f9700920d94040872726ae125c8a28843036621ec44993e922ea1d443928bae907b459c0ca8f97009202042eb874b107a0a4c8b785ef26fa1c5499f859b22ea16ac997888b117e1fbc993914526ff051c9898180a64f083498e516f832a4e6c3a58293264d22ee0a393d103f64e8a41ed167032a1d2c7cb80490102175c1b285fd21ee22ec8a2937f01ca42cc8b783e1273e45d42d5932f111622fc3f7883d27b24d029bfd167032a43dc3a58f97010217f407290b322de4dfc1f0537da6fa020245dc74b1ce239bc0a581b3052217dc38a818f0d5a082c1ae82e0832b3e5c024808122a206548a293a721ee22ec257848b22ee1cb413b93fe917706548a291511f2e0124a0287b9117621ec8bb87f7262950167cb804926dd22ee0a380810bae0d943dd87b9104e21ec42288950fee0e640c1818104de07c445d936d0c3245c4a00c66f22e64f9e2f793a4917750042f791730cde4f9a0cacf97009202042eb8365097e06548a88f9700920204a0590f700ae501c8bb872d0dcb50240a580810bae0d94422889511760e64a01932f0c3206440c685790be609bca0286e4a81745449d3c0eb1f2d12fe24593a70735065604085fd038245447cb8049097e0654a04c8270f764dbaa03c0810bee0a6c98e9401041a500c8b9884310f6224c958419580ae052c04085d706ca211444a88bb0732500c98e91770e5a4cbc9b686190af245c4a0381950be61a448b9540784de062437293a5280b19ac8b9531d80ae052c14d931c897f454425f8f96a807083483493d122e55006040871b0e6e1c543539174a7ff17640a381830ff2209c957c89511764aba9ced3ef27394ff639c8080a7f716ac39a932ea54f4b6c30b915d0b5645d412e92a6a7df052c9f743a78bea0db41d353f98a7a15d29fbc05907494fd623a84f8a7e3011c9f8814b22890e9e02d83a690d3141c43488bd10e54fce3928080a7e3011c022914521ee4fbe1479274a7db1cec04053e5a7ca42ca9f5c5ab0e624cba9f4c5ab0e3e4cba9bfd37f273f1a9c2e5939ea79317dc9e453e781021cec30c53e5804e019a991c89310f61ee4033527b80b649ea92bc0810baa0f548ae8363075211dc9e9917510721c7c43d889326b545be04083bd06ca13e422a8475272e11dc8ae91750e6200ac1be8885a4d64cba40ec7bb2646))) (q (q (ReplayFast.packedGroup 6 0x48e0828122824304140904185828e06120bfc14702fd0e6e1b2839a8303051c0c0439d86ca0e723f2c82f0fc91f6641787d88f57209c3d547c5904e1f123ddc8270f751e9e43d87a6908721ec42147c390f61f0a425c8a51095211e45288468ff722943fd4093917a024a408c8bd1021208646288208f4b23143d24849918a2122411c8cb10452056465881490e7227c45b4859916a21623dfc8c10f7d1e7645f879c8b0f22242c34871910e161a283c8790a0d21be4398506904b21d4283482390de141a410c8710a0d0bbe41282ee903f208417747cb90460bba3d2c81f05dd024e3e58092800b1e94002479d8f3a00123d3c7a700091eae3d58004a0d3166c32d50278bca015420c930c9f2f17c499e4e71809e4f42737c055276d0e8e1dd83a29a7705249954b098ec64c6a4dfc055261d22e62ad92d09143069c96e489786d64b0a448c36b25751abe02b92b4813b042c04e41d38ec61aba0a6c14d03a51dc63b087708eeb1d843ba4191829606420c7c14b031d0466083811882e705240b94171829205c20b6c14902d905be0a4816e831b052c0c6438b86d60e2a1c8c36b072119063b28640874b0db41d24237829e08da229c37108a505ae0a4816a825b0424096438d86d60e321c4c36b0711022e02b808a910317d49f1487780ae4ed242fc34b25a91dde3b087769073016c93c483386d64a623fcc30105f60a7a0c1c44b096d030e2ec81470186060a3f7c68b0c21158e28382ef0ac621da3e4c71f27111ee603580888f4317c494346e78c6e1962371c34924a5158e4408824873f209c3fc438f8342158a148d2fd0c29064e2b292bc822f0684396931501874bf430b408b82960a6c94240818ce21852034c0811f2e01a40cb81ab22a2022c02493f122cd022e0408f9700d2068c8a281ab22a2065c04593ef21ee22847cb808100d206ac8a88e6f1ce2065c0d191450116016c2fc84b106ba4fbc87b836d01ca42cc08b8257017a0b8c27284f10749022e0408f9700d2068c8a2814b035645440cb916706ca175c1de80c309160e6c42088b50f920e3c859819322da03b487b828f00ae4ad4940818d0be6046c0f8917320d2107c04541939f2e020403481ab22a20e3c85991670bae0d941de80c309160e6c421887b1172224c0d19145032e0d84148917727e6064c9bc91750b561a8c308877d0dc5064e7cb808100d2068c8a291670bae0d941de80c309160e6c42088b50f92210c43d88b920d20e7c0f8820d032645ca1cfcf97010201a40d59151032e068c8a28361052245dc9f9814b032206342f9826f0dce45ca1c7cf970102459c2eb8365077a030c245839b108222d43e48069034645140a581ab22a2065c1c790f7051e015c95a818d0be607c48b990690327107c9c940c381023e5c8b383bd00d2068c8a2814b035645440cb80c3051e015c0c9818d0be6500c8b990691082107c45a87c901023e5c03481a3228a065c02b814b03564544147818d20d207c406e811b0115030e7cb90f7114202047cb8069034645141cf9069000e004c87b838f2166459c1de8365035645440cb8e711cde018c1b0829122ee4d5c41f88c110661efc9e980bf0176030c128810f0416089481381d500d601d2148c2910e960b8227bc14b052217dc0c7439fa1ee3e5c45080811f2e01a40d191451cde39c40cb81ab22a20e3c859916706ca0ef41be917726ae20fc460883300c64f4c2fe84970f420e7c1f0803b018612c42f99173108222d43e4902720d2107c03589ef000a12fe06380868963052c0c98191050e082a061c257022e030a1cfc9bf09ea04dc83490271612031c9a7438f81ca3e5a1bec14b279101a67cb808100d20ea41e483bd07a245748b3916d06d60df40208047008a451487b85f9268d0df67cb808100d20f248ae836b07a245b41de916707520df4258847500760e3c2d385910b12171c2e5917122ea0e7c24584ab095a45dc87b85d5097e1c7c35186e9116e227c3fa88912682184c8a2868b0366016c9c5917289630df47cb808100d20f248ae836b07a245b41de9167075212c42568059107a0e948a285d10bea17c48bb917309ee1fe4413889506f645d42d5871f0e7b1a4430944f786d601641d285f122e6051c2e893d5030112c67cb93db21650fc62fa933a86fb3e5c0408069079245741b583d122da0ef48b383a906fa11d401d838f0b12502c87b84ad27ed0e9e02d928686fb454439e8f96832b231442f40699f2e0e9c8a2804701020e9c8a285d906fa0db40ca806922da3e5c9fe8839216613dc87b84b109661fbc8ae87b907e11fbe04092db0f73224c43d87b926dd0e9e1be83a700d245b47cb81b327390df61d38195091601a48b68f97010217f48b383e306ca175c024839b107e210c460887b1066224c9fd80f322ea42cc1be932f25b6169c8ae836b0076225a1bec0f32166020438d872b22ee4e7c8ae85ad005613641be43f1807602047388e6f0c2e4db42d385ab22e245d423e8391253a4e420cac06922da3e5c04083a707e21fbc0ca91770baa45bc04a8d3b00b220f4951914504de051c02381830ff2209c44a92a69a7745bc040819522ee17543f783f1074e01a48b68f970bfa459c1f18049272a123c42189c11a762e0443d82d511264a8c96d861727f6001c8ae85a7112e45d28b7cf9700d245b407990b2907b) (ReplayFast.packedGroup 6 0x177c9c983a9214201ac0fd81810fe64d24044841f01d6486c89c93e580b24a4a9f1c5bb25d14ede2ef8025276d4e4e9208075036a46c47fe9053004a017c9de90a080eb414c02f92411ffa48c403a9237079a4f8c02f93e5272617049ed407580be4f949c98ffd041e43bc03a88b3274f03c48f353538b72056a03ac05f27ca4e4c10790ef246217048298ffd00ea461401293a7243617ac9d6935323ce09a411f8b52a72748c48298ffd240610341e19392a7cb01d48c2923107523ff4829802527a2017c92080670f6a49dc9f493e524054fa62dd917680eb01d491853b58cde060203ac0752406414c02f924107ee103434a8b9280eb01d42e1905300be49047fe93b5246218ac9f2c3d727c7486c9e9c5dd09614ed603a93d100be49042f585ed243646c445290a0896300942584075a7a607940f485c302923ff41d488b3276a48dc25f920306d600f4107883302e24efc2398267045e19042d285eb00e919061f68640a7b717ac31553d984560a829e9c5c302de00e4877803d240605b47fe9053004a4f4402f93d323ce22cc12d92430b6e118406493d590761eec03353d3a1de03c47fe44bf897e3ff29e8cffd2793010c85053518bd60f5c9a853bd8bbe011c9dbc1fb00ce4c0c0c053a780be49047fe937b8bba12c620b92f880bf490402f937b247a4e9c2589052a74f001c00580091ffa4e9c0cb8ffd254222cc8c281a523cd4ebe1e3923689634dec91e8023000e065c7fe84b12362066c0cf918523ce00f401c920321de4ea490d9231082e0fdc4df80f3107e48dc93b83610ea60de4171846104b6490a9d6c5eb0ea60f6431653a99ffa0394079913925be48da258cffd256642840f8804300d64bfc90d85ed1ffa3cac79493ad227203ac07280ed23ce43bc91b84b106c21d4c9d453ad9ffa21dc96f91e701ee48da9bdc007032e3ff40d181ab035246c48f39185007a00e490190ef20a60f249bd921b00924eb489c828f031a07c4850806b25fd4eb60728ffca6f73ff40d591e7034646c40cb93ef01ca44e202fc19724823ff47958f2920a6017c9d7918526f648f40d181ab077a46c48f393ad24354dee9d79185032e3ff47958f29276e479c0cf91b126f6016c03a53b7832e22ce7fe93b5246e1d4c459807580ea486a9dacffd079a48c29d7cffd075206a40cd923d23620d6490d805b252522ce7fe88b3274f480c25fc3c324610d667fe8075876e48c202fcffd004a065c7958f2900be01d491e828d230a05140cd81a52362479c2f68877214244e403580e501da43bc91b820f06c21d4c90182e306c6095c258805b2436107c738883f10821e8c9a484be851b065c7fe8f2b1e52170c0b8816f064e4e9c89c83592362067c8f381e505190d6602b937a851b4e9c89c8ffd1e563ca412c824f21de0c340798359051a48dc3a982e0a74f3ff407580e523ce096487740759ffa00940cb8f2b1e52068c0d581a92362479c8c293a70026016c02b921b22724284072806b1ce243bc41f82590f7e05ac05c81d5021e01d29d3d3a7096216240b8816f049e0794105830d051606329d6c05b0bf212c49d3c1e904aa05aa9cfc3f724614e761eb838ca73717e40c8539982e205bc12a939783ca0c329c9c3f716f50206040930ca723014413a8688a6df4dbc446538b8a1212ea9c4c589250d4e0e2e1816ea7034a544468614a6fb1174064537b8bda170c339819102e21b8c0b753798b9e05c29bbc5cf02dd4dc60ad9184a6df4a540ad536387520f5490192310d26459a209c5d903460602206c40d0a1a104a442c5ad110a43da8add15b21ed4d8608d8142a2eb1a8c9b486e910e620da42ac03107ee110c42b885524ee4b9c8ba535b8456098a9abc5f703214d3e36286c307214d3695e930ca68f4bec986533f8b26196299dc6c508fd4cd62b48142a657179c2de8628a6530fd49715275a5c649d42215327937e4bec220531b8a7e15d2987c34b06194b762f8927c871f01441c7485d84ba11fa3e2c7c510b94b5641187d0a5a31a748b3485b90b6186a961c3f3088d4af697d8442813b02c404e52bb8b561cdc30b50f7806243da95bc5b701914ad623a93bea55f1a7430a52a78b820e3294ec41916f94a662898574a51317a43a093bca50b150c24092798a36102a93ac859106949963f28506912b1eac44a461b8c3615dc30c525788fa492a92ac72d1169494e2b3812ca49b15842ba406f87de01ba736ce6b1cda14928bbc3f725d145d69748577261945ce3a68486a2b749ac8b350b3a16645a41e0915aa2e31cc46a2516fa2ce16b401a888d24ee03228b6c5d72619216e42d8892a2cf16b430a51618be20e928aed2fb088945464df85b18b6239ba8a2c5bd0c4d43de1fb92e2a1670ed41d59160917f22fc4df48cb8832105c83648c581124d2c0c048c18d2607ec20d8c42917f21141cf8180917b08342f98190891301ac0fd8489030922ee2fc83a4916f17ac1d244b1836612c245ac5d92699045e2ec8116914b177445d46ed80a61bb244fc71f266922260a59288910f0c8492a457d80a215f243dc36b26c51c9e02a872690f30d949ab4875828a4ada417c54324c9044e0818112823f041408f4125820a04920abc14502ad05760a2815c82ab05140aa415b828a056a08ac10302290446081811086f30d8c1bc482785564932093c105024d)) (q (ReplayFast.packedGroup 6 0xac03387b5252a06f411c825926e107de03a91b11ffa4284021834500be480c01580670f661a1c094868904de024c3da929524ee06f49db81f7037e461416f85bb0472056a094c093068a3ff4850804300be480c01580670f6a4a5493b81bd00ea46c42bb85d9247a4edc8c2815b047204a40fb81bf05bd07de7fe802b0ea61d3c91b9369248504a62bb8ffd00be480c01583452142010c03387b5252a024c0de80752362176491e93b7230a05640ea85d10f661a1c137817f03e206fc112835d05a618a2049c3451ffa4284021805f240600ac03387b30d0e1ed494a927706c606f404f80752362051c79391e7025211c413782a3053e08c43448e6f02fe0314113822b0aee176490d81f303ee032491e845525be02fc91b803908ae414c8c2806b02b608f404944718afa158c0de8095068a3ff4850804300be480c01580670f6a49dc459921b00b2037c256923726d2490c25f8471273204bc05e48b3868a3ff4850804300be480c01580670f6601d48d892e727ed207e2ec873f25b515f68f383451ffa4284021805f240600ac03387b30d0e1ed493b8075116646c2094d1e7068a3ff4850804300be480c01580670f661a1c3da927700ea46c4094826f0d1215dc40f41298afa44e409485628afb0d147fe90a10086017c901802b00ce1ecc34387b524ee01d42be91b0916744e42bec57d103f4ba49cf90528ac706f404a83451ffa4284021805f240600ac03387b325ce01d48d880d901ba0164245921b0bca0e6a0ebc1d70ac511c625f83451ffa4284021805f240600ac03387b5252a06f411c8470897f017c90181bd0b7616b48c2923d03764ad2049c81f01261e8a238c15b04c246121a2c05f097e480a02fc05f20a50a360de807523623ff40cd819f034646148f393d12479017e0de803b00ea46c48508ffd00be48f40d185d9051a495c92185ab08e248dc1e8873509620d1430b447180be48f40de803b051a495c92185ab00ea46c47fe81a3214201ac012804308ea4efc1c585cf07e6461423887b527e6019a238cffd004a1efc94a807702b6043c11c80bc851b01d48d88ffd00be48f40d190a1075212c43d992e7051a48dc1ea9400851b01d48d88ffd00be48f42ec90a103460ea425887b30d0e010c34482a5112611c414691e688f716549e7447180ea46c42ec8ffd034606f401d82750e7e44e430b80950b5e16ac8c2924304c24a92146c07523623ff4850805f247a17640d184b1054a224c459938680bf42847fe8025037a00ec03a91b1041e48dc02f921b0bca0eec918841925f2066c146918480bf17040de820f00be179c01d83d7277e11c423d851525264cf402c84ba88f706f42e0803b07ae4efc23d840f273906f67fe90ef037a4e9a968c027078e4df2957c23f02a906f687781bd247a01d48d885d91ffa068c01390a100864fd403382a5112648c49689203255e22ce2d385af0b564614921803d27fd0d662e793fc837b3ff49d4921b00ea46c40de91850336009c8508043037e0d6403388b30f664b9c3da927700ea46c485093c92803486c9fbd02724614f269e492370ea60f6431753c99ffa009c9fb85a70b824f229fbc05f0bce4bac315874f07ae490c9b49202837b017c7fe85c3037a4bac3a980f3246d4f269be9202a76f00e49e853af800e05c29cccffd0056115423b93af01914d8e02b828f0ce54ad601c85cd04c205c224cc867093149061ea92b4896712cc93e4f2b8b9e00f41c846e58bae0ef401483a78b5e207203ac3a700e9166e31f814c874f017c10685f32766017c10685f3032e064402b8007031e3ff47958f29074e48f40d581a923ce4614145828727310e9e0cb8ffd00be3cac79492eb074e479c0d2918502de05c40f481e504560c341a58684874f44e42cd8ffc80eb017c10685f31ffa01d491e938d036a015c89c835d25d60e9c8f3859b8ea603b491b43a7a27203ac7fe435da766017a03ac05f0be642847fe807506ba0ea41de83a724350d767fe84b120a501d602f820d0be63ff485080430f664b9c03a9185035e064402d921b077a175c9868419246101d602f820d1ffa17cc2d780290f6a4a540ad823900ea479c9a99243114243bc1ae921b1072016c02f927d10be1a121aec2a51126017c7fe83bd265e1c6c39f92370d0611dc2cd858b0d9501d63da92951ffa00a443a81d500be08342f98f2b1e5206cc0c7828b050e1a0c112863f06ba0c3202fc07527ee414c02f8ffd11260a9425890a08c330a940d8c02500cd01d6920805f27ee01d491e81b1230a16bc2e986e48963009402180668363490403a923d0d2206c491b93c9054a224c9fb9053248201d491e85d300be3ff48b386152406169c2d59231007a490c258847324364d8c9df41b19ffa490402f81b12362011c9fb9053276e42820d8c075247a49040d88693246106c69e482a511264fdc9208075247a174c02f91670c2a186490185a70b561cfc01e924323ce096c0d88170a7933ff49e493f71ffa414c012805f00cd4ffe0dc825b02e14ff601e93bea7f700942e98693103b207403353f780ea48f49facffd27e70f3c91844a989521294292441383f6104a9f8c475112d02062e98693082e02029f6c03b24ad2096200884b10494f460de85c3272709640b8535384824d4a03ac05f24823ff49e8905300ea06fc0da91e72362) (q (ReplayFast.packedGroup 6 0x3c4a043c0751d6608f4012810b020e0e9c0438197035e06d42588e771e261ed42d79277252a056c9f49353114208e47668f231c6a00ec23e80c0810f22f402b80eb1cad01d611e802500d606cc49f80871cee01d410686af27360d947724075847a0094021806b1e3e4fec78980c71dca0d9403a40c790ee17b428c851f00b60df4943927d07b212ea043c06b047a24fc93b81b3004a148c288840f0a32147c2c086af1e3e01d441e917700b617e4766837d250e49f487b84bb07b23c4a03ac41b00863b941db92ff1ce207c442084f7269201d404380c71cae1e8e02b828f0319031e28c851f018a125c06384c113de1e8a357c1b30086146428f8109074e17cc10686af273613dc72b84c11dca01d420c8879092e211458c89ef018e1eaa49fc1b3008620fc3e38f1f074e17cc10686af273613dc72b8ee510f201d23e3c83f0f8e010c20d808903e24e6c77283b71ce108f6012804300d6148c288840f1d22051c49f8e57047a065c0cf944103363acc73b93b70b8638d4a24808f0b021e8c3e394430112106c78f458186ca0d8c77291771d9908f6748804300d6231478f83a709624c0c11e43a78a46144420783a9076e0f3c1e183cd1dca3c4c7668f070b824e74448800722c21394095423d80d6010c74888c51e3e24fc72b8147004a148c288840f05fa0c0c25887b50f6649dc94a92e7204e3b942f883a70d124d042c085e31e261e8c02f808f14de38d4759829d047a39dc0dd828d16c20fdc766423d8a46144420793e926a63b3411e803b27390e9e01285230a22103c13a827b1d66017c5378f1321ee3b348bb8e770d3a0e9a8bbc5110a3e06e4419803d0b9e3cac1ea8f29a7fe05c412c848294df17c40df8749051a18a476685a722ed24fe7488025008624fc96f84b10f6a1ecc93b92e7204e3b9479486870d1209bc5374f298aee17642f18f131e5222041eb91771d994b7e1db83cf079a3b9478992df1e0d29be3d992e7021604248138ee500b20362462c1fb0bbe106c462493f9d22051c012804300d60c1c08382fd032e067ca20819b1d6639dc9db85c31c6a5114a2480890f8e510c1098a6f127e02843d15443a5d61d4ca215449832e146417e851103f63c7c97587490ea615d43ba8f070ada511e1b092c4a88b106477292df288703cc78343a783360f3c2ec83a6a8833a440d18f12a87f16a40d186149dd30bf49464e039c06106c20c8ee8a737016c9cd543d89e615d2a1dc82b06ad4fee1e785af03524fea708c5190a3e016c2fc883d24fa4a1c1ea837d0975381673c81a91e2d380e29185190a22147c7028e11082e380aa1cc1070212050aa1bc3b727a5509600a80170bce5092a1acdb5076a36e2a19c5f1274906de31b85f305fa0c0c2de81b726564c1437982a0a86316f4315542f8dee12da9c0c5af2701231e05588c6a78f18dc9e3542d8f7e01e2a15ced128523adc04994151e5950a673c8eb7276e38e272dc8771cb5028e93b87a301460de20dbc14b036e5092a13ce6901ee39caa12c5bd0606147c31b932b0b4a1d3c3a481d2a81b1d3c0db8628a5c34b8403c52f7807250321d1c04925ee0e8aa11c7752843179c33f541b85fa506aa0fcdb5075e36c2762d41f07920f3c762541f9b720f046d8541d8e4a3742372c0490dc9506e3ba867e8cc700ec331485d8216041c288851f0176217405c52b98216043495c4855882e1a5442a54198216042406d4ef18b7e1d343134edd87fa0f249744ed99de23b641e68edc9de30edc1dd8ef0a7ab4f5497454179b6200f46d24de5851e4d126efcde507f60fd46ef4de59bca0ff47624121819a0482a0ac25b02d9504e0398114905b206441654118eca18f4292540f8a5e479aa06c26102e51b2e2ca85890d95078e1f283df0bd649f20eec1e305ce0772a05d1f51fc20ec4903445988b2100a463c5330d721da446384678892131c233540986264dc2a03cf9d22fe068c8a541738b9a05caa02c34f28071bdca00c5650ee94ff62248822830f061c15153f78ac24fd61a7928c919b2054406476f8cea23343b753f38bee063a9eec6b90495200e40187fca7a3142c25d53cf838a05dc0ff4203838a020c10153c98aca4b329d4c5c902dd428604184258406428421253a7a70e080a9cfc5c902d94e6637c8774a70f1f8c4045371838a077a95bc6510a6e1da2200c3e908014a9628a840ea5270dcc20552578b8e4efa1ffc3e907fd490e40c87de8f6317cc0c7424d90c61ec4126523d8ab6020c093523787d21092918c0592501486e94884248f9708a40bb87cb100e07fa901c5f52679479e0538112a363112c23f518590c2118a89cc395094144062f3862aa1df17b40c750a19016214a07ccf2701f1414e42587d69ffb17340b64f278fa61f32459c03902d515f62e1816c8ac72fb46a68073155112fe0b6816b0b12001c0c8447181062d3222bc60f1ae10d7602c83a0868b0d141ae805500a63dfa1aec3451f4a01447c14345808a011c0249100851b17049ee423d8b7e170490042318bca06020fbc203100e1f2a0dec3510ace1dd2094c5610ee9024e23092b680bf3ff403a91b1037a017c0cd828d0072461202fc093068a3ff4850804300be480c0158067054a224c3d9868700ea46c4094868904de07dc91e85ad0c2e1c6c118836105b908c604983451ffa4284021805f2406) (ReplayFast.packedGroup 6 0xc0c28f8d9d106e22b42228da5110621141358dcd0906117c1228c8b0eea1df46464845832e16f44418dd10bc636f428c82fd0a3e1d3c9a8862f265636d425b83a91b921de402a848f1b724e5420b8d69108a359c6b2866d073e1b5c0c248ad807a0e9a41bcd9d007e36f4288851f090236c422e8837115a03d46d648ad9b7a16f40cb851905fa147c441874f1ba218a499585eb1b921de46da84b7091e1db46be4837851e00fc6de8d9d006a0d8c6d481470b7a065c6e685b726d220c441b88ad06fa220c6e885e3262e1a8c9d0879f048a18cc5378da486fb065c17a8303088a099c0f5857c851f00fc6de819707520eb43e38db481c701d401f81970216042449f828f02a217241d381eb00725054003802302da08e4071837d282e37046de8d9d1b9a16b41e2937d0e6a20dc45680e9274236843518dd1052603621bec37d12da03cc718496d834603cc70f437d9e06068c74440e380ea0a3c2e4819703d605b411c893f282a00fc1d3803d0072001c071837d12da25c47298e491c32393c7318e5f0e5616b4968845d0d464f124b8c0ed01ca38b24b6cdbd1b3a03a46d0428f927e00fc0cb85190a3e27bc071828f1b4237046de8d9912da0df445e8dd1097637242498db90d26106c6b2496d927e27bc1478dc1032e00fc6de80e31b42146428f805b1b6a50d425c84911b6a36646dc83e30832349a147c197007e24fc4f780e31c1e25b40768f0281c7042c28c851f0212015c045828f27de12dc071496d807e06a473989ef127e25c44b680f31c3925b61b58e730296042c086803b0042015c4b64971835239cc4f780f31c3a39cc084885d1bca25b60768e40927f25c44b6893f167525b66d6896d1b8125c60cb8151074e07ac01c803d12e2065c00388bd190925c64b88dc11b5206846d6403f8a46144401f8197074e00f42058b18990b32146ea8dc51d4a06ac77a4dd59d6e06ac78b4dc59baa106c6e24dd59c1606ac6fe4dc59b8a3ab40788e309b8b148c288840b020e06ac34985631bb532160118db9282e36646ca8dc907ee106c6e086931d8a49d258cc1eb0cbd00fe01f819705ea146417e8303088a2c646dc8da51b3236b44b68dc10b7a22c42f683d90c5236d43a3874d083238d43bc8dd104ca37346e4876d0482321258cc197007e111428c82fd16322cec6fe8ea50b7a22c42f683d90c523a843a38e3508323afc3bc88551d6d2c660cb803f088a148c28c82fd0a22147c0d2893f00d216f445885ed07b218a473687471c6a232c3bc8e7b1cf221563b686951ae511166e28da51b5206646d6403f832e00fc00383a70082146417e8b19044211142de93ad284a1d4c44187790c5e18a41d483db0bda37546dc8dc91b6a365442a8db09bab01141bd86951c0633ec6b987851ae1111658c82210432065c01f8007074e041c08489ef00b6015c27b8e35028638442b48e051cae37bc20f8e77076e39c442088590d2a111258cc197007e001c1d3865f07e62c644f7805b1c6a37547028e571bde39d473bc06903523bd273ac41f076e399e738884110b21a542214dd59b7236646e08dc91b6a50d47018e710d264af258cc65f032e148c28887530c5e0f6c205437b9d2a066c73c404580d2066c742403f8216043401f81eb2542399a01fcb19032e00fc3a9862f0c520f6c2c992e50cb100fe0cb89ef117a0df40228191031a4ae44f7828f04de065c9cd810702120d840a1822503aa0dec1718239007e0ea41f0803b1c2238147078e571bde39c4072883f1baa38c470e929525dd384628c851f09820bf43bc8db91b8237246e88da11b6a1a4c24b876d1b1500fe28c851f098213e405b803e86f727bc147826f020e13cc16884ef017a00fe1bd803e808b2c6410c8045113f164c32d404593de065c339826f26c608640f888bd06fa052c085810d1cea0dac708802100760dec1d48383113e38147078def1cae011497f806b01ca375244fc1071b7236546e08dc90d26380c2b1437b8a32147c260837b1cee36e46e08dcd1b9237446da83b50d261db444f4e779c0a383c6f78e57083e39dc0728e309cef06a41de80690d2634a273ac2191ccf4b9432f4b19832e16242e385bd0b924b944f781910432197a4f7cb1913de37023d4c7a92741395e70581a91bf138d62f9820d2749383e72981a91c8137be77081a91cd529be0f5865a92e325c45374dc59b8a06940cf8e669b8b39f40cd8e6896773ab40d48e68927f06ac49f4b1996323a340cd8e749633068c0d48e6694df3ab40d18e7c93df36a40ce8da492e306ac0cf8e8c92db069c0d58da4927f37040d28e74916317b4a1848a1821604344b689710041220e3a488b0907b16f432e47c78b7a4f6a3d5c0bb04d51abe085810d0b3a167c01045818bde1a0a1d3c1eb275101d603a8ef8847b17349ff40c78f821eda060c88302b101d603a8dee8147042c086814b00b60082043d30102b101d603a8e0e80ef066c03340759b8a08f4012804300d6148c288840f00ea3acc0438f1f083603043e392770f7e031c1d381ab1e261604766836307ee0f0c4e992e900ee01e42db80a303aa3c8c97b8e348b03042c086883325420f6c02b8f0701da395a1d3c5230a22103c085810d17160fdc766883325420ea402d93d31dc9031e18382f5020e07bc73b81a5171629640398b3a818306bc0da8e7727f6))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc08393ed153a34cc0548d9c8a230dac6dc8dc9021604341ea8db5082e27dc28883f307060084020934c8a23041c2b18d9486f737240bf8dc11b721a4c01f81070a3214446de85750ada0dec55a888d111e4a5442c862717f64b0c6ab80731b2919ce1bf83e48a3f008c01d815b048a36721bdc73925610a462569418836f147c03a863702fe370401f81b707520dec14885c707aa36f46dc87390d3a186c44692950c4e196a148c37b036e05fc6e08db10b5a0f942558db9075200fc03a8e35274a49f46d481f10082176434e829103010dee0db83a900ea36d49d286ed06f5189e0bf8dc1007e01d40ea81eb1b2a3694017887486f700fc0f8820d106e36a20dbc1b700ea18dc0bf8dc11b7219cc34e87210c4e27244e2837b1b991c866dc817f1b821a7433981b7007e3b14a1a83cb110236f46ca8da11b3212ac035804b22c2001c02d9385248236a46e68d9d028e17642d58731005a023c3098a3b112919ce6dc81b702fe370403a85c70b8a3b146e686278d3a45c20dbc0750c6e06dc22fc67f0dee480a1ecc275018506de38d807507b2171c0db43d99b6a01d431b817f1b8200fc6d8941f0b5a4cbc44587211c6a36a20dbc36b00ea18dc0bf8dc1007e0bf418194351b721a744e28b8510f6169432d92c1042a1a020bfc0750b7a05fc6da83d90bce19cc0db83a90c4e1d1c6de83b31b7106de3dc807507b2179c31b817f1b6a06dc6d48055007e4c4c22f47b982fe36d4376cd99083236e2339c3d90bce147e03a86370a32506a1eccdc902fe36d40db8da90bca015403a85bd007e0c1c28c82fd1b32084c0fd88a5083e2d1c11883a9037606fc3fb8843073a0f6428f8627188a17a46e887790daa311a28fc74d0e8236f42478dd087b336b46d282f5060637341328241180d06de0bf8db500ea00fc28c82fd036a06dc6cc8dc9083e2e7c946877d174505fe03a803f02fe06d40db8d991b9236e420d8695173d05fe6d485eb00ea16f401f8db90f723664026841b10aa37240f886370cfe147c3398da507b236f40bf83d70fe21bb46d8417f80ea16f401f818102fe178c6e892bf1b4209d46d681bf11051ee66dc8da9060e0bf46cc87b91b92084c41ec1fb0fe71a5462147b99b3201346dc85eb00ea16f401f85190a2218dc9d2867f03e219cc1ec8dbd0f7206040bf85e31ba24afc2ba8da10ada09d45ce81bf1b5919ce2f58627250e19cc33c47b99b321fcc9a487b91b291bb61df803724ee4a549f186ed07e6075441e485588364e946e446338b7618ca422c4ab1ba120de02a845e8c6700dc31947e980aa2292390c5e500aa1a1c9bf46ed806e16ec0ac4679802e4c42339c51905fa4b3a319d2e924e2056222fc5e5117d111606c84ba86fb106497c437b8d4e169216fc7e910e90a3e94d887481c716b4974404585a2037201fc07501c600fc14782df08be111417e851906fa0dec3328779008a18cc28c85110ada15d4a2346339d12066c739445f832e117a1bec2df0b7a065c2f488830c5211143a083a700720df21bdc51905fa0dec31b94228a3f18dc2de8a6e86f70b7c14785bd007e065c74a837b1e163cc40cd819f074e07ac4568eb72852008c0b68ed1282a08e41e38f2d28561a8c39087a885bf0b7c0cb81b7007e3c2c147851f1cf206940768e5b1d6d06de2f688bd041a005c02b81b7031d147e2de85ed0c520e9c0f5800702da4e3433982d11e1603dc75b42df832e0b7c22fc8ad25ca2c6216fc5bd032e0a3c22f808b110600fc16f81a5284d117e332819711620ea4147803f0a46146417e85110a3e1de422f8e731bf239ec0218633096e39b46ec848f083e01ac6b28d690cda4bfa319c5190bda147c084836d00b649f405184bb1bca509a22fc2fd0a3219943bc85ed051e00fc28f8109034a117c1b6805b24fa028c25d8de51d7e37f4752841b10a9117e01f810b0a32147c08484b708be015c06d445f807e0a3c0d28519020e144408482df06c215d40a142df9c8a03b4754428f8b7a065c181851f051e052c45885ed1b320ea416f888310ee50346e88da103a6012c22f826f279619cc0c78db5002e50940f885e110f216946e488410c661db420f889d0cf1117e0cb85bd05be220c6e8828f0bda50346e686a305fa14643ba88771b4200fc28f84bb11620ea46de845f00b650946da8dc90eda1bb216fc197051e22c46cc803f1b7a148c28c82fd0a22147c16f8da100ae022c9c68dd10ef2372422f84b707ae36c46dc841b1b2a102c1fb876d1aa1117e6cc85ed24fa36d4247938d1b9236d420f876d1ad10b7e01f8dad01de36f2147c03f1b7a117c6d0828f01d23672147c45f1b4236a401f8dbd0b7a065c28c82fd0606147c4228445110612ec1538dd10bc609ec2498cc9051e2284a128dc90ef233343358cba851f065c2de88831ba200fc6de8023007636c4147893f19964c5c12e82de88bf36a40cb845f106e1114422c039074d20de01f8dbd0b7a065c08585190a3e042444193b71ba236942f1883704de21146d8885d051e00dc00380db091612dc2f58629127f1c6c3a791751b99211613781970b7a220c6e885e3276e36946de810b020e00ec42280bb0172373498b8455047216e435186bb114e19dc16886e90256123c6da48378a32147c084928101ba016425b445f9b5200fc6de85bd032e0bd428c82fd0a22) (ReplayFast.packedGroup 6 0x165c2ce867e8d0317cc3404ebf9d7e1f7a772c323249d3b46224849c9d9b022c5374ec5875e3f4275fc7cf01fd3ade46487689d6717a43bc4ea99132194a752cf4d1ea2069c7ad4ea18c524bac2f487729cf339e45d84e958efa28da748c6751ad53a363378d6e9d131df462c4e858ece3f0a07cc32301f2493a129c253061939f640a87d09cf71df46b74e798efa2ed273bc77b1a2939d611586f9053d39ce332928c9cdb015c45e4e638f624fcc3b94e5f8df206f272dc2c51255395e263925a918b032c14045458a8a2312729c55d25a512f69f98839031a015c25e4e49819e1b841414e45858a0acc5b14e41841a0a7a444c56706a22222718c70b0ef138b6361816304d1387e17d81ee9c3b0ff48db4e19818a0a82708c5092549383e3b281cf0619382e19381690d860992702c64d038a076a701c79118a937e636781bc9bdf0ef48e94deb9a261e2468a40b3816604626f4d4091bcb20043eb4dd580ae06426e8c6c704cd373693986529b9302bc05980209b8b1b1c1344dbd8ab64b4a38bc3290e2d36d6199833515b136c631293829b5b20a492288b91ad536a62c493b29113222402b812c998f331c0668aec9b4b08bc0e947a98f52024a6d0c26504ce00e40b74a29945228b42d24d959aa236542d24d9d8c9a2f9a6ccc22f0d7e4b026cac7911451064e37b81929b231e445d84d7d8d861d5a6a8c791145934ee2a1837f0813102423f4d2591720cf49d34ccd8a8e04624b8c70912e10fbe1f683ef029932ee19a833115d932361998c8c8387070c0f74c8d86623052642c22f06193116068811e982716342c48714980f0c3493181cf0b492d1e9238356849f0c9c12793968033006406f41ff85da07fa59dc1bd0b021dda58cc24f06192a5e3c687911b1929be2b383510ef127de33e85a4938b093c0f749718e0616924b6c79118dd25663c88c908c83073c32045318fca14c249fc78d1b21231e06885570245102628d8408918b02d408c48bf860207ba37ec6f30dfa1692071c3b501c522ee02688c4916b1764a1f43a387760e8a458c04f25fd02061da8080910b0ed444248af8782456a300c54b0c010bd62e982f4836f16ac0db417f8b7205fa452c31d118d04862ab812091430c6c8f3481f8342207a44ec033255d1b960d486e48827011c2094895863e1ee208ac3230229223e0da88b084630154118487b8b9a5052146c5eb051921e61e393ba812700d404944b38be212ca43bc321256d217601d924087e30db41f8485580a621e2422c03d26ed20de02d88ba8fdf00f469d47b98a72504a395c5390cd2504a390c53301520c8c08946ed8ac20d2c3ba46af8d8a120a355cdeb1bd2149224ec49d0245189e2ab80cd02451806262925a8a630fa42988506822b14ec08a451f891e416a288c78919c5101e2ad87750ee20cbc332921b02490dee37a88ae860f0d44929427185da0cc41ab827103f90a1620284070a490a0e14282e905050bd62d487ee852317c433f41b78baa1c7c30b417f848a056a086c4eb0eb9038e02a8080814705fc6e0803f014617440db8db501c60104a1a82f5021a4cbc44592e71b720a44986410d85ea06dc0bf8dc100ea038ca1a8041014616242d685af0b5636c46d28dcd03d622b408681af1b5a36a46dc837b0bde1a7445a8dd085eb06dc0bf8dc1286a028c2c485d105ea16bc2d586011b4a3734376810d0e7636b217ac1b702fe370407194350146165c01f8db90f7237242f7941c81c736e40db8db502fe37041da82f501464ae414880e285eb013c6cc429188323662071c023036e36d405185930b1217440bf8dc1007e01d4083930d107e49dc94a86270cba0fcc0718db1282e00ec1c183870b5e056c6ce8a97015a34920dbc0a3052217c46e482fd0a3217d43bc8dd10bf236a4183830300b236641098da1054e07ec13d81b68523028c2f88dc90bea37442fc8da90ba205fc6e0803f25720bd41488dbd0e5636640fd804d03021a1c44592db282e16bc6dc86930c250bd605185f105fa14642fa87791ba217e41818da1054e36646d4827b1b920c1c17e81fb042606de60d8c170cd6304a051c17f1b8214440518ec4821b06e4a0a40a38a220ea40bf8dc10216043405185af0b5636946e692a1270a36e41e58dbc814714441d4817f1b82028c6e68db9076a0f2c6da8dbd270a4a1a051c51106e606dc6e4817f1b8200fc0518007282e147c94a888d1b720ea42e983b507961a4c6da8dbd0c260e9438f884481471ac428883a900ea36541b5817f1b8206dc6e485d3007e0bd4181943524ae36e41e586931b7a11d46ce802d014607ac4568d3b0ac706e413340a39b3a028c6d486b102160bd4181810d1b4a09ac122895902b600843f380410d0e1aaa288c17f1b8206dc6e485d3007e01d46dc86930dda0dec6e685ab0c2a2234447929510b214446d8836b0b8e1c846d287b90a3e1abc32e83f30ac6110a3dcc6930ba618544458687000e01040408db5014636a4355c6ab1b311c860bf8dc1007e1a4c2e9861511161a1c03a810b021a22b495081b9035e01046d68da901024e446da80591b4114460bf8dc1007e1a4c2e985108ac7106c6cc437b82fe37046e485d31b721a4c01f837b1b6214468ad8d9486f70dec0bf8dc11b92174c6dc86930dda14442b146ed82fe370401f807503d6189c9c08da48ac7)) (q (ReplayFast.packedGroup 6 0x51848be81a528a945f63b3917ca8c31d9c8ef545f886e16f42e187490e821d1ca2ed45522f606948ed52ff80264bfa21bc7470e8218842de85c10c4610340a0945d170a2ec421b84c9175a1bdc3bf8bb8886f5174a2c8b85176210dc3bf8bb928be1d9c911545f8df22d9409a826d158a032c898545da8b2192c3be878f17062ed421c86f71756480c5ce945b872a4822a2ccb930f1e2e42a2bcba9099e14f423f844b175951567f687671fe110262a18408a6e714fc9b98574a363150c8d852498a7a138492449c5864e0c044e254539dca4f04091545191424f04313544f869e1dcaa26c5eb2679512e30e83dca0f7020c90d4f2781063c9a752cea520f54ebe0c7818d0b124eba73ac2d11ce9311619c8c4482ff00cc0bf540f8636503a259c05909651f2e19b87ca846b042c11a5449895a0e92a23c4cb09b6135469754459f920f047f5544384ca4fb41314b2d8bea1c622a7c54f0aa2152c59654418fa61c82a1fc5cb072150d62398266a8570cd4313542980ae4c92a13c35306190e9602c83a4a84b17e42d2542386b2505a8d0c1a903364682a0fcfb5075e3edaa0ed1bb0762471aa04d3ff1f9250247f5541b8b120e92a0cc51b0a1a120aa0bc2f905e209929b7d36f0c25025e04b80baa82b13c41f1541387c20dac1c085a48a8b0ca42a2409d889e0272a06c3c923e54ffe9ff91f707624832a04c3af1fa54ffe1de83c923d9225e4198389112e172c13453fb8b7e170c132530f8b824efa8d3c4d509963402395c31f0e55463613b872d16cd45564638990a29308ac1a5829c813b08b404e4e1d808e4fea603c327180d377e70e91d49577481490e83bd1fbd0b1e6ef80748573171c1c442b585720b1c56382b515752c663ed812284ab095458c4f918ec208ac9874f1fa29244fc7c8819d03523c7a89fd1490356068478f4f919f22068c89f5149a29245540cc81a51e3d45568c6819b1f7945268aa9149033e3e6a8bcd179234e06740d48fa8a34f3e640d19146a2f345e47f5819b234d4fbe2ec88ae8b2b16542c486c69ba305dc8c442c7858e0ac457846a789ba135468342b9957a2c0415c8ae68033099c35391771ba100460088018a6034c5c9e088c681af0cf408280d68d7b1af498041dd80e6193c0ee8894a7d30bc43ba47b980e6193c3dc53e3867a189a9e2c109278a04b29cfc845273e1032927c2c1176137967028de5249d07ce1a080cb03e54f7626880cd24b6189a0f9d29f1ca5035e922881501ae047c0f9827c998f001c93e45c58b7a17143ab4b27964e331a9edc5bd0c614f4e2e686c899131adc64453c581320c329cbc791165d4c469888b6316b20aac5b94e2d85b238b214bc3511cbe500c06f429385260b7204cc2970131345668a939718dd4d36198934c9ef3475434b91d2815b1ae40568f78a6a334fc3c88cde9d4b3a940d59350a0f7419483d81a91d494eee11b830c813302643568236a7670a840628126a4870ce492153ad8206041452653a7865633329d0c19d1fc14e765d8815317f5322635a8c88a73308a4748539786aa34541648c92a5e717d497953918156119a9c6c1c506321e92462c229055e231295ec31d0ed1456e3ff87a50476076a0fec7dd0fc21e94403822722b607f26ced2bd0c96367295ed2bd17f54e066c88b72a6ff0b5414f534d85564d329bec5c90cb13a4618d8e91262d4de637b9378a4db1be43bc4e8d855e0a02408c31b014e204445042358ec608d418646738c4a13c4339424984520aac1244c4198823a3462c4e91815a49b2620ce9118aa19ac6204e918cda3a429bcc4e526c94dde06680fc9a2b0afc1618d149c630d2c71853718bd61692746ce8d1b1d1ee69b88de50f71494e92987d4889b113c2268236a6d313c43af5363866a0d5a64ac5c302e12c2611986bd1611081e10387f8840b1df464a4201840a0bac1005351834a41aa9a6c82d104d4d0605693dc8d831b0435e89f6905b20b41ab532b8d821d7a98bc31b0a6a02b408948c78672231a989c6f50c55497e01e937890231f544088246a48703442ab82812486048a124c35724be0922988d31118ca0af46515311855a0ac4637526da4da092a981cc950efa3242980c6c10b493ade29d83231d6e04522b1c56304d527de33d89f6a5ff001c05d52ed84ce00e413252df8aba0d040914e459c8a328c15b8b72a5a304243b092ed0eed4b3e6e792c38ece371a960c20d266d4af63288d5683a3074403752b986620d5a95bc4cf1a154abe2e185bf04d12c9e06780cb164d4a862e2865a946f266c3c08a36a53f490c13e529b84c645dc0b752758b92196a6f5c44b09c6150c1bf847e990b1d8c6424a97952e37aa939c543253d49c606283069cef1acc3cf40b38a8e0ca4059493f9cee24fa92dc7df24a71f3c07e52418d8a1c5a8f3c34b273145de13185cd04cd345e02c80de927f24fc68b4e778f0239da8bac1c51e4d3b462ab84c71da145c629b864b0ed11dbe13285c91b4115662ac876e87df0fbc18641df9bca077a8adc175053d3e8e2e486309e631df45ff4f2d8df20a8207dc7d50f9e03ea793c66f1a493ade3ec8eb69e470cf419f8b329e3f3e8c7c781a71f55120628e850f090107763eb880103b93ace2f38eb29e2f112424ec55709393c4e79381009e0f14d47834f0b8a6a0c54783c0a902253c0e05484669df3) (q (ReplayFast.packedGroup 6 0x65c2e886890d0e222c2c481bb0eca1d84389871b183607e40fa82150cb603ac6e18dcb1b8e334e2d4868b0c25306e38d81971dc63bac95892f51db507d63b08713032e17443448687111606ec0fa81f98e36368c72a8e5d077a4ac20facc1b03ea03ac6e541f58ec207ec0fa81f922ea334c34880eb1b8545d63368559197d306e3b08c170efa306a8b1ce7f1c8e3a8c3938ec0a2bf457c6df8edf07623b228afd15f1b660eec761515f875a0f1c6db515980d622ea42ec5cf10b93ffe256835c9ff717d425a87189f9f3a1c02a8eda9f631d943b1814906d6173c2d24fa18bae17647414e858e761ea2657cee31d960ec46e147a98b5a0ebc997439d8bb2185a029c053092e0e72121c2430f512f7e347863503b2194a5eec54324f2121a54ec335062208a41ab80d71051233605492531e0d1a36041917489a70d1c3ba44bd81964b4c157925a819300ac2d980c8894716e40ae445f864e49447078682881309bc737408980d607ec0444077805201da125c869094503e62f2930a816b092c05a80f90b8216f42e186210b161d243a085e90e8e102425e84d31f92457c8fc91fd0d1a00a48fd935308be1f9c8f686870d0607c410682312325134e3a385e90e92162c31085bd0b8203e405a8409097a134c34d8fdf07624814440882781d6449a269cfed0762483c44080eb226112f68ed91b91f761a341d891dd08be4712204c24b016a03e420486230b8216f431087490e8217a425e84d31f7e3f343be8791075a2de47eb86f911022d7c9e58f8b04ea3eb2269c3c701ee519a25ec4bd07760f1c3be87910ece2de48f886f7267912f63be87910ece2de47e786f7075a480c7ed424b816a03e431185c10b7a170c31087490e821d1c12584d3104e0f1ca3194651f421bfc0cc87671ffe12f47d84827a2fa5172125c7410e92170c2de85c10c461d1c9ce80b528ce0f1c7429462806f00dc0ae40b581f2102431185bd0b8618843a487410e8e02d43c88c6b16d21b3c3c7877d19be339437c86f7193633741568229026e490c57940b584d2027c3c88b69104e326c3be8ce50dee337454e88cd150a02d466d82b704952a763c7813719bd2336579833901a2155ca2948278df21df4672423b84761bfc37c8d3c847732ac37b8cb281f31024311862101f208ec5c28ce1056232bc37c880d8f02351a269c4d322c606947e6423b8e8e1d042de8623081203e411d82b3101a1be4162946c901b0b145b2423b96ea019415b8ca50dfe3434267945481f308ec3a087490b7a1d1c310840919c203e4699878128d2092e263939c84771d043a485c128e651aa07cc7470e821d242de86210b82188c9ce845501f22e14a2b84db176103e63a385c104761d043a485c304d202d42de8621273a027c07c91bf0f024dcc18b8a9d1a8e1be47728caf0fa60cc4a1d40f98e8e08ec3a087490b8609a405a85bd0c42188c9ce809f0ece1e04a39946904962a7437c8caf019e444c07c808b17bd092e2678d468477188c204823b18e22d6c406824b0c4208eca398c78901b0ac463386f904ff1e0464c424b8c4208eca388c7884771d1c3a087490c42170c2de85c10c461024367831d1ff62e1467082bd273a08ec69986b9237e456422e87811a8e1be465783310452092c406881504fe066c5ee423b857a0c743678485013e08ec3c08d4728d21be46578229019e092c466882684771d9c15e86cf22ae1e4c3c0823b1a7e351ca3486f9195e490c09b8b0c9ff71d1c3a087490c42170c2de85c1081251bca3b8ffb23be1d9c900824122f60f1c7ce5201a8ea4e728efd46104821d9c8b14ffba3be0ab465286ff246a3fec2699200a46b45f491a4ffb878e51947fd5477a8de1d043a485c1057a51aca3782bd28e71d1c3a087490b7a1704a3b546f8e8e1d042e087490b7a188c2048b7528e651bc5b282ab28ef4e743b391bd28eb0f1c7df546f8c461024a378b74a8e7188c2048b7528e20aaca378b64a8e317043a4874128d746fc3a387410e9216f49ce83c728d551be37c946d8f022ee2a35c7410e923f0aa33d1bf28c31d9c8de539da8c2476a8efd1df237e4dce1df91d6a2cb4e746484bdd9f6a116c7e144c983323e9a21bc0691fbe06948e84409886e17042de85c30c421d243a0874717ba519c264840889a71d9c7e79165034a46fa264d17d044213240a08d9d09a651aa264d17d26e6135426b8d3e8813519c5ee84370b8216f42e186210e921d043a3917d04421024a2f8d3326e6136c6bf44098442102426481411b391326204822122fa1dfca3686511a42356c26486f71aa951b65f18c0309921bdc5fb546b9a4219445f154699a8e1bdc69c5465a8ca3e840cc8e849f431d9c7d054658ece3f3c7d883ad106e3f6a28dc21d0299143628d850d08fd517e5f986511aa5493e3bf8d84a363493c648514b97be3e747df81991f592f7e5ef81a5033e452a5efd1570336463a5eec4370c4616f42e1874928be5194a34945f0b8216f431087410e8e1934110937328d62f8426584d517be46c45ee546b89b6135c2678bf123622fd27ffc7670d1a3f0c7d08fff033208347d85469a8ce05043c782211b39519ea2f84370c4616f42e1874928cb518ca3280f722ad51960d2819b231e022c0769112a8c73e747df81991f5a022c0778f8aa8bf10dc2de85c30e921d043a3945f22fb) (ReplayFast.packedGroup 6 0xd143428f25042a4bdc20940e383f2173c02887631b56015439c80e308e60d6436383a90e8636ec6e9869d24a9038e7d8819705ee0c146e785ab01c60d6423a85630fde07ac96140e380aa0ea408b8dbb1ba6038c2f78dca8e733ec40cb8dbf07724d9c6e985ef0e4f372c3f48d9a83f3173c1b585fd00a21d94290830b0a2e0bfc2878305029207e46d58db725e60a7c6e9872d04ee3ec42f88dcb0a2e173c0a4836b0a1e1d94290830b25e6374c3b0876d19aa1d5c3ae847307aa0d620fcc051032e07e43938e83008e3b6c6f183cf0e760094991861a8e4f1c9c02881f90b9e0dac3b285210616145c287814925e61ce41a287f59d26017c784804707a2495239cc2f7060a21741ea835908e6158c3f781eb08251c9e0cb805103f2006439380590e723ec428b85cf02920dac28787650a420c2c97985a90ba21fd4374887381ee3a2a3fac0f71e211c9e2d4819700a207e47d885d100323a0c02386e91dde1c9c44586870d1209bc3fa80f71dbd1fd63b084af0e261d0c3b38eec8e4f3ec42e885a90dd23bbc2f78eeb116a334c1d483d10e6e0d6476f84731dd91ba6396935d279907e67d88373068a19c47418ee7008e16a43458eeb0bde3bbc08b83a907a20d640fc847501e2389a338cfb10b9e0dac3b285210616145c287814925e617c43388f330d16017a338cfb10be20dcc3388f211d2e16a4023811707a207e442e80f11c7519c634586931df5104e0788e3680a3065c6d78e7f00a23a747d886e91d4617ac2f88eaf1d7219c47d885f11d7217ac757872711161a1c2098dfe8e7312b41ea83a08e4f3ec42f58eaf0e4e0f3c75346e98dd206ec75746e980a23a746d78e7f032e0ef43748ea70e4e222c97390271bfd1c9e7d885d10c2a186c2d5871b1d7a165423987391d55014673f80511d4606ec75785ad1b5e0ec42f2802b008e065c40e86e9868a1a5c75a4623986a19ac61942918ec23be2028c7650ec605241b680511d5e170c9b840519cfe052400c8daf008e014476085e306da065c1e482910be23ae431191670ce31a2c1a28eb48c470f24015804726450a462f18daf0056065c3b28763029216942e481631d6a1ba4446927726523a9a028c36d032e1d9429087630616145c2878761110212d42fa92f307521c6438785a70c4609bc38d80c31d5d00660cb876305fe1d84182829d037601446d78e7f1d5e391c2ec82911d821c9c00c8e9d0ce21fd475185f501da1c642558eaa8ce316b43b1876122ce185c38d834524ce19c475a47f58bb2011c3fa40199b5e06ec75787270bb2011c0cb87650a420c2c28b850f02920dac2e792f31d4600643fac88b0d0e4b9c73780cf073500667d885ef1d72145c0a4836b0a1e1d94290830b0b9e4bcc7518daf03763abc39385d9032e1d8c3fa8ebd0032057c0f593d31d6a1c6c9b647f58b56038c75340198fde0bdc18292f701da3aac3a1847300311c9e1e483bd1d3a3a8c2fa8fb0852301446d78e7f1c8e06ec757819705ee0c149af868711160a4439383a907a20f241de8eab1d3a3a8c42e87ef286a0d62393c1b71d7a4bdc0728e228dd31d8c2d683c90c2e06dc38d93d31d790a460dd80511d5e39fc0cb8e4726be1a1c44587f124ee17646d781eb1d6a37741c78e9d0dd20ea41e883bd06b23aac751847305223af475c871f19a51ba62d48e7f1c8e4d7c343888b0d9e17648b18615052219c63458eb8871f00942d48edc83eb0ff49744051837607d40288e5503ea01441c79175068a1cb42ea8051032e4f34343888b19a615e21c7c1f500a2065c1c7457981d639621c7c72d0baa0d141c78e931c863a5c2d486710c2e222c97388550af119c61de857985223a0a1c7c3450e5a175402393150d0e222c0758e5d1cb24db41de82911c990d163b2838e85231d943b0829083f33b7c7648f0d0be23ec2028c1bb032e370c6d58da30e5a0d1402883d91b9617c46db872703f20ee46df4051832e4d7c343888b0fea21cc02882770e5a176492a8613075215e42d685ab0dd236cc6e7849306b211cc6df43d98eca1a2c6e3838f83d649d21a2c19726be1a1c44585d90eca1d8c3b081491f6236cc2d687a90c2636dc1b685a50b92371c345867f1b9507d60dd830505fe0a740cb87630ec207d41a28dc31b56368c6e985d9071e17d43438fb10e321c444458db309561c6c96d8dbe868b45d41a285f51bed0d16023836d0eca1d8c3b081491f6216942d385cd068a39541ec8719095619c21ecce651e6a1cdc1ec46718bb2011c3b185170ec2147425d87110e360f6430b8e4b1cc23944338888c9cab03ac72a4671a4ee21e21a2c7630ec20d1478e8ecb0e320f1c2558f04868b1d8c3b083d107923b5c764827589561c620fac1bb060a0bfc14e819703ea3ec413a8caf22be0d141de83c91d850d160fc8db684eb0d143b187610ce245f46e18dab1ba636cc13a87110b5a1c6c061517d81d619c63b187611caa39947268e4b1f421c64388848b0e360e6c33887a883eb07d46d5917581d6390a0fac1f50bde374c6fbc0eb1cc907d61a281bb060a0bfc14e81970bf607d413a8da31caa393472e83bd0fd237da0fac5d10376065c28b851d0d121fdc42181f5091612e48ba8e4d01d636da8bac39b075207e41de8e55195e039c1ac8c1b88ea38ca0fcc3a91b86368c1d780e71b66367c23a835883eb)))) (q (q (ReplayFast.packedGroup 6 0x5242d386070c0a090c9798e871d8e006417f830524be0d64061825b0d8a11cc14f8eab1e2209dc5b3439b871e038c1d480191b8636cc92f83590736181c2d586030c0a373c3628bb687370e3c6d98fb10be2372c28b836d0292143c3b285210616173c9798dd307520d6422a883307e6006492f8239108a07540718dc3073e160c2c28dbb07961a4c6df84731b9e1c7c35d88ab1132194c1cd439f82920e3c6d985cf048636ac7d885f11b96145c1b6850f0eca148418592f31ba6038c6e18dbb028e0ea41ac84551f62174400c925f04720f2c6df84731b9e1c7c35186bb114e1e7c31a839b915a371a1c7c38f07820f246dd438f81c60e3c6e140e38292170c071438f87863bda13ac7630ec217d413a429b80564ca2121c7650ec60db4a124019835e00620b2c4af02c9085623a9434819349ac06441658ec61d842fb829b0e31058e3b187610bee1c3a00cc1b9003105863b187610e96045a028c76300a1045e2fa84ab0e1d03262d683c90e65030e2d58efe81271d8c12d875127a5014612d93d280330bfc182801900a2030c08b81bb1d1e0e3c049829f02c63b8c064816106b21d74239875682c30f5412140c986da024c78e82770eca14843b1850f0ec2052476580c902c207ac10a85a51e2a10446f685f107fa304478c8cb90cda32da064c0c9012a4bdc3ad84ad1a2d058e0cb8051018606ec747811700320e3c0498f1d279a1fdc15280470726058c765802b0735058e0dd80c3022e00640288e8f071e024c1c987611f6217ec0b182150d09058e3ab92f7019303c47194093832e1d94290830b0a2e143c0a4809301923b2c1b58fb125e60f62064c0c90e86090a064c37302c603241a28f1482c70ea44408cae81933c6c2db802b032e37b41fe92e910761eec2588e0c8127011c0cb87630ec216242e485cd02ca173c0b18f151e363b2c0648ee3195e1794049868904de1c64257824381ee3c12064cecb1e361c6c02381970ec61d8444084b507521c6413780930d1215fc1218e33012a0f9427880be81271fc493b8093019238cc22a931e871f06ec08b80c300a200640cb87650ec61d840a484131f623b2c1b1838f06da16942d385c90b9a058478a8f1b073e12d4387439f9d1e051c17f8305053e3c742f18277279a1c8c351839f179a19242c3438f8376030c2098fb11d1e065c7718caf071e07e63b187610e1e1c44245826f03f1104e08b80c30376065c1c785f507b317bc7718f191bda50dc77b439b9dc6065c03383a9195e0eec078835918363c12044c047083e02221c7c0c303763a3c02882ff060a0a7c78e82770e521d84668877d19a907e62d880f8822f030c0dd8dc281c71d943b1836d26e1030e028801901c6030c6d58db3022e01346cd411783f236dc2ec81970ec61d8408b888b0d0e4c543448dd304de3fea08bc1f91b6e01642d685d9032e207c6df84ad071e374c39681170c260ea41ec91611b950e3e3b187610bea220438783a90e36185a0fcc1971d0a16b41d78055022e374c2ec876111161a1c97381810d120e6c0f8826f09164dac39340c381c601440cb8413018601241de81f90056098699187a883f30ef42eb8e8104c23b5c0fc83bd0092175c3b0888b0d0e4b9c0c08689073607c4137848b26d63b4c3f48e0084c34f3497e838e8187104c07180510032065c0a482611d02011c06193cd0d0e222c1c783cf1d8d0e3e2ec81f9a6da0d1476740c39d861d8c3b08ed703f212d42fa88810b4e1c641d4826f0185098620980510032065c2d683c904c211f41c79277111a185c1ce8fa1257e3a6a1c7c19700320144209826108fa0f241c785630d563a640498e208d570f242d687630ec2011c061826f01e21ce471384af16590e3e2d6802b07924ba41f9873308aa065c00c80510826098423e8765029200e404a86ab008e03dc061826f017e058c0af86610e7e3b9c1c78de28e7f1d94290830b0a2e143c1b68d1725e612b478846ab812a00e43b285210616145c28781491d063a6c1b692f302c602fa23ec3c90b5a0bfc18286cf0baa0a7c30b888d111649dc34393cd1d063a6402c887901263a2c71084ad254509861e485ad032e1d8c2e682610baa185c446888b24ee1a1c39993cd08aa334a130c5cd079216b43b285210ec60c2c28b850f029211f41b685a525e6174430b888d24ee1ccc2b1845504c21b3223ec3c90b5a1d8c7418eef073a223493b873301ee115442e8ede88271cec02841f98eca148418585170a1e3b5c761836d25e5038e02881f901c6104c23e86ab0e7e1cdc78746ab80a207e4071841308fa065c43986ab1b4616ac07b8f0e9b470ef41ce889301ee0a942588e0888fb1ce423e8da28d57014407184130a42145c287851d01ee1aaa6fbc5ab1be9368e1c985fd07c60d6239cc0f701e238ba209c1f901c60ef402485cf00a2065c3b184130e723a642398cd38d9a09840788e208e733ec42e892bb11164b9c9868e87083237ea209c0e303f23ec42e780510ec6104c2f7873908e621763a186c68e73065c1de8fb10ba21ce477e87e91c0d1ce61de873911164aec79794371be91ce697389bf204e105c709441383f2038c1de804907263ec42e885fd00a2065c3b085fb08261ce479a92bb11161a1c0c081f10d091ce62e7876308e61b34130856381e238fa209c3bd00921d8408b85a90b56) (ReplayFast.packedGroup 6 0x191479986d10f3d07e606485c300aa00e404f816303f212040498ea701e236ea0fcc7630d8e1d343a78ef301ea3a9a0b1c7671dfd032602a8039006a027c25880c30032143c28e80c90b9a121c0b185d703f23bfc2308b8d0c9645ba0fcd32924d609da0b1cef71e360fd42308b8c819301542d98039006a12c41b280c300321d943b187610292032477b83f5124624845cb92e9172619142d288310d1e17443438f190f3e4c142f78e8f1e3a1b7473740c980aa12c400c80c907ea1a645c940c98bae01542d98039006a12c41b280c300321d943b18761029203246f3868b07fa07d477e892312422e5c41892770c8a1694446879f0bde1ea43688f00819316cc2eb8615111a49dc99481f51bcd0156258876500aa4df477d40558072027c2588393018600643b287630292015424080c90b9a15ec0b1845d16fe24940fc41638eca196478440c98072027c02a848109620e4c061801902c637d423083df16fd015601c84b100aa03240b1817108b63c520b8c76526f9058e04f801905ee143c1fb8119171a02a452b40c98962015406480390032058c1fb8b8d08c20d147924163807212c402a80c90bfa0e4c06180191bea11841f08b7e81931d8c2e686c70e361d3406488851be21d940b140c98eca058c78a40558072027c25880c30032143c28e848700aa05c4064826116f613c45ca42618032030c0b880c90b9210b413045c988122e1c2778b82881313c42768bb284c32e842788b7c82e3138c2708b7b170610b45be40c9818600643b080c902e209845c084ed175610b45cd42618ec21b545c484ed176a10b45d14171972e1b545c740c98b9a1d94064816383d61982064c7611e2a4a2402f405588aa175c34e916e807312c406180190a1e1d8428e8055256a05c422a847f0072032401883f716f6248c5cb837909e2138c276883124ee2e545c78b910d0e223436a82610812058c2eb88af086a2e2a204c7650ec605242e185a50bd2196402f426180324ad4061827702c64edc13041638ec23c740b1871308123a3a064c03900aa05c425880c884ef175c34c91668193006495a8df504ee11540618d97019237b213bc019256a4edc22d826187ea1d9c13b4039803200e402a40c981924faa0b8c05502e2006401cd2b51dfe00e413087671df5098600c83a683eb00c40fa417180aa12c40b883f507ee098422dc5c306ef1d9432c8df084c30fdc1fa8019256a030c22d84b916fe0ddc6ee8df51bda365c39b804904c112e61c983e088b700642c285c91be105c602a84b10726030c00c8b7b171a05c49db83e082e305c4258876100322e5c0618b7b08b61ad45ca84f30efe2e4222dc055003212c40618b7b256a0e4c1f082779d7a006449187650ec60bfc18281490b8616942f685e9053e3a6479a827716c105c600c84b10ec22e5c49180c316f60e4c3b2876302920f742e185a50c3a1dec5ca405589620e4c06180191c5612e45bd817100aa2e341ef801901862dec3b080931c7a1ad435c8b9516aa13cc16b85fa82e338ac25c84b101860064287851d090e12042e6845b02e238ca25cc3f71bad116e3a6876116f62e545cb84e3171e4a2436a8e3e82e31d942eb8dd7115e1a6432c8e3680ab12c4715845b00aa38bc3b181710d8e1c6c3a68e33110a375a0b8ce2b0726030c00c87650ec60bdc18281491c7a099c3018171001e16946cf83e11bae50dc2f38e3a88b7006417b850f060a14742e485cd22ee38dc71e848707ea2e3435c8b5480ab388c1c980c300320bdc18281490986120402a85cd0b8645dc71e83dd0c05015626183930eca1d8c28b851d00aa12dc71f848f0e5e249c5c08baf03f3512c2d2405583f2124402a8e1b0bca022c71041f9898612041c987650ec6145c28e86070972022c71081f901f238cc4218893103d07e63b287630bd216940fc89250e82116c71e4607924e2e042d285e907b901563b187610916124470d808b1c420154303930d22a2210c13788930e32207c2f48e328c0f38ac3b28761082e38ec2f7867e8af717342bd460584b6120436645fba67217ea301cb7f0d722d4a2fdcb790efe2dca2face8f0d9e0bfc1828eaf053e067c13b8b648b631d943b08587841a1a022c2c0392725160e75a81ab1b8d15fe0cf93cc8af700643b192b509021b1a2b1c5630cde19d46a345639a5a19b4694439b8c3a1692061c3a9073620cc0618563076e0ec476345639b760eac6d940c387520e6c41980c31b6e3b0c1e18eda87370ea41cd835909631484287840a87371484287840b09620e6c061820f0ac636dc76d83cd1dbd158e2b18dbb076636fa2b1c3b707763bca258c39b00320ea4317839b01860064287851d0962497c8b9915e89630bdc28783050a3a1b14241875304cd0e6e1cd80c308fb370c77183b71ded0e6e061838fa5ea36ec1de8eda81870e6c1c780e30752030c765841390660e7e00c85210a1e22b420740c3871e0ea41e783d10186104c1cf81a308fa49fc740447d8292173c1218e868827045c1ac87250a2e0db40a4850f0eca148418585cf25e63c4423987311e69045e38d87630ec23b2420981171dad104e38d872d0e3e3a740288ed4873f3b1c7d885f11dfa3ec42e8873d10660fcc00c884503aa22342bd839f07b318d43458652873f00644568efa81870e3c1b683a90eca148418585170a1e)) (q (ReplayFast.packedGroup 6 0x13c1f192f30c86006492f840f1e5603e4955805a81f300d42e7803d0032143c28e8f2881932ee43bf8bb0809f00d402783d507b60e7c795941509da016a049c6990d1e3c6202dc761259201463c58d4e809f190c01a85210a1e103c4194035818600640a4804f0962051c01a80e301f201442fc93cb00b6090c13785a70b9a22f493f927d07ca122c25584eb0986024c34c80c91da6380408b841b1ae1032634c83f5053620c441a92770cee2164446844301923cbc20d8e148193032420d8f330baa1f22064ce131c2e1c7c17a40939d963c6c78c8e0d1e3a0d8c01583f525d218d42ed841b0d464a5c4e9887080a303e401a80e3009e12c40a480511d960fd4049836d0eca1d8c3b085f124d21692049ce0d1d1e0c2417f8f19042607ec20d8c3680a303e40a3804f01861a640288e810bb2068c02388b511161a1c34480c904de00d407184b1018600643b08b7b172e0f942618275022e3b5c5ca86e109d62e3a028c04f01f21a640a380c3053649dc44688b500a206ac73f809302c50146061814701f2013c34c829b24ee223445a803501c6014430d40f9809e03e41488ecf07ee37c207cc4b101f205c476740f9806a038c25880f902e23c5207cc147005600d4071804f01f20f9425880190ec216b4971883124ee1a1c44681f5172e0a442d681f5006a051c06181611d261764023839d0d1209bc36b827500bd05862d681f5006a051c06181490486173479281b700be05840b285791d6907d601a8147009e12c406180190356068c0b88eb51d26024c0b0805b117a3c9402f8f210baa1c7c349861081f300d407181470962030c00c8b7b02e23c540d1927f1d2500d6258803501f205c477340f9806a3b0c07c8ee30b5a013c0a383e106c612c406180190eca1d841fa829b13662dec41892770356068c4468ea31d06024c2c38eed1dd618d42e98e7705e903e60a380351d8600ac02784b1018605242e182911dce16cc1fa92e9106a226407c81d503f23bac34d81f483f31a3c97840f9806a3b0c02782911dce0fd40a3802b018616cc97488310d0e170c1b180190eca1d8c0a4857d2706003c2d285e90bda03e47778e831dda15fc12d8ea2828f00d40a380e31b6d07d63b287630bce278c2d24147806a36dc258814702e2371a0b1c7671d31051e0a3836d009e030c00c87650ec605246e18dcb1b6617c42d285cd1b9e058c6cb86990b5243dc93b888d0c2217646d5805b1179058e38f87350e6e374c6df81611b5d051e02780c31b8636cc6cb90f7106a21646cd868f0836098207cc5d10bce17a42f68eeb1dde3a0c31a86a3028e1e7a049c0190ec6173495a8092809f12c402781711df5013e0b180351db6038c77b836d1d8e00643b285210ec60c2c28b850f0292173495a824325e616942e885f11dfa1a2c027809381261812027cf011d0e16b475381a10dd236ea01ac1f91bce12c401a804f03f203e477b82771dfe05c41a28efb0b5a175c1b280c300321d943b081f524ee22341bb88b304b23a9c0d087371d0e0bd42c38efc86ef16b40fa9277111a4a5c1fe8eff0a1e1474715848708c22f944eb864910e219343598610868b075402781f901f23bdc2d680c31df60d1477e86350d16379c1fe8dcd03e90d160fc80f91dee00d43b28761068909de2d680c30eca1d840b88efb1bce0ff40fa8835113209dc0ea83d91dfa0d162c38e87034636ea13bc01910f63a9c0d58dba81f312c40b885c303f2013c258839301861d943b181491df609dc77e85dd0c6a0d142d285e90bda3c047438fcf1bce051c2d983650ec20ff40fa883125ce1e7c07c93950d461b4c36d8ef31dfe1d346ae434583f23bec13b8efd0c6a013c2d984b1018600643b0800f270607546f383fd03ea27ac4ea88350cd63aa213bc7650bce1d8433f41f98eca1d840fc9421009e09dc1fa83f7096205c46f8427783f2013c258827702e23c542d88e8f0b66030c7069027107e37b493b81f484ef12c41c980c30d3a09da148c4b102e1014638d8e8f0e621cec74c80511cfd07e60fc804f096205c479083f50b66030c6f9803103ea20d43e08e13083201ac6a6864d00f109de1f08d2083f312c4027839304ee105c06181f902e23c5434983e11a5109de20b87650ec605242e182770b4a27541fa83f706ed09de2e1841701861d943b185ed0cb207e474989bf107e49dc6f8803107ee0de468f92e90c3a11542db86c71e4907e61fa868f1a99013e258876503f23b2c2e1804f0cb23b3a027c1f91d963b1c3b28761009e1a3ca108ed2809f3b1c0618e010832013c420885904ed013e02787650ec24c3473885d10cfe3b4a0fccec70962030c0fc8e010072210442c81711d9e1a6413bcde104c30fec22141f99d8e10647004039809e10648b64035806a12c43b2803926fa3b3a01cc0351d8e12c40618019007203245bd4039807212e202ad2e70d0e0d940a38e6f01f21b7c370879f0c8e2e5a01cc035018600640a485c300723b1c3b28763123e16942f38ed3082e2df201cc5c3006a3b1c00c87650ec6052401c80550d1e3b4c2f382910b4900e600c80351d8e12c401c80c987f6378202ac92d07362eda01cc7610ef62e5a01ac4b106ca030c00c87650ec61d840a48039006a01542d980c90b8607e41fa8b7b124624845cb92e90b4a20c42e8861d0bce17a45ca8b930d1e) (q (ReplayFast.packedGroup 6 0x23b4053895702be24ac1a2825b06da0dac2048a3108261b1416b89c308ba0f521cfc3ad11da029c4ab815f04b60db41b5899b0f1a396c5188a37073e104c4e183d50e9606f40a1415f82be088c4cd44098812183c4e143ad82760eb2209c34509e20e7a1bcc55b020a1124298942a82bf0d5404f859d0b1e0dac1b883450f1a28c416c86c5090e09a451b85090a86057c8f389df0cc224dc4ba837900e60acc81d425b84b624ac11183ad9aa2266a12dc36d06d6096c221439f813e0dac1a280a7090a1b144ab425b86da0dac12d841304b60eb41b6836b1f960e7c4e183ab28150e7e1b6836b07c1096e12d85970b1e4e3a12dc3ad032e027c2c7801f002e003c1b5839f0e9a1d4c22e825b01ca01944e184f109d6281c1a280ab11da255c194826904ce05bc11593a701be277c80a910907ee443222ec197013e120212dc7530e9a0dac7e1825b1f690e7e1d6836b08ba3f2c1cf8fbd0ea23fdc12dc461140e13c427289c304b6286a1cfc197013e396c16082b71336255c4ba832502760e7c47686c5068911761b6836b082701941f089c2875b0db41b58413075a11748f78fd501e201948e389c30ea213c490b8461140d11760cb809f06da1d343a9845d1f6e120672d82c1056e266c4ab845b12e911763a9874d06da0dac0788065239a46d44e1846109e2281a221c14707be270a209c36d06d6110c20983de8887065c2cb858f06da270c31680651fa9104e51882cb032e165c2c7836d082618a48e344139462163c1b685a106d6110c487841308ba3e0c7e280cd1436138c50384610d8e3f6a22ec1970b2e163c1b680e50c524482209c01f002e036c06c84e3140e02ac4ab82cd0825116e192839e888728c409a84138f1a266a204c36d06d617f41f043d984560d2c79643d5a83e0ef41e491b4875b051c17a89c2873f08ac1668266873708ac166834305390de6328893686ef0b640af8268868b02a4503430b86de0dac2054309869639d20dbc36d06d60f7c0db4305866a1caa17fc7810f1a291a17bc2f7083e105c83942f7a34a106483b42f586da0dac1ef429b91e61e1c47d41b7828e06dc0a08982836f051c4dc8147036e1e044e841b7828e158498d8575136e149c2a0853d07d2237c4de878d020627340db89c10aa6112441187d10e410a4614889e30ca224e2148c64b0c9a24c213bc55f0ae9014e2f0805284eb4ffc1dd83d1078e47ba130c3ad07723f2a12dc39513e9084e2ce85970b1e16841098e951451084e3bf878f148506de2b281b6828f051c109424393f628043c3898884270db41b582131f923f4c1d58fde84270db41b58213076e0f0c8f6421386da0dac8f983b12409051e0a3836d06d6084a11ec3c91d89084e0fc8fc507663f1a0fcc3bf075a3f420a3c3c7028d07d63068ff2836f0db41b8942e82e3027c77241658faa2184232416382c6275421d89fa82c710b421a89e282c31d842b0925c828f0db41b583cd077647aa08bc561263503e61e785ad00564ba4375809281c716242c9865c819302ac0538a5a81872d5c0548a528127010c1e78066810f012402dc029010d013e2d78614807b438c07891da806b00d45628609158d00d6306860f1669006601e80191d4e013c77980f71b7500660278019006a497c2e7850f0a3a096c2c2848300b502066c287811a09015637d84b6809f00f402a804f1dfd015601a847300b5013e02780350032497c17b83050d62099c23a805a809f00f400c803524be096c77f80551f62013c2fb8f010e3e16ac351876506d61d8c2e793051dfa174411c80c30d22184444688a90d76115402dc39f1e55015601a8fb1009e17b402d404f809e006401a925f04b6020402d8019006a22b401e8fb10ba2497c11c80c30ec23bfc7438413073e3bec78085ab0d460f54795871f1b763b6c22a81a30d7601544534081806a0f6c209405b807a3bda027c035007a3ec42f48ef7006a3ec42f78019006a22b401e87611d0e3bf4209839f1df61a2c7958dbb09da068c064403d803200d401e804f00b622b4773405b80b600d4209839f07aa03e4795405b807a013c01a85cf06d600643b285210616145c2878149082622b47738dc71d6a038c12192f307aa3c5433887f4807b013c01a8fb100320e4c209839f115a3cac6e38df1007a3ad402d8f21286e160c0cf8f150bda3a4a02dceb51b8e0bfc18285e70be617bc78a94151d260a7c02f81ab231900f60278035003222b46f88025073e3cac2098fb10ba200f4061823d01f23c941ed84f11e2a016c79085f30bde3a4c02f81a30e3e102497c8435176d016e00c8035115a013c209839f1e5603e41ed8f1509e2173c2c28e37007a08f402d81a301ca3a4c72c83612745016e02494371bee0202027c04f006a3ec41cf805b01c6179c6db8d971b960fec34784171a99016e01a839f1e56104c28b850f00b613b42ba405b803200d492f839f1e56013c04980f900b61b143af405b806a0e7c02d40938c8611cc967404f809e00d47d88413073e3cac07c81170d1e051c1f185f10125051e2f38f0d01ee3ae208bc04f006a0e7c79580f90032104c08b8fb10b9e0dac28b850f0292051c30e857500b5051e3b285210616145c28783e304864bcc2fa8f1c822f013c28b850f028e15d408b4147882600d208bc517006a0dac0a485cf0a1e1d94290830b0bfa) (ReplayFast.packedGroup 6 0x493448d46ad8a7a09da222c335026e1e0429d9451088a289450186ab8ac21a8e29e869189de15d2222c015003a157c27485750a1614f450985b30dee1112345c94f129623f429e84ef1dca1f44922942b04ee2542056c01d001a02e405688d70c8b1e4447740ad815a252c47e8f0b0fa24914322894925a6156c4a646458b66119e3c0895c815b1ae498b87d3105616442d184550d9a005400e80ad01b242b423380cb0c8a2402233c31b12c223fc15f9362815b14d498b87d510c2119c3e892450b661a2c4c88901135a13a496f90e701da02b2345d3170fa620ac18d82bf1d220ba41ab4681815202ac468467f8cfe1a0486a83c3219d1a061d883b721a119fe7b68f6b07563dba331c1050ab6198a33bc4d70afd19c68aa89608a6314c43ee466387d22092330d299090519762b293788ca70abc159894a8c93003400e814f0292099413186c501750a762cc814b0b46053c14e82a306961c3a323c2291d19191615593988c6b10bc91b427586220af41ab426184c23e1488680f1214d09861308f6f01d64312130c0e701ca3ee20fcc275281207e41308fc48c5b494c77246238a6620822fbcca50f261e3466785f719a1109e1ca84268bef32942fb8cc915de18b430d8a8309de188a316c61b150617dc66485f90c4750ac66287dd0fa63c2a2fbc4e90ac24fe42b086f709a6329430d8a83037a2bbca01834f182e33147858cbf0bee1f4230fc61f0381186e09e8ccf0276185e3c98ca48c2b1bd433e944e8c271c1c38084e28c23456c95e45db88ce176c31346078906198c23f46058aca1dc2301c3350bf7496c09145f98a7a49322fbd245117117d683d88b88bcb033476845db90c21f7a060c0290336011c06086888baf1df43c88b788bab51b45ba45d38bd21ab427145cd8ac21a122e4c8830e92304a21fc3b5087e4bec8b6402b80560f0c02393d48b8f4e043c9878f16e916ce37c86ec8b6311242a5849a8307157c0c140558abe112c02a45ab8aa22c642b745a990aa125c9d545a58e2a3e44387400f801e301a2d0c00f1b91167600786bc8b2f003c4fb458f801e1b022c1c00f12e10dee007837a8af3003c37e4563801e4c62271c00f0b490086007802088fb159437b8770871f0ed48ae803886db0db484c841924210db620b841b211106369ab82a1031901de023807686174e3441542f5871e11f2027c5d7009d0a6e14d82f5189e19ac62942f58cea19bc6c5429b9ad230fc3368d648487158c3118c2e846f18bc2f480b50c55084e03588b0836f197c2e3840a830f42cc03441619f6e3ef41da8fb88193032416182bf16ed03265a882c916b9030e06480c282bf057c5d384cb1749057e26a84c71755005e8d38016825b002c9a1401f803e04b482483f5207d04b61fd83fd23e5007e90f904d07ee47e200bcd03098e342a007c00f003e057c0db85730ae2005a00fc30b046d003e007830b003e0c2c17a401f830e057a00bc12d003d003e096800f002e06dc2b98571003f3ba40b0400f803e003c10981b7027a15cc2b880bb09c6090c14d857901521e1c506424386160db42c1858f24ba38941218e288b1f0c2c1b68e2b1c4e090e20b82428b0704b42c144e3803e003c05d830b025a263c46d84e30152160e71c8e3b24b915e60548a168a3715843b844e3861626844d8866b131112e61a5928c86e30d0c1b84411859a4aa21d7c31f1e0d0dc616693d886df0d04313436b868e1dca185c141002f057c00b821285ff0ed41e78fc485eb06dc27782ff13621dec4d44291968e50aa0c3c77f0f2626c2096c2f51df204b41488371030e3be2148c7610ac215cc2ce858f0cb60dbc1b5925d08220a4403a4017802e0c2a1b8c59d0b2e0874341430b8f1e1e2c51e418782be005c0c342f58b3a165c10c8682828f0c7c3dc412d8b3a165c096876b0cfd04b617a81b702be051c4e880170259061e0c389a10f2a26a20c3c79b0f3228f2096c1b702be051c4e487951399006e07890a8802f006c1a894030036397c00d83510ace007c00b80df025905be29784b882c70b540c3401b8036007c00b816f069603640b1836d06e2159437b84c0846f1e3c11b416fa806006c0b1c16302de08de3c989a082df10d43cd898882c7138c3c789151342287c2968578803708743b08347003e005ca0180db0b0604ec2cb92830b3a1a0c3b9928d0a12058c2d082370a32167400d835f0442146c18641638b1e007c007836b06e20b5c1118221061605bc0b185a904d202ec99d874709e23c7c1d7891e8b530db41b587430e82051c1ef8f1f123d05360a693ba8b0716742cb86f9266e0b4c151820d0d050ebe1b6836b0b06502c1d78593877a3f1a2c3c7470379160e1b6836b23d608f4903457f9e0e02a4789457b872a10822bcc4cb096250aa298c7d31e0d14761a894028a1f491446344e38a9a154448244bd815612f225cc56f10a2503a258c7db0add121619e945089030adc0a982291021118645c83e9010610b490d445d86660d5a080c4d700ca0402221c6691dc90f561ea941d1f79104ea1580cd24b510260e283ad810634920afc15f075a23b2200c42f08010e7e05f811882bf28b40af879113350d1630591e284b70d1ca01415f82be3b943e8924504b628c410983472806286c09a821d121e4f8c4a2425b8b3a165c2c785a10f1228a20afc39f075a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd43cc85270a7614dc2ba8515097613642ae873506821e6429b85270aea145425d813f25ae1e044c244d9a5ae238225dc55d06821e64299853b0ed6239c09f8738865f1cd42af85750a82149c28586ad09160cbc25d855b0e7a238c4f689fd0e7e02a426c82bb019618b225dc10506d20d9c41185070fa21f9496987a910be12ec508877b142912ee1b4836710461f4439088f509b21cca197c55f0e6a04141b48367065e1cf441185070fa21f9496987a90dfe12ec06292df142a1c8447c47a991a61e7e390896a865f157c39a825b28061bdc19784bb018a1e642ad89870f2227e23ccc10506d20d9c28387e502451e56082836906ce155c26888210e8b219c235473f93e2217c4b4473d8ab615744ff473b828226ba39cca150f02263239ac4f309ce13b439a81950e72130c2ab846b10da1f94a15873b0e7a263429d813f11cd1cf6082836906ce188a39dc557020a1cb239cc4c306c60da45028a230d6a14cc231473589da139c26188670e6a13f4235853314091cd627684e709e61cd42ad855713e11cde09f88e88e6b219c261810508d62814511873386c60da41b386b5230a21ba235c36906ca033424d442986ce0414235855b06d2208429b85270c46020c1b285750a2a158445c87e10f5e10a433a89e925ae2852235c7dd117111a623484ff08d5030613d80c08e6324fc3c9893f0efe1e2c68e472f89d209da323c8a11cfa191a396c36706d22082393c2af056631ca391ca910efa2a5238fcc8919261ae46c047198926123c88547138efa1e3c6a14711a4be1b141ac470f8e1e3eec0cd91528e1f06640cf8f988baf451c0d2918a8bab04dc58842338bae1752006c00d0465184e00686128e0f0034a0945a1801a16822cec00d0b39165e00685968b1f00342c74583801a160a1bdc00d06f515e6006857889c700342714021801a008236dc34f0696063a360c67508111af61ab924725a51a2e2d786e88b3f0edc014937a8b33194402f45919f5e06a48d54467a80e0eb61d691a903363fca1d6c1a9033a3eb20a5c1c5069639cc1d64149a63614fc95240ada77e1032006c00d029605042c8400d8ec2167c2cc800d043a1a0c96685190d790036360868b0ac204dc8f3846702921b3c37b8561027a00340568991120215d419c853d0bca262a35ec35b06be498a2d1c69d27dd164636d859f0b3216442d186bd14651b062cf85990b22168c3608d95132d1bae0398de911291ba603580d88dbb13a498d46c18f261b02345c68b133a1e244d246db8f1e1dfc51f46d5864e3e4214cc44b09c212ea14ac7b127e61dc2047c299052a0c32025c08f00961e72063c0c700f1013e1de804e86fb0edc1be46d38a2a4b5a364c0b5265508c629b83e90a0d037e005800701bd02260fd8089269608c2359c78916e9174e5628791157916c686380e51f7509261888248815b1ba405644c5898a16c202ac4ef00a908f61e0823c829f053c2e9418389c2060a208c34308210f6616883d880730ed401c40378b7600da30dc61b1505190632a86408d0300646d342e586463792138c2e504e1092619882488ce30c449a6465386464d02324c35125a1093e00c824e8ab30c84702433f867e156212ac01904a91916154913e888b0ce446242338aca184c3ba41d38466074a14ec3291999052e2228670829325dc3c8896081b300bc9708158817316ec015401da0ee066c8364015814e18b2006c29d001a13a4345400d853a005406c80b902961644006801d0b46052405d8dc48173036400a829d06aa02e4329885f0db902e62c8800d003a168c36480b924921acc340414b8db61b7206cc0ad002a1924178829d0f021e44a018a3e802b1a2c05682d101b21b3c154829d0c8a0c543c080150da625ec36283310cd21b5206cc6eb053a191434580ad05a20b643c080150da61b1412e874f029500562af8015003a147406c86fc8297052c0a48a13125e02a487690bf033a42e237ed3d10ae91bae14e86450d1602b416886f70e8a1b4e154855f001a00743c0897b26360cc435689e701761cac375893a871f10641c7429d8c8a1b4c09b8015003a036c37e82a905920acc14e89788dfb0c543c68a21122e0a4619a82908d031a0486646eb829e05249ef46d3888a158432280ad23ce04dc37486eb0eea1b3c9fc86d30f22244450e85e514111bae17880ad0dd215848f386d30a76003400e814f029215d429e80bb04d61ac43c88911143a282405485da8dd3158437593e90dd11bae006801d029213bc05d86de8dd31924006801d029e052427787510f551b86135875104c51b7e3a5874304d11b763c0878d14891b6e29e84e124991b5e2a892d28dab3c2c50946d3866a0cc447f46ad89c21ab2209c4d108251b4626c88cc8d8f1d2c0de468b8f1a1e4451c46818d021a2c4a746538ca6252415f89608d831e3c4ce46bd8efa28a235dc2b701961ade0bb90fe8d671acc4a786b512b51ace35b86b9141d1a2e05388e488cf167c2cc877508ce1dc2338c99d0efa26b2233c34f0d0511163c08791147d02b609e80ad0d0202b409e81410ce2029c4a7894b0a7a13bc9268466815b04f40a08137015a1114338c8e511ae14f42778781249a23da222c13d028204dc056868b088a262c4808ee50fa2491427786ad0ce226442d98627068226b2222c137088a241c29e84ef0f02) (ReplayFast.packedGroup 6 0x152c41187d10f3d092e20187d682631bec37884e2822f045c0988a350efa28aa0b1c12502060da41b385408263045c4f9816306a2159c09889990f1a1dd451786cf0dee092c50c4163822e24344f981170262266419a81250a76040c1b483670ab6208c410879910521f7445c894304ea058c5174275822e04c42314163869e031419a81172806286406889730df20f640b1895504ea24a2098c1250a76040c08b836906ce04c4517825b14320d944868557104620843e887dd13e6231c45c89731286479c37c933701c2085c28a8935112a27742059321081d080e337833d04050d9608b8131145e096c50c81bd0d9e27cc125c55324e2049429d810306d20d941b3824a8263045c3c48a2a82330cac08c4125822e04c4475812509be04c609883d28e77132c4f847398c260034302834f0e6f17c4341449986fe11ae286840a85070da41b3891d12fa041493292d2827f132c48541318efe04fc24c84dd099604c448e89191216096c37b8282826304c43bf846b026204fc26e87370f26269a39bc131027e132c1a894030f26264a2aac351280627c224cc7930aa214b4082872d0fba04ec4d784cb25a61ce44c94423917224f209fc13f0efe108a1b1c36306d214a42324423827e108c08b813b0f02266209fc423027e12643c9878b0276269a24cc117145e04ec231c78d133104fe211813f022e126428b84631432096c4cc446388c6096c3c7899e8a2f1e4c26fc1170f2228aa26cc36506ce15342104499822e28d4211813b08d71e4c4d744638276264a211c11711d6118c08b88eb027e23a423588f904b6108a235c1170efe23aa141c7930efe240c0de89ae827f0a0c09f80cd019e11ac46788d30f1623d472f877f11f111ae0978283027e04ec066879312050cbe3bf8a14827f0a0c1e9813b05060cbc1e98793027d118e3c988d888471e2c47a43d38f1e23c2197c54b020a14b425d4283822e23ac08b8283025e2432141c1170e7a049209fc12f120504e60bb8282824b04ec4cc411789b20504211811709b205044c98557024a26bc1978981099e11ac435886d108e1f9496989630b66269c4cf83d3130d04ce1b4836509310496092811709b20cbc1b48365027226044c988d90aaa04cc4818341019a133c26f4139824a04e41a08517024a118c08b832f019a048c3ef87ad08d604fc3ca4517824a045c39b4463822e15542ae88e90262242a092c14109b204dc4818341022e13644c9855502060da41b3853b10421f7431341178282136408b84e9134e13844c6853309860da41b186b508c6218c3ec813d0e42236208bc4d906ca0d9c0a08517135e045c09b8903130e156c092893d10be4fdc4b186650e75049619e81248e73217c4b141178282136428b89af0e72045c4c247398282136419789810856261a28bc4d902820da41b38277130a04f409b88d90a2e240c29c855d10461f4439086ad13191cd629e872e84ef14fc13b46e387da138a2a0cee50a764b5228bc103020a236409a88ce89770da41b284ba89bf1cfc09143d386c60d94304843307a513663c684d88533157c14c44d989b2130c28b832f139604dc09e891909be1ab437144d989b2145c19789cb026e246426f855f0e71137e51184df0e79145e09e81370a2e150492687aa8a83136429e853f0f5227642a088e08a2f130c27484ef0a2e1cd23d5c13d0f0204dc19789cf0f72135c26787aa8f73247447c85410e7a1eae50a86ad144d145e39e8a050a82145a3d4c32f0a7a14fc4da84d713b11e5647484cf11b91cfe965849a8e734c6c4f244d9827a13621d0d33d07421624003838c89b313643c8832f138e282c26b873e89b31ce42b084d927f11ce63c887811481137e26784df144513663ca878109b2289c261873d0e71145e39e88e889b31e543d484c309b21cf409b85168f5304f43ca84c309de14dc3d48a050a8223a23d4c4ef0ac2479c09e879509860cbc39e8735037a1d2c90187a889331cb424c47a98e7a1cd40de86cf06d20d941b387a911a6238c15980cf0aa63a7c434849e8f530cbc1b28541137625ac4f682b30856470a39ac735119d1e5627084e90f2a1ea409e878d11e91ea626185408f2b1e3450846e38dc623d239fc73f11e11d161c58389000e506a39fc54114151cf62ab846b259650aa39dc42125224b4a39cc137123910a63679242824b020c092432f865e1e44214432f826e0cbc48947358a822422399c1bf07c91b8e508854186c60da4293c5350152059478545178f1a246226cc78d144512ee3968867093510a60a084288807212c2014429865e108e09b8902827304e409f88ce824b0d941b3855b08460492197c735065e10a425d853d0aea14542b084d90a6e4b5c4f444d9865e10a439a84bb0a7a15d42b08a27019a15243cc83350e7512ee082836906ce12ec26c8a0511d214cc39087d11046156c4f844d9820a0da41b38557019a136450a88e70a761e54411879914221f4419c85b30f5113662ab810506d20d9c26386230e8912ee2a0813f0aea15242b08a15144e26bc29980cd066a1e62214c32f020a0da41b3855d097603342148a050a66208c3e887210a2d10a619784bb019603344b7855d0e6a041429e857513e210a44a084d90a2f04f447444d98a32145c1b483670a76208c3e888a10da6254c4ed86e3112a24ca25dc55d0682)) (q (ReplayFast.packedGroup 6 0x1dfc55c42178f3a0334265852b042e1c3c216856f0b5621fc1a087d3121a22543c78c02921b1e3c55c470f8f1e1c3a10bc79d019a132c2b488990a561e3c387842d0b560cf41a0821718b90d8e3bf836292170adc87f46b78b3a1ada24ac1050a9614ac1f4842d0ade21f4426849492131e2c6604907819e033457346b789e21d522edc33d0bb5090615b86b683c301cc3288eb703c2029c120862c920b1ae49c84903819e0056157801492031b149b448ff8b021a0c2f9841091f710b447d48fd8f1e2f5a472c78f155115362a68a7901562ab219bc42d11c909f619b827c91f710ec6b2427d856e09f247cc6b11e0523de265937691eb1e3c6644495892a1082411c78f1ac9125624a882291e7226428e88a691bb1dfc46e48ef86924c220efc1df0ad223bc4799405114d23ce47787f491d710b4475489391262a52478c0c905824cca477c21d03bd23662a888d891db21f443f92450fa64b4c45848eb88762c72474c337279d101e0e2833d07d219bc85041df880e23a40ef825b098123a60ef88e78efe1e3c62e48e588762aa20efc77f080e077c462825b11af1e3c3c58d58918b1e3c6ad41df880e235c12d877f04421e3c60181c50ca20c84462889500e6077a46bc40711ae238e09a879e91c31e3c3c58c0091af101c3bf88dd11be217c2a8878f0f16334496987dd0fa6225446b48df8f1e1e2c1108c0091bb1e2c3c78d9288c3154423048db863e15fa46cc4d50979235e09d8ab691a70adc09c48d18d8a099a467cb17086a2c4a462c13b1571021e2d783bd010d22d62f98dd49163186c44a8bca915f13546c248ad959a225452748ab955229cc33a8ab891532b543358ade893322e46b9425f8a86126205cc19b0171094e12f8252809f06a4027488187f62202453c7f7152d22663fa92c491170aac54e48818b6a2f7a418c333066a2b72412c333066a2b6a203c7930e62101a40fc0a728a51cc63988cef085a33ea398c4350876339a203c793080e11163c78c28880f1e4c3fa84451102159437b84dd0d4e101c44246a78f1e33ea26ec78f15fd111629688810ad220943988831067a217c4458899019616ac26e86a719fa15442b4873110be226496987df1032159420386cf088a151440f48998f16329a449c89517b5222e99a888191021fda442c78f19dd220628e87f4801b073c006487b815231b243cc64b180521ce3368cfa90e3159442f8294865f135419745e38b5e021a060c5e3018121be3c58cd090d335c462d86751b2513063c58868873f0e7c26048638f16218a436c6850b025002434c78f18b5218e3c78d8290bb1e2c3c78bb690ab1594718485187c60f7c2e092ea908315a4389877f1a8d1c3e3bf8d72899301a42648fb903364622264c1a50991175e420870f0bad211e3c7924e9087162499f48418e1e3ea241dd0d71fbe03948934133818a04ca419c50b0e4e48c425b48318f1633c2412c78b1601207e3c58c72878b0f441e28fc6880f0fa404184068fef1e4c3fb47f58f261fd23fbc78f0f1634623fac77f0f1e346a3f8ca910e4234120b3c32702cd1f6e22584b700b24d922d4c5e10b51181630287bba4b212da3dcc35924ae07ba386c7bb0e1a1ee465347c98b024a323ddc70d05920afc63447b9858631823d5c2bb16bd1c9e285938a8e1b0aec39347058cae195427145638ac6008233cc70d0e0a19e22c9ce0b001d094e00c825288a3502c11e859323d50e7e2858451073d1ea630e862109c51e9ea0886408ac7158c037427d82ee09f23cfc78f0f162cd23cec77f0f1e2cda05fc013000e02fa3ccc68d19ed1e5637785968e7f19bc99646c98d920dea39ec17704011cee2c690688de322e467b46d38da61bc2396c78f156119de0f281e90619058e18a8676822f058c9df404b822e012a002c11700091bee08b879c8de3045c43846d3822e1e9a2d2c7910f02362a2b6c33506662b5a2b5c7910f1a36222aac55b0a81153605380a9190d150619c85178196141e054945289bf14fc26cc4f3249912ee29d88a088c71e3c211c7931a19100e64285a487a70adc6e843698ab6358a1b2c78f0f1636221b1c78f1b150cbe06585aa85070dc4a148410836f156c337808311724a4431a41638016114a09fc38303c504ce37f8370824b1b146f54117822e1e2c09281170f1e28ea092c13f0266045c0db832f06c60d9409281170a5e24742a881630506027c053895f06cf1b1422d4365826a04fa1b1c77f022d06de09281b710c61f6439041b7824a06dc0548162836f045c092856b01520d8a09fc1330a2e045c3bf89ae8267045c3c78517022e04cc2a585510a9a1554481825b121504ce0db85170266049408b852f02060da41b385070fca04fc12d94031206261c1a78422827f049408181170a5e0d9c1b485070fca0d944638125022e14bc081813f019e12ea1b2d2d3121504ce28e8133026a264a099c1250206045c297872d109e1ddc33281bd0d9e04cc2b684d90e7509d695f8306836f145c09281170a5e040c1b4836704ea1be48f38e5f266e038428a85490cca141c39687e5109e267c48989f911721364216894713c2085c70881b70c6109d628b811712c6096c4b7896904ea132c09281170a5e0d9c1b4810304b625bc2a5882310fa04cc2b786cf085a10c426989670da6259213ac125022e14bc1b383690206) (ReplayFast.packedGroup 6 0x19fc487823f18f90e7e1d48d9d103a11f4a0186f70aca0bc43ae875709ca0e7c0e0817325ee4d143998260873f20e42f99283000e015c1cf81428b4706e41128d9d1086168c366c6f9266e1d743ab847b26a213c46d486cc8b47065c46286e50fde06bc93784eb164e0374883901d223644ac2d191348dcb070441c83e309d62c9c06e90fb224644ac89a8f8b0d3a1b920dcc1b9114d1cce442879102f305e4597427b84f6243c6a584331aad09ee7f1922707a2487a0dcc22505aa06e40d98d9d108623fc332847b0e664d4440e86f700be214c476890f23463f8c913827b077a0f448959209095a487a487c42b087235aa40ecb2701ba44ac89a83cf1f151cce0d981b905aa23fc0cb807507521ccc59380dd2256441c89a901d21f63e2c2d7869d0bb200bc023881c8e671d8437b856509d61ccc3aa83e30b9617c427186cd0c7a11ba47fc47d164e03748959107226a407487d91371c3a3e2a47ec15317cd23ee5e28c811812102457148ed97ce352c58a840918710de6475815315962f545fa8beb06f22fc2475c069280e0fec810902903463cf2462cb0b020a0aaa442cced1a2610e466f4843918a239432f82e30432210c44282da85572f8463b8cad18620aac66f48e5843e197a462c65f0432087c0f58843114e171c46788c50b7a196431b933708fa063c59380dd21fe43d40cd8f8082f733b40bd8d1291af07ec10948c58cbe086410f8843114e2314442818e918b197c10f88c50b8d233e16082c518dd23160f58f1e90172b2c4058bbc88b7116c46280f501ee3dda462d0e501e23fba22dd1dd219603cc7e04095812a4c1a1cdcf8d226603dc88a40bba56e337a006c2fb0019004e166822b08b64bb496c80bb07360dc4009935690a730544298aec916b0acc15f8c6490a7333c65a81b71979070e10f840d1e4e497c0e1484f863e1b4a424c2bf16b1202e0418bea8ff70adc466434585960d12333c2cd04564fec31486670bd210423f2c1e300b20f7a266c4cd227106b63fd81ac8da7032c15d86d08d7b1a3467c4363819a13441b146a5855e328a31ac6431c2116de0a98ac28803100457144278866109a29bc0830cde31149c3932c86d3155c1b4442d94e21a34553442596961a345ce44138592104a200cc090d1a32021ffc4c7119907262ad86bc82f304140bc41c7885a22e20bdc42f19f105e662a8bfb19220aac667412795fa344c61381b719f10246337842f07d2192c29b81050ab60cf431a8425109e214c17381c70392212446188210fca202c20083ff22e2049c10080310b6e1a94048817902f61b4a458c34b24d922b637c933723ce35ac3328549010607dc0fe8227276522865e28c09080e3202442d3a5266d21de5ea8073151d1c562a993fc894f4a343ba847b0bde160438a84a7282115ee2a983e9085615ea203c42f0ab6101a199c53d09050ac619982b086171f9411842b185620d5a155c333055608a418581e0905b14e43278073112a414c20043c7845609aa1ced1f5243a0f1c7f0428f8b5e0e74017828e900301a47f281a924511cc61f285eb07bd18fe37b851a8b3300542a7813b04830054120854f8f262212295c2b3105a234a120c135048111761608362848311741a3801503be153c2cc863f05ae088c10e82eb1cc6037429587310f1e30ec1208b928e631e3c65b463f802a235a300c2af06c516660ef80150a9e14b42cc878f154516662cc84cb0a9605bc4678485043a1e3c61d45998f1e31fa1b1c3631141153e3c78d548a57033c0668aea840f0b3437c9337040e18fc47f44958df229bc18485f3045604241a5876108bd117600a877f118910ee04f8366842f085c3e8442da48e0786189845c802b1e4c00a405185664ae200ac015025e014200ac1e10a56077c231854b09960ddc00a88fd112a1f4c43f842c86ef1e3c54840158f1e01440f08569113206f436781df08c6229c72f8a91194a033c10c8c29002a1fc468287d110ca180200ac5691132229c72f8ca508c6132c067801518e206f4367854b0a561b1421688a710fa21fc40a87d31dca027c1bb88d30b8d0cde3e880cf042f219472b41e1826a01463c7821700a204ec26e81df08c6132c2a58569114e14ac0f0865f17ae194419b88ed085b1cc42b743378df24cdc67d849500bd078610b8051027613740ef8463019a132c2b488a70a56078465283390e6216aa0f0d33719f6199423082191851014610b93350442197c0ef854f0996152c295805103c20cdc3e9887f11d615ba19bc78f115907862a7854b019a1664216843b03c20b5c10e822305d6037443b87dd0fa622c419b8895167e045415b83fb22250bae99b8309116a0f620f0c43b085a0334265852b066e23ec5f68c83063e1f5ca28880105d607822ccc78f0b31125633284948b33132c295854b0ade23b437c93370cca166418483d9044639b22ccc4cb0a96243c4728a69092a1662487c52b0ade21fc3e9816f112a2f1a028c79f00a2243a488c78b156d243e06684cb0a5616ac19e821d098123ee21d842d0a560cdc4508c8290ef4b4c65f454f91ea088443b88fb0a9d21de3c78ab1112a2fda2a7c55106ca14ac3e887d30fb2491443f88c90a9e15bc37c82d309861d64358878f10ee2fda47ac78f1651153e2a892d311e90d8e0539252842f15a444c813b03be0d8c2a78216921b))) (q (q (ReplayFast.packedGroup 6 0x4140e2814d05aa0d2c456414d817e087c3c8821b02f102fe4538899017e035618381bd1cbe031436787910ce2333a05fc0bf0b8e0af4188879117f62cbc10c833518aa36b41ab40bf91321d840ea8225069e03542b38777037a04bc10480be81ab226445381d5044a50142e382bd06221e446c38291165d034e20692ad070a1b8a004c00901a603541118e7881ab002444c40d3832e002444c8221043a197c6ce86851882034c8c19165040a054c79840d3832e15f425f92391ff2068c8d640bf865a4f12015c11904f5002e03483cd07963e6a004c009001602fc111821f0436239401588a71b3a397c11f8fbf23aa229c11f8eb10b0e18948ed83cd055500ae00480bf0446087c472821b00160c1c015931d037900ae6ce81970ace07043f7802b047e345406a80d311624b741f0935108a2243c0bd82bf18f900ae7df91e1207647548c791bd0b5a0fdc01540bf801204d400480bf024f397c45340bf8012049c18380bf029a08642b383511d6637542e381bd043200240058307018a0d4408487610d9e026433b914b09921a6c0978d571a26324455a8ccf07f23234323414d86a204243b081ed03ce16f41868659013218dc5374127801202fc10c85c700160c1c09380d3029a4c7445e8a6e829b0024183800b017e171c09380d301aa0e7c1a881090ec23c7c92f8677013229bc96e83d507c24d42093c219060e0d44084876111123c7c33b8099037902fe004800b060e197c6ce8225017e0de42be914b270102fe1068ecc801700240058221043e0b8c72f82da8017002c0048307026a02fc0df81bd1b3a0a4c3a592bf042502fe004830706a204243b08777044a082409782db065a4a2a005c009060e0d44084876111ca197c0f681e704420c3414482da801302fc110821d0446049c05f8221044600242be814d0cbe367410e914b0bda37542be8d9d0cbe002c8ab8f9d01d643ea0b6c19302da06840d58fac82db46a40cf8ff282d706e40b581a5034e3fca0b5cfbf03524782004c14d017e08846ce865f04460874093800b03721fbc0b68ffd02d622cc2c4858b000e1a0c0c8836b259a064c2898509090e002437c871f247606848d74009868e0d7c00441b9a2ae45fc0d58f9c829b0d8405f400b824e05148b2800b02a611dc5f38bbd101602445f5400b98fa2284571400980ea1d8473183ad280e05b40b5858d0b160024005814c824f2cf45c88ac316962ec42038b9c823304641e2839c82330efc1e583cd1f9502fe05f88a681c306fc17140bf817e210c070821f043606fc0da86251b3a046437c82a326a24f940dc84790cca23ec47682bf024d06e67df91d5076e472208ccd9d047e06e412488c508724752070c0bf10860e7c0708119043236742be915722ca47543c8817a8233038405f8843044a046495985ed1baa001c0c786db192a1be415082f3117d046611280e1017e210c08c834b0df21fe414f82a305e607bc64a885f0259046607088430231092663e8b1519da30e40b98cb48373344c62a8b2f1922333c0b9c0cb111504661cf88530b8e04640dc864b02e506e662a8b2f1ad605dc041906e8233171c8c791d502ee380c0bd40e1817e210c16d8749266e038408c82db017e1d3c3a491e70a26074c99b854901c2217c3a98843043219ec6ce857d00be09242cb87a90b824d4423f81b9003e05ca124cd9d1aae344c59791651ad6361c082833522f6189c246830a8233179c1128683039e04640a141738f2233b208cc32b02324edc0f740bf914e02fc0b9821f0432210c0a1832b04920e349cd839f0b8e1b340328160871b1be41cf87f9054607bc92f86cd23ce4cdc25983d4849305cc0a1832b043e08644218249275e07bc17d8e62849302fc0b9821f073e086442188530b8e3c7c0a88193071a344c648876704910e3634d8f78832747847df81a3231d02fe0b9821f05b6086405f8287032507d67f08abb07723f420c9d1e70a3207d205fc173043e064c10c8843017d09eea228fde8373135c2678d76817f050c16d86f90696500c8f3933701c204640dc8143065607bc18081cf054e1a0c9aa812d0966162405f941526a20e34228869b121e355a0c9c84302e6087c16d821900ea064c14381f484270f8c10941f586964cdc2f986831c1e0cac0a1419382e6087c10c85c710860b6c0fa8192842709ec9a841f58df24cdc0708143023206e66d4858483271be41a58143065607bc18081cf054e1be41a5940323ce4cdc070812d0d0612cc08c8589263e50549a8838d00ca11447f983b51fad05ce4538d9d108607d40b9821b073e40ec0f881b920fa0de4106819323ca49ec10991c886f336741cf8fbf23aa40ec8f08379231e1fbc0d191bd07ee2e421cfc8cf10922dca1bccf1f1b220e7a0fac17310860de41d4821b05b61be41a78d9d04f61d44a0187730eea038427a820d0a2607d43f788b3090d07d66ce839f1b22501c03281f522c911de2db8aca873f2f546768c6f16e6054c475437982e6086c16d86f9069e210ca018773041a19ec33e93510d6e0e7c6ce85c7280e0de44b69164873f1fbc0b58cc707c10de6a03837911f905ce0b988a6847f22d43528c6e837347848ea83cf1f7d061e02c80da82e7168c1d481b9044a210c1cf86f910be1d743ab84f508e611dc0c381af02e604b41514187838249ec0c383d508a2) (ReplayFast.packedGroup 6 0xb5c192813b0446088473181890dea05f4037c6c502f2034c3b7830100de02742a192030372017496680210a2602dc1c3848682fb398c0ed848b01ba05f20c4c36b09a60534708417d8a5a033c2cc84cb0a96122c2b486cf0dea06242b7817d045b077c887801b80363e1a0efc4f50e8e1b7c42283e1081a49f400393a882fb4bfc93e81df221e416c7c390192206447c15b802502fa0df20efc4f50e8e1d0c1f08381260e08b46d041898a9621f44328e570311076e3c78aee80330494083827b015a1e7c19e81db11ba166424580190d9e1c2438185e510c60c94166822b0446088442e80d30c861dbc01f92a10c763e4200cc2cd04560d0c192877506e210441418519025a00620edc12504f602b408388dd091603743cf833d0c4e1f7406684cb03be04ec1a387610b320cf408283250ad20c641398e4f044214bc2a187d311c2071418f81130f4a027c113928503b60c341c2840f0c76196a139c4fb06fe150c96b92e50a2a129a0efc33d10c604ec0ef41af856e05dc1b090fe811f0c943b0808e83131e3c592401984c6006433b81af2535041e092827b015a041c16a833d0f260b5431387dd0ad2132c2cc8143032a0b54082854b0a8a151c9d3852d013e1e3c68284490c4611941f39292820f049413d80ad266a1fd416a83290ad21514083879304e5041e4538329020e0bac1848f91266e06249f042738b320334265833d0c4e1f8c082810f0a96333404f85fb0f1e186c6828bd7064217940e2827305dd0496056827b057a04943c788f50efe0d946c582d7068e088c5d682eb1cc6037435d8cc885e71e3c4864125857a0494179430b8aa222e421884b083bf15443c7878b156e145c437412584f6077c09d830b063a136c19588dd024a2102195c78f0efe22ba18ec551063a1c3c46e88b9024a4914420887d086214b42b7431d8f1e1dfc387890d1b0a22e4188d3c10e410c2e0ef813b068e096c42f93c910da0fb431b83110fba1f4c18583198f1e2442185c30b255a218a188c55111724b4c484430b875e237a174c2e90cea19bc59b42e985d22c82179c2bd015a0bcc12d879c85e702b43cf42e98cda2c72172c529065d0af613d80ad0fee1e3c21187930fea0b5423e866510be15a46528cfb010622e43f0880708120af45eb42d58f26137215ec21f0e7a171a155c8b919f50a8e3468cfc8123020c04842a1a48a22e45544289a85a20fa103c4150989023e1ec91e70612081c28c808e84f709ec3c78c0a847f112406684d50a52154408284350ade21f443f924510ca208411f812084f70a2405684c105ae239c12d82a10f1e313c26580cd027609ec191822305d62d3460b80dd056e23348878f81189601942788c3285431e3c56d429381ea03bca2942898f26111213dc78f14e502b609a80ad0f26097e3c78c7084931dfc64c420184ea4b745374117822e0a12056c2010f2604bc120827b064e097c056824884bf04bc120835104be1ddc0de8d990dea4e94069425f8ad204d413d821f092a04bc479837708c6171c191825e84f709ec09a87f684f7397c09a812f04820d442b488f308c61ddc0de8d9903721b3c37a80d30a961e3c13d4217842e3c1a13dcca50fe20cdc682425f89961e3c6528d05019e1fea124c35102121ddc0de85810bde073c20142478f562dda11fc41d0989084e33a8872840b19bc67f4201826a1fd20edc52107dd02c604e80b101364f5a0b3caaf086a2a92056c1bd0eee17bc2b383510ec204240ed87010e0a21b410f858b039e0c1c0b384b5095e214405641ff83fe09f20f7c791156d076e93983ed10d907361aa88a6838704bc12041a1839a01ba0c8c6f3161105ee88a87b121fd05362e28630824f049c44c4011867a48f2004c011026a0044111821d02760884004930318824eb40bd8e89029a39ec7448f230a761df45ff8b33010606420bdcc410d0a2fec8b28b2f18aa2ec46b58d8f06320714041877b067e1f2c8368d8d0d9e333c7fe857d05a61d5a004c011043a08840048c9108022f12004c011044204ec111800902f608740d041b9a74a162431841918c9a07149968191100905365338a4d14ba2a9c18e864d038a054c19e81db100605320d0c1a103de06e42128b3c837307bc0dc8beb02a6070a0f7cacb08ee070e05382e4837322e43ee87d309750686533842d149905ee00480110446087409d8221177a2d2c56c8a710f12054c62b825b189a14eca2882c1017f0ba44084009802208745978c551ad6020c00440998346418a004c0110442088c8b2800906c24e7c8d89064802302fc004817b002204bc547821f16e608646138c6f1132229c0de83071cbe1b3c37a86ef018a328c98881390e0a08a440b80d3101e194c681401182f6226445388f31cbe06f418380990ace0d443b08777025e004419693c50c92166a0bdc17b043e171c05f8219184e002457e8c6f063a344c0a193a70656027c4678cf90cde020c0e18f2711720bb43ee87e1101e201c1238201033606747ae93c71eb5064e1148177118e034494f4191863a230c308417b817e344c5ea864d114e226457e8c6f00121af4613821b280a171c9cf8cf91a16054c034843319be2294681817989e203561bf80d525ad0536041873e81ab0fb420692a104bd02fe4ac88a71132035405f821b043e0c4445388990f222fec5978c55104a)) (q (ReplayFast.packedGroup 6 0x33a2196c34d065a2bd43c88b16869b2bdc3c88b1c867f0c543348f0a865b0cb45778aff149e2c9419bc31705620cbe9308720865b192c217866f0f221a7c57c8a492882228a18cc4df0c4a16cc279924d0a7a050419685d30ab60c645b08a570a822e32196c62516da1e445cf43198ab606dc5b28a5f0a822ea2179c2b702f50af615e82d5869e04a215ec79527ed09ee009885b088d097e19a8b288013004c00441198232097c7fb83cb1fcd097e1e883cd245504667f89233079e488a015c02b0232097c1ce83c323ed097e1e7940c83a71bcc0e9424984921e443c08d92849334643be8d1c84831dec3c68b7884271e343c481af8ef6346a0c9c78d0d65062ea2f864d0c962f920b7c7910f022cda0b3c013272d049e326864b179d04960098d6e8243084c614866b1841006684a9059092e421a00ac67b0b1e1b243ac4013824200640c980150446048400a885d0026059c09d83190a5e120446f40138242237442f812100260d92090c015024e0484009821d024a06ba093c121002a04ec179940f0fa249140908015026a1e7410e88e711721c3a090c01504b6004c00c812702de0874090416f8026005412d813b0e5a503c3e89245026a23d445c8822824f1e3c64741218f1e313a00ac7f7002615a444c8463280a0af43c985690026118c47982d50aa22264a0182f110be0cbc37b8565002a4b4c46c87dd03161f4c32e84e50fb6503c9408ccd065900562b488990026118ca02844511e60b5423e86650a9e118435340138026087400a411d905a33fa00ac7f50026087408e879b002a006412f411d80260874093410386460334081844901523c1ca2987d1248a219438a811d0241049e00a80190f2631c200ac013043a00543fb40ad84362eda00ac013043a0054056879b0a9605bc35340ad802a004c2b4940f014e0cfc3ea87cf0c2e397c10d82d50b8e0b0447b40158026005410e832c802702b40098127035f1e3c1244127802a02b4179852f11ce049c24281350f3902b605681270026005418c84c1032614bc24288e2815b02b4093801504420b4c99b91e70df2142428a814d081e09020c9c78f066d02b60098015032609ec05681af18ce2b8453a84cb067a033429785ab086a318a0d7c193091602b406e8013024e033c111827b068e398c0d7878f16b5064e093801506be064c1a68ad114d6132c066852f08ba088c5a1434d8f1e0d320c9c35f024e005411183690f1e004c19f819286d31e3c009854b15de064c19e80cd103d0d7e09a8126869b29cc19fc4cb12050cde3c58c96832729cc53d8a5f0c36064c527416f899610d40b742ad8d1a327211fc2271c320042093c015065a004c265852f0ad21e3c3c98c2918e208fc2428ca5024e0b520c9c2ad03250cbe2b488990f1e17da196c79306ed064e19e819285d321ec13ac0a701562a2a11fc0cf0c01080613a81bc802b166409d85691132005409782d5019a132c3fb879304020cac1bf84f10e61005609d8015002604bc16a878f0a5a1e4c6148c711a0a02ac35c85da802b1e4c174812f027613743fb86150d4e132c00a80cd0a9e006412f82010656062c11f88d90bee229431a91e686574b5c1bf84f107da167428642018d4e1fdc26e854b04021e3c2968ce10b5615bc1ca833910fa17dc4268865266e126c332850508410ba609d87f484e70ba41398ada8403080467d843119c108161098204863b154c266430b8aa6109a180c3250ccd0bbe2ad85f485cb1e3c963411989860462155c533120908b619a822c854315441b440138472004a092c239024900561f9801480fb1424419407b80fa000403d40df86fe037a141c60b161d09ce17488a8845b0d0419e8c2c840f0aac6144201887a10d466c41df854220a20e8c6f11849070e89692250922482a071c0e32289065643c8be8823b047420e849a83171e3c6824189a5820c2204ec4730311022e04e8d0480df224c67940198b3201bc00c82390026070c05981df032a1fd42a2829d280a02bc3c9878f08c633ec68281d10042022c2fb818b0611022e22480cd0aa2041436b808b0fba1f7c31187ad040d077e09d82d483b70fb43d441c38472004c00c821d2669065611c821d0025059e3c7886e81bf1cc41f286290b7e16f469d408b86720b9200cc0190472086400940198472004c037813500321b141a681090ad21fd42cc87610eee06f46cc8597016a0e1410d8209041a10342e38bdd1f464dd478f4019838608e4009806f025e04d41a681090ad2049c3fa88f3060e00643bb867b0cfa06f46cc81670b2e037c05a92d91c5a171c045820903be1c1c3af944704aa45e20c4c84508ea09a20bec37f07b9059e36185970eed041e1db920c816f1d34134409d99ea19ac684408fa24e125c902406f8472004c10e87f6803301641004013820e0c94092827b015a006416b859900de08ac047813b044608843ce833d0c4e1f740ca80130d8a09943b788450819004e179852f064a211c47c801280df04940838019015a09ec037848b01ba1e7409d82f30e1e033419e84cb0a5e189c3ee87d301060c2c4208721108e13c482d406f891603742cc82d70996152c04e833d019a08840c486cf0bca127427f85ab05ae16641a3822103121bd41118e6302763664192806f0b3215a40b3822d067a027ca29409d868e366424580dd0b32) (q (ReplayFast.packedGroup 6 0xfac6ac8361280a30ec78587d1248a22e46a643eb839e2c5c1b0842510be04f465b8aa3062a1b4a1b0c42505f616cc1b08d53026e35542638cb70566033c2128b170aae180c05483dd827a2a8a1b0c5f908490bee3c68d58839f04dc21241cb8ac20bec0e581cf0f9204a21add33d240617c428d431b894e0c2e2c1812882ff1c6c0bf42978152104a0bfc1cd027a07ba08ac27f01562aba052c6c52491001618d8005010b397c09a88a6800b0c6c1ad8791037a1b3c2b38351251a19943b082290236042409a88a709aa118428280bb0a9610cc06783950aa61284433886b0fa61ffc46188070f5e0c2c2bd842109a60f9c28083eb060e04bc24383231e0e3b9408a8521014202942a18525089e0a5c02086fb000a1ef43f3934900f20214326855911d205fc3b4435b826a23ca18dc13511310c0616c875c855f2f7421984390ad10a667e991c5033e4662114c1370f2204d426641dd8f0e1e5c62f40d781ae077456640d784522fdc26085570532063c1578bd7066a0334a1580d70fba09fc3e98f0b17e6514c29e86c5013e1982157c4c10532035c13f82af06820ce419e8c03179606245df42af89820a6406b827f05ae2fdc066818f0452155c08d9453063a027c5f9836701ba006a114cbf70982130c2778bf303ba2b34114818f053304f426042298aae14d40818bec83bb04dc26040d7831e0c6c06b84c309d213bc5fb8bf3019a14d4466845d057e2cfc1118bd681af063c0ee8bf3262e1f4492280d717ee4c041b78bcb0b66300a06bd3170fa20c6c2af80d7018a032c2d18bca81af491496f8c030b6650145e58bbf04520abc06b41dd831e029c11c81dd17ee0c0460183410aba514c06280cb05321bfc5e543018896157c29e86f70c7e500c32e81830be20bf430394110b39077629e81dd249a300a0eec0cd0aae063c053834128a5063e0ee818f14c507763c88a68831f0504246416b843a088c1ad8361044215f42e983dd0276002409a8435086215bc0b58151108a077421e840d1f4649d494686390a12102a0b5c4310afa1934259842702d6452c2f6818f05d60c02213c4310cbe03d421393db286216f494787731d420a8437c81790aaa150428b442789663c7c3c4818f1baa0f6421345d38efa10c207ac589113d006e2e9801b01ee03d47b145d39f02443c07990a4832b065432686511ab517163268a648b7f29a43288aa28a531a541304481882e16020ffc5290902145c0bb81fe8b6f106422045ad8f2213fa2d5c791084513262668791077d0e363c88ee508450df621888b908c50de62ee8049261909fe264827f026e2b9218ec557019a141a13fc38d14f60de463883350236132413f84c306fa323c2ab80cd0c4e1f743ef87d30f9e1eb47858c8b09de13b464b8c790f0a0b2464c80ff063a319c06e82dd0db244341db84a0863b132437686cf063a320a1bec4c904fe0e3453d837918e20c5435684e91916325c16486d10f0a032c64c885f18cd09fe264837918e20e3453d827f19163c2c3e892452856323c2af837d19324b7c7298785018a319c64b85a38dfe1bf21bec37918e20e3453d827f19163c2c3e892452856323c42f8c6706fa4b4a13fc4c90a7a0de4638827f249a1322009c0131b6902ee00980ba8b37004c43b443f802610fa1c7c013071d16660098b268b1f004c6ce458d802639122c5c0131975161e0098c8c8b03004c993457d80262ef22b7c01315b1110600984408ad3004c6a544478026111a2aac013182915460098a808a9f004c656454b8026328a297c0131a6114b60098b228a53004c66145218026340a28bc013189114360098d368a0b004c68544ff8026361a27dc013161513d60098aec89cb004c57e44dd80262cc226dc013165d1356009899489a7004c67644cd8026337a265c0131a2513260098c90898b004c5ea44c180262fea25fc01317f912d60098baa8967004c5a544b180262cf224ec0131585126e0098b62892b004c5b9448d8026299a243c013151d12160098a9a8903004c5d3447f80262ec223cc013170511de0098bb288c7004c6b54461802633e2222c013173910f60098c38886b004c538443180263152216c013184d109e0098c56884b004c6ab442380262ad220ac0131afd10460098cce880f004c6c6440380262c6a200c0131ad90fe60098b3287df004c6c743dd802631621e2c01317fd0efe0098d3e8773004c6a143ad802635021cfc01318ed0e760098c30871b004c09e8c9086fb156c64143798026050464843778f222dda1b8c78d0f0235221b4c77b19c507be3c681ee8493084c1244365a14e03b47b7435f8efa2bfa196c77d1a190af63b1876509c509c609b813d0b66188415e84f30282493429e8271065a2b6c3c88ad2865b0c641af832d0ab61e44621435f8f2229ca196c32d0f22305a196c5410f22312a18ccc0d184229b42aa8c2284e3137c31286210b66187415e818f09e6493429e81410bfa0c641968271066e156c45c81b7248a20a41a68ca515221504682434d862e0b149b14337869a33ec65f8aa9066e357a1a6c64b0f222a2467a8323067a02a478387d1248a189c3c88cf7193a1bdc23e807d02ee1b9c85e427184e235343c88ce684e314f417388b9248a20a43ef88190fc2201c0418cb719de032c138827c85cf22e43ee87d31e4e1e441738a871e0e) (ReplayFast.packedGroup 6 0x14a083d39b0c5e14fc6dc8fd11eae3f8420f81a7020e3ee411e81f50c1e1834170828b070a15c418d886880ff06ac9cd862f00fe093c75284f70f46060c12e8f5d1eb63d5420b83b5020d09760d4909f213a41748458497082e0edc693424f83564e6c31783f303aa093c01481a9034a09748228ee3238e3b8490a806b05c60b84143828b00f20c9c18687c303ce226c440921284bb18bc1db8419039634ac69485dd0bc20d1427b923e849f093c20c810705ea08f41d983b51fd637042b8846d050a092417f928c849f3f547ec841b0d26115c08341ab88f638d42f980d2820f34ac66c87971a5101fe9cd862f00fe3e547a68f9b08320ed41c7860b1a5501fe9cd862f07e6075403f8107076e018a083ce6b0356041c8a7407f9d4a13dc170828b02520922031c41902ce072c5828d29185e215c2ff806300fe1efc03c90288397010c20c934702cd004e10f800d01be18bc1108119002505867c78f950b3a3d320afcf5b1f5616747ea40fd80d2468407e411993de3c7c083c2490396160a07ed3a11f4d012e8bc80a30016051401583f303aa0f341e58f491eb63eac035802f009a01e43de87c30d0e1bec3f6808d02ba158c2bb85b50b7201640c2846702323e240fd943327da012c87540a383ea02cc1e583b31fa9004e10f800d01be14fc10c822100263844206840f070a148c1f685a301460b8c170857508e611d41e340b3879e0f3408340a385fe18bc05180c9064e22fca2140a384920c6c05180b30e6e1de2059c6132405028e0b081f50afa0f3c8e34013843e003406f862f07e608840ea864303da168c009830325ca028c07e8ed908e611d413582e3019202ca009c221043e003406f810b0432168c32a86570c5e004c0af82e104920be429f8561049e129c015424f880a0e64142846f04d211320afc2f906160922009c221021607b40f3830d00260d2c124401383da088410f800d01be042c0f3830d043204dc2d1862f00260d4c11e8561070e10141429273089e037402e856281bf13b406f401383da079c0068137043e086411085a30c5e042c18683530026101401584e10815004e0068219044204dc0f681e702160c341a98561043e14fc09e881324e6004a085c761049103f632a865703da0fcc10f822103aa0c0c17e810b0a464b9496b828d070e158c07e82e10166510c38640fd80b20a9c33c9202816737f46ed8ead0d1639a2009c1930aea2b1c5308baf16ee20c423a8543019a155c2c59452801b003433283dd00120c9c10f821904421ddc0098143199a151404f8169114e19043bb82eb08fa16341f585990166195c1bd87710a92048c3ef92450f9e20a407e8017069a057a0b4c4030ade19bc26d40b38c8238443b8928d06f605a417f400d87ba0884a1c8009064e087c10c81d5114e171c175858d04ba11ec3d8800d025e06f41a883071676147436793e70bde031470789c5015e034c05985870a4a16ac18a852b0f221042059c461099610b42a584d3085e0f4a057c0af090e1484282832307fd02be2c3832e801b08641ee821f0012088445382eb03aa0c9c2e3825d0f6211ec6d487612872004c0a181a1092a02cc66685450a8e02bc2d0805d04da03742b29403001a0eec20682ff081e1ee412783ed0f5204321ddc47b1b524f1c22993bf047a132212ec2eb0b1a08e43bb847d0026050c06e859907e6043c6668f8d222a407c03d825900c609743e190fd22761fb425141f583ea0eec55d445387c650541f084eb08a60a121ddc3d10776481a114c229077d093e004821f0442093c2c28351053a050a24ad4330be21a0c31e840f0a8e08040a143dd844222620b3c3b70b6d004e1ee8013058a111424e84b308fe06dca2c401380260c5c1ab8829248a059c3c8837c87bb125423084cb09aa10b41ee84e48623130c27984e904860a6c03280cd1d7e189a0f7c1ef15fe081c6828311152107be0f785f9904a0c541ab8829105649143e98f0b164a312c45c8d5e8843108458045f584e24c4c28d45db9b52174e97582712201168e5b487911709167620c85808aab504439c4205833a3e7a090c2050242346a123c555048d0f1e19383c68b172d740538a608b070b8436a82e28afb0edc6f741ab8afa3e540d591688afb069c0d28fd488a31c648e74425891e0a6a17fc2f11c3d08f62128451047a0bfa2bdcf6b1ede0f047b9456995ce29f46068c9f067a0c746504567858a0b2c15b8ca68ab346f48ea83f72075155616482c505662d9a2a1c2630dc20b8229ad1d9207a0fdc8e0432f862e1e441ab8415065e108a292c7910861145e5248a6d14aa23545438091151114463c884e482eb05d40bb830909e914060cd8232891b1e345db445d9e920edc822443d839e1e2467844278a223382212c451084a0f0c1d58fd4884b3f2c1db91ee8843268c5bb8d19185633c40488cfc88272bfc3c48b0088170fc47cb851a87d7162c216833d09c90f7604884d2840b04841028c2c86c3338466b897f15e630745b4809119b105fe548817f156d0bee35a8aae839f10940e7814119dd073e21281cf06c2354c27782fa86c30f742128f0b0fa249141f58d5528560d821f5c3dd062a1e046ad81cf084a13a46ac813710be2c5c3698cb687bb2a8c09e8424839f073c3c08d5a86c304dc58b41cf884a073c2fc8d52839f10941ee81cf162e))))) (q (q (q (ReplayFast.packedGroup 6 0x419c4658580804b010c0129067286e41b2012c02507520fcc0ea8633008e421484690a307b60e8c84c4047a86e41c402380770f660a2c14b86872769010e80090050b3e402a013c099005a009c801900100ee00a416f40278066418c02381b1004e1eda019c0250b5e21d406c87ed00061862016d075201241ac03b80250f6a1efc94a807b02aa029c11c80bd20a9003e00682210432087c09e8137002606ac005803907520fcc0ea802d001e00cc021804d07c6139c08c803101be1064822404d8c524bac2e881cb00a600a40268031205e4ef48234053a2d6014c8a1404d8052066c817919d00d6106c03c87c50881010e021806926b2013431492eb00fe066c8cb9031234a01ac1448e7080ff019c3da929502b205542dc823901c2032436591d68067003c02182210432087c006813d026e004c0d5800b005a0ea41f981d5006a00cc026c0fd00fd00ce29f803307520fcc0ea804d006e014e0fd841b0fe501360ea9033023200c201bd04f2302066c018400f8442086410f800d027a04dc00981ab001600b41f981d5006e003c02680351fc23d247d5806b0dd222ec2da8ff528663fca026c03907520fcc026815f25d6021c2ce828b08363f62026cfa71fc23f4497587e91fc9003e00682210432087c09e8137002606ac00580390752003c07e8fa71e8a00d49758fd111ae3f92007c2210432087c006813d026e004c0d5800b005a00dc01c83a907e60754029815f1b863d247d58dc11e3e01ac017804d05c60b8403c826f001e1ef47fa86870bbe0c1a029c2210432087c006813d026e004c0d5800b005a00dc01c83a907e600d431492eb00a6190c0f3803f010e06642ce8fd91f6e07ec20d85831886077461040879f4a3ebc20c8e6680b74bec22040538bd20ea429f83f32662384420782ff07b63acc9d880531f523e947d784251f65014e2ce8fd91fae07ec20d868f188500e632b8162806b087c01a40378442086410f800d027a04dc00981ab00160ea41f980691f36058401ac5eb051a18a432b840c805b0ea429f83f303aa17f4000802d1e3e27bc07e82e305c208e40ae8f8f0d0205844608f9f1b52003e115868508f617c41a5800e805b0fcc01680691f1e3cf40b0806b11763e7c019cda908f650cc2f886e3081d00b62d786e91e8a00b40ac8157006608e405e8f38805b1fac013c8590d3a111a000c3a907e60754021802d000216bc02d400187520fcc0ea806901f200c4811902107020e0c2ec800103964092000c1d507e600c46ec853f006a000401388bb201a40b404b85cd08f617c43d384e2806b024c9de87b7205a2164a1984470d3240aa018c04300d6009406381b0805b17f407e81a903464084035802500f21ef43df92e710ae00e42208447050a106c34c808d2299002e1f981d50c5e014c01a82f50016021c78f917905c60b8411c826f013200dc01681a903464084035802500f21f0441a92e301e603b48a090af012a43ca016c15d1f1e3cf4035818500f2008c018802d1f263d949df92ff271106162ec804d0f7a1efc3438857030a11042238083050505760ce8f3f00d600bc97092ee806f00dc7a48f9b00d600bc03c87bf0f86215c3f6844102ba106c2da8ff5011b50cc2334037806e40a4035802500f21efc42b844101e6106c85a918125fe1e8201bc043028a066c014903300d601e43de87c30df61fb4046803701e6465498390ba813302647ad9075033641aa04cc0991e9e06747a6409983520262005c2f50c5e002c0258f59079e425a025c3cd07963d6a005c2f50c5e0fcc0ea83031e3e45e417182e1079a0f2c005823904de3d247d5804b00d600bc026800700f24a1c3d087bd0ba23fd4343830783f60612181c28705150bd631783f303aa01a407e808700560a9c17a85af0dd23d141e8904885eb0fcc0ea904b0dd2169c2dc93bf2456001c2ca9286854f3d5c84983d1212100d6029862f0a7e07542b884f907e23ffc2528119010e0a2c14b843300d200d40608f56806b10cc1f981d5006a3bd482587a70dd209242d38738806b00d43048083169d0306839909320b242542d780c0852f12345ba428b83262e82143c43302cf11c456240538c5e0fcc0ea8119010e014c083824f079e059c845405380a60ef41db909302cf064c5638b4f01062e82031c28700c600a40cd90752066059c035942d10ad018e031906a850f06a40d1806320c50a16142919b033645a2142c1a90346450a0d5c00d0a7e087c10c822104d609242b081aa84d738d42f986830c7a103a12ec0a3076a3faa0d5c4b90529058e1c0933081bf2e8452c8b6d157e2e6414b8b9a80ff4d64825909300ce01ac063405384da09747f08419174229645cc8b6d0592058a009c3f3001a04dc10f82190442075406f862f00264e6c0d58053010e08f403f824f04d609b67ab83b51eb509ae12e8fe11e923e6c1d986e91fd616e42398ff684bb0ed4034868b1e89093e7ea8f431eaa1a2c7ca407f847a01fc08380b3079e1174239916921161ba42dc9216820f01a490390870d16410203fc07f076e0ef48494087970a2da43cb8b8680ff01fc1db929c80ff01a4043904b24521ba420f85bb0b722df48fa922b08e607d2029c1ab0c824e6c31783f303aa01fc4008069020e00a40d481a52096474c903909300d613dc3d1841f00f248b489487bd25ce) (ReplayFast.packedGroup 6 0xb4018c0651fc100b630686850d2a00868c08ff503360edc2c8939b2429004e1d4853f07e615842d9924d052a130c27484ef081608f41b9801300320a1c083841f072a10745a482ef1581006652c8b9917362db42248526802714fc92684ef09d215843b08f1f01fa27bc3a5869b0a36119c6d4847b022d00060078003001a002c29f83f3026e04f410f82190442075400085a3002600642b085b3249a0a5427480fd08161a740af80630509006600c8cd90f0e34b200cc01901062bcc3c38b10803330743c38c34802734a461980831619000629f83f303aa1364279868507c60f949cd837f0466191400c8029004200040094029824217e4455401981fa1a141f981d500321a54010cff5006e46aa00cc0010d26004e1028fae801f000c006800b043e0864110800f0752004a007c02507e604dc11b800f0042146c00c801d0466146c0148273024208b4032802c803b18aca18801c805b00b47e88fa71fd2107c0fd876d188d00b620d82c5062200b41d984cf09ae3e9414d81fb00aa30f2016c41b107a3ea2014c02900d23e7c1db916a805300a47ec8faf1fca0ecc0cc8fef0ea63f02014c19b233a0edc8d240198032168a012c5db0d09006628d8243003100862f6888f0c5600762e0840c8033006400e819b233a469401091b2803b010c7ec40199f3e011c8b5401380161874195800d027a086413886850c821ea4110821f0a7e13cc01c8019006602f400183f303aa00b400e87410aea14542af8813051a009402580490062375400990b721ca43c401481a50745004e009829b214e438424990d680971a1402540318d0a01240238501034a00c4807404b9eee3dc42128f7a8093431400990ca804b42c47b690c3004a4042019c327045e1afc132402d8442087c006853f001613cc01c821904e21a1432087a900321a8430e832b057a000c38d83f3026e04f40ea801d0e821aa42ba85150a32157c708881303ce07b4146830d06a609bc35f802d1baa00cc0248fa51f2a3edc0cc8232809301248a1914f033e08ca024c50101e2461a019c6850066011c28080f1231615342479190808f01a42ce8013229900ce34280430536011c24780331f31011e7d9859d1fd1010e7d7859d1fc900ce738829b107e123c94a8fbb0bae2272016c03300861a147e98fdd1fb200b47c14043813e1a14130845b018614a420c8121058a00d62fc8aa88067027c342803301e200d40098260806b47a42d49114806703c434291c52396114414d401d8442087c006853f001613cc01c821904e21a1432087a90032187415e8137003900960d28030804317840e5401d8a7e15d43ac85191c22053c2bc81e703da509a00cc74f110615d42898da503a60b6a009c5dd0395000e006800b0a7e04f410f82190442000c009828d001e204c27985150ae9004e1108219043e003409e800b000614fc00c840d1026195c28a802700261d1c2ba4013881a4f1c00e84f3111e004c7ab8f551eba3d4c1d5824280270fcc009401d8a2a4c6a009c013006500661108219043e003409e800b00061c6c1f985c1004e1a14320801d1eae3d547ae84170042090c2c084f30c3a1ea47a786a121de4acc6ea826f0af201049e180188043105c7a683a9076608dc7ac8f61041e1d4c3a68f4b04d23d7c12293b8803b086410f800d0016088409e81370006170401386850c82068429f83f3004a0074279861d07061ea435080350de604c4877835301ba15d402e8e110042079c0f68234806b1a1438d803321de4acc6ea826f00824f0c00c908f211a422482b802d89260a6a00cc6850032428c2d4905e8033177414d8019082e00b2019c685006614040218068806741cc83c907105ee1784024802da68e110200ec6850b4618ac12185ed0039009e2e985f4804b17041d48025046e174c28d40258752170431585ed004a419c2809070804b0ea42e0862b0bda0edc034850120e5004e1d483f3081a223c00983b707624202009d06720e2421c05c907e801f0a343e3840c80070fcc0ea800f00d23d5c8039093005206a42d780d902b2000c3f682a500ce0ea415383bd09d2041c1ae920327360302007c53f07e60754007939b04d6004c0128f5b1eaa3d7420b86931a5213cc1f14025804e009484e8417008d00960248025035241b44658693087d00962f18024804f422c8339005035200ca009c013079e0edc845401384da3d52007c3f303aa026400783a90096009c1368f590026093a013c3a9079e0edc84b908b002713a42058232801f02641f981d5004a003c7a790750066400a007c0990e360754009800e804b1c6c835869d04f5004e1f981d5005218cc03b87b5252a21d4016908306fe168a007cf4d1e6e0a3c7ad400b87e6003409b813d043e086411081d5002606ac00583a90072003c0128f571e9e3d3479b802f004e02647ad85af10ea176406c87e70fd6000c036868710b21a240c08441088e09bc79382e1056a3d42013cf5707e6087c01a92eb1eaa12047ae4025801e088410c821f001a04f409b80130356002c1d483f303aa0094034935920e6401c0cd80770f6a1efc94a807b02aa21d411c80a72126038405e80c921890096007800d0442086410f813d026e004c0d5800b00720ea41f981d5004e00d431492eb0ba217a40128043033641c483b82f7008f016c1bc4043a0c6)) (q (ReplayFast.packedGroup 6 0x14ac218859704320804260872b039e05f41c281f9077d012e26081cf0b1e1baa021c009009608ac02d84cb11320734042933723ce1d841a583d906121be423184db0cca17cc28c854908be366406283350982048c20487dd08621f4c021859711de35f419492af013e0e3202dc067043a088c02d82eb080d019e1f7804d026a04ec26d842300ce1f743e987211dca10ec20a406786de4b7c09984fe80bb04d426d404b8096226402e84cb00970b4c025840680bb0aa404284db10be0172031c55b08c5017618b829109fd016e025871b114d012e02d804b04fd016e1a1871b064a0b3410e813504460004026847f0596136c218833d0456217c27f93dd013e4a6c003812d031a4522025c04b0276108a025c2c304721c6c29d804d10be04d402540558a0a154c26680bb2271014e0fa80a3016609747e9404d85ca0fbc3bd84068097136c13f836309fd0126260877d0789010e10887f8806f0004112402785d209d453b402584fe029c08a401786e20da4672400f86620cfa002c005223e47140758fd2800b001488580ed1f6d001607780f71f05000e3c88135000610b400084c5025e121c29d814709a6226445388f3000a1ddc0bc85050372148400b840d089202a41d7837302c9003640a8df90501000e09a8899026a04bc4538791037a1ddc30a820108c2121c377867b000a1ea400084c5105a1c1c26940018442086410f800d026e00040018027001e1e24210400f804e08840018001001a04dc10f8219001e009401b85610d4633a461181b719e900de012877d185a26ac5bc8cf3012233fa012caf90a7a13bc926877d1605003e007802704420c8c0018001001a04dc09e821f04321c843ec88c9008600dc57a8afb22e213a41af86b1160618fc37b80250ea900de1108219043e003409e81370002000c013800f08aa1c8402180490fa2491445c877d03a2115467f84e90b66493431f887116da00dc6d4833680932b4c3be8c2d0b660c62021c7210faa21843e89245015214ec24584c708921194021831d27c6231c11685b31819010e1b9845515ea0dd41af8043160609c427983e4808f1e0c58140278f22000a007c0030002003409b813d043e086411087910a2d000e0068137027a087c10c822100062bfc5628a4f104a0b1419f8b250f1a012c02640038442086410f800d027a04dc024800314be2a440ef834c8007088410c821f001a04f409b800100920cf40e780030a72009c5ba8323001e0aa416082b7006609fc652832726b608ac2d9809f04ca346c77286b10d8a15743ea87d30fb23414149945310c2232423480eb0ed2011c1fe8f46801f0884013821f16ea0864006813d026e012419e800f1a1a1ab468287210fa24914103400f8c4e033418e87dd0fbe341400787cf098613bc27680ff00ca109a013c2210432087c006813d026e012419e8053062a1e343c08027067e0a446bc856b0d561692029c6ad0f1a1e042fc8027858a0acc5db8bb90b662d92001c00d026e04f410f82190442000c013804995b629cc6148b4d066a0c54162833f0522312c3568c4e804f000c0068137027a087c10c8221004e2094024805305920b141598bb716ca16cc1194053862e20941ab8829248a013414888b9006a1ab46b2404d949e0cfc592853d0aea15840b7404980922b1452782c5067e2c943c6804b89de2cd2024c04b0fa21f4c922882b27c60d3402484e91759012e18b804b009a3c2c3c68a5f156e0b1427482911561013618b8ba9058a0a446bc84e90f1a360a025c4ef0d5a0124414924527c615aa024c34d052d009e0a8813716ea2bfc548833d004e011c3e987211a0a13bc35684ed1a3200cc6868ce10c4e019430781ad0fc1011e3e687dd27c6343435684e909ce34140198ce101520402013c00f0fba081a007c7d309763b94390827f013e341429e85750a26158424186c50491002e8f091d307f640e2001c7910006003409b822103d6000409e821f0432002c01384e909de13cc0218065008e2bd460f8a87001e33a2023c64b08723f8a021ccdb183a2a1457980a9067a0082013c00d044207ac00180010432009c29e86a3249a173409080430efa33ca021c64b245e1df42178cfe804f088410c821f001a04f409b800103d6000c79580370c96009c01583e506c1009e2e18027004a0484917905107ee47fa01bcaf519ce0b9c60f400f867a0c74675400b96d62af45a281b716d9000e00681370442000410f82190f121e442104001801a04dc09e821f0432088429f800103d607940f48e11081a103c92f85cf0a460fb400785750006092436a831b0b060a5417c8215006e00e4005816d0d2e1a6c8e940398ace091a01bc29703de00ce16282cb1a31008666e8a850aae0334a29400389e6000a007c00d0a7e00040f5840d043e3844007862f07b615d2009d10d1f7203b48e8400fa87a1a441ac400b83260dda001c3590a46173c92f871109de5064926825904a61d6c2bc83528003003429f8137027a087c10c822103aa002c001800f00020ea400980210ec215842d9924d052a13a4277840b047a00b478f89ef0e96146c0948da908f6045c17f402d82ce2e7a010c2330d0a00b40198021071e0f3c7ec8f9f273606742c840338242106c018c7811ae500b6342806901fa20049cd827303ea08b401881a70621004e00982330c1a) (q (ReplayFast.packedGroup 6 0x37409d8e63012602342a8804b1215024e27a816902ea0bca046c00301ba166419e82a10246514c3f087df100e206404f80a90a52006c13081ff09e2027436282af002d021e0048223043a05ac000800308ee12c424e825b05d60cf425a849b0a6e1112024c16b00020124001877d07f21a34092405b8646016a042c4d1098e341a03fc77b0f1a2a542bf8d0880db09045dd878116ed0196032801680a70f8c029801680cf156481a83f5206d018e1f0823d002d01461ba801680431284281849e802f01b402884cd00423374356806d00a2133400b8ce50042337403f851d15e616cc0318cdb011a019c2a0855b19b101fe028806d19b602340338323099a021c03f80630da6025203fc05100da008466e801710be3392010c06d00a202340338323099a005c672856100421f743e98f0719b601fc351808680ff01b4028878919c1016e3688729042d0086028806d084e01b4028848b099a016c04a401780a201b40428af30126337403f80630676005c0108086812701b402884cd0126025609b8af2812701b402884cd012614f400b872f010d005e38d876b00a2005a049c05100da336c2ae807f00c602342a0806680ff1dac028801700a201b40428af306821574266808d00ce008466e86ff09d201ec35680c50a0e336a010c48b011a019c29d806d00a213340109451063a027c635807f19b502160368051026e133202dc8c706de018c2d9808480a305040068713045213ec02880630672032c04680670a760d1c04994030a1a514402d8557063a0e7c3ef94530a5e0c9416b8819013e1b140b5822304ce11e4113827c8127024c0064051811a019c29d822909f6003410e839d067a1df41dc885f0a1a5144313831d073e1f7429787d300a2024e3c48086811b04ec036813d099901b63c8878101260254036808d0e6a0212046c09501261aac036c095101a023404985b3181e018c09e8067062e01b404982b3067e34bc1488137160d01b62b0806c812f0b2419f40958f1a021a046c0930132158404a8335012e0c4c09e8067011a021ca0285b30d46018c1598291067e34ba046c797012604f403380930132158404b83130f1a021ca0285b30d4634e4031808d1a65026604c80930f0202142af83550dba005a04cc7811a46025c04c8067112a1f5c4258355002e19440398eb70fb21e0404a853b012602142af81050d4634d4696855b07d211641184099827a024a04ac093026e025204bc0010f222f8a04ac7911619024e3c8800c810f0eb40a08ce30f223512042c087010a019a043c3b9010e05046724091898e02a407d8f06811b033c15983fe810f34f404383b90baa14ec1dc83350aae033418e945128a634d463d809f00ff14f4277807f0d5d021e6a480870f1a3392043c1410771021609e83b880ff142c94c407b8abe1bf203cc57b00f243441e790d280f30f241e190d880ef1e4413f406b86b2510a033c48500ce0504542406780d6121403380630b6601da033c06700d71e045504067862e019c03580778f1a2a7a035ca4b090a15840358a9900db1cbc27486f70a161814393406b85660a42033c1370909018e0338c9b00c6153c0358cab0abe019c64d878109d21cbc11d8cb30a16146c3dd872680d7153c09e8a7f00ce326c0358ae9066a0c74654853d0f1a32c43c084ef249a32ca035c1370a9d019e0a0854e80c71e34658405d8f0a360a02dc8c709f501460b88366809b166c269404b8aa205dc21a4043862e0c84262400d801a08e4004400d84fe010c208800d044611fc15b821d08fe04d426d804b008610442188177009a13fc06e93e30fbe20644698e490d9e1b641f7836b080e199416b817a809b010c208843102ee04d426d83390276108c0258325009a0b5c12d83ef0aba07cca298541044e027c4688414809b10c40218411026a136c025804d068e15943ba86cf0272206c3f1837c8097010c20880cb00b90036453827f00b6132c03184ff1132010c20880cf0566012c11382f9045e019c00084c1001a1b0c02884db01ba490c88b86cf0ece053488940518086104418b82b3037a02d4028400d8086104415983310b2e10c423181e1038e20a400684da80cf010c20887770ee610a426d404b9132012c1a78d9900d6165c705806680d7132c03184ff1132010c20883310eee513c26d86cf0bca050c920841480cf132c03184ff1132012c1a78d990086104406782b30b2e1b0c03381bd029a03748898767222d019e265831700c613fc44c834f1b32165c36180430822033c15983310d9e02d43af84c300a2136c78b806708290146361875f0986010c20884ff019e04bc100842307fe18b420a809f120238b41df809d07a9012e265806309fe22643b080430822033c159843100a220a4922881510ca50ac26d810906a21ddc0de8d990d9e17bc09c847f0b2604bc21180af009619cc23183bf0aa6133c89c405180861044265831700a1018e265831700861044159833106ae010c2088829248a23cc03184da80cf1c5c0a1405b84fe016c27f806711e6136a033d361099604bc26d878d080e0b6423f834d1052010c20884db248a018e03192d280b7132c18b804308220acc02d812f0522136a02dc4cb0f1a010c20880cf04fe132c18b82b308460ffc20a889909160cc420382d908fe050c363877706a206f46cc86cf0b92) (ReplayFast.packedGroup 6 0x22540e7409d81ce00040018a77178631d418f85b3010a3184636853125a5024604880ef01ce000c04e813d1491027604880ef000604f43c88a4e8123020c0778091013a02a4081409d8646027419882b30885027607380ef013a000a081c0d1010a05ba04ec79102de16cc2fb409181de039c048835f1605024607380ef15fe0004564864d0916000c2d9808501ba241c06884c70152045c04884f309be197c8984091821e4bfc07780d101ce2bfc0008ac90c9a040c0548449098e14ec000832309163b94048912b0faa03d4430927d08ca027488e410381ce03bc0818afe822f000c07380ef15fe42a427990a7020702e457b40858d56000a041c0ef01062cd407387911601020e0738557022e03a4549853b01060214683810319f9020e08b80e70236020c0008bd901aa047c061c21b01850356000800309da035208fcb770c5e019400b8fe1017233f208dc0830002039c08b8bd9000633c409e8119952620b467e41178f22020e07380010006017c68c8c0119a20c4c14880550436316c1248561029635c2023c0830f2e011a08ac149000500c60188cfa822743e47c4819b2209044605780bb1fc5043641b81c0821347547df80b3237902d65eb8d0d19f601cc02580b52081041e162809280cf3ef405991ba809b15640268066820b0acc1648bcc820316fc0c7864f0b8903fe0738001024e2f5c3268651039d03f690f9209289244aa06cc0d91fe503ee168822b037606d4a0b937e81f316f403140ef826e000a047c1c3011e124c247911c81db03b40778493092e4222077c51f20ad03b6847909b09224182075c05300c613bc9df40e9827a000a008c01104050236165862f011a01947de40e78282000a055c32102a60b0405586b9049a0aaa06fc0df0b4a0cb206fc5a51a2103667f083fb1e91024e04980650afd034659280d10f222be2068c1410a59033e925826881930c8c190818e818f449c0c3920481870a8c61540c18f022ae200bc60d002d02ee1e48016817310cc00b40b58856005a059c3c3002d02be1e0801680c3018400b40a7899e005a052c3bd002d028e1db8016813f0ed400b409d8762005a04cc397002d02561e78016811b183c00b407d876e072a01fc00906b500b6003813e801b2ca40048ab1199200346864009801213a42b28575007e002431f84e90aca1bdc285853f0e4e12dc02c802d0f4100fe004940305fa501431f85650dee14f40c1844b1b521552016c0090dee13a41388755021a14742d9802d04b601ec9a282db287e49ba004c02d001100469c38010802700fc009402d8006159437b85b309d21474016807d0ae900b637b825b09d25014a0182f905e2005601b82d9060206ec131400d801a158400a81f10d46025200ac315002a00b4785800d0ac202343518c4a805b032c19c811b0fa21f4c922882b25a6047c2ad802d0562310a00ac00d0ac200543518098802b003416a86cf27ee501418a82b301960ce4148833f0ce2323c6bc82d909de005204cc2b3023617e204ac2b30672025419f8c4a812b0c541598339280a0a4419f8d788127135c00b408d862a0acc19c817326c60a4419f827f105220ac92287d325a622e427e8113013e357c00680a51ac9017e68c831705660ce40e48d708007000c006401b811a017c00d408d803616c407480ed1ed100fe01f80f7104d021e41d808701d203cc7c2408786ca435a015c02b07ca005a041cb010f0e2ce203cc439002d017602e8d8480ab00cc02a405f81ce03bc0758f7080ab2dd41648bb6809b0fec6ef4049802e01e445b867e808714e41258110807f3f7c0778f848007012444c88a700be00fc23e9337010e000c19c80010086155c0688791098a002416c822527ea513c23085130a121b3c3a580830ffa023444381230bca1f7c29087ad0a8a4cec02a837f0099023615482ed2485020e01f80491132229c0019337010e11f428780438b5a1412001c0490006144201fc0490f2200fc3268001098900fe02480830b8e00fc001805f114e00243c884e5011a024c2828557008a021c0658339020a22643b0800100861314112834f041211849ba825502860ca42a2829d061a1484269865f044e14cc22483e9085e198c0eb90fa812701244538899280a00da046c04900be229c1688008810f01243c8854a81070124453805f05b2002202fc08d04360124001879109ca024c2a58339000213144538899085a017c23e80870a09017e33280490f220004262842d038a000c27280930a960ce43268043020a229c44c84610372020c101853703ee202428287e30dee004413c805e81270234024800100861e44262800309ca0414453889906964cdc10d86f908c21994216833d038a020c0fb81fd047d02360248001044a01244538899011a0624004408d80921e44000800309ca229c44c854b044a501404680d10a09023604680490f22000426285c70c9a229c44c834f280a19ec23085050126025404c820d02d902663d48d990011025600b8f970866516a049c049114e2264a02808d00024f6c02480030b1a0374886869d22210236024879100061394453889908fa4cdc282854b01a2163406e91150d2a4432043c53708c1012e1ca801680931e24001800102d6012426e84bf0d1a1002024c0490f12021c1a38009044608740b580010006096c16b82eb0b32)))) (q (q (ReplayFast.packedGroup 6 0x86c164800501de039c000801500372bec5e98d0d0f32309200ac0130436005415d82c90033039c60680011792329407782ad15cd0056073885f0425004e16482a9000a039c01b803911e22dc41a4822b00261c2c72088548027039c16480550f062de2002c00501ce005407780130e36104a00ac78d0009004e0028013000a1e2400a80cd0aae03a4002871b0916039c001817f1a36158402d8d050032329437684b90e06039c00080030ac214f42ba84ed0cca2f5c67d9203081202d4614843d0b2e0e14017401981ce03a400280cd0e3605fc2ab805b1a0a00045eb84d10db24b4c3ee87df0fa61eb444a8021087a03540258cfa802b001438d80e70ed60922009c2c9062e0a42002c01d0106000c00984f309de000401380050cbe0244066848b01de03a403580dd025a011496c838b021200540318059009203c47e681111fe500563a3874d007e03ec9c140138036000c00a80050032020c013809101de039c000801d0cbe0334245807500263e2c72c80f701e6444c85582d904b2095c128803721f6082c2809106802704b4022801300b2061c992809b003e00ac9a7826906663caa00fc3d703c5004e022812d0cbe004c02985c10c4a36c41c886c504d24c9402b914b0465006e00180150002020c013800500320244066848b01de039c00d812d008a007c00980530b8218946d883910d8a09a499280570bae08ca00fc48b010603bc0138091019a0064002801b008a000432f8059264a007401e8fec803b001400c800101fe1e040ca401b8002197c80c912722620fec07f81950f0e073a00ac0050916024406680a7002a014c077801b025a4a9c000865f003e073c04880cd0032001405380010cbe007434d80be803b000432f921f01fe1e1c0ca4015874200ac2f583a52232449c0598f86800b020c0138091019a122c07780010006001427786c5016200541bf80a7003a0e4c0c3944d018e3e1c04a912e803b0dfc053838509de1b14058882f091603ac00d80dd008a036c02b826f0322010400e802d1fbe48848cf9205212241240328088805b0db4016809901463d647d48fef09123d1a016d0432112466414c91592421007699085e701a5006e88f912701463e1a00ac0030a7e11aa009c4f307bd00160018027027a00640418091019a03bc0738001003a13cc00a803b0036014c312811500a603342459321000a0b442e4808f01da004c20d806e80274494899848f22790016009800507361a5420b80308037000c00080e701de020c04880cd004e006409e801d00760f5c00a84f3091600b408a848b24f6033407a927d25fe021c00d82d9074e08cc08991790d3a131c040403b89e61034409802b0e76076a00ac0830006000407380ef012203340138019027a0074279848b0fca009c001813d091603bc09692d90106011406e822b0002039c04880cd003200742798077108a06ec10d805300764afc00a4077804e000c09e848b01de04b496c8083008a0374115800101ce02440668019003a13cc9ad8269061e00ec0298625251204540a6845b00ee131c081808a80ef01dc21b823280ef0db4037c695006100ee17880dd257e49ec14f401d87e6122c0178359003a04b402292d9019d00be206881301ea1cec1f6933d01f2138a00ec0a709160d6400e930f000e00ec45b802f007e447c7c3905b013201f201fc753016d00be893875304c1007600e80691f0a44a40d480a5223a00bc119401d847200747c48065014608cc890802f85b2043200ec09f012a3df479d8f83005e16bc41b8f7f0d3a06742ec936e8033020c0138091019a122c07780e7000616cc04280dd01d201bc29f84df007e4934053821b27ee0b5430a840b003a08343a5806306e60d6478f80190096447489080951f0501be24580ef0006020c2d980dd01220334000865f00de03fc04280e7225601ac2798271226244d4263869d1a0901ae7c5912b00d60254051874511224482037c0010106009c32f80e9091603bc00185b301ba021404880cd062e01dc14882a91f1603dc89884f300dd01dea1587dd0fa60404785818a80df225c035d11b225602cc7c5403f807e039c01b82d9010a000c29f84df022a1034207835907da01ac135861f0d0501ae2b0851b251a1d0ca0b403f81ce00dc16c808500061584000865f0a7e137c926803f0372146c946874705f20bc40358062804f024406685570106000403b80ab01d2009c32f806f01ce0272013c0e901560244073808300ee03342ab802700de0276116810f013a207c54a406f8aae122c07780e700061dac2d9808509be027408d8569014e12f4545402781d202ac04880030002039c0418077019a122c07780ff00de16cc04280dd017a009c855406f891608b431387dd0fa6035c3be806e8157000c09e80aa817f122c05391311fda487c1ae80a3241d01de18b8291057e01da055c21b0002039c0418091019202fc08b811b031e29dc52a80ab1515046e0738027019a155c00194531dca0d0419c87d5013a21841558d090b66327a08bd42b05221f7416282bf0fa6294c3908b56817f000407380830122032410d8085017e040e14882c5046502fe0418085043600040738091019a155c05f80cd0aae0d0408180e70e4502fe04e8b7917b62a5416081530a7602fc40f410f86821c8c081c77d103e09fa06bc0d71522) (ReplayFast.packedGroup 5 0xb8442f801d0192008c5b78d0700ca01fa011c06d00ca024c03f8a92800f005c00382c7000615cc005801109d2138427380e7032e06fc007810b00c612a41f3878d01ce00045eb8d05152203fc02880730152010a00bc011039d001e00881cf0006139c27083890b960ae4005801706b24fc411c813d0b12169c1c58023000e22440088001005600bc034803100ca0184072815b0fce4a54446803b009e412c01c92268077130c07e8039202e12b48204039828a07640c7807101421bea018c3890b960ae47f187671fcd00be00184e7005e025404f92871e860fec7eb402f800613a427380d900ca028c072800f005e12bc25692190e3a485a017d01b07f644d2015c00309ce00ac017809520260fec874402f9e720fec7ba402ba1be1d9c86d4017800613a407382dd09d2217c124400b8022000c27084e7005622449f882b9039e002c0178fb904c2029400b402f812a3d041fd8fbe8057004401581ce805b00bc01680b3015e3ef2015c00309d2139c000804d01c6000c27484e700c612ac29a802b005f46dc7dc80bb23a500ae015800f0e4a019a016cfb5012a46ea015c19700ca3ed4057862f1f79005e25691c28023000c274801701ce00dc0cb8010802f000c274800309ce086c31780110006139c07384e1098604f4077800100ca005c05c802b17a233f45448cf50596236a015c2c50f2e00aa00ec003027a0c5c31780ef01ce007402a8027005a2adc3c28ab8805b024c02e40279752297c0138ac4803b01e400b8797001d005e03280171fc100565eb8b751a0a2a4402a831f012500463c4800f81de039c0008015001e02b400880ef16690046007800501ce000402f802d1ae1003e00980ef0002003c5678b4104362f0418b936310524914017400f8022000c00e801301de04f4356800f006200aa007c0ef15e2294400780d080630c4c00993630ab6071c414924525a62d9c10d8c1880572c7c5558d61004f0cd419f4011803a00140778001175e2cac5fc8ccb0436032c62880111acd0076009800501de000400e8baf16562fe410d8c51038e359a00ec26f000a03bc000801d0f0e217c0158b39180a07147938026805f22e45f7401d843600c2009c00501ce004c00e802f0436015401c8baf00631e1c42f8bba805f004c00e82b3000a03bc073802f16562cd4578885f008d00be009801d056600140008027005a1e1c015868d17f2041442f8c04805b33446c48c0118b6217c3608d928057314460c885f0f0e317a013cd671ae2330442f87871ae90086001853f06961c2c42a826b2551007e09e8ab2803b004c07780e7000200565bb8d191602030c5ec40138026)) (q (ReplayFast.packedGroup 4 0x5bc19a8011001600243c08d851e160cfc3e882c5248a2ee410d849918b9002e001813d001600463568002801703bc07380010016346400b885f01ce06bc68c400b8022073c3c680ef001600046008ab7060a2cd2008c003000e09da005c0e70015001e008800309d2039c0058011000613a427084e701de039c000813d000e005401383170f1a007200bcaff17ae3414548884f1949001e00184e9032e003c00b8007059e086c07780e7002204f427080010046008457f8bd71a0a2a444278018804700d467d40218bf2063c52781c714e5001e0088003027a139c27484e10042086c003402181de039c0008015004e0c5c046801d956e041c6c140078022000c0038017027a138427384e901de039c29f855f006e065c007801d00461654778802d06b24e140e0928300420922011cebb23ae3f0c12480b310be129ca1191be803b0bec2fc86b51a09005e001813d0022000c27484e109ce03bc07380bd004a005c0cb821b003a0b7407081b310be1a14011802b00524372015c0951ece3d2c4608f768047436485d905520264564875401da18a3da405980a3012a4304861812b2191005e073862f05c6432486280951ed1001e008800309d2039c003800b8066004a003c0010cbe000c09e80170016000c27484e109ce130c0738001000e) (q (ReplayFast.packedGroup 3 0x343c5d78b2b1af60b1419a833f003d002e003800501ce002c001813d01de0014003800f00221e5c5584011812e1e5c12f400f800e001407387891a1900260cb821b0026003c003800501de039c00080090035002e68087971af10026001813d000e0014077856d0f2e001c00280e71af20cfc0bf40078016001c001855f027a15d429f80110006157c00385750a7e04f400580e7000200243c88789087a04645ec401181ce00043c8877d17b61c8c08e8cf28017000c09e801501ce004468280ef15fe002c0048d1b068215740038003152202a42a09453194a031437f807a802b000c09e800b00120304005800901de) (ReplayFast.packedGroup 2 0xc0008007000a1694042856a8007001400380e71a1a000406f8789010a343a000c007000a03bc073800100060024074800d15f62f4c6808a8d075e1f44922800b0b6632846de8cf6801b03bc002800701ce03a40048003001616cc3c8800c8017001c00280e701bd00260018007000a03bc07380090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34043 : (runProg 6 (evenMask 217) (s34043,get4 s34043 0) p34043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h62 h64 h72 h80 h88 h103 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34043 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R (R Z6887 u70 70) u71 71),(R u1 Z4 1)⟩,⟨(R Z1171 u24 24),(R Z4648 u103 103),Z7760,(R Z1171 u24 24)⟩,⟨Z1948,(R Z5503 u120 120),Z1948,Z1948⟩,⟨Z2639,(R Z6132 u71 71),Z2639,Z2639⟩⟩,⟨⟨Z316,Z3763,(R (R Z7129 u71 71) u104 104),Z316⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨Z2184,(R Z5627 u103 103),Z2184,Z2184⟩,⟨(R Z2835 u120 120),Z6412,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4210,Z7323,(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5265,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z5732,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,(R Z6624 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z959,Z4515,Z7553,Z959⟩,⟨Z1750,Z5376,Z1750,Z1750⟩,⟨(R u49 Z2497 49),Z5844,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6768 u68 68),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z6946 u70 70),(R u65 Z34 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4682,(R Z7799 u104 104),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1998,(R Z5534 u103 103),Z1998,Z1998⟩,⟨Z2668,Z6184,Z2668,Z2668⟩⟩,⟨⟨(R u12 Z460 12),Z3824,(R Z7165 u71 71),(R u12 Z460 12)⟩,⟨Z1409,Z5156,Z1409,Z1409⟩,⟨Z2214,Z5657,Z2214,Z2214⟩,⟨Z2893,Z6498,Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),Z4277,Z7364,(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5291 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2325 109),(R Z5757 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3055,Z6676,Z3055,Z3055⟩⟩,⟨⟨Z998,(R Z4540 u120 120),(R Z7606 u104 104),Z998⟩,⟨(R Z1813 u103 103),(R Z5394 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),(R Z5966 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R Z6803 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R (R Z7001 u70 70) u104 104),Z88⟩,⟨Z1322,(R Z4719 u120 120),Z7844,Z1322⟩,⟨(R Z2052 u8 8),(R Z5561 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2731,Z6238,Z2731,Z2731⟩⟩,⟨⟨Z510,Z3868,Z7238,Z510⟩,⟨(R u12 Z1427 12),Z5202,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2241,(R Z5684 u103 103),Z2241,Z2241⟩,⟨Z2986,Z6528,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4399,Z7491,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1569 29),Z5324,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2359 109),Z5780,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3080,(R (R Z6720 u68 68) u70 70),Z3080,Z3080⟩⟩,⟨⟨(R Z1039 u68 68),Z4568,Z7695,(R Z1039 u68 68)⟩,⟨Z1830,Z5428,Z1830,Z1830⟩,⟨(R u113 Z2551 113),(R Z6006 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,(R Z6835 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3710,(R Z7066 u71 71),(R u12 Z150 12)⟩,⟨Z1353,Z5085,Z1353,Z1353⟩,⟨Z2156,Z5587,Z2156,Z2156⟩,⟨(R Z2785 u126 126),Z6284,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z563 u76 76),Z4155,(R Z7270 u104 104),(R Z563 u76 76)⟩,⟨(R Z1464 u76 76),Z5235,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2269,(R Z5713 u120 120),Z2269,Z2269⟩,⟨Z3018,Z6578,Z3018,Z3018⟩⟩,⟨⟨Z922,Z4470,Z7525,Z922⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5354,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2411 109),(R Z5820 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6746 u68 68) u71 71),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1120,(R Z4607 u120 120),Z7718,Z1120⟩,⟨(R (R Z1867 u68 68) u104 104),Z5468,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2589 49),(R Z6064 u70 70),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3464,(R (R Z6857 u68 68) u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R (R Z6895 u70 70) u71 71),(R u65 Z20 65)⟩,⟨(R u88 Z1178 88),(R Z4658 u120 120),(R Z7771 u104 104),(R u88 Z1178 88)⟩,⟨(R Z1971 u104 104),Z5516,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2645,(R Z6144 u71 71),Z2645,Z2645⟩⟩,⟨⟨(R Z323 u8 8),Z3774,(R Z7138 u71 71),(R Z323 u8 8)⟩,⟨Z1389,(R Z5140 u103 103),Z1389,Z1389⟩,⟨Z2188,Z5633,Z2188,Z2188⟩,⟨(R Z2839 u103 103),Z6422,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4227,Z7343,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z5271,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z5737,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,Z6636,Z3043,Z3043⟩⟩,⟨⟨Z971,(R Z4524 u103 103),(R Z7580 u104 104),Z971⟩,⟨Z1759,Z5381,Z1759,Z1759⟩,⟨(R u113 Z2506 113),(R Z5857 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6773 u68 68),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z6953 u70 70),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R Z4694 u120 120),(R Z7804 u104 104),(R u29 Z1255 29)⟩,⟨Z2003,(R Z5538 u120 120),Z2003,Z2003⟩,⟨(R Z2676 u120 120),(R Z6202 u104 104),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u12 Z472 12),Z3843,Z7181,(R u12 Z472 12)⟩,⟨Z1413,(R (R Z5168 u103 103) u120 120),Z1413,Z1413⟩,⟨Z2220,Z5665,Z2220,Z2220⟩,⟨(R u113 Z2928 113),Z6506,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4295,(R Z7371 u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1532 93),(R Z5299 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),(R (R Z5764 u103 103) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3059 64),Z6682,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1005,Z4544,Z7618,Z1005⟩,⟨Z1818,(R Z5399 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R Z5978 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R Z6811 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R (R Z7009 u70 70) u104 104),(R u1 Z92 1)⟩,⟨Z1329,Z5062,Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z5567,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2743 62),Z6254,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u12 Z515 12),Z3879,Z7242,(R u12 Z515 12)⟩,⟨(R u12 Z1432 12),Z5211,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2247,(R Z5694 u120 120),Z2247,Z2247⟩,⟨(R Z2994 u126 126),Z6544,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4422,Z7495,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5334,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z5787,Z2382,Z2382⟩,⟨Z3087,(R (R Z6725 u68 68) u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4576 u120 120),Z7700,(R u29 Z1057 29)⟩,⟨Z1834,Z5443,Z1834,Z1834⟩,⟨(R u113 Z2555 113),(R Z6014 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3385,(R Z6841 u68 68),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z194,Z3719,(R (R Z7087 u71 71) u104 104),Z194⟩,⟨Z1357,(R Z5098 u120 120),Z1357,Z1357⟩,⟨Z2160,Z5595,Z2160,Z2160⟩,⟨Z2791,Z6358,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z569 12),Z4167,Z7278,(R u12 Z569 12)⟩,⟨(R u29 Z1473 29),Z5248,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2274,Z5718,Z2274,Z2274⟩,⟨Z3023,Z6586,Z3023,Z3023⟩⟩,⟨⟨Z927,(R Z4483 u103 103),Z7533,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5363,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R Z5827 u103 103),Z2435,Z2435⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6753 u68 68),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u88 Z1132 88),Z4619,Z7728,(R u88 Z1132 88)⟩,⟨(R u45 Z1873 45),Z5480,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),(R Z6074 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R (R Z6861 u68 68) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z6908 u70 70),(R u65 Z24 65)⟩,⟨Z1187,Z4663,Z7778,Z1187⟩,⟨(R Z1975 u70 70),Z5523,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2649,(R Z6154 u71 71),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z421 1),Z3797,(R (R Z7145 u71 71) u104 104),(R u1 Z421 1)⟩,⟨Z1395,(R Z5144 u120 120),Z1395,Z1395⟩,⟨Z2198,(R Z5643 u120 120),Z2198,Z2198⟩,⟨(R u64 Z2845 64),Z6430,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4238 u120 120),Z7347,(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z5276,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z5742,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,Z6648,Z3047,Z3047⟩⟩,⟨⟨Z985,Z4530,Z7586,Z985⟩,⟨Z1763,Z5385,Z1763,Z1763⟩,⟨(R u113 Z2510 113),Z5867,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6795 u68 68),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R (R Z6963 u70 70) u104 104),(R u1 Z42 1)⟩,⟨(R u93 Z1292 93),Z4700,(R Z7810 u104 104),(R u93 Z1292 93)⟩,⟨Z2035,Z5546,Z2035,Z2035⟩,⟨(R Z2680 u120 120),Z6210,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z495,Z3850,Z7206,Z495⟩,⟨Z1418,(R Z5179 u120 120),Z1418,Z1418⟩,⟨Z2230,Z5669,Z2230,Z2230⟩,⟨Z2946,Z6513,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z806 80),Z4336,Z7378,(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),Z5304,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z5769,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3063 64),Z6694,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1017,Z4552,Z7625,Z1017⟩,⟨Z1822,(R Z5408 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R Z5990 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,(R Z6815 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R Z7027 u70 70),(R u1 Z102 1)⟩,⟨Z1336,Z5070,Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5574,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2754 62),Z6268,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z531,Z4138,(R Z7249 u104 104),Z531⟩,⟨Z1443,Z5223,Z1443,Z1443⟩,⟨(R u12 Z2252 12),(R Z5702 u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3000,Z6554,Z3000,Z3000⟩⟩,⟨⟨Z883,Z4446,(R Z7514 u104 104),Z883⟩,⟨(R u93 Z1595 93),Z5341,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2386 45),(R Z5795 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3094,(R (R Z6737 u68 68) u71 71),Z3094,Z3094⟩⟩,⟨⟨(R u93 Z1082 93),Z4588,(R Z7705 u104 104),(R u93 Z1082 93)⟩,⟨Z1838,(R Z5456 u103 103),Z1838,Z1838⟩,⟨Z2575,(R Z6022 u68 68),Z2575,Z2575⟩,⟨Z3451,(R (R Z6848 u68 68) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z256,Z3735,(R Z7098 u71 71),Z256⟩,⟨Z1362,Z5110,Z1362,Z1362⟩,⟨Z2171,(R Z5604 u120 120),Z2171,Z2171⟩,⟨Z2801,(R Z6372 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u12 Z579 12),(R Z4175 u120 120),Z7288,(R u12 Z579 12)⟩,⟨(R u93 Z1484 93),Z5255,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2282,Z5722,Z2282,Z2282⟩,⟨Z3028,(R Z6602 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z933,Z4492,(R Z7541 u104 104),Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5367,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2468 80),(R (R Z5832 u103 103) u120 120),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3258 u128 128),(R Z6757 u68 68),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1148,(R Z4627 u103 103),Z7738,Z1148⟩,⟨(R Z1920 u103 103),Z5489,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6084 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3500,(R Z6866 u68 68),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z6925 u70 70),(R u65 Z28 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4675,Z7785,(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1984,Z5529,Z1984,Z1984⟩,⟨Z2653,Z6170,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R Z7154 u71 71),(R u65 Z446 65)⟩,⟨Z1403,Z5151,Z1403,Z1403⟩,⟨Z2210,(R Z5649 u120 120),Z2210,Z2210⟩,⟨Z2852,Z6440,Z2852,Z2852⟩⟩,⟨⟨(R Z722 u70 70),Z4243,Z7355,(R Z722 u70 70)⟩,⟨(R u29 Z1505 29),(R Z5286 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),(R Z5747 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,Z6660,Z3051,Z3051⟩⟩,⟨⟨Z991,Z4535,Z7598,Z991⟩,⟨Z1788,(R Z5390 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2514 113),(R (R Z5958 u68 68) u71 71),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3283 64),(R Z6799 u68 68),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R Z6986 u70 70),(R u65 Z69 65)⟩,⟨Z1307,(R Z4710 u120 120),Z7833,Z1307⟩,⟨Z2042,Z5554,Z2042,Z2042⟩,⟨(R u113 Z2713 113),Z6218,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3856,Z7213,(R Z506 u76 76)⟩,⟨Z1422,(R Z5189 u120 120),Z1422,Z1422⟩,⟨Z2237,Z5679,Z2237,Z2237⟩,⟨(R u62 Z2965 62),Z6520,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4356 u120 120),Z7390,(R u80 Z813 80)⟩,⟨(R u29 Z1565 29),Z5311,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),(R Z5775 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3069 64),(R (R Z6714 u68 68) u70 70),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u88 Z1026 88),(R Z4560 u103 103),Z7690,(R u88 Z1026 88)⟩,⟨Z1826,(R Z5414 u120 120),Z1826,Z1826⟩,⟨(R u49 Z2531 49),(R (R Z5998 u68 68) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R (R Z6831 u68 68) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R (R Z7060 u71 71) u104 104),(R u65 Z129 65)⟩,⟨Z1347,(R Z5080 u103 103),Z1347,Z1347⟩,⟨Z2144,Z5580,Z2144,Z2144⟩,⟨(R (R Z2781 u120 120) u126 126),Z6276,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z559 u76 76),Z4147,(R Z7266 u104 104),(R Z559 u76 76)⟩,⟨Z1454,Z5230,Z1454,Z1454⟩,⟨(R u12 Z2258 12),(R Z5709 u103 103),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3009,(R Z6570 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z906,(R Z4454 u120 120),Z7519,Z906⟩,⟨(R u88 Z1637 88),Z5347,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2396 45),(R Z5811 u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3101 u128 128),(R (R Z6741 u68 68) u71 71),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1114,Z4595,(R Z7710 u104 104),Z1114⟩,⟨Z1852,Z5461,Z1852,Z1852⟩,⟨(R u49 Z2579 49),(R Z6046 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3458,(R Z6852 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3741,(R Z7105 u71 71),(R Z270 u8 8)⟩,⟨Z1376,Z5121,Z1376,Z1376⟩,⟨Z2179,(R Z5613 u120 120),Z2179,Z2179⟩,⟨Z2813,Z6386,Z2813,Z2813⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4187,Z7314,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1489 93),Z5261,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2292 u76 76),(R Z5727 u103 103),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3032,(R Z6610 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z942,Z4502,Z7546,Z942⟩,⟨Z1734,Z5372,Z1734,Z1734⟩,⟨(R u49 Z2492 49),(R Z5839 u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3263,(R Z6761 u68 68),Z3263,Z3263⟩⟩,⟨⟨Z1166,(R (R Z4635 u103 103) u120 120),Z7749,Z1166⟩,⟨Z1938,Z5496,Z1938,Z1938⟩,⟨(R u113 Z2617 113),(R Z6114 u71 71),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3506,(R Z6874 u68 68),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R (R Z6888 u70 70) u71 71),(R u1 Z8 1)⟩,⟨(R Z1172 u24 24),Z4650,Z7761,(R Z1172 u24 24)⟩,⟨Z1949,(R Z5505 u120 120),Z1949,Z1949⟩,⟨Z2640,(R Z6134 u71 71),Z2640,Z2640⟩⟩,⟨⟨Z320,Z3765,(R Z7131 u71 71),Z320⟩,⟨Z1384,(R Z5134 u120 120),Z1384,Z1384⟩,⟨Z2185,(R (R Z5628 u103 103) u120 120),Z2185,Z2185⟩,⟨(R (R Z2836 u103 103) u120 120),Z6416,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4211,Z7325,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5267,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),Z5733,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3038,Z6630,Z3038,Z3038⟩⟩,⟨⟨Z960,Z4516,Z7557,Z960⟩,⟨Z1751,Z5377,Z1751,Z1751⟩,⟨(R u49 Z2500 49),(R Z5847 u120 120),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3269 64),(R Z6770 u68 68),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨Z35,Z3594,(R Z6949 u70 70),Z35⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4683,(R Z7800 u104 104),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1999,Z5535,Z1999,Z1999⟩,⟨Z2669,Z6192,Z2669,Z2669⟩⟩,⟨⟨Z466,Z3827,(R Z7168 u71 71),Z466⟩,⟨Z1410,(R Z5161 u120 120),Z1410,Z1410⟩,⟨Z2215,Z5658,Z2215,Z2215⟩,⟨(R u49 Z2895 49),Z6500,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z747 u16 16),Z4280,Z7365,(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5293,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2326 109),Z5760,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3056,Z6678,Z3056,Z3056⟩⟩,⟨⟨Z999,Z4541,(R Z7607 u104 104),Z999⟩,⟨(R Z1814 u103 103),(R Z5396 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),(R Z5968 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3320,(R Z6807 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R Z7002 u70 70),(R u1 Z89 1)⟩,⟨Z1323,(R Z4720 u120 120),Z7846,Z1323⟩,⟨(R Z2053 u8 8),(R (R Z5562 u103 103) u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2734,Z6244,Z2734,Z2734⟩⟩,⟨⟨(R Z511 u76 76),Z3874,Z7239,(R Z511 u76 76)⟩,⟨(R u12 Z1429 12),Z5203,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2242,Z5688,Z2242,Z2242⟩,⟨Z2987,Z6536,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4403,Z7492,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1580 93),Z5328,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z5782,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3081,(R (R Z6722 u68 68) u70 70),Z3081,Z3081⟩⟩,⟨⟨Z1042,Z4572,(R Z7697 u104 104),Z1042⟩,⟨Z1831,Z5432,Z1831,Z1831⟩,⟨(R u113 Z2552 113),(R Z6008 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3378,(R Z6836 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3715,(R Z7082 u71 71),(R u12 Z155 12)⟩,⟨Z1354,Z5091,Z1354,Z1354⟩,⟨Z2157,(R Z5590 u103 103),Z2157,Z2157⟩,⟨(R (R Z2786 u120 120) u126 126),Z6286,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z564,(R Z4159 u103 103),Z7273,Z564⟩,⟨(R Z1465 u76 76),Z5242,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2270,Z5714,Z2270,Z2270⟩,⟨Z3020,Z6580,Z3020,Z3020⟩⟩,⟨⟨Z924,Z4471,Z7526,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5358,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),(R Z5823 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6748 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4608 u120 120),Z7719,(R Z1121 u24 24)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5469 u120 120),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2590 49),(R Z6068 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3465,(R (R Z6858 u68 68) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R (R Z6897 u70 70) u71 71),(R u65 Z21 65)⟩,⟨(R u88 Z1179 88),(R Z4659 u120 120),(R Z7774 u104 104),(R u88 Z1179 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5517 u120 120),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2646,(R Z6146 u71 71),Z2646,Z2646⟩⟩,⟨⟨(R Z325 u8 8),Z3793,(R Z7139 u71 71),(R Z325 u8 8)⟩,⟨Z1391,Z5141,Z1391,Z1391⟩,⟨Z2189,(R Z5634 u120 120),Z2189,Z2189⟩,⟨Z2841,Z6424,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4231,Z7344,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5272,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,Z6638,Z3044,Z3044⟩⟩,⟨⟨Z979,Z4526,Z7581,Z979⟩,⟨Z1760,(R Z5382 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2507 113),(R Z5859 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6774 u68 68),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z6954 u70 70),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),(R Z4695 u120 120),(R Z7805 u104 104),(R u93 Z1281 93)⟩,⟨Z2031,Z5539,Z2031,Z2031⟩,⟨(R Z2677 u120 120),(R Z6204 u104 104),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u12 Z475 12),Z3845,Z7183,(R u12 Z475 12)⟩,⟨Z1414,(R Z5169 u103 103),Z1414,Z1414⟩,⟨Z2223,Z5666,Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z6508,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4296,(R Z7372 u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1534 93),Z5300,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R Z5765 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3060,Z6684,Z3060,Z3060⟩⟩,⟨⟨Z1009,Z4549,Z7619,Z1009⟩,⟨Z1819,Z5403,Z1819,Z1819⟩,⟨(R u49 Z2524 49),(R Z5980 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z6812 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R (R Z7010 u70 70) u104 104),(R u1 Z99 1)⟩,⟨Z1330,Z5063,Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R Z5568 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2748 62),Z6256,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u12 Z518 12),Z3881,Z7244,(R u12 Z518 12)⟩,⟨(R u12 Z1433 12),Z5217,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u12 Z2249 12),Z5695,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2996,Z6548,Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,Z7496,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5335,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),(R Z5791 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3088,(R (R Z6731 u68 68) u71 71),Z3088,Z3088⟩⟩,⟨⟨(R u93 Z1070 93),Z4579,Z7701,(R u93 Z1070 93)⟩,⟨Z1835,(R Z5450 u120 120),Z1835,Z1835⟩,⟨(R u113 Z2556 113),(R Z6016 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3405,(R Z6842 u68 68),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3721,(R Z7089 u71 71),(R u1 Z195 1)⟩,⟨Z1358,Z5103,Z1358,Z1358⟩,⟨Z2162,Z5598,Z2162,Z2162⟩,⟨Z2795,Z6366,Z2795,Z2795⟩⟩,⟨⟨(R u12 Z573 12),Z4171,Z7279,(R u12 Z573 12)⟩,⟨(R u29 Z1474 29),Z5249,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2276,Z5719,Z2276,Z2276⟩,⟨Z3024,Z6588,Z3024,Z3024⟩⟩,⟨⟨Z930,Z4487,Z7535,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5364,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2441 64),(R (R Z5828 u103 103) u120 120),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3211,(R Z6754 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z1134 88),Z4620,(R Z7733 u104 104),(R u88 Z1134 88)⟩,⟨(R u45 Z1886 45),(R Z5483 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2604 113),(R Z6076 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,(R Z6863 u68 68),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R Z6911 u70 70),(R u65 Z25 65)⟩,⟨(R Z1200 u71 71),Z4670,Z7782,(R Z1200 u71 71)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5524 u103 103),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2650,(R Z6156 u71 71),Z2650,Z2650⟩⟩,⟨⟨Z429,Z3799,(R (R Z7146 u71 71) u104 104),Z429⟩,⟨Z1396,Z5145,Z1396,Z1396⟩,⟨Z2199,Z5644,Z2199,Z2199⟩,⟨Z2846,Z6432,Z2846,Z2846⟩⟩,⟨⟨(R Z694 u16 16),(R Z4239 u120 120),Z7348,(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5277 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),(R Z5743 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3048,Z6654,Z3048,Z3048⟩⟩,⟨⟨Z986,Z4531,Z7590,Z986⟩,⟨Z1765,(R Z5386 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R Z5870 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6796 u68 68),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z6965 u70 70),(R u1 Z43 1)⟩,⟨(R u93 Z1293 93),Z4706,Z7820,(R u93 Z1293 93)⟩,⟨Z2036,(R Z5547 u120 120),Z2036,Z2036⟩,⟨Z2681,Z6212,Z2681,Z2681⟩⟩,⟨⟨Z502,Z3852,(R Z7207 u104 104),Z502⟩,⟨(R u12 Z1419 12),Z5180,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2233,Z5671,Z2233,Z2233⟩,⟨(R u62 Z2947 62),Z6514,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u80 Z807 80),Z4347,Z7379,(R u80 Z807 80)⟩,⟨(R u29 Z1555 29),Z5306,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5770 u120 120),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u64 Z3065 64),Z6696,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u88 Z1020 88),Z4553,Z7628,(R u88 Z1020 88)⟩,⟨Z1823,Z5409,Z1823,Z1823⟩,⟨(R u49 Z2528 49),(R Z5992 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,(R Z6816 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,(R Z7029 u70 70),(R u1 Z103 1)⟩,⟨Z1341,Z5075,Z1341,Z1341⟩,⟨Z2133,Z5576,Z2133,Z2133⟩,⟨Z2757,Z6270,Z2757,Z2757⟩⟩,⟨⟨Z555,Z4143,Z7251,Z555⟩,⟨Z1446,Z5224,Z1446,Z1446⟩,⟨Z2253,(R Z5704 u120 120),Z2253,Z2253⟩,⟨Z3002,Z6556,Z3002,Z3002⟩⟩,⟨⟨Z894,Z4447,Z7515,Z894⟩,⟨Z1604,Z5342,Z1604,Z1604⟩,⟨(R u45 Z2393 45),(R Z5798 u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3098,(R (R Z6738 u68 68) u71 71),Z3098,Z3098⟩⟩,⟨⟨Z1091,(R Z4589 u103 103),(R Z7706 u104 104),Z1091⟩,⟨Z1839,Z5458,Z1839,Z1839⟩,⟨(R u49 Z2576 49),(R Z6024 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R Z6849 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z267,Z3737,(R (R Z7099 u71 71) u104 104),Z267⟩,⟨Z1364,(R Z5111 u120 120),Z1364,Z1364⟩,⟨Z2176,Z5605,Z2176,Z2176⟩,⟨Z2803,Z6374,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z580 12),(R Z4176 u120 120),Z7307,(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),Z5258,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2285,Z5724,Z2285,Z2285⟩,⟨Z3029,(R Z6604 u104 104),Z3029,Z3029⟩⟩,⟨⟨Z934,Z4495,(R Z7542 u104 104),Z934⟩,⟨Z1712,Z5368,Z1712,Z1712⟩,⟨(R u80 Z2474 80),(R (R Z5834 u103 103) u120 120),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3259 u128 128),(R Z6758 u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1160,(R Z4631 u103 103),(R Z7741 u104 104),Z1160⟩,⟨Z1924,(R Z5490 u120 120),Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R Z6088 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,(R Z6869 u68 68),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,(R Z6926 u70 70),(R u65 Z30 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4676,Z7789,(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1987,Z5531,Z1987,Z1987⟩,⟨Z2654,Z6172,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z447 65),Z3816,(R Z7156 u71 71),(R u65 Z447 65)⟩,⟨Z1406,Z5152,Z1406,Z1406⟩,⟨Z2211,Z5653,Z2211,Z2211⟩,⟨(R u64 Z2854 64),Z6444,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z724,Z4250,Z7357,Z724⟩,⟨(R u29 Z1506 29),(R Z5287 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),(R Z5749 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,Z6664,Z3052,Z3052⟩⟩,⟨⟨Z992,Z4536,Z7599,Z992⟩,⟨Z1789,(R Z5391 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2515 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3284 64),(R Z6800 u68 68),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z6987 u70 70),(R u65 Z70 65)⟩,⟨Z1316,(R Z4711 u120 120),Z7834,Z1316⟩,⟨Z2044,(R Z5555 u120 120),Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z6220,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3857,Z7221,(R Z507 u76 76)⟩,⟨(R u12 Z1423 12),Z5196,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2238,(R Z5681 u103 103),Z2238,Z2238⟩,⟨Z2970,Z6522,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4366,Z7392,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1566 29),(R Z5319 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5776,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u64 Z3070 64),(R (R Z6715 u68 68) u70 70),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u88 Z1028 88),Z4563,Z7691,(R u88 Z1028 88)⟩,⟨Z1827,Z5416,Z1827,Z1827⟩,⟨(R u49 Z2532 49),(R (R Z6000 u68 68) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,(R Z6832 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R Z7061 u71 71),(R u65 Z130 65)⟩,⟨Z1348,Z5081,Z1348,Z1348⟩,⟨Z2150,(R Z5581 u120 120),Z2150,Z2150⟩,⟨(R (R Z2782 u120 120) u126 126),Z6278,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z560 u76 76),Z4148,(R Z7267 u104 104),(R Z560 u76 76)⟩,⟨(R Z1460 u76 76),(R Z5231 u120 120),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u12 Z2260 12),Z5710,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3011,(R Z6572 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z907,Z4458,Z7522,Z907⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5348 u120 120),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2397 45),(R Z5813 u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3102,(R (R Z6742 u68 68) u71 71),Z3102,Z3102⟩⟩,⟨⟨(R Z1117 u24 24),Z4599,Z7713,(R Z1117 u24 24)⟩,⟨Z1858,Z5463,Z1858,Z1858⟩,⟨(R u49 Z2586 49),(R Z6058 u70 70),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3460,(R Z6853 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),Z3756,(R Z7122 u71 71),(R Z271 u8 8)⟩,⟨Z1380,(R Z5123 u120 120),Z1380,Z1380⟩,⟨Z2180,Z5616,Z2180,Z2180⟩,⟨Z2828,Z6394,Z2828,Z2828⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4188,Z7315,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2293 u76 76),(R (R Z5728 u103 103) u120 120),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3033,(R Z6612 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z943,Z4510,Z7547,Z943⟩,⟨Z1735,Z5373,Z1735,Z1735⟩,⟨(R u49 Z2493 49),Z5840,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6762 u68 68),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z1167,(R (R Z4636 u103 103) u120 120),Z7750,Z1167⟩,⟨Z1940,(R Z5499 u120 120),Z1940,Z1940⟩,⟨Z2626,(R Z6120 u71 71),Z2626,Z2626⟩,⟨Z3512,(R Z6875 u68 68),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R (R Z6892 u70 70) u71 71),(R u1 Z18 1)⟩,⟨(R Z1173 u24 24),Z4651,(R Z7769 u104 104),(R Z1173 u24 24)⟩,⟨Z1956,Z5507,Z1956,Z1956⟩,⟨Z2642,(R (R Z6138 u71 71) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R Z321 u8 8),Z3767,(R Z7133 u71 71),(R Z321 u8 8)⟩,⟨Z1385,Z5138,Z1385,Z1385⟩,⟨Z2186,(R Z5631 u103 103),Z2186,Z2186⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6418 u104 104),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4224 u103 103),Z7326,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5269 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),(R Z5734 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3041,Z6632,Z3041,Z3041⟩⟩,⟨⟨Z962,Z4519,Z7559,Z962⟩,⟨Z1755,(R Z5378 u120 120),Z1755,Z1755⟩,⟨(R u49 Z2502 49),(R Z5849 u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3271 64),(R (R Z6771 u68 68) u104 104),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z6950 u70 70),(R u1 Z36 1)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4690,(R Z7801 u104 104),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2001,Z5536,Z2001,Z2001⟩,⟨Z2674,Z6198,Z2674,Z2674⟩⟩,⟨⟨(R u12 Z470 12),Z3830,Z7177,(R u12 Z470 12)⟩,⟨Z1411,(R Z5165 u103 103),Z1411,Z1411⟩,⟨Z2217,(R Z5659 u120 120),Z2217,Z2217⟩,⟨(R u49 Z2901 49),(R Z6502 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4288,Z7366,(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5294 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),(R Z5761 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3057 64),Z6680,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1003,Z4542,(R Z7608 u104 104),Z1003⟩,⟨Z1815,Z5397,Z1815,Z1815⟩,⟨(R u113 Z2521 113),(R Z5974 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3321,(R Z6809 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R Z7003 u70 70),(R u1 Z90 1)⟩,⟨Z1327,Z4726,Z1327,Z1327⟩,⟨(R Z2055 u8 8),(R Z5563 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u62 Z2736 62),Z6250,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z512,Z3875,(R Z7240 u104 104),Z512⟩,⟨(R u12 Z1430 12),(R Z5204 u120 120),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2243,(R Z5689 u120 120),Z2243,Z2243⟩,⟨Z2988,(R Z6538 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4404,(R Z7493 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5329,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),(R Z5783 u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3082,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4574 u120 120),Z7698,(R u29 Z1044 29)⟩,⟨Z1832,Z5438,Z1832,Z1832⟩,⟨(R u113 Z2553 113),(R Z6010 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3380,(R Z6839 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3716,(R Z7084 u71 71),(R u12 Z161 12)⟩,⟨Z1355,Z5093,Z1355,Z1355⟩,⟨Z2158,Z5593,Z2158,Z2158⟩,⟨Z2787,Z6288,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z567 12),Z4162,Z7274,(R u12 Z567 12)⟩,⟨(R u29 Z1469 29),(R Z5243 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2271,Z5716,Z2271,Z2271⟩,⟨Z3021,Z6582,Z3021,Z3021⟩⟩,⟨⟨Z925,Z4475,Z7528,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5359 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6750 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 Z1122 88),Z4611,Z7723,(R u88 Z1122 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5474,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2591 49),(R (R Z6070 u70 70) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3467,(R (R Z6859 u68 68) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R Z6903 u70 70),(R u65 Z22 65)⟩,⟨(R u88 Z1181 88),(R Z4660 u120 120),Z7776,(R u88 Z1181 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5521,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2647,(R Z6148 u71 71),Z2647,Z2647⟩⟩,⟨⟨Z406,Z3794,(R Z7141 u71 71),Z406⟩,⟨Z1392,Z5142,Z1392,Z1392⟩,⟨Z2192,Z5637,Z2192,Z2192⟩,⟨(R u64 Z2842 64),Z6426,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4235,(R Z7345 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5273 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R Z5739 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,Z6640,Z3045,Z3045⟩⟩,⟨⟨Z983,Z4527,Z7582,Z983⟩,⟨Z1761,Z5383,Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R Z5863 u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6775 u68 68),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z6955 u70 70),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),(R Z4696 u120 120),(R Z7806 u104 104),(R u93 Z1286 93)⟩,⟨Z2032,Z5541,Z2032,Z2032⟩,⟨Z2678,Z6206,Z2678,Z2678⟩⟩,⟨⟨Z478,Z3847,Z7185,Z478⟩,⟨Z1415,Z5172,Z1415,Z1415⟩,⟨Z2224,Z5667,Z2224,Z2224⟩,⟨(R u113 Z2934 113),Z6510,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4300 u120 120),(R Z7375 u104 104),(R Z776 u71 71)⟩,⟨(R Z1552 u126 126),Z5302,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5767 u103 103),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3061,Z6690,Z3061,Z3061⟩⟩,⟨⟨(R Z1015 u24 24),Z4550,Z7623,(R Z1015 u24 24)⟩,⟨Z1820,(R Z5404 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R Z5986 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3333,(R Z6813 u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R Z7017 u70 70),(R u1 Z100 1)⟩,⟨Z1333,Z5068,Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z5572,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2749 62),Z6260,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u12 Z519 12),Z3884,Z7245,(R u12 Z519 12)⟩,⟨Z1440,(R Z5218 u120 120),Z1440,Z1440⟩,⟨Z2250,Z5697,Z2250,Z2250⟩,⟨(R Z2997 u126 126),Z6550,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4438 u103 103),Z7497,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5336 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2384 45),(R (R Z5792 u103 103) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3092,(R (R Z6734 u68 68) u71 71),Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1076 93),Z4580,Z7702,(R u93 Z1076 93)⟩,⟨Z1836,Z5451,Z1836,Z1836⟩,⟨(R u113 Z2557 113),(R Z6018 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,(R Z6843 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3724,(R Z7091 u71 71),(R u1 Z200 1)⟩,⟨Z1359,Z5104,Z1359,Z1359⟩,⟨Z2164,Z5601,Z2164,Z2164⟩,⟨Z2796,Z6368,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z574 12),Z4172,Z7281,(R u12 Z574 12)⟩,⟨(R u29 Z1477 29),Z5253,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2279,Z5720,Z2279,Z2279⟩,⟨Z3025,Z6592,Z3025,Z3025⟩⟩,⟨⟨Z931,Z4490,(R Z7539 u104 104),Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5365 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2452 64),(R Z5829 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3216 64),(R Z6755 u68 68),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u88 Z1136 88),(R Z4623 u103 103),Z7734,(R u88 Z1136 88)⟩,⟨(R u109 Z1905 109),(R (R Z5484 u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R Z6080 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R Z6864 u68 68),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z6921 u70 70),(R u65 Z26 65)⟩,⟨(R u88 Z1228 88),Z4671,Z7783,(R u88 Z1228 88)⟩,⟨Z1978,Z5527,Z1978,Z1978⟩,⟨Z2651,(R Z6160 u71 71),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R (R Z7150 u71 71) u104 104),(R u65 Z434 65)⟩,⟨Z1400,Z5147,Z1400,Z1400⟩,⟨Z2203,Z5646,Z2203,Z2203⟩,⟨(R u64 Z2848 64),Z6434,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4240 u120 120),Z7349,(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z5280,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z5744,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,Z6656,Z3049,Z3049⟩⟩,⟨⟨Z988,Z4533,Z7591,Z988⟩,⟨Z1770,Z5387,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R Z5954 u68 68) u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3281 64),(R Z6797 u68 68),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z6982 u70 70),(R u1 Z44 1)⟩,⟨(R u93 Z1299 93),Z4707,Z7824,(R u93 Z1299 93)⟩,⟨Z2038,Z5550,Z2038,Z2038⟩,⟨(R u49 Z2682 49),Z6214,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z504,Z3854,Z7209,Z504⟩,⟨Z1420,(R Z5183 u120 120),Z1420,Z1420⟩,⟨Z2235,Z5675,Z2235,Z2235⟩,⟨(R u62 Z2958 62),Z6516,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4351,Z7383,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1556 29),(R Z5307 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),Z5773,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3066,Z6704,Z3066,Z3066⟩⟩,⟨⟨(R u88 Z1022 88),Z4555,Z7688,(R u88 Z1022 88)⟩,⟨Z1824,Z5411,Z1824,Z1824⟩,⟨(R u49 Z2529 49),(R Z5994 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,(R Z6829 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R Z7047 u71 71),(R u1 Z104 1)⟩,⟨Z1344,Z5077,Z1344,Z1344⟩,⟨Z2136,(R Z5577 u120 120),Z2136,Z2136⟩,⟨Z2770,Z6272,Z2770,Z2770⟩⟩,⟨⟨Z557,Z4145,(R Z7257 u104 104),Z557⟩,⟨Z1448,(R Z5227 u103 103),Z1448,Z1448⟩,⟨(R u12 Z2255 12),Z5706,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3005,Z6560,Z3005,Z3005⟩⟩,⟨⟨Z904,Z4451,Z7516,Z904⟩,⟨Z1606,Z5343,Z1606,Z1606⟩,⟨(R u45 Z2394 45),(R Z5803 u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3099 u128 128),(R (R Z6739 u68 68) u71 71),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1095,(R Z4592 u103 103),(R Z7707 u104 104),Z1095⟩,⟨Z1846,Z5459,Z1846,Z1846⟩,⟨(R u49 Z2577 49),(R Z6034 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,(R Z6850 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3738,(R Z7101 u71 71),(R Z268 u8 8)⟩,⟨Z1368,Z5115,Z1368,Z1368⟩,⟨Z2177,Z5607,Z2177,Z2177⟩,⟨Z2807,Z6378,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z581 12),Z4179,Z7309,(R u12 Z581 12)⟩,⟨(R u93 Z1487 93),Z5259,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2290 u76 76),(R Z5725 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3030,(R Z6606 u104 104),Z3030,Z3030⟩⟩,⟨⟨Z936,Z4496,(R Z7543 u104 104),Z936⟩,⟨Z1723,(R Z5369 u120 120),Z1723,Z1723⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5836 u103 103),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3260 u128 128),(R Z6759 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1161,(R Z4632 u103 103),(R Z7742 u104 104),Z1161⟩,⟨Z1936,Z5494,Z1936,Z1936⟩,⟨(R u113 Z2615 113),(R Z6092 u70 70),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3503,(R Z6870 u68 68),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R Z6927 u70 70),(R u65 Z31 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4678 u120 120),(R Z7797 u104 104),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1990,Z5532,Z1990,Z1990⟩,⟨Z2662,Z6178,Z2662,Z2662⟩⟩,⟨⟨Z455,Z3821,(R Z7159 u71 71),Z455⟩,⟨Z1407,(R Z5153 u120 120),Z1407,Z1407⟩,⟨Z2212,(R Z5655 u103 103),Z2212,Z2212⟩,⟨(R u64 Z2857 64),Z6496,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z741,Z4251,(R Z7362 u104 104),Z741⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5288 u103 103) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2323 109),Z5751,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3053 64),Z6668,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z993,(R Z4538 u120 120),Z7601,Z993⟩,⟨Z1791,(R Z5392 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2516 113),(R Z5962 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,(R Z6801 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R Z6990 u70 70),(R u65 Z71 65)⟩,⟨Z1318,(R Z4712 u120 120),Z7835,Z1318⟩,⟨Z2047,(R Z5559 u103 103),Z2047,Z2047⟩,⟨(R u113 Z2719 113),Z6224,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3861,Z7222,(R Z508 u76 76)⟩,⟨Z1424,Z5197,Z1424,Z1424⟩,⟨Z2239,(R Z5682 u103 103),Z2239,Z2239⟩,⟨Z2975,Z6524,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4379,Z7393,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1567 29),Z5322,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z5778,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3071 64),(R (R Z6717 u68 68) u70 70),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z1030,Z4564,Z7692,Z1030⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R Z6002 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3372,(R Z6833 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3696,(R Z7062 u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1349,Z5083,Z1349,Z1349⟩,⟨Z2151,(R Z5583 u120 120),Z2151,Z2151⟩,⟨(R Z2783 u120 120),Z6280,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z561 u76 76),Z4151,(R Z7268 u104 104),(R Z561 u76 76)⟩,⟨(R Z1462 u76 76),Z5232,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u12 Z2261 12),Z5711,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3012,Z6574,Z3012,Z3012⟩⟩,⟨⟨Z908,Z4466,(R Z7523 u104 104),Z908⟩,⟨(R u88 Z1643 88),Z5349,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2398 45),Z5815,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3103 u128 128),(R (R Z6744 u68 68) u71 71),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z1118 u24 24),Z4603,Z7714,(R Z1118 u24 24)⟩,⟨(R Z1865 u104 104),Z5466,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2587 49),(R Z6060 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3462,(R Z6854 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z273 u8 8),Z3758,(R Z7123 u71 71),(R Z273 u8 8)⟩,⟨Z1381,Z5127,Z1381,Z1381⟩,⟨Z2182,Z5620,Z2182,Z2182⟩,⟨Z2831,Z6406,Z2831,Z2831⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4202,Z7316,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),(R Z5729 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3034,(R Z6616 u104 104),Z3034,Z3034⟩⟩,⟨⟨Z954,Z4511,Z7549,Z954⟩,⟨Z1736,(R Z5374 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2494 49),Z5842,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6765 u68 68),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4639 u103 103),Z7751,(R Z1169 u24 24)⟩,⟨Z1943,Z5500,Z1943,Z1943⟩,⟨Z2628,(R Z6126 u71 71),Z2628,Z2628⟩,⟨Z3527,(R Z6876 u68 68),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R (R (R Z6893 u70 70) u71 71) u104 104),(R u65 Z19 65)⟩,⟨(R u88 Z1175 88),Z4656,(R Z7770 u104 104),(R u88 Z1175 88)⟩,⟨Z1967,(R Z5513 u103 103),Z1967,Z1967⟩,⟨Z2644,(R (R Z6140 u71 71) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R Z322 u8 8),Z3773,(R (R Z7137 u71 71) u104 104),(R Z322 u8 8)⟩,⟨Z1388,Z5139,Z1388,Z1388⟩,⟨Z2187,Z5632,Z2187,Z2187⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6420 u104 104),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4226,Z7327,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5270,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5735,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3042,Z6634,Z3042,Z3042⟩⟩,⟨⟨Z967,(R Z4523 u103 103),Z7579,Z967⟩,⟨Z1756,Z5379,Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R Z5853 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3273 64),(R Z6772 u68 68),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R (R Z6951 u70 70) u104 104),(R u1 Z37 1)⟩,⟨Z1254,Z4691,(R Z7803 u104 104),Z1254⟩,⟨Z2002,Z5537,Z2002,Z2002⟩,⟨(R Z2675 u120 120),Z6200,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u12 Z471 12),Z3842,(R Z7180 u104 104),(R u12 Z471 12)⟩,⟨Z1412,(R Z5167 u103 103),Z1412,Z1412⟩,⟨Z2218,Z5660,Z2218,Z2218⟩,⟨(R u113 Z2921 113),(R Z6504 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,Z4292,(R Z7370 u104 104),Z750⟩,⟨(R u93 Z1531 93),Z5298,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R Z5762 u103 103),Z2329,Z2329⟩,⟨(R u64 Z3058 64),Z6681,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1004,Z4543,Z7612,Z1004⟩,⟨(R Z1817 u103 103),Z5398,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,(R Z5976 u68 68),Z2522,Z2522⟩,⟨Z3325,(R (R Z6810 u68 68) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z7005 u70 70),(R u1 Z91 1)⟩,⟨Z1328,Z4728,Z1328,Z1328⟩,⟨(R Z2056 u8 8),(R Z5565 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u62 Z2742 62),Z6252,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u12 Z513 12),Z3876,Z7241,(R u12 Z513 12)⟩,⟨Z1431,Z5205,Z1431,Z1431⟩,⟨(R u12 Z2246 12),Z5693,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2993 u126 126),(R Z6540 u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4407 u120 120),Z7494,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5332 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2364 109),(R Z5785 u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3086,(R (R Z6724 u68 68) u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4575 u120 120),Z7699,(R u29 Z1056 29)⟩,⟨Z1833,(R Z5439 u120 120),Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z6012 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3384,(R (R Z6840 u68 68) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3718,(R Z7086 u71 71),(R Z164 u8 8)⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨Z2159,(R Z5594 u120 120),Z2159,Z2159⟩,⟨Z2790,Z6350,Z2790,Z2790⟩⟩,⟨⟨(R u12 Z568 12),Z4163,Z7275,(R u12 Z568 12)⟩,⟨(R u29 Z1470 29),Z5247,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,(R Z5717 u103 103),Z2273,Z2273⟩,⟨Z3022,Z6584,Z3022,Z3022⟩⟩,⟨⟨Z926,Z4479,(R Z7531 u104 104),Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5360,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),(R Z5825 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6751 u68 68),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u88 Z1125 88),Z4618,Z7725,(R u88 Z1125 88)⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨(R u113 Z2602 113),(R (R Z6072 u70 70) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R (R Z6860 u68 68) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z6904 u70 70),(R u65 Z23 65)⟩,⟨(R u88 Z1183 88),Z4662,Z7777,(R u88 Z1183 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5522,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2648,(R Z6150 u71 71),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R Z7143 u71 71),(R u1 Z408 1)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨Z2197,(R Z5639 u120 120),Z2197,Z2197⟩,⟨Z2843,Z6428,Z2843,Z2843⟩⟩,⟨⟨Z671,Z4236,Z7346,Z671⟩,⟨Z1500,Z5274,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z5740,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,Z6644,Z3046,Z3046⟩⟩,⟨⟨Z984,Z4528,Z7583,Z984⟩,⟨Z1762,Z5384,Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R Z5865 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6793 u68 68),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z6962 u70 70),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),Z4699,(R Z7808 u104 104),(R u93 Z1287 93)⟩,⟨Z2033,(R Z5543 u103 103),Z2033,Z2033⟩,⟨(R Z2679 u120 120),Z6208,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z491,Z3848,Z7202,Z491⟩,⟨(R u12 Z1416 12),(R Z5174 u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2225,(R Z5668 u120 120),Z2225,Z2225⟩,⟨Z2942,Z6512,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4310,Z7377,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1553,(R Z5303 u120 120),Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z5768,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3062,Z6692,Z3062,Z3062⟩⟩,⟨⟨(R u88 Z1016 88),Z4551,Z7624,(R u88 Z1016 88)⟩,⟨Z1821,Z5405,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z5988 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3335,(R Z6814 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R Z7023 u70 70),(R u1 Z101 1)⟩,⟨Z1335,(R Z5069 u120 120),Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R Z5573 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2750,Z6266,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z522 12),Z4123,Z7248,(R u12 Z522 12)⟩,⟨Z1441,Z5219,Z1441,Z1441⟩,⟨(R u12 Z2251 12),(R Z5698 u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2999,Z6552,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4442,Z7513,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z5337,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),(R Z5793 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3093,(R (R Z6735 u68 68) u71 71),Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1077 93),Z4587,Z7703,(R u93 Z1077 93)⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z6020 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,(R Z6845 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3733,(R Z7096 u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1360,(R Z5107 u103 103),Z1360,Z1360⟩,⟨Z2170,Z5603,Z2170,Z2170⟩,⟨Z2797,(R Z6370 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z575 12),(R Z4174 u120 120),Z7285,(R u12 Z575 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5254 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2280,(R Z5721 u120 120),Z2280,Z2280⟩,⟨Z3026,Z6596,Z3026,Z3026⟩⟩,⟨⟨Z932,Z4491,(R Z7540 u104 104),Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5366,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u16 16),(R Z5831 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3237 u61 61),(R (R Z6756 u68 68) u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z1146 u70 70),(R Z4625 u103 103),Z7735,(R Z1146 u70 70)⟩,⟨(R u109 Z1906 109),(R Z5485 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),(R Z6082 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,(R Z6865 u68 68),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R (R Z6924 u70 70) u104 104),(R u65 Z27 65)⟩,⟨(R u88 Z1229 88),Z4672,Z7784,(R u88 Z1229 88)⟩,⟨Z1983,(R Z5528 u120 120),Z1983,Z1983⟩,⟨Z2652,(R Z6164 u71 71),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z441 65),Z3811,(R Z7152 u71 71),(R u65 Z441 65)⟩,⟨Z1402,(R Z5149 u103 103),Z1402,Z1402⟩,⟨Z2209,(R Z5647 u120 120),Z2209,Z2209⟩,⟨(R u64 Z2851 64),Z6436,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4242,Z7350,(R u80 Z709 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5281 u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2320 109),Z5746,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3050,Z6658,Z3050,Z3050⟩⟩,⟨⟨Z989,Z4534,(R Z7597 u104 104),Z989⟩,⟨Z1773,Z5389,Z1773,Z1773⟩,⟨(R u113 Z2513 113),(R (R Z5956 u68 68) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3282 64),(R (R Z6798 u68 68) u104 104),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R (R Z6984 u70 70) u104 104),(R u1 Z45 1)⟩,⟨Z1304,Z4708,Z7825,Z1304⟩,⟨Z2041,(R Z5551 u103 103),Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z6216,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,Z3855,Z7211,Z505⟩,⟨(R u12 Z1421 12),(R Z5187 u120 120),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2236,(R Z5676 u120 120),Z2236,Z2236⟩,⟨(R u62 Z2959 62),Z6518,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4352,Z7388,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1564 29),(R Z5309 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5774,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3067,(R (R (R Z6713 u68 68) u70 70) u71 71),Z3067,Z3067⟩⟩,⟨⟨Z1024,Z4556,(R Z7689 u104 104),Z1024⟩,⟨Z1825,(R Z5412 u120 120),Z1825,Z1825⟩,⟨(R u49 Z2530 49),(R Z5996 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,(R Z6830 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z7059 u71 71),(R u65 Z128 65)⟩,⟨Z1345,Z5079,Z1345,Z1345⟩,⟨Z2138,Z5578,Z2138,Z2138⟩,⟨Z2779,Z6274,Z2779,Z2779⟩⟩,⟨⟨Z558,Z4146,(R Z7265 u104 104),Z558⟩,⟨Z1452,Z5229,Z1452,Z1452⟩,⟨(R u12 Z2257 12),Z5708,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3006,Z6564,Z3006,Z3006⟩⟩,⟨⟨Z905,Z4452,Z7517,Z905⟩,⟨(R (R Z1627 u16 16) u24 24),Z5345,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2395 45),(R Z5807 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z6740 u68 68) u71 71) u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1101,Z4593,(R Z7709 u104 104),Z1101⟩,⟨Z1847,(R Z5460 u120 120),Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R Z6036 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R Z6851 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3739,(R Z7103 u71 71),(R Z269 u8 8)⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨Z2178,Z5612,Z2178,Z2178⟩,⟨Z2810,Z6382,Z2810,Z2810⟩⟩,⟨⟨(R u12 Z585 12),Z4186,(R Z7312 u104 104),(R u12 Z585 12)⟩,⟨(R u93 Z1488 93),(R Z5260 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2291 u76 76),(R Z5726 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3031,(R Z6608 u104 104),Z3031,Z3031⟩⟩,⟨⟨Z941,(R Z4498 u120 120),(R Z7544 u104 104),Z941⟩,⟨Z1730,Z5370,Z1730,Z1730⟩,⟨(R u49 Z2490 49),Z5838,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3261 u128 128),(R Z6760 u68 68),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1165,(R (R Z4634 u103 103) u120 120),Z7748,Z1165⟩,⟨Z1937,(R Z5495 u120 120),Z1937,Z1937⟩,⟨(R u113 Z2616 113),(R Z6108 u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3505,(R Z6871 u68 68),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R Z6928 u70 70),(R u65 Z32 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z4680 u120 120),(R Z7798 u104 104),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1996,Z5533,Z1996,Z1996⟩,⟨Z2663,Z6182,Z2663,Z2663⟩⟩,⟨⟨Z459,Z3823,(R Z7161 u71 71),Z459⟩,⟨Z1408,Z5154,Z1408,Z1408⟩,⟨Z2213,Z5656,Z2213,Z2213⟩,⟨(R Z2863 u24 24),Z6497,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z745 u16 16),Z4276,Z7363,(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5289 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),(R Z5753 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,Z6674,Z3054,Z3054⟩⟩,⟨⟨Z997,(R Z4539 u120 120),(R Z7605 u104 104),Z997⟩,⟨(R Z1812 u103 103),(R (R Z5393 u103 103) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),(R Z5964 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R Z6802 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3644,(R Z6994 u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1321,(R Z4718 u120 120),Z7838,Z1321⟩,⟨Z2051,(R Z5560 u103 103),Z2051,Z2051⟩,⟨(R u113 Z2720 113),Z6228,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3866,Z7225,(R Z509 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5200 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2240,(R (R Z5683 u103 103) u120 120),Z2240,Z2240⟩,⟨Z2976,Z6526,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z819 80),(R Z4391 u103 103),Z7490,(R u80 Z819 80)⟩,⟨(R u29 Z1568 29),(R Z5323 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),(R Z5779 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3072,(R (R Z6718 u68 68) u70 70),Z3072,Z3072⟩⟩,⟨⟨(R u88 Z1033 88),Z4565,Z7694,(R u88 Z1033 88)⟩,⟨Z1829,(R Z5427 u120 120),Z1829,Z1829⟩,⟨(R u113 Z2550 113),(R Z6004 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,(R Z6834 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3708,(R Z7064 u71 71),(R u12 Z149 12)⟩,⟨Z1350,(R Z5084 u120 120),Z1350,Z1350⟩,⟨Z2152,Z5585,Z2152,Z2152⟩,⟨(R (R Z2784 u120 120) u126 126),Z6282,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4152,(R Z7269 u104 104),(R Z562 u76 76)⟩,⟨(R Z1463 u76 76),Z5234,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u12 Z2262 12),Z5712,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3015,Z6576,Z3015,Z3015⟩⟩,⟨⟨Z920,Z4467,Z7524,Z920⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5352,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2409 109),(R (R Z5819 u103 103) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3104 u128 128),(R (R Z6745 u68 68) u71 71),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z1119 u24 24),Z4604,Z7715,(R Z1119 u24 24)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5467,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2588 49),(R Z6062 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3463,(R (R Z6856 u68 68) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z314,Z3759,(R Z7128 u71 71),Z314⟩,⟨Z1382,Z5128,Z1382,Z1382⟩,⟨Z2183,(R Z5621 u120 120),Z2183,Z2183⟩,⟨(R (R Z2834 u103 103) u120 120),Z6408,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4206,Z7321,(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1492 93),(R Z5264 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2298 45),(R Z5731 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3035,(R Z6620 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z957,Z4513,Z7552,Z957⟩,⟨Z1749,Z5375,Z1749,Z1749⟩,⟨(R u49 Z2496 49),(R Z5843 u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6766 u68 68),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4647 u103 103),Z7759,(R Z1170 u24 24)⟩,⟨Z1945,Z5502,Z1945,Z1945⟩,⟨Z2635,(R Z6128 u71 71),Z2635,Z2635⟩,⟨Z3528,(R Z6878 u68 68),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34043 ok34043)
