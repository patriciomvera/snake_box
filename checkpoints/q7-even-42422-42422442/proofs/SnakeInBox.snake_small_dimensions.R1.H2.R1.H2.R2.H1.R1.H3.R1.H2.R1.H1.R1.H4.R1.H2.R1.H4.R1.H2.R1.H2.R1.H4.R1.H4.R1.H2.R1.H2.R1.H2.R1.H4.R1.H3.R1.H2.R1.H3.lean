import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s42992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 111225898279995991998988336) (lf 1071947981182058534) (lf 57349)) (node (lf 253979) (lf 3178821) (lf 972891874627551300) (lf 253979)) (node (lf 105015777091735) (lf 6346391613663047041048) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 954863187835650102) (lf 14430134423) (lf 14430134423))) (node (node (lf 13490004103) (lf 17114783975) (lf 7969732104954111623176) (lf 13490004103)) (node (lf 30239724199943) (lf 3277173) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362575901) (lf 8265042148516679974936) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 8264961095818015064110) (lf 15101305045) (lf 15101305045))) (node (node (lf 11745222791) (lf 70927023743041) (lf 1071938082557165588) (lf 11745222791)) (node (lf 90673421238057828838834188) (lf 963856087936163868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15503909065) (lf 8264952078723155656732) (lf 15503909065) (lf 15503909065)) (node (lf 1925283) (lf 8855337980866691924032) (lf 1925283) (lf 1925283))) (node (node (lf 84023517438318590189256710) (lf 3359007) (lf 9445795905419894161444) (lf 84023517438318590189256710)) (node (lf 16174686383) (lf 963869282075697204) (lf 16174686383) (lf 16174686383)) (node (lf 1958031) (lf 9371729702649489375262) (lf 1958031) (lf 1958031)) (node (lf 62129722712109) (lf 85221546950668) (lf 62129722712109) (lf 62129722712109)))) (node (node (node (lf 1335435) (lf 141303419117745) (lf 1153018270221033520) (lf 1335435)) (node (lf 2080563215) (lf 3424597) (lf 9002983999846767853648) (lf 2080563215)) (node (lf 35737953558553) (lf 864783497632940056) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691760790363645214744) (lf 954875282463555660) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 2885804043) (lf 17249001657) (lf 1062924286098440200) (lf 2885804043)) (node (lf 6715398561535624495238) (lf 3441023) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592303) (lf 6346391615862070296604) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 8855446057362144362542) (lf 8523603999) (lf 8523603999))) (node (node (lf 114361021612168) (lf 17248952545) (lf 8781442895090918227990) (lf 114361021612168)) (node (lf 8707709976289488437388) (lf 864777994370547742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745161) (lf 9371810766343270563868) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 9372026958916594040896) (lf 16443613413) (lf 16443613413))) (node (node (lf 118209782210711) (lf 3260711) (lf 9445669805729839185958) (lf 118209782210711)) (node (lf 12148170899) (lf 963875879145463872) (lf 12148170899) (lf 12148170899)) (node (lf 1712329) (lf 7896071241543333707806) (lf 1712329) (lf 1712329)) (node (lf 15906676941) (lf 972862741193359374) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 11074084997) (lf 1675403390463279156) (lf 134150821412932) (lf 11074084997)) (node (lf 6509797401) (lf 3473755) (lf 9445840980998586548332) (lf 6509797401)) (node (lf 106115288703129) (lf 6641611576436974796824) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564270233) (lf 7822203208151649861676) (lf 14564270233) (lf 14564270233))) (node (node (lf 13758472331) (lf 1153056760913395896) (lf 6789194529629104635916) (lf 13758472331)) (node (lf 128104984289445) (lf 819738699561877528) (lf 128104984289445) (lf 128104984289445)) (node (lf 12819226783) (lf 864783497901375516) (lf 12819226783) (lf 12819226783)) (node (lf 6510321745) (lf 7822338320538517733428) (lf 6510321745) (lf 6510321745))) (node (node (lf 46732801155093) (lf 3178761) (lf 8781623039076013375510) (lf 46732801155093)) (node (lf 97318524510375) (lf 95668787241006) (lf 97318524510375) (lf 97318524510375)) (node (lf 1925323) (lf 9371909845535072895004) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 9371954912317672259668) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301641) (lf 3244337) (lf 936845484885573680) (lf 31337759301641)) (node (lf 93091568025198314593337380) (lf 1144026466477916236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 8265096195010743402526) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 972862741596012564) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 10134610055) (lf 16443547829) (lf 1153040262265569368) (lf 10134610055)) (node (lf 10773348927599370608674) (lf 3228009) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1007659) (lf 9371756720948718764056) (lf 1007659) (lf 1007659)) (node (lf 1810635) (lf 9371810775139363586092) (lf 1810635) (lf 1810635))) (node (node (lf 1215997190170861578) (lf 2089087) (lf 9445561706144642564110) (lf 1215997190170861578)) (node (lf 11745468587) (lf 1143997876692082712) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231119024) (lf 9371720694350722990108) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942181) (lf 8265006136212335362102) (lf 942181) (lf 942181))) (node (node (lf 117108525670533) (lf 3326223) (lf 936838887815807012) (lf 117108525670533)) (node (lf 35737416622125) (lf 918828892922937388) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 7379472335485979164702) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 85221278515208) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 119307280507029) (lf 3277113) (lf 1062950674377506872) (lf 119307280507029)) (node (lf 9002857884217955877012) (lf 1144046255204073539) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 810743601713020974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 828752501791981604) (lf 62129856913457) (lf 62129856913457))))) (node (node (node (node (lf 548871) (lf 141303419363565) (lf 828759098861748272) (lf 548871)) (node (lf 1269907) (lf 3293509) (lf 1153035862406725700) (lf 1269907)) (node (lf 100617327796375) (lf 7084261376612771282968) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 900825489865244736) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 11342520453) (lf 16577781943) (lf 9445480638052814864392) (lf 11342520453)) (node (lf 10847144907794593103878) (lf 3211639) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559221) (lf 8265060162915189489688) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 7896071250339426730030) (lf 14832804045) (lf 14832804045))) (node (node (lf 14026924173) (lf 17249067249) (lf 9445669795834234535956) (lf 14026924173)) (node (lf 97318390243469) (lf 1080953531236483100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1892487) (lf 7379517370382741323804) (lf 1892487) (lf 1892487)) (node (lf 7315726437) (lf 8265060184905422045248) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615582834835) (lf 3211553) (lf 8707655927592038826022) (lf 100615582834835)) (node (lf 12953460909) (lf 864791194952532022) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 8264952079822667284510) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 1062934733606715404) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 872488965) (lf 9445818464106941382832) (lf 972878684984377400) (lf 872488965)) (node (lf 855771350710796430) (lf 3359063) (lf 9445795929609149972560) (lf 855771350710796430)) (node (lf 1405154423445291032) (lf 963862689435271192) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14564384981) (lf 963886879764824148) (lf 14564384981) (lf 14564384981))) (node (node (lf 13624254603) (lf 17248985321) (lf 9002947931467330224136) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 734172511369134104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 7084261378811794538524) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 8264961099116549947444) (lf 15101321375) (lf 15101321375))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 8707691947592964833302) (lf 82814444134824463330082835)) (node (lf 61026184060967) (lf 918823944785068062) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638143177) (lf 9371846795140289593372) (lf 15638143177) (lf 15638143177)) (node (lf 7449944167) (lf 9371954905720602493000) (lf 7449944167) (lf 7449944167))) (node (node (lf 7896026205551489900690) (lf 3391789) (lf 8781713119864653971494) (lf 7896026205551489900690)) (node (lf 8929043885775664726162) (lf 1080969474624847936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 7527172388865490616350) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 698140415546802196) (lf 1957999) (lf 1957999)))) (node (node (node (lf 738671712145571973) (lf 2007283) (lf 140747891277892) (lf 738671712145571973)) (node (lf 1297089471254331416) (lf 3408225) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12416622745) (lf 7527055291976643887128) (lf 12416622745) (lf 12416622745)) (node (lf 1007709) (lf 7822230229749414133804) (lf 1007709) (lf 1007709))) (node (node (lf 13758472325) (lf 1040507) (lf 972854491232108556) (lf 13758472325)) (node (lf 101716705222793) (lf 900809545872900120) (lf 101716705222793) (lf 101716705222793)) (node (lf 1581121) (lf 963862689703706652) (lf 1581121) (lf 1581121)) (node (lf 8657838169) (lf 7896161325630509187124) (lf 8657838169) (lf 8657838169))) (node (node (lf 86321931657363) (lf 3293449) (lf 9076861016248450646038) (lf 86321931657363)) (node (lf 131404458762415) (lf 105564391104576) (lf 131404458762415) (lf 131404458762415)) (node (lf 42336231399437) (lf 774711505488019486) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 96767426125872) (lf 1908841) (lf 1908841))) (node (node (lf 3825410069) (lf 3424565) (lf 1153018270220582960) (lf 3825410069)) (node (lf 101716973740197) (lf 1008922871206674499) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 8855401012569777553438) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773485231) (lf 738675561106538518) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1237127) (lf 69826975260727) (lf 1099005862830047336) (lf 1237127)) (node (lf 95119098552453) (lf 3195245) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548459) (lf 8264961083723387158552) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 7822338316140471222316) (lf 1826971) (lf 1826971))) (node (node (lf 1171595) (lf 115457138711704186634616894) (lf 8781713106670514438158) (lf 1171595)) (node (lf 15772016811) (lf 774708756574732316) (lf 15772016811) (lf 15772016811)) (node (lf 680003) (lf 7379481341585722294300) (lf 680003) (lf 680003)) (node (lf 942183) (lf 8265042165009354391606) (lf 942183) (lf 942183))) (node (node (lf 7822230220957885309074) (lf 3326229) (lf 7969930278730879074340) (lf 7822230220957885309074)) (node (lf 1369129474381430828) (lf 1080958479508570156) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898132620) (lf 8264916051025648255006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145129) (lf 1062934733338279944) (lf 16175145129) (lf 16175145129))) (node (node (lf 101715094446217) (lf 3391803) (lf 8707800052675719594040) (lf 101715094446217)) (node (lf 31339772698647) (lf 6420169582758764707864) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1080959579355742254) (lf 1761367) (lf 1761367)) (node (lf 70926084186217) (lf 1044925283906158628) (lf 70926084186217) (lf 70926084186217))))) (node (node (node (node (lf 1106053) (lf 141303419363537) (lf 972874286937866288) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 3440973) (lf 1153040260453302340) (lf 85837127663780156267462668)) (node (lf 9076653869361651925158) (lf 7895918115857467949080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1080969474960392256) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110512261111941) (lf 140204310192311) (lf 8707655911099364409352) (lf 110512261111941)) (node (lf 127005338443943) (lf 3342711) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058221) (lf 9371900836136794882072) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 8265042160611307880494) (lf 14832738461) (lf 14832738461))) (node (node (lf 11879424137) (lf 141304358904001) (lf 6493992586751244533782) (lf 11879424137)) (node (lf 103915460010125) (lf 92369916772382) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 8855256896282189807644) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 8265096213702441074752) (lf 7315693637) (lf 7315693637))) (node (node (lf 118208171548823) (lf 3195173) (lf 9445561719338782097446) (lf 118208171548823)) (node (lf 132504104607913) (lf 954863182198366262) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271052884082760) (lf 7379517371482252951582) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507057873069) (lf 1153006726154289164) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1409392645) (lf 16577896691) (lf 1153022668267544632) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 3539287) (lf 9445795934007196483672) (lf 8191210140077751713934)) (node (lf 101717107974297) (lf 6641602569237720039448) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384969) (lf 1008923975550238806) (lf 14564384969) (lf 14564384969))) (node (node (lf 42334217674763) (lf 16443580601) (lf 9445705818034183798792) (lf 42334217674763)) (node (lf 128104447402149) (lf 92369916723224) (lf 128104447402149) (lf 128104447402149)) (node (lf 8523341855) (lf 7895918118056491204636) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 7896071253637961613364) (lf 2089183) (lf 2089183))) (node (node (lf 12013723795) (lf 3285391) (lf 1062931982679834646) (lf 12013723795)) (node (lf 34637770711055) (lf 963857187447791646) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013001) (lf 8855355975473992138780) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 8265105227498765598796) (lf 7449927719) (lf 7449927719))) (node (node (lf 1253401) (lf 3522861) (lf 9445804913718660546598) (lf 1253401)) (node (lf 29140480991253) (lf 918844286085726280) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 8855337962174994251806) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541573166) (lf 792718756500865044) (lf 13503584177088541573166) (lf 13503584177088541573166)))) (node (node (node (lf 2617319431) (lf 16443662517) (lf 1062963871671484496) (lf 2617319431)) (node (lf 319523) (lf 3514795) (lf 319523) (lf 319523)) (node (lf 12416524441) (lf 8855220865286147522584) (lf 12416524441) (lf 12416524441)) (node (lf 1007711) (lf 7379517379178834346028) (lf 1007711) (lf 1007711))) (node (node (lf 95118293049477) (lf 17248919773) (lf 9076861010750892507148) (lf 95118293049477)) (node (lf 6789194545579406164104) (lf 954846689523949592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8657575993) (lf 6420241642551826022428) (lf 8657575993) (lf 8657575993)) (node (lf 9445746397716005191888) (lf 8855401024664405458996) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 117108525670547) (lf 3244301) (lf 7674593222366639472676) (lf 117108525670547)) (node (lf 131403384938639) (lf 117659019796566) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 864783498035593246) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 698139315229851656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48932092846101) (lf 3359031) (lf 8781623053369664536624) (lf 48932092846101)) (node (lf 101716973625493) (lf 1008923970718318659) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 9372026940224896368670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 85222218039318) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1188963496369373188) (lf 65427854778423) (lf 1108015261108060268) (lf 1188963496369373188)) (node (lf 125906229502117) (lf 3260783) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564827) (lf 7527136356769936703512) (lf 1564827) (lf 1564827)) (node (lf 999920077649821850) (lf 8855446056262632734764) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 11745353871) (lf 141304358887615) (lf 7674593213570546450452) (lf 11745353871)) (node (lf 26941055082509) (lf 810737553593761820) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943860034904130) (lf 8264925057125391384604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 8265060179407863906358) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1237015) (lf 3293463) (lf 9002947946860493013028) (lf 1237015)) (node (lf 97318524526761) (lf 918829992434565166) (lf 97318524526761) (lf 97318524526761)) (node (lf 1827025) (lf 6715398556030482104350) (lf 1827025) (lf 1827025)) (node (lf 1925227) (lf 698136016963354636) (lf 1925227) (lf 1925227))) (node (node (lf 828746454143238280) (lf 3522875) (lf 8707836081472738623544) (lf 828746454143238280)) (node (lf 65424633159703) (lf 7379400274593406222360) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 954862088324022324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926084186161) (lf 1153011674963247140) (lf 70926084186161) (lf 70926084186161))))) (node (node (node (node (lf 1138823) (lf 141303419347153) (lf 1098975076504469552) (lf 1138823)) (node (lf 990878240020267148) (lf 3244369) (lf 1099009158747635780) (lf 990878240020267148)) (node (lf 9076653868811560468630) (lf 774711505085366296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 963880282695057480) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110512261243017) (lf 16577896665) (lf 8707691939896383438856) (lf 110512261243017)) (node (lf 100617059360903) (lf 3416479) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548461) (lf 8855446045267516456984) (lf 1548461) (lf 1548461)) (node (lf 8523620447) (lf 8265060175009817395246) (lf 8523620447) (lf 8523620447))) (node (node (lf 96766553849992) (lf 2105537) (lf 9445480645749396258838) (lf 96766553849992)) (node (lf 8707709976289488486564) (lf 810737553727979550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 7822284264148849655836) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 8855401031261475225664) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615985488019) (lf 3326245) (lf 1153012772662444070) (lf 100615985488019)) (node (lf 1466419) (lf 1144014371850010678) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 9371765731446508404766) (lf 15101206733) (lf 15101206733)) (node (lf 132507057823949) (lf 792718756098211854) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 4630683653) (lf 16577880243) (lf 118757658394692) (lf 4630683653)) (node (lf 4362330137) (lf 3342681) (lf 9076861061328427384936) (lf 4362330137)) (node (lf 12953526455) (lf 7895981166252251250712) (lf 12953526455) (lf 12953526455)) (node (lf 119311307448473) (lf 1144037461929738336) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9887797112474035109892) (lf 17248755897) (lf 9003083039456151584776) (lf 9887797112474035109892)) (node (lf 101716168335497) (lf 783715955561054232) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114341567) (lf 774711505353801756) (lf 17114341567) (lf 17114341567)) (node (lf 6510338137) (lf 7527172400960118521908) (lf 6510338137) (lf 6510338137))) (node (node (lf 29139004465171) (lf 3449251) (lf 8707800033984021921814) (lf 29139004465171)) (node (lf 91277957880799342247591950) (lf 1080950779504255006) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1663051) (lf 8855392004271011168284) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 9371954907919625748556) (lf 1908967) (lf 1908967))) (node (node (lf 48929945346069) (lf 3457327) (lf 8781478938181588418608) (lf 48929945346069)) (node (lf 64325255864357) (lf 963882476215304259) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 8265060166213724373022) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 85222083821588) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 9597689991) (lf 16443547861) (lf 1044953871208480856) (lf 9597689991)) (node (lf 1466531) (lf 3309923) (lf 1466531) (lf 1466531)) (node (lf 516147) (lf 7527082313574408159256) (lf 516147) (lf 516147)) (node (lf 1007691) (lf 7822284272944942678060) (lf 1007691) (lf 1007691))) (node (node (lf 25840603750411) (lf 140753864851644) (lf 7674584203072756809742) (lf 25840603750411)) (node (lf 8560118009301034123400) (lf 1080953530968047640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 869299194305118384) (lf 7822194192156302082076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564909264) (lf 7379562420672666271798) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 99516071190661) (lf 3162383) (lf 8707655926492527198244) (lf 99516071190661)) (node (lf 8781505959783715651726) (lf 139649252048963) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 1008898686111711262) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404873) (lf 792718755695558664) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 48932092846089) (lf 3506487) (lf 9076861030542101807152) (lf 48932092846089)) (node (lf 6936804533563976614036) (lf 1080987063388209219) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 918828893258481708) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084202605) (lf 1062934734277804054) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1188989885655097350) (lf 13798732086115580952630) (lf 9445372551661757775880) (lf 1188989885655097350)) (node (lf 8412490009117514285188) (lf 3457393) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855787295240175770) (lf 8855301930079440338968) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 7822230230848925761582) (lf 6510321693) (lf 6510321693))) (node (node (lf 10671480971) (lf 1153061708313116862) (lf 9445525680646158417940) (lf 10671480971)) (node (lf 90671650296583557193433100) (lf 864776894858919964) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115943859833552900) (lf 7084360458003596869660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 7527172407557188288576) (lf 1925351) (lf 1925351))) (node (node (lf 30238650327059) (lf 3391773) (lf 8781623046772594769956) (lf 30238650327059)) (node (lf 11879702697) (lf 1144009973803499566) (lf 11879702697) (lf 11879702697)) (node (lf 1958091) (lf 7822203200455068467230) (lf 1958091) (lf 1958091)) (node (lf 15906726059) (lf 738675560435449868) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850667656) (lf 3473729) (lf 9076861034940148318264) (lf 972878684850667656)) (node (lf 93696104730988573316399126) (lf 8264843990133075312664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967054551) (lf 1144013272673927220) (lf 14967054551) (lf 14967054551)) (node (lf 62129454063665) (lf 936839992360697894) (lf 62129454063665) (lf 62129454063665)))))) (node (node (node (node (node (lf 90117) (lf 111225898279995991730552880) (lf 1098969578946330662) (lf 90117)) (node (lf 221203) (lf 3195205) (lf 1044949469739221060) (lf 221203)) (node (lf 101717107859607) (lf 6420178589958019465240) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716439) (lf 1008906383364194358) (lf 16577716439) (lf 16577716439))) (node (node (lf 92919001325703) (lf 17114783959) (lf 8707601867903835865096) (lf 92919001325703)) (node (lf 56628540203047) (lf 3309941) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094074925) (lf 8855337958876459368472) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 7379562416274619760686) (lf 15101305037) (lf 15101305037))) (node (node (lf 11745353871) (lf 70927023611969) (lf 1153002877057794068) (lf 11745353871)) (node (lf 90673421238059478307602444) (lf 1008892084880695324) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430052487) (lf 8855247889082935050268) (lf 14430052487) (lf 14430052487)) (node (lf 1990819) (lf 9371846814931498893376) (lf 1990819) (lf 1990819))) (node (node (lf 84023517546404981246148614) (lf 3408159) (lf 9445804912619148918820) (lf 84023517546404981246148614)) (node (lf 106114751766697) (lf 1008905283517022260) (lf 106114751766697) (lf 106114751766697)) (node (lf 1071978771065159822) (lf 7084360459103108497438) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129722662957) (lf 936833944040112140) (lf 62129722662957) (lf 62129722662957)))) (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 101165472186424) (lf 1335443)) (node (lf 4228112399) (lf 3473749) (lf 9445705857616602398800) (lf 4228112399)) (node (lf 35737953542169) (lf 900812294651969560) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438467608) (lf 1008918477992099916) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 5033287691) (lf 16577798361) (lf 1098953083654275080) (lf 5033287691)) (node (lf 8486322024707362447522) (lf 3473791) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592287) (lf 6420178592157042720796) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 9371954891426951331886) (lf 15101321431) (lf 15101321431))) (node (node (lf 114361021595784) (lf 17248952513) (lf 9002803823975835500566) (lf 114361021595784)) (node (lf 1433647) (lf 900806791724818462) (lf 1433647) (lf 1433647)) (node (lf 14564335817) (lf 7527172387765978988572) (lf 14564335817) (lf 14564335817)) (node (lf 15906676901) (lf 8265060189303468556360) (lf 15906676901) (lf 15906676901))) (node (node (lf 118209782145159) (lf 3309863) (lf 8707836071577133973542) (lf 118209782145159)) (node (lf 16308936883) (lf 1008911876090232867) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 8265006123018195828766) (lf 16175079633) (lf 16175079633)) (node (lf 15906676909) (lf 1044920335231418382) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 10000375941) (lf 1675403390463148084) (lf 135247849619483) (lf 10000375941)) (node (lf 6510092317) (lf 3490139) (lf 9445831974898843418734) (lf 6510092317)) (node (lf 12953526453) (lf 6715398552731947221016) (lf 12953526453) (lf 12953526453)) (node (lf 8265118743802991411352) (lf 8264925065921484406828) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 95118293049483) (lf 1108019664322756792) (lf 9445525676248111906828) (lf 95118293049483)) (node (lf 101716168319113) (lf 864774695634100248) (lf 101716168319113) (lf 101716168319113)) (node (lf 17114325167) (lf 900812294920405020) (lf 17114325167) (lf 17114325167)) (node (lf 8657838173) (lf 7896125296833490157620) (lf 8657838173) (lf 8657838173))) (node (node (lf 46732801187861) (lf 3211529) (lf 9445705825730765193238) (lf 46732801187861)) (node (lf 105015240155303) (lf 98967322124340) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663115) (lf 8855446047466539712540) (lf 1663115) (lf 1663115)) (node (lf 2023655) (lf 8855446079352376918102) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 3309873) (lf 972874282441408560) (lf 48929945346057)) (node (lf 93091568025198314593337364) (lf 1144026463994478659) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 8855392005370522796062) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735727) (lf 1044920335634071572) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 11208351879) (lf 16443416757) (lf 1153040260453589080) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 3260777) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 94905178124558540946620442) (lf 7084369463003828371480) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 7527172396562072010796) (lf 1810587) (lf 1810587))) (node (node (lf 1215997190170861574) (lf 70927023792239) (lf 1152999578522910734) (lf 1215997190170861574)) (node (lf 11611234443) (lf 734173611149213724) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620096901296) (lf 6641611578635998052380) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 827459) (lf 8855301946572114755638) (lf 827459) (lf 827459))) (node (node (lf 117110136348821) (lf 3391763) (lf 1062939679261229092) (lf 117110136348821)) (node (lf 62125695688749) (lf 954857684640227372) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472298815690) (lf 7527046288075924013086) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15638241481) (lf 936833943771676680) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715094462601) (lf 3309881) (lf 1071957873766465592) (lf 101715094462601)) (node (lf 9002857885867424645268) (lf 5829873772398985314328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098997070630109332) (lf 900815594260594734) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926084202577) (lf 90170355908644) (lf 70926084202577) (lf 70926084202577))))) (node (node (node (node (lf 155659) (lf 132507192107217) (lf 828759096714264624) (lf 155659)) (node (lf 1269899) (lf 3342661) (lf 1062968266563715140) (lf 1269899)) (node (lf 135802505322663) (lf 7379409281792660979736) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 918839888374759488) (lf 1777753) (lf 1777753))) (node (node (lf 13490004101) (lf 16577650871) (lf 792708305771692040) (lf 13490004101)) (node (lf 10847144912192639614982) (lf 3252619) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559213) (lf 9371864807339775852568) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 8265006131814288850990) (lf 1810645) (lf 1810645))) (node (node (lf 11879440521) (lf 17249067201) (lf 9445705824631253565460) (lf 11879440521)) (node (lf 130304007577765) (lf 1080949679992627228) (lf 130304007577765) (lf 130304007577765)) (node (lf 126458200129670) (lf 7527091322972686172188) (lf 126458200129670) (lf 126458200129670)) (node (lf 7852597349) (lf 8855355995265201438784) (lf 7852597349) (lf 7852597349))) (node (node (lf 118207768879251) (lf 3244321) (lf 8781442903887011250214) (lf 118207768879251)) (node (lf 132504104607917) (lf 864791188510081078) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 8855247890182446678046) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429720636300764741676) (lf 1071941932861472780) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1409359877) (lf 9445818463007429755056) (lf 1044936279022436408) (lf 1409359877)) (node (lf 999886538786652302) (lf 3408215) (lf 9445831958406169002064) (lf 999886538786652302)) (node (lf 1405158271937331224) (lf 1008898685709058072) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311441764505) (lf 1008922876038611028) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476787339) (lf 17248985305) (lf 9445669789237164769288) (lf 11476787339)) (node (lf 97318121824421) (lf 702645109250031640) (lf 97318121824421) (lf 97318121824421)) (node (lf 8523341879) (lf 7379409283991684235292) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 7379562419573154644020) (lf 1827031) (lf 1827031))) (node (node (lf 10134659219) (lf 3195139) (lf 8781478923887937257494) (lf 10134659219)) (node (lf 61026184060943) (lf 918821190502998046) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564270217) (lf 7822338307344378200092) (lf 14564270217) (lf 14564270217)) (node (lf 7986815079) (lf 8265096220299510841420) (lf 7986815079) (lf 7986815079))) (node (node (lf 7896026202252887867526) (lf 3440941) (lf 9003074048749571244070) (lf 7896026202252887867526)) (node (lf 1482805) (lf 1080969471201927232) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 7822320294045380313118) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574823) (lf 738675560972320788) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 1105927) (lf 16443662549) (lf 972891879123910736) (lf 1105927)) (node (lf 1297089473536049176) (lf 3440993) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 106115288604825) (lf 7822203197156533583896) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 8264952087519248678956) (lf 761883) (lf 761883))) (node (node (lf 11611119757) (lf 1007731) (lf 7969930265536739541004) (lf 11611119757)) (node (lf 128105521225897) (lf 900803493190197272) (lf 128105521225897) (lf 128105521225897)) (node (lf 8657575999) (lf 1008898685977493532) (lf 8657575999) (lf 8657575999)) (node (lf 8657838161) (lf 8855392017465150701620) (lf 8657838161) (lf 8657838161))) (node (node (lf 99516071190675) (lf 3326217) (lf 9445795897723312766998) (lf 99516071190675)) (node (lf 131403384971431) (lf 109962438402120) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132727140421) (lf 783718704742776862) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282160193960349040712) (lf 129752774959212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5972893717) (lf 3473717) (lf 7969930285327948841008) (lf 5972893717)) (node (lf 134702322573477) (lf 1080980466318344259) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 9371909846634584522782) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943791) (lf 747682760361295894) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1368199) (lf 69826975162455) (lf 1071986464089030764) (lf 1368199)) (node (lf 125905692598437) (lf 3244397) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548443) (lf 8855256894083166552088) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 8265060173910305767468) (lf 1728715) (lf 1728715))) (node (node (lf 10671480967) (lf 115457138711704186097745982) (lf 9076861011850404134926) (lf 10671480967)) (node (lf 8633859947400709554314) (lf 774704902311346204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 7527055294175667142684) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 9371846809433940754486) (lf 843843) (lf 843843))) (node (node (lf 7822230218758660702340) (lf 3162391) (lf 8560226089090658467876) (lf 7822230218758660702340)) (node (lf 1369155862660497452) (lf 1144008874291871788) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1062970472097464460) (lf 8855211861385427648542) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132506789159081) (lf 1071941932593037320) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 119307280490633) (lf 3440955) (lf 8781587028970692018232) (lf 119307280490633)) (node (lf 65424767508519) (lf 6641530511643681980440) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1144009974139043886) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 1062939682415673380) (lf 62129722695761) (lf 62129722695761))))) (node (node (node (node (lf 1138821) (lf 141303419363505) (lf 1044931880975925296) (lf 1138821)) (node (lf 103914386137229) (lf 3457357) (lf 1099008059235991620) (lf 103914386137229)) (node (lf 9076653869361651925142) (lf 8264852997332330070040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1144019869743693888) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 11342651529) (lf 9372058511608756486326) (lf 9445525674049088651272) (lf 11342651529)) (node (lf 100616656707719) (lf 3449251) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058205) (lf 8265105198911463276568) (lf 12685058205) (lf 12685058205)) (node (lf 1810589) (lf 8855337970971087274030) (lf 1810589) (lf 1810589))) (node (node (lf 14026907785) (lf 141304358772929) (lf 7674584207470803320854) (lf 14026907785)) (node (lf 130303739076749) (lf 774708756708950046) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 9371765730346996776988) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 8855392024062220468288) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615582834823) (lf 3227941) (lf 936839987327434790) (lf 100615582834823)) (node (lf 16174686377) (lf 1008906383028650038) (lf 16174686377) (lf 16174686377)) (node (lf 1513271053890756680) (lf 7527091324072197799966) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 15906726093) (lf 698140415144149006) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 2483134469) (lf 16443662547) (lf 114354578554907) (lf 2483134469)) (node (lf 2080612377) (lf 3211609) (lf 9003083083436616695896) (lf 2080612377)) (node (lf 12416639157) (lf 7084324427007554584600) (lf 12416639157) (lf 12416639157)) (node (lf 119311441666201) (lf 1080981569588297814) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42334217674757) (lf 16443449529) (lf 9003074032256896827400) (lf 42334217674757)) (node (lf 101716705222823) (lf 92369177829400) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575607) (lf 8264852999531353325596) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 8265006135112823734324) (lf 1826975) (lf 1826975))) (node (node (lf 14161207443) (lf 3293443) (lf 1071939182068793366) (lf 14161207443)) (node (lf 61026049777679) (lf 1008895937332641822) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 9371864809538799108124) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 8855401037858544992332) (lf 7986798631) (lf 7986798631))) (node (node (lf 1677910037) (lf 3359023) (lf 9445831935316424818726) (lf 1677910037)) (node (lf 64324987412517) (lf 1008916278633300040) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 9371846796239801221150) (lf 14430150867) (lf 14430150867)) (node (lf 13503584177088541540398) (lf 792714906532446228) (lf 13503584177088541540398) (lf 13503584177088541540398)))) (node (node (node (lf 1543626759) (lf 2007269) (lf 1071971070926241872) (lf 1543626759)) (node (lf 1351843) (lf 3539297) (lf 1351843) (lf 1351843)) (node (lf 7084382990303170461848) (lf 9371729699350954491928) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778267) (lf 8264961094718503436332) (lf 778267) (lf 778267))) (node (node (lf 112711552966797) (lf 16443613405) (lf 9445795892225754628108) (lf 112711552966797)) (node (lf 8560118009301034123428) (lf 963853888912908312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8657575985) (lf 6715389547731715719196) (lf 8657575985) (lf 8657575985)) (node (lf 1013431976714764496) (lf 8855446060660679245876) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321931657349) (lf 3260685) (lf 8707610890496253411364) (lf 86321931657349)) (node (lf 7010555477762724118670) (lf 123156577935456) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 900812295054622750) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551800392) (lf 698140414741495816) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 3825410057) (lf 3408183) (lf 9445705840024416354352) (lf 3825410057)) (node (lf 134702591025317) (lf 1080981565829988419) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974708232082422267924) (lf 783720904437121068) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718383) (lf 82471627030550) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 9740205143286557491204) (lf 13798732086116386390102) (lf 1108015258960576620) (lf 9740205143286557491204)) (node (lf 125905692565637) (lf 3285391) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466539) (lf 7822284261949826400280) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 9371954890327439704108) (lf 1810525) (lf 1810525))) (node (node (lf 1302671) (lf 1153061708850118878) (lf 6789194534027151147028) (lf 1302671)) (node (lf 59926672416805) (lf 819740898585133084) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926090784102505085681668) (lf 8855220867485170778140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 8265105215404137693238) (lf 1892581) (lf 1892581))) (node (node (lf 30238650343447) (lf 3326231) (lf 9076734923155465437220) (lf 30238650343447)) (node (lf 106114751783085) (lf 1008901984982138926) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958097) (lf 7084333437505344225310) (lf 1958097) (lf 1958097)) (node (lf 7449976939) (lf 698139315498287116) (lf 7449976939) (lf 7449976939))) (node (node (lf 972861642219094152) (lf 3350935) (lf 8781623057767711047736) (lf 972861642219094152)) (node (lf 93694038668630720082395158) (lf 7526974227183351070744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856315822102) (lf 963869287578779700) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 62129722499121) (lf 792724804284579878) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 1204359) (lf 132507057660081) (lf 1107982273275625499) (lf 1204359)) (node (lf 990895282651873428) (lf 3342673) (lf 1153052355081388100) (lf 990895282651873428)) (node (lf 1515577) (lf 783718704340123672) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 1008916278968844360) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 7379454317793297612932) (lf 16577896633) (lf 8781478916191355863048) (lf 7379454317793297612932)) (node (lf 127005875364007) (lf 3359103) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548445) (lf 9371954879332323426328) (lf 1548445) (lf 1548445)) (node (lf 6510338079) (lf 7896161322331974303790) (lf 6510338079) (lf 6510338079))) (node (node (lf 114358739894408) (lf 17248952545) (lf 6789194535126662774806) (lf 114358739894408)) (node (lf 8707655931444491223180) (lf 819744752982736926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333810761) (lf 7896071240443822080028) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 9371909865326282195008) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171532435) (lf 3162407) (lf 7969930279830390702118) (lf 118208171532435)) (node (lf 3691421747) (lf 900825489529700416) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 7379562407478526738462) (lf 16174948557) (lf 16174948557)) (node (lf 132507057823917) (lf 85221681168398) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 4630814725) (lf 1108019665060905138) (lf 127553751547972) (lf 4630814725)) (node (lf 6509813785) (lf 3359067) (lf 9076870070726705397868) (lf 6509813785)) (node (lf 101717107875993) (lf 8264916047727113371672) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 1144046258022760560) (lf 14564368537) (lf 14564368537))) (node (node (lf 9887797121270128132100) (lf 15638143161) (lf 9445804897225986129928) (lf 9887797121270128132100)) (node (lf 128105521160359) (lf 783709902542848024) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292335) (lf 783718704608559132) (lf 12819292335) (lf 12819292335)) (node (lf 6510338129) (lf 7896107282434980642868) (lf 6510338129) (lf 6510338129))) (node (node (lf 46732801122323) (lf 3482023) (lf 9002947939163911618582) (lf 46732801122323)) (node (lf 91277957943850287122169870) (lf 1144003926154002462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181279307) (lf 9371900838335818137628) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 8265105231896812109908) (lf 15638257831) (lf 15638257831))) (node (node (lf 1677910025) (lf 3506479) (lf 9002839867066505691184) (lf 1677910025)) (node (lf 64325255864341) (lf 1008918477656555596) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 8855355976573503766558) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 936830091722448916) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 10134560903) (lf 16443547829) (lf 1062968269717995608) (lf 10134560903)) (node (lf 1351717) (lf 3342691) (lf 1351717) (lf 1351717)) (node (lf 516139) (lf 7822230218754297856024) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 7896071249239915102252) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9961448981879698046982) (lf 140753864720572) (lf 9445471634152094990350) (lf 9961448981879698046982)) (node (lf 8560118009301034107016) (lf 1080947480969371672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933595545776) (lf 7895981168451274506268) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430691536) (lf 7527136373262611120182) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 117108257235077) (lf 3211535) (lf 9445525689442251440164) (lf 117108257235077)) (node (lf 8781505959783715618958) (lf 783720904101576748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 1080956280149770270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404841) (lf 828747552714588168) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84628054252196339615170568) (lf 3522871) (lf 9076870037741356564528) (lf 84628054252196339615170568)) (node (lf 9002857885867424759972) (lf 1144037461594194016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 1008900885806055468) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946225) (lf 1071941933532561430) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1188989885655097348) (lf 17114783987) (lf 9445408580458776805384) (lf 1188989885655097348)) (node (lf 8412526037914533249156) (lf 3482023) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548349) (lf 9371810764144247308312) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 8264952088618760306734) (lf 6241820749) (lf 6241820749))) (node (node (lf 11745222795) (lf 1148553160883421374) (lf 828743699860488212) (lf 11745222795)) (node (lf 90673421238059478307651620) (lf 900805692213452828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761481) (lf 7527082315773431414812) (lf 1761481) (lf 1761481)) (node (lf 1990887) (lf 7822320312737077985344) (lf 1990887) (lf 1990887))) (node (node (lf 47832446984211) (lf 3440925) (lf 9445705833427346587684) (lf 47832446984211)) (node (lf 132503030849705) (lf 819754099167117364) (lf 132503030849705) (lf 132503030849705)) (node (lf 1663119) (lf 7895990176750040891422) (lf 1663119) (lf 1663119)) (node (lf 16040943787) (lf 747682759690207244) (lf 16040943787) (lf 16040943787))) (node (node (lf 972878684850651272) (lf 3506497) (lf 9445795916415010439224) (lf 972878684850651272)) (node (lf 101717107957927) (lf 8855139800492854706200) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667287) (lf 864791195288076342) (lf 16577667287) (lf 16577667287)) (node (lf 70926083956785) (lf 972868789379727398) (lf 70926083956785) (lf 70926083956785)))))) (node (node (node (node (node (lf 155653) (lf 111225898279994892218925104) (lf 1107976778201088038) (lf 155653)) (node (lf 1286299) (lf 3227973) (lf 1071971067906097220) (lf 1286299)) (node (lf 135802102669479) (lf 6641539518842936737816) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038103) (lf 1080963977402253366) (lf 14967038103) (lf 14967038103))) (node (node (lf 110511187370119) (lf 17114783927) (lf 8781388844198808289288) (lf 110511187370119)) (node (lf 10846928735012479320070) (lf 3342709) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4094074909) (lf 7822338305145354944536) (lf 4094074909) (lf 4094074909)) (node (lf 1843421) (lf 7527136368864564609070) (lf 1843421) (lf 1843421))) (node (node (lf 9597722761) (lf 70926084087873) (lf 7969930269934786052116) (lf 9597722761)) (node (lf 130303739125901) (lf 1008895937198424092) (lf 130303739125901) (lf 130303739125901)) (node (lf 1892567) (lf 9371756723147742019612) (lf 1892567) (lf 1892567)) (node (lf 1089999768121016482) (lf 7822338327135587500096) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 84023517546408279848181766) (lf 3490079) (lf 6789194543922755797030) (lf 84023517546408279848181766)) (node (lf 11879686313) (lf 1008905279020490804) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 7379508364282998194206) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 972862741059141644) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 729663413244969092) (lf 8892402629997261095088) (lf 101163324702776) (lf 729663413244969092)) (node (lf 34636696838159) (lf 3490133) (lf 9003074071839315427408) (lf 34636696838159)) (node (lf 11511056563710617616408) (lf 918826693161484312) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12691792317210304249880) (lf 1080976072030158924) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 9597722763) (lf 16577798329) (lf 1152996279988027400) (lf 9597722763)) (node (lf 8486285992611741450374) (lf 3506559) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523358271) (lf 6641539521041959993372) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 7527091336166825705524) (lf 1843423) (lf 1843423))) (node (node (lf 1204243) (lf 17248821441) (lf 9445525681745670045718) (lf 1204243)) (node (lf 26941189349415) (lf 900809546275553310) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638077641) (lf 7822320292945868685340) (lf 15638077641) (lf 15638077641)) (node (lf 16443547813) (lf 8265096218100487585864) (lf 16443547813) (lf 16443547813))) (node (node (lf 6715326495144419672198) (lf 3326247) (lf 8781623047872106397734) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 1008911880586788928) (lf 12282388627) (lf 12282388627)) (node (lf 1843409) (lf 8855301933377975222302) (lf 1843409) (lf 1843409)) (node (lf 15906480301) (lf 1062934733740933134) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 11074117765) (lf 13724904574675183108148) (lf 135250333057092) (lf 11074117765)) (node (lf 6510092313) (lf 3318163) (lf 6510092313) (lf 6510092313)) (node (lf 101716973658265) (lf 7084333434206809341976) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 7084360466799689891884) (lf 761939) (lf 761939))) (node (node (lf 10537246853) (lf 1153056760108089528) (lf 9445561705045130936332) (lf 10537246853)) (node (lf 128105521160357) (lf 864780748853870616) (lf 128105521160357) (lf 128105521160357)) (node (lf 17114325151) (lf 918826693429919772) (lf 17114325151) (lf 17114325151)) (node (lf 70925010280529) (lf 8265060178308352278580) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 83418980840614172431630340) (lf 3227913) (lf 8781713111068560949270) (lf 83418980840614172431630340)) (node (lf 97318524477583) (lf 100066833752118) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 9371954881531346681884) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 9372026971011221946454) (lf 16577781927) (lf 16577781927))) (node (node (lf 48932092846103) (lf 3375413) (lf 1062946276330995760) (lf 48932092846103)) (node (lf 93091568025196665124454420) (lf 963886874261880899) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610181) (lf 9371900839435329765406) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194287) (lf 1062934734143586324) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1171591) (lf 2023543) (lf 1062977065811017832) (lf 1171591)) (node (lf 10773348927598900822020) (lf 3309929) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564861) (lf 7379517368183718068248) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 7822320301741961707564) (lf 1827027) (lf 1827027))) (node (node (lf 10671480971) (lf 115457138711704186634747998) (lf 9445669792535699652622) (lf 10671480971)) (node (lf 15772000427) (lf 711654507528044572) (lf 15772000427) (lf 15772000427)) (node (lf 565315) (lf 6715398554930970476572) (lf 565315) (lf 565315)) (node (lf 827427) (lf 9371810780636921724982) (lf 827427) (lf 827427))) (node (node (lf 6641530511650192507012) (lf 3424531) (lf 1071946878650187812) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 1008900885470511148) (lf 62126769446959) (lf 62126769446959)) (node (lf 990906280989769868) (lf 7822194193255813709854) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638241449) (lf 972862740790706184) (lf 15638241449) (lf 15638241449))) (node (node (lf 119307280507017) (lf 3326265) (lf 1153022668267094072) (lf 119307280507017)) (node (lf 1499191) (lf 756690509505986584) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 954858789789138990) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084202545) (lf 936838892849070116) (lf 70926084202545) (lf 70926084202545))))) (node (node (node (node (lf 286739) (lf 132507192074449) (lf 96767425675312) (lf 286739)) (node (lf 1286173) (lf 3375437) (lf 1071975465952673860) (lf 1286173)) (node (lf 135801968320663) (lf 7526983234382605828120) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 954868685393788992) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 92919001325701) (lf 140204310421687) (lf 7674638242969750470664) (lf 92919001325701)) (node (lf 100617059377319) (lf 3277175) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559197) (lf 8265096191712208519192) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 8855301942174068244526) (lf 14832803997) (lf 14832803997))) (node (node (lf 14026924169) (lf 17249067249) (lf 9076861015148939018260) (lf 14026924169)) (node (lf 103915728511117) (lf 1144003926019784732) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 7822239228152575868956) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 9371864829330008408128) (lf 7047258181) (lf 7047258181))) (node (node (lf 87421443301511) (lf 3277089) (lf 9076590809066900946982) (lf 87421443301511)) (node (lf 16174686381) (lf 900819991971561526) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 9371756724247253647390) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177963) (lf 1098963530625744908) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 2483101701) (lf 1990771) (lf 1062950677531951160) (lf 2483101701)) (node (lf 999903581552459926) (lf 3424599) (lf 9003074076237361938520) (lf 999903581552459926)) (node (lf 1405158271937314840) (lf 1080956279747117080) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101272279) (lf 1080980470076670036) (lf 15101272279) (lf 15101272279))) (node (node (lf 7453250302387237781643) (lf 17248985273) (lf 8707836055084459556872) (lf 7453250302387237781643)) (node (lf 101716168335525) (lf 734173610880778264) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228243487) (lf 7526983236581629083676) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 7527136372163099492404) (lf 17114587351) (lf 17114587351))) (node (node (lf 12013707411) (lf 3219847) (lf 9445561710542689075222) (lf 12013707411)) (node (lf 25841409253391) (lf 954852741804097566) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012041) (lf 7896125283639350624284) (lf 15638012041) (lf 15638012041)) (node (lf 7047274535) (lf 8855392030659290234956) (lf 7047274535) (lf 7047274535))) (node (node (lf 7896026205551489900678) (lf 3457325) (lf 9076861025044543668262) (lf 7896026205551489900678)) (node (lf 31339638579237) (lf 1144019869408149568) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 7896107270340352737310) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 747682760227078164) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1006706695) (lf 16443662517) (lf 972891876976427088) (lf 1006706695)) (node (lf 1297089473536032792) (lf 3473761) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953526441) (lf 7895990173451506008088) (lf 12953526441) (lf 12953526441)) (node (lf 778323) (lf 8855247897879028072492) (lf 778323) (lf 778323))) (node (node (lf 13758603405) (lf 1007723) (lf 8707836057283482812428) (lf 13758603405)) (node (lf 128104984289417) (lf 918817891968114712) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362543153) (lf 1080956280015552540) (lf 4362543153) (lf 4362543153)) (node (lf 106390194929471084095537232) (lf 9371900851529957670964) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 117108257235091) (lf 3178765) (lf 9445804904922567524374) (lf 117108257235091)) (node (lf 131403384971407) (lf 112161461657676) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 810740302507048990) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551800420) (lf 698134917183275016) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 31337759285257) (lf 3506485) (lf 9445669811227397324848) (lf 31337759285257)) (node (lf 134702322573461) (lf 1144030864524427348) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 8855446048566051340318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 792718756635082774) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1122313) (lf 69826975162423) (lf 1099008061853302892) (lf 1122313)) (node (lf 99517145063557) (lf 3309933) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564851) (lf 9371765728147973521432) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 8265105209906579554348) (lf 1728667) (lf 1728667))) (node (node (lf 11745222791) (lf 115457101795695841518534718) (lf 9445831922122285285390) (lf 11745222791)) (node (lf 1417261) (lf 783715955829489692) (lf 1417261) (lf 1417261)) (node (lf 42336097181701) (lf 7822203199355556839452) (lf 42336097181701) (lf 42336097181701)) (node (lf 942187) (lf 7822338321638029361206) (lf 942187) (lf 942187))) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 8707800041680603316260) (lf 7822230220957683957892)) (node (lf 1369155863667154990) (lf 864786796906020910) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1062970472298815628) (lf 9371720695450234617886) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15638012073) (lf 1098963530357309448) (lf 15638012073) (lf 15638012073))) (node (node (lf 119309428007061) (lf 3473723) (lf 9002947957855609290808) (lf 119309428007061)) (node (lf 65424767508503) (lf 6715317487938654404632) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856315822162) (lf 819754099502661684) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 62129722695729) (lf 1071946881670430756) (lf 62129722695729) (lf 62129722695729))))) (node (node (node (node (lf 1204357) (lf 132507057856721) (lf 1062946279485440048) (lf 1204357)) (node (lf 121506572181645) (lf 3490125) (lf 1108015258624950340) (lf 121506572181645)) (node (lf 9076626847213796245654) (lf 8855148807692109463576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 918844286421270600) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13490135177) (lf 17249001717) (lf 828737102790721544) (lf 13490135177)) (node (lf 127005875314855) (lf 3187075) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548469) (lf 8855401009271242670104) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 7822338317239982850094) (lf 1826911) (lf 1826911))) (node (node (lf 14027202701) (lf 2105585) (lf 8707601875600417259542) (lf 14027202701)) (node (lf 130304812884109) (lf 783715955963707422) (lf 130304812884109) (lf 130304812884109)) (node (lf 57730333745221) (lf 7379562406379015110684) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 9371900858127027437632) (lf 7852564549) (lf 7852564549))) (node (node (lf 118207768879239) (lf 3260709) (lf 1062940778772856870) (lf 118207768879239)) (node (lf 16174817457) (lf 1008906378532118582) (lf 16174817457) (lf 16174817457)) (node (lf 12396716473473078755400) (lf 8264961087021922041886) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906726061) (lf 738675560569667598) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 4630618117) (lf 16443662515) (lf 114359611818052) (lf 4630618117)) (node (lf 4362330141) (lf 3277145) (lf 9445804941206451241048) (lf 4362330141)) (node (lf 106115288719529) (lf 7379472332187444281368) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384921) (lf 1144031964371599446) (lf 14564384921) (lf 14564384921))) (node (node (lf 42334217805837) (lf 17248887001) (lf 9076861008551869251592) (lf 42334217805837)) (node (lf 97318121824393) (lf 774708756306296856) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575599) (lf 8855148809891132719132) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 8855301945472603127860) (lf 17114587295) (lf 17114587295))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 1153003976569421846) (lf 7748434236364146507923)) (node (lf 91276186993368266130636814) (lf 1008893184392585246) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 7896161312436369653788) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 9371909871923351961676) (lf 16040927463) (lf 16040927463))) (node (node (lf 13745439023113) (lf 3408175) (lf 7674674293757002055728) (lf 13745439023113)) (node (lf 33538930286629) (lf 1144024264971190339) (lf 33538930286629) (lf 33538930286629)) (node (lf 16309199059) (lf 7822338308443889827870) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735787) (lf 828747553519894548) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 2617368583) (lf 2007253) (lf 1153035862406725659) (lf 2617368583)) (node (lf 1368227) (lf 3162467) (lf 1368227) (lf 1368227)) (node (lf 499763) (lf 7084360455804573614104) (lf 499763) (lf 499763)) (node (lf 680011) (lf 7379562415175108132908) (lf 680011) (lf 680011))) (node (node (lf 7527046286980775231620) (lf 15906611389) (lf 7674512145478718750734) (lf 7527046286980775231620)) (node (lf 8560081976655523119240) (lf 1008895936929988632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96718788228421268288241712) (lf 7084324429206577840156) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942040) (lf 9371954894725486215220) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 99516339658901) (lf 3293453) (lf 9445480653445977653284) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 131952670957680) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 954855490583167006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621357445551784008) (lf 738675560167014408) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 5972893705) (lf 3424567) (lf 8781713125362212110384) (lf 5972893705)) (node (lf 134702591025301) (lf 1144031961552699459) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 864785697729937452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372026984762366017710) (lf 936833944711200790) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1188989884648439812) (lf 13798732086116386258998) (lf 630578719186059272) (lf 1188989884648439812)) (node (lf 6641602578041397330052) (lf 3342703) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1466523) (lf 7896071238244798824472) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 9372026947921477763116) (lf 6510321749) (lf 6510321749))) (node (node (lf 1433743) (lf 1153061708850118846) (lf 792714902841458708) (lf 1433743)) (node (lf 59926672416781) (lf 864776894657355804) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681079912863791333380) (lf 9371729701549977747484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 8855446061760190873654) (lf 1925349) (lf 1925349))) (node (node (lf 47830836387863) (lf 3522841) (lf 9445669804630327558180) (lf 47830836387863)) (node (lf 11879702701) (lf 1008901980485607470) (lf 11879702701) (lf 11879702701)) (node (lf 1712271) (lf 7379481342685233922078) (lf 1712271) (lf 1712271)) (node (lf 16040960235) (lf 666609718919331852) (lf 16040960235) (lf 16040960235))) (node (node (lf 972878684850667668) (lf 3375425) (lf 9445705844422462865464) (lf 972878684850667668)) (node (lf 93696104730989123407855654) (lf 7822122132363240767512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 1008905283852566580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926084153425) (lf 828753599156125734) (lf 70926084153425) (lf 70926084153425))))) (node (node (node (node (lf 1335431) (lf 141303419314353) (lf 1107982275759226928) (lf 1335431)) (node (lf 990895282651873420) (lf 3375445) (lf 1153055653616320580) (lf 990895282651873420)) (node (lf 35737953558581) (lf 810740302104395800) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287234073) (lf 1080973873006903368) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1138699) (lf 17249001705) (lf 9445561702846107680776) (lf 1138699)) (node (lf 127005338427527) (lf 3383707) (lf 127005338427527) (lf 127005338427527)) (node (lf 1564735) (lf 9372026936926361485336) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 8265096203806836424750) (lf 8523604055) (lf 8523604055))) (node (node (lf 936845489046913160) (lf 17248952513) (lf 7969786155846221561878) (lf 936845489046913160)) (node (lf 8707709976289488486540) (lf 864777994168983582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 8265006121918684200988) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 8855446067257749012544) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615985488007) (lf 3211559) (lf 8707800042780114944038) (lf 100615985488007)) (node (lf 7717953587) (lf 918839882200670272) (lf 7717953587) (lf 7717953587)) (node (lf 1712333) (lf 7527136360068471586846) (lf 1712333) (lf 1712333)) (node (lf 16175177933) (lf 78073580519438) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 9463472261) (lf 2007157) (lf 129752774836292) (lf 9463472261)) (node (lf 6510092319) (lf 3391835) (lf 9076897092324469669996) (lf 6510092319)) (node (lf 12416639145) (lf 8855211858086892765208) (lf 12416639145) (lf 12416639145)) (node (lf 123709622395033) (lf 7084333445201925619756) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 10537246859) (lf 1153056760913527000) (lf 9445831918823750402056) (lf 10537246859)) (node (lf 128104447402121) (lf 810737553325326360) (lf 128104447402121) (lf 128104447402121)) (node (lf 12819292319) (lf 810740302372831260) (lf 12819292319) (lf 12819292319)) (node (lf 8657838175) (lf 8265042163909842763828) (lf 8657838175) (lf 8657838175))) (node (node (lf 29139004497941) (lf 3514795) (lf 9445669796933746163734) (lf 29139004497941)) (node (lf 91277957943850287122137102) (lf 1144001175226966046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679563) (lf 8265105201110486532124) (lf 1679563) (lf 1679563)) (node (lf 16577847527) (lf 9371909876321398472788) (lf 16577847527) (lf 16577847527))) (node (node (lf 3825410071) (lf 3178801) (lf 9076626843361478115376) (lf 3825410071)) (node (lf 64324987297813) (lf 1008918473160097859) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 9371864810638310735902) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16175194343) (lf 936833944576983060) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 11208302727) (lf 16443416757) (lf 1071975468972752984) (lf 11208302727)) (node (lf 29140078338053) (lf 3178857) (lf 29140078338053) (lf 29140078338053)) (node (lf 516123) (lf 8264952076524132401176) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 8265006130714777223212) (lf 1827037) (lf 1827037))) (node (node (lf 1215988393071165446) (lf 140753327849660) (lf 9076590795872761413646) (lf 1215988393071165446)) (node (lf 1400875) (lf 1143997876691820568) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151800) (lf 8264916049926136627228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 7822284278442500816950) (lf 843877) (lf 843877))) (node (node (lf 117110136316053) (lf 3244303) (lf 7674674287159932289060) (lf 117110136316053)) (node (lf 8781505959233624260750) (lf 810742501865848876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939107644646129676) (lf 1144006674933071902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 828737106481709064) (lf 15638257833) (lf 15638257833))) (node (node (lf 84122774184073) (lf 3178809) (lf 9445831940813982957616) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 1144037459110920259) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854716114) (lf 1080958479844114476) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084202601) (lf 747687708499165220) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 10268778631) (lf 16577880279) (lf 738665110243147784) (lf 10268778631)) (node (lf 8412526040113556504708) (lf 3178869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575925) (lf 7527172385566955733016) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 7084369475098456277038) (lf 6241820701) (lf 6241820701))) (node (node (lf 96217938911367) (lf 2105473) (lf 7674674278363839266836) (lf 96217938911367)) (node (lf 90673421184014633310388236) (lf 918820090991370268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1892553) (lf 7822230220953321111580) (lf 1892553) (lf 1892553)) (node (lf 1892515) (lf 7896107289032050409536) (lf 1892515) (lf 1892515))) (node (node (lf 47832447049751) (lf 3473693) (lf 8781713118765142343716) (lf 47832447049751)) (node (lf 12953460911) (lf 954862087988478004) (lf 12953460911) (lf 12953460911)) (node (lf 1958111) (lf 8264925058224903012382) (lf 1958111) (lf 1958111)) (node (lf 1071986469458493610) (lf 792718755963994124) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269787) (lf 3522881) (lf 9445804923614265196600) (lf 1269787)) (node (lf 101717107957911) (lf 9371648634557661675544) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 900819992307105846) (lf 14564384919) (lf 14564384919)) (node (lf 111225898279995991999184976) (lf 1044926383417786406) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))))) (node (node (node (node (node (lf 90119) (lf 132507192107241) (lf 1153012774474874918) (lf 90119)) (node (lf 1302683) (lf 3260741) (lf 1098992666072973380) (lf 1302683)) (node (lf 135802102669463) (lf 6715326495137909162008) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650839) (lf 1144014372185554998) (lf 16577650839) (lf 16577650839))) (node (node (lf 10268778629) (lf 16577781975) (lf 9445471630853560107016) (lf 10268778629)) (node (lf 10847144912193109418018) (lf 3162487) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4094009373) (lf 7896125281440327368728) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 7822284274044454305838) (lf 15101304989) (lf 15101304989))) (node (node (lf 11879440525) (lf 2105599) (lf 8560226080294565445652) (lf 11879440525)) (node (lf 103915728511141) (lf 1008892084880957468) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761415) (lf 7084369465202851627036) (lf 1761415) (lf 1761415)) (node (lf 1876069) (lf 7896125303430559924288) (lf 1876069) (lf 1876069))) (node (node (lf 87421443301523) (lf 3522847) (lf 7674638259462424887334) (lf 87421443301523)) (node (lf 132503030833321) (lf 1144013272338382900) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395977) (lf 7527082316872943042590) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148749317144620) (lf 1044920335097200652) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 1089541) (lf 9445818464107209818288) (lf 936849887965347896) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 3539285) (lf 9076861048134287851600) (lf 86441664369572064459407374)) (node (lf 1405158271937331252) (lf 954855490180513816) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441764553) (lf 1144026466813460556) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 11476770955) (lf 16577667257) (lf 7969930263337716285448) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 3539327) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309039) (lf 6715326497336932417564) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 7822239241346715402292) (lf 17114603743) (lf 17114603743))) (node (node (lf 1543675923) (lf 3162371) (lf 828744799372115990) (lf 1543675923)) (node (lf 26941189316623) (lf 900806791725080606) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399305) (lf 8265042150715703230492) (lf 14027399305) (lf 14027399305)) (node (lf 1892455) (lf 8855446071655795523656) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 3375405) (lf 9445705834526858215462) (lf 7895918115861830975622)) (node (lf 16308953267) (lf 1008911876090257472) (lf 16308953267) (lf 16308953267)) (node (lf 1974481) (lf 9371810767442782191646) (lf 1974481) (lf 1974481)) (node (lf 8855504637150434525356) (lf 1071941932995690510) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 11074183301) (lf 1675403389523623988) (lf 140746078847003) (lf 11074183301)) (node (lf 1297071879068287000) (lf 3375457) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12416622761) (lf 7379481339386699038744) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 7527082324569524437036) (lf 761931) (lf 761931))) (node (node (lf 11610988677) (lf 1153055660596461752) (lf 936825693676273676) (lf 11610988677)) (node (lf 128104447385737) (lf 864774695835664408) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371810785588483047582) (lf 954855490448949276) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510288977) (lf 9371864822732938641460) (lf 6510288977) (lf 6510288977))) (node (node (lf 83418980840616371656237060) (lf 3260681) (lf 9003074039953478221846) (lf 83418980840616371656237060)) (node (lf 131403519221927) (lf 105564391891008) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 9372026939125384740892) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892519) (lf 9372026976508780085344) (lf 1892519) (lf 1892519))) (node (node (lf 1677893641) (lf 3391797) (lf 1071953475719954480) (lf 1677893641)) (node (lf 93091568025198314593222676) (lf 1008922875703066708) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 8265105202209998159902) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718443) (lf 1071941933398343700) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 11208417415) (lf 69826975260759) (lf 1071984265065775208) (lf 11208417415)) (node (lf 99517413531813) (lf 3342697) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548467) (lf 7527091320773662916632) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 8265042159511796252716) (lf 1827019) (lf 1827019))) (node (node (lf 11745222795) (lf 115457138711704186634747966) (lf 9445705821332718682126) (lf 11745222795)) (node (lf 11745452171) (lf 92369916755996) (lf 11745452171) (lf 11745452171)) (node (lf 614467) (lf 7084333436405832597532) (lf 614467) (lf 614467)) (node (lf 876647) (lf 7527172402059630149686) (lf 876647) (lf 876647))) (node (node (lf 7822122132367603810436) (lf 3195157) (lf 1153011673150816292) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 1008900880973979692) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062963875027697804) (lf 7895981169550786134046) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175145161) (lf 1044920334828765192) (lf 16175145161) (lf 16175145161))) (node (node (lf 119309428007063) (lf 3359035) (lf 7969930289725995352120) (lf 119309428007063)) (node (lf 31339772796967) (lf 6346382606463792283672) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716052) (lf 1008901985317683246) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856716849) (lf 972867689868099620) (lf 62129856716849) (lf 62129856716849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 132507192074417) (lf 936845489918836784) (lf 77978150488493595035746308)) (node (lf 1946329101) (lf 3391821) (lf 1098997064119550020) (lf 1946329101)) (node (lf 7010591510958326464662) (lf 7822131139562495524888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1008911880922333248) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 110511187370117) (lf 140204310323383) (lf 7969786148149640167432) (lf 110511187370117)) (node (lf 96218610196615) (lf 3309943) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581245) (lf 8855392002071987912728) (lf 1581245) (lf 1581245)) (node (lf 1810637) (lf 9371810776238875213870) (lf 1810637) (lf 1810637))) (node (node (lf 14027202703) (lf 17249067201) (lf 9445840932620074926100) (lf 14027202703)) (node (lf 130304007577741) (lf 1144000075715338268) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852101) (lf 8264961085922410414108) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258149) (lf 7896161332227578953792) (lf 7047258149) (lf 7047258149))) (node (node (lf 100615985504407) (lf 3178789) (lf 9445525690541763067942) (lf 100615985504407)) (node (lf 12953460905) (lf 918834384642531382) (lf 12953460905) (lf 12953460905)) (node (lf 1513262256791060552) (lf 7084369466302363254814) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507057873101) (lf 1107970729880502284) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 4630585349) (lf 7986913395) (lf 1071957876786708536) (lf 4630585349)) (node (lf 999903581552459918) (lf 3490135) (lf 9076861052532334362712) (lf 999903581552459918)) (node (lf 106115288719541) (lf 1144006674530418712) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 1144030864859971668) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1155085) (lf 16443580633) (lf 9002983960264349253640) (lf 1155085)) (node (lf 92919941079177) (lf 711652308504789016) (lf 92919941079177) (lf 92919941079177)) (node (lf 8523341871) (lf 7822131141761518780444) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 7822284277342989189172) (lf 14967038111) (lf 14967038111))) (node (node (lf 14161191059) (lf 3227907) (lf 936831191234412566) (lf 14161191059)) (node (lf 61026049810471) (lf 954849988058832926) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 8265060165114212745244) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 9371900864724097204300) (lf 7986864231) (lf 7986864231))) (node (node (lf 7896026205551422750854) (lf 3506477) (lf 9445795906519405789222) (lf 7896026205551422750854)) (node (lf 31339638579221) (lf 1144019866924638272) (lf 31339638579221) (lf 31339638579221)) (node (lf 16175079633) (lf 8265042151815214858270) (lf 16175079633) (lf 16175079633)) (node (lf 13503521126143666995246) (lf 792714901499109396) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1543577607) (lf 16443662549) (lf 1044949473161969744) (lf 1543577607)) (node (lf 303139) (lf 3490145) (lf 303139) (lf 303139)) (node (lf 12953526425) (lf 8264925054926368129048) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 7084369473998944649260) (lf 778315) (lf 778315))) (node (node (lf 13758734477) (lf 17248985325) (lf 8781713105571002810380) (lf 13758734477)) (node (lf 128105521160329) (lf 954852741401444376) (lf 128105521160329) (lf 128105521160329)) (node (lf 70922862534705) (lf 1144006674798854172) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345441489) (lf 8265105214304626065460) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 99516339626131) (lf 3195149) (lf 9445831926520331796502) (lf 99516339626131)) (node (lf 131404458746023) (lf 116559507521603) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 819747501761806366) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040712) (lf 698136016694919176) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 48929945329673) (lf 3522869) (lf 8707836077074692112432) (lf 48929945329673)) (node (lf 103916265447589) (lf 1144030862041055299) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 9371954882630858309662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773452463) (lf 792716006044074006) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 40133852209159) (lf 69826975031351) (lf 1108015258624950299) (lf 40133852209159)) (node (lf 99517413499013) (lf 3162479) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564843) (lf 7379562404179991855128) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9371909854331165917228) (lf 1663131) (lf 1663131))) (node (node (lf 1171591) (lf 141304358953199) (lf 7674584206371291693076) (lf 1171591)) (node (lf 24741897609229) (lf 783712101566103580) (lf 24741897609229) (lf 24741897609229)) (node (lf 55531042086981) (lf 7895990175650529263644) (lf 55531042086981) (lf 55531042086981)) (node (lf 942115) (lf 7896125297933001785398) (lf 942115) (lf 942115))) (node (node (lf 7822230220957885309060) (lf 3277079) (lf 8781587017975575740452) (lf 7822230220957885309060)) (node (lf 1369155863667154988) (lf 900815593925050414) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1712331) (lf 6641611579735509680158) (lf 1712331) (lf 1712331)) (node (lf 8855486620552901755048) (lf 1153006725885853704) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 119309428007049) (lf 3506491) (lf 9445669815625443835960) (lf 119309428007049)) (node (lf 65424633258023) (lf 7084252369413516525592) (lf 65424633258023) (lf 65424633258023)) (node (lf 12617996333166656897046) (lf 864790095776448564) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 70926084186193) (lf 1098968479434702884) (lf 70926084186193) (lf 70926084186193))))) (node (node (node (node (lf 1335429) (lf 132507057856689) (lf 1071953478740197424) (lf 1335429)) (node (lf 846763051944411276) (lf 3539277) (lf 1153051255569743940) (lf 846763051944411276)) (node (lf 9076653869361651826838) (lf 9371657641756916432920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 954873083440300104) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 13490266249) (lf 16577896681) (lf 7674674271766769500168) (lf 13490266249)) (node (lf 127004935774343) (lf 3219847) (lf 127004935774343) (lf 127004935774343)) (node (lf 12684992669) (lf 9371909843336049639448) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 7896125293534955274286) (lf 6510338135) (lf 6510338135))) (node (node (lf 14027202697) (lf 2105569) (lf 9445471638550141501462) (lf 14027202697)) (node (lf 6936768500368374268044) (lf 783713201077731358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166948361) (lf 7527136358968959959068) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 8265105220901695832128) (lf 7852564517) (lf 7852564517))) (node (node (lf 118209782161559) (lf 3309861) (lf 1071947978161815590) (lf 118209782161559)) (node (lf 8855301943827497320616) (lf 1080963977066709046) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14027432137) (lf 8855256897381701435422) (lf 14027432137) (lf 14027432137)) (node (lf 16175177957) (lf 747682759824424974) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 2483200005) (lf 16577880275) (lf 118753161936923) (lf 2483200005)) (node (lf 6509813789) (lf 3293529) (lf 9445831962804215513176) (lf 6509813789)) (node (lf 106115288719513) (lf 7527046284777389129752) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 1080987067146436704) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887652997285959254020) (lf 17248886969) (lf 9445795890026731372552) (lf 9887652997285959254020)) (node (lf 128104984289447) (lf 774702703288090648) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575583) (lf 9371657643955939688476) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 9371810779537410097204) (lf 1843297) (lf 1843297))) (node (node (lf 1220629) (lf 3350935) (lf 7969930271034297679894) (lf 1220629)) (node (lf 91277957943850287122169894) (lf 1080953531370700830) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044953874766045320) (lf 8265096193911231774748) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577798375) (lf 8855446073854818779212) (lf 16577798375) (lf 16577798375))) (node (node (lf 31337759301653) (lf 3440943) (lf 8707691961886615994416) (lf 31337759301653)) (node (lf 31339638464533) (lf 954875276826345539) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 7896125284738862252062) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 828743703551475732) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2617434119) (lf 2007221) (lf 1044953867785797659) (lf 2617434119)) (node (lf 1400995) (lf 3195235) (lf 1400995) (lf 1400995)) (node (lf 499755) (lf 7379508360984463310872) (lf 499755) (lf 499755)) (node (lf 679963) (lf 7527136367765052981292) (lf 679963) (lf 679963))) (node (node (lf 1171471) (lf 140753864851676) (lf 9445408583757311688718) (lf 1171471)) (node (lf 8560118005452542083208) (lf 1008889885857701912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744817) (lf 7527046286976412385308) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 9372026952319524274228) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108525703317) (lf 3326221) (lf 7674638258362913259556) (lf 117108525703317)) (node (lf 8781442908838841073806) (lf 139649252352126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 963862689837924382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145191) (lf 747682759421771784) (lf 16175145191) (lf 16175145191))) (node (node (lf 5973155865) (lf 3473719) (lf 9003074054247129382960) (lf 5973155865)) (node (lf 134702322458773) (lf 1080987066810892384) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 900814494748966956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974385) (lf 1044920335768289302) (lf 1974385) (lf 1974385)))) (node (node (node (lf 9740205143286557491204) (lf 13798700558169410289718) (lf 7969624018563054534664) (lf 9740205143286557491204)) (node (lf 8412526040113757855906) (lf 3375473) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1400987) (lf 8265006119719660945432) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 7084360467899201519662) (lf 6510321741) (lf 6510321741))) (node (node (lf 96217938911371) (lf 1153061708849987774) (lf 7674638249566820237332) (lf 96217938911371)) (node (lf 59926403915789) (lf 864780749122306076) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115941660810297348) (lf 6715425576528734748700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 9371954895824997842998) (lf 1876131) (lf 1876131))) (node (node (lf 47832447000599) (lf 3375389) (lf 8707836070477622345764) (lf 47832447000599)) (node (lf 106114751783081) (lf 1080959579020197934) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040730767) (lf 7527055295275178770462) (lf 16040730767) (lf 16040730767)) (node (lf 15906726091) (lf 698140415009931276) (lf 15906726091) (lf 15906726091))) (node (node (lf 7969822186296669536392) (lf 3408193) (lf 8781713129760258621496) (lf 7969822186296669536392)) (node (lf 93696104730989123407855638) (lf 7895909108658213191704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384979) (lf 1080962877890625588) (lf 14564384979) (lf 14564384979)) (node (lf 70926084153393) (lf 91269867536422) (lf 70926084153393) (lf 70926084153393))))) (node (node (node (node (lf 1204363) (lf 132506789224625) (lf 1153018272033013808) (lf 1204363)) (node (lf 1302559) (lf 3391829) (lf 8707836094666878156880) (lf 1302559)) (node (lf 31339772813337) (lf 819747501359153176) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438565912) (lf 1144024267790205000) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 1006739467) (lf 17249001689) (lf 936823494653018120) (lf 1006739467)) (node (lf 127005875298439) (lf 3408255) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592311) (lf 756691609286066204) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 8265105211006091182126) (lf 6376054815) (lf 6376054815))) (node (node (lf 114361021612172) (lf 17248821441) (lf 8707655918795945803798) (lf 114361021612172)) (node (lf 8707709974640019669132) (lf 864780749256523806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 8855301932278463594524) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 9371954901322555981888) (lf 15638241445) (lf 15638241445))) (node (node (lf 118208171532423) (lf 3227943) (lf 9002947947960004640806) (lf 118208171532423)) (node (lf 12282405043) (lf 954868679756505152) (lf 12282405043) (lf 12282405043)) (node (lf 16174948553) (lf 7822284265248361283614) (lf 16174948553) (lf 16174948553)) (node (lf 16175177901) (lf 936833944174329870) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 10000343173) (lf 1675403390463279188) (lf 130852286480452) (lf 10000343173)) (node (lf 4362313753) (lf 3440987) (lf 9445831973799331790956) (lf 4362313753)) (node (lf 12416639129) (lf 9371720692151699734552) (lf 12416639129) (lf 12416639129)) (node (lf 15101272217) (lf 7527055302971760164908) (lf 15101272217) (lf 15101272217))) (node (node (lf 11610988683) (lf 1153056760913526968) (lf 7674584201973245181964) (lf 11610988683)) (node (lf 97318121808009) (lf 819744752580083736) (lf 97318121808009) (lf 97318121808009)) (node (lf 17114325175) (lf 819747501627588636) (lf 17114325175) (lf 17114325175)) (node (lf 6510321753) (lf 9371846808334429126708) (lf 6510321753) (lf 6510321753))) (node (node (lf 46731190542357) (lf 3547567) (lf 8707836062781040951318) (lf 46731190542357)) (node (lf 91277957943849737030778894) (lf 94569275613228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980235) (lf 8855401011470265925660) (lf 13758980235) (lf 13758980235)) (node (lf 1958119) (lf 8855446078252865290324) (lf 1958119) (lf 1958119))) (node (node (lf 5972893719) (lf 3211569) (lf 9445561724836340236336) (lf 5972893719)) (node (lf 93089501971846011145191444) (lf 1080976068271767619) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 7896161313535881281566) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 936830094608564244) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1122439) (lf 16443547861) (lf 1153040260453302299) (lf 1122439)) (node (lf 55528894341157) (lf 3211625) (lf 55528894341157) (lf 55528894341157)) (node (lf 417835) (lf 8855247886883911794712) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 8855301941074556616748) (lf 1810643) (lf 1810643))) (node (node (lf 1215997189164187654) (lf 134156258083004) (lf 9445525677347623534606) (lf 1215997189164187654)) (node (lf 3154485291) (lf 1144003925751349272) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231151792) (lf 8855211860285916020764) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876645) (lf 7896071254737473241142) (lf 876645) (lf 876645))) (node (node (lf 99516339626117) (lf 3260687) (lf 9445561718239270469668) (lf 99516339626117)) (node (lf 1450033) (lf 864785697394393132) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 7084324430306089467934) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145189) (lf 74771354312712) (lf 16175145189) (lf 16175145189))) (node (node (lf 101715094462613) (lf 3211577) (lf 936849882932084792) (lf 101715094462613)) (node (lf 9002839869819446395028) (lf 1144046257687216240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990910679573217428) (lf 1144008874627416108) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856913489) (lf 792723704772952100) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11342520455) (lf 16577880247) (lf 7674584199774221926408) (lf 11342520455)) (node (lf 1368103) (lf 3195253) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 7822320290746845429784) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 7527091332868290822190) (lf 6241755165) (lf 6241755165))) (node (node (lf 10671480967) (lf 70927023743073) (lf 972858889278619668) (lf 10671480967)) (node (lf 90673421238059478307651596) (lf 954848888547205148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646727) (lf 7896017197248293535772) (lf 1646727) (lf 1646727)) (node (lf 1990891) (lf 8265042170506912530496) (lf 1990891) (lf 1990891))) (node (node (lf 84022336846697872777953286) (lf 3490077) (lf 9076861023945032040484) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 954862082686738484) (lf 132504104607919) (lf 132504104607919)) (node (lf 1826959) (lf 8855220868584682405918) (lf 1826959) (lf 1826959)) (node (lf 1941613) (lf 828747552983023628) (lf 1941613) (lf 1941613))) (node (node (lf 237595) (lf 3547567) (lf 9445831945212029468728) (lf 237595)) (node (lf 105015777091751) (lf 756691609017630744) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650899) (lf 918834390816620598) (lf 16577650899) (lf 16577650899)) (node (lf 111225898279995991999184944) (lf 1062940781927301158) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))))))
set_option maxRecDepth 524288 in
private def p42992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1334530836ca7a718ac9e8c5b30c114f360d8874909ca1c3428a931d14be299454b8a45140625249e681dd21de00e49e7c5c709ed4f3683f82db005e01dc1a2804d21b14f2e02e8255024a049c01290ef03d6059c10a93c981d2047a9e3c05d0362026c15c93c5837a45729e1c04f2783060c0028076a77f1cac41788770bd217ac8b4806b0e8e142c28693b70a564584532907f148a013c0178949277b06ec03b53bb87e24e9a9dcc9f314ce1d329dbc50d276b1d449d9c70d22c14ec653293af80ee4eb65228948a757079402d809a882f1d0c02f850a882b105423684168303014c1108180a753014c04f800e806f093c01b53a784a24e529d2c0f303514e8e12883eb05164cec3a953a184a20c9c14480db273f267c9ceca8b12b94e6e2fe850aa733005400881a4a72f0944144934700ed4e56396805705154e4e4d08a7312dd0f8e2d2931e87bf0f8c23383dea53701ac94d539183221abc304538f82ae1a342f045a38b464e3635286d6a7171bc44398a57152e2a229c4c6b10f8223ca952c4c3254906b632e84bf11ed06a60d6801b03514ba644292e8a70f094c0228274a70b04ac0b249ad94f626b24d8c9ff13614e0e16f833aa70303e4012537f897a1304154537d8976103a9bdc12b034d4de637986f50fa94dde359822ea4bb0cec464925ca6db27cc53349a9a6da26a2131c24f00660bdc1315375825605aa9b9c44707b54dc63558670a6df0294012536d95322a7a9b1c15126c54dae12a93698e8a0aa236dc44d09c11b6636d865d0db127c6553846313fe27c29b3c3f726cb2a844eaca9313a94d8e3469248a6c31304953535f840a08729aec44d09b14d6e2da883a94ff2a5c53f535984ae0b8c0125357864e037a9aac3eb05154d4e1a488f10fa94d464ca8a8194e62a029a7c39f08f14d3612a87410e094d2e12881bb07e201c49a4c28b268f498c4a0534585721d0402e82a4a68701d44c8c99126832a5c4a14a6194c2270654589c0a67f1d3c99ec2892677498c52e5339952a26f299bca95128128865498a20a66b1c1441b8670a6672a5449353318942135227ac4e509e94cbe331866f0ac94cb67808db10472320a995c24f04c54ca668a8cab04722fc2993c1c703763ea2992c4e50e1a144427a53238396171c64653218a7a159298fc6a50da520ce4198670806f0edc387803704c94c7638685150ea14c6e128805707d20a2498cc429262f266c54a89dca62b218c46d53138256059a988c6b5098a23e2933c4bd24cd4c3e356889111ed4c3625c887b2617243c47b530990be213c382422d840e08b2983c4b90d4e244c47b873d091e1a14980c8dd0eea05ba2afc6a7260115662ac86470abd4c1633a86170d994c0e345885511bd4c0648992ff897223e297ec68f11b9138e2a086b10f8e23e4237877c82df236c46e88310e421c120b4c169002a05ba270c4e308ca138297dc00f125b24b449552f990f623dc332883aa5ef494452352f5898623ea979c71f05621dba978c25508060aec15352ef8fc21ca43a952ed8e1e098a975c2550566100c15352e9897e23d2973c4130c120e7c2d9816ca5cb17ec285493184aa1cec15b82a4925327744f0892912622a1c53192c390ee1b843a840098012000496152e3874e11e2970c52525bf1ce428552dd873e104296dd2cb13bd4b6624a849904f94b5e4988a350c414b5609581aaa5a729cc4f04a6f8d1219c24b3ca9712cd24d654a8a6e8ae324d4541456f8ade15c43008670a5a33e9c33852cfa596297a966ca4514114b2e54b8990a59317a431052c78bfa148c2854999825a11e249bc93713314b1601280ad841602b21a0c343068211e2961c70d0ea24a2427b52c194e628d295fc575257b15cc1ac52af803e06ba4c0d2af13014aee39187a6a5730aa43a0874511f54ade3a282a6a56b095415452b382560692958c10306b14abe54e8a46a55b05840a8802482b705340ad8024a55709a418b52a98aea403a10dc68d04354a9e3598207020608ba94ac20525294a9635887d311f14a8e12a874705514a8624684de92a32a2c4a8529f891e137a923c641248d4a4e226844f185d29ae1029292939f2a2c535493f927e273a94eca9714054a6e3a382a6a533002400087110f1213d45358a8b140928a654e8a28945f2a644d44a2d94a228ba49cc93914594a5e5178a5113b14a1e1029286a52b1a44949c48d04394a465048a45132d4a3e245927ea51b280c54b8a3281a71a4406952878d264a1a945c00900021c3427a87512513280c54b8a5ea50f126c10e5285894a12bc7414a9b900229e654d8a9d14ed24ee49d8a78a5071104927528184ae096423c527f85c20c7293ec4990f4a237a936c49f24d925e654c8978a4f7099c2488316938f2a644e352798b6217c293bc39f24eb0b842488478a4e732ac6058d8524e3124c0aa9248a4df087410c849302d549b61cd83f6a4d710ec0fc526982ba07ea933c207031e08b2932c98f24c72a544cd5261954e497e26a89fd927e27f252ac92914aa1bc292ec8eb24b72a8c4dcca7b137126ce54e89b2a4b304ac0125257840e08ba92ac5b30bc1494e552898594a22612928ca9d1535493e24484d8a49b124418c524b95362a744fa40d3840a034c24b821c927b24f44bf421b840a055c10d5249840a086a923c09903f549163be84770ce1) (ReplayFast.packedGroup 6 0x179a52bd1710e2a13948b9882f22ea45ac39c916f11e61cbc4718c6d15ba4e2c3b88705074e20ea006c72f0ee621dc5448a91152e27cc52b89730de200340c145e780e2179c215545b948a278a407c80f0edd51664cf8a8b12ba4f8298cc1cd07764c62534ca9714d1515e38a85cb10894c661f5931926a9515606f9453952a2562a15c2f50e22154ca15544fa6720daaa1ec2512879512e0f59447807e026aa1dc7af27eb26944f98a748d4f1a9c36b53e18442038a9e0c2f50aa602ea792d3a10017002c0bf4c7f899a0db24f3ca9d13ce118a2f3c9e114e6251a2b8d16b0bce012c035806900be4544889907f0ae222ec45288b122d245cc8b881c307e21ccc2f5882f10ee2a345488a7313e6251c4b993c08ae301a402f806b22a241fc8ae804b2226070463f93490e6645cc44b91710dd21b748b4805f20fe15c48b04c7fa7ba228c03b917312924f849aa4145824e06e42e380390289311e12893f4985308840c24ac98e361dd440387a6950743bc8ae917107be0eec504c5cb1be1179e614907f22d61ce4296850b0d562b2416788bb116e2294458916922e645c44178c4703c6026c01f85e722c243bc50485c70e2a2914541883e988f45d48b491130c12197c2d986d1188e026c01f916121de171c0dc8c7e988f07a487785c90d923c92564c52d22ba2b24623939b22d250ec04d803f22c243bc2e381d118fe2154a23543b8e7214b42858c47159245740cb93c922a2501c6fe53c984aa4a6a623cac922ba1ce4296850b0d56444c623809b007e458487781b7288e22bc44b91690c12171c2d98c7e988f444c8ae850b0d563f9431a8c47007e08748a89431280e50ec08590d9045608846c8421d84aa0a9494d84bb1116104c3048467073e0e9432f85b302da009405e821c988f142c31a81f49593457439c852d0a160af41669151280e513c9cd860722d245cc3998093289604ac01f81d71592311c9e48024a8a34e7c06f544b8c0e45cc8ae85e921de0744565944b22c1513e15e915122ba17a488980572862024c63281c522d2228c457917322e251363999421a6aa20bc43b9421134950c644584148bcf009ca1845e38bc6197c2f3544b8b8e00e43108a33146e2a5c5228a03151e13dc3708876a893049c2e381830c4225cc4f98a38a88f43bc8ae917107be0eec62b5445836643baa21c03f039243baa20c1d722d150fe3468218a87745748ab84cd1bfa50ec704543d85120db499cd3391335311e8ae9157099a4544637810521b20c9c62384b509b211a41a9543b8966103c23384d8a87308846a954378072171c09384f7030628044b5ca9512d51b9637286dd286b0fa414554338a7a160a9aac25126a950c69ec9160a80f0fac1f4940722e550be9ee8076a85b07040ec9113273645a2a15c7730f1150a60938182a84f010c92c539b8e7214a49cd5425868a24c2a0dc5bb0c114b9637e8024a5931cdc29492e4985345ac9648c28a7ef1a141f152c98dca1b74a139173259245449fb915d116250929fbc05107d60a2c4cd8a9512824fda964d2c928364572964d427285245a40ec8079129625244f98a4514722a444f189c30e7609548b992c922ae0adc15383e508564584a159414a5931cec12a86e10dba50b41f282a705521db4191850b259217a48b8862310e622a48ba84cf11fe0db2a16c42b099e45d48b0942b91521c548b85429915e5092a13c897284b45c438a9160a84721ec382541b916245c445d91690e764bc488991610386013ca0d542193e62a42a0fca9714ae1bc2a0ec255054d15c601785c527b220fc2b88a0894fb20fc43b8a7d152a2a1aa00d4010e09506e01793d928334d040395417838e43ba9fdc1bb222500160028182a7af007c06a4c29a2d64fec8b4941722ba22c48b88c2922a201449fb8943152e280c9eb4c29914a45cc39c825525e20aec88982a7038617ac21f8c2909f6308aa0bd3fb22d2076403c894312922a5c5228a031346505c8a8825100a24f5c8b8889726aa45ca9ebd16109ca00bc9eb52c98a1650149645417a7f645a40ec8079129627cc51c873904aa505c153876d0a1617a43108623280a45c445486c922e9505e9fd916903b201e44a48a4513c6250c54b8a0307ca10ac8b0802f282a139427b85c5115245c2a0ac4d122e9504e8b7858121b14d563999354a8231dd43d3407980f2000403d540f880a0a9aa06c1df25a9502e266842aa8130ca48ab54078c0e444aa02c5c522c1500e1748478a80315043be53ff8b0204829a0d341140521e6109816c90eb21e43748874a7fb00bc9ec53fb8e7214a428585fd0bf6444c8b9804f27ee252c4a4894113e6291454a8a91134625ac9fd915104a21ccc1f8828aa7f71ce4294850b0bf645cc2fe911304aa4fec1f283ed25360aec8ae53fba7f622ec8ae53fb8e7214a428585fd2226013c2fd91730bd207040c293fb10ee1cbc8b78581044243629fdc82f115e45c29fcc73b25e14fde9ee8074a69309440e083e9269201e29fac32705114fce21f8c28a7e30d1c49853ef898a1ad411653ed905e21da9f5ca650ea14ee69dc89a4a7d30fa41dd9319274d4f9e2ed93e587aa05aa9f1c251037a0fa40bf939305154f8652289a2a7bf199c2b146ff8dfe1f529eec02f22c14f6e1948288a7b3139438a93d78b8a13da9eac2bd056a45ac8ab87e125de)) (q (ReplayFast.packedGroup 6 0x4bbc5318a7313c2502a96ac63120fe45740ec800d06be1d2416d85211c324c64889806925aa142c8778747005645440289446a633003429085eb009e45cc3a1850b00d64bc68a8872d26914b5683f800d0c6214845a5835f02560484091806100864dba318d07f001a45a496a86311172229c459941322ea45cc8b887f70e561c2c417874d14ba2a544cd8a872842316c978850b0bd217f443b911307ca0fc49e49150a5e314349fd4c5b8e8e1cfc8a8916f150709449ed4631a2d24b5483f800d22ba2a0c31885fd0c6a444c0e0942c9507457483f81d322d24b5483f92f121de4c64286863722c22a0c44c917318b601e298cd15d282a4c64a2b944d80d2142a98cc00d06be1d243a187470e7e45cc8a8916f00a24c643f09171289a30b2a0ad15d001a1904a0a945780560034889804f27ba511aa26c8ab1051511e0068077129625244f98a4514ce268c977942122de4d2e39f850aa5e345a496a907f26962ac4a2392f100960144027804d22a2444c86c8747054a040c9bd52f1a2c200bc006870d0a1a01dc9788c5b0eaa45cc3fb889f22e9511e006942d98464f7628c9160a69745a483f864103c2444c02793dd00e2252452289a32842142c39387430e8e45cc9a59150a8430034035806522a2502486c541580d2142c39387470e7e13348a8916f00a20ca43f0943ca8270144a09825522a1316e4a589f314ce316aa09c051009e4544889940f88064a6aa04c72d188d501638687290fc21d3a9fdd2f122c14e6e8b8938b915645d29b6c745281d4cde1f282a6a5ab41fc006835f0e920b5416d88b9114e22cc21e845122ea45cc8b887f70e561c2c417874d14ba299454a8a4512b22a1c4a4806b0e8e4a8c19192d50a1a142c2f485fd10e621dc88988e3009e45bc2c090d901c6037c0b9800300e14b56035800d22e61cac38591750fee1d345328a45129201e496a85fd27f54b5652f8a9714060034385916109ca00bc27b85cb21de4bc402792d522254c8e877802b038e01da98bd33712b14bc6017916b94ca3806522894900e9316e0068a8d8e564eda544c94b26da1d3a53ed36d129515c63e992f483a32a544a08078828b1fb43a7400da2d615c4286800d117622dc458916922ea0514889806903a241fc1678a5703c643bc8b085e30db21b2499141d1801a45ac2b888bb03a10516006916b116245c44529173105e051439988bb22d2094402b85eb07e221dc5468a7313420a2a538c1270372060a52bc1e9288d20769a380708c3f01a49cd457f8afe19c210ec0690c0e142a0a2d151001a45ac39c85710a1a0aec458917100d6095415384050a161aac9789113028a41fc45d843f22d2182404d85b3007e458487785c50372309a0a2c00d22d61ce4035825505760a9c20285710a1a142c35592f122260a9445d88b7087e10e48b4860922ea4a940e1865f185e30843688903185500368b5881d0e3a45c410e916922c217143b285710a1a1ce40a2805f0a161aac8ae800d22a2501c7f2861f0e661cc48b9916f0bfe222c2bc8e010d1619c230fd16b103a1c748b8821d22d245842e2870722ba00348a887390ae214340a2805f0a16501c2f4861f22e620bc53e461fa2d6207438e9171043a45a48b085c522ba00348a887390ae214340a2805f0a16501c2f48607113a444c30f9174903b00348a88a5722e61ccc8ae916b0e7215c4286814500be142ca0385e904a229c44549171105e21dc5468a7313420a2c143805521b216048b7832922ae0b3440e876e94e300348a88a5722e61ccc8ae916b0e7215c4286814500be142ca03825122ea2a24538828b050e015486c858122de2b760859408951308748b481d722b929c652b917322ba00348a8916b0e7215c4286814500be142ca0385e9134a266c4f98a951522277443a842b11c6133c8b7880f22ad295e10e91690ae214348b5889722e250148ae8739028a017c285860722260714006915100ae22748ba94070bd2094430f873122de160486c880f22ae0c9c2678285262e10aa407c2cd101d28e68b8915d21de0f7c2f183bb1d4d187e0e2805704a20a2c4d289f314721b2430f49698652504a10ed15d001a45448b587390ae214340a2805f0a16501c2f492c9273645cc889873300ae22bca109170828b00348a8915d0ae245ac83f814500d2444c1f481c1043a45cc0e8805126aa266c54a89dd085622d4a0a421da0fe45ac2b888a303a1051683f800d22a245748b587390ae2143428585e9280e08748b8814522e64b240e8421da2d615c483f88af03a3295c8b4414580a25132006d15d22d61ce42b8850d1fca0954035850b0bd200348b48a89057a0a9415383e5111645cc5389171105e087487783df03a20eec877917122d245842e285e328ae316c542819713e6444c4b48144843b01ac28586ab007e026c0ee821c94e30c8c8b587390ae21434454871d22ea1dbc3eb87c522de1cbc47188750f662a345398a70951300348b4857120fe295e28b91608bcf133c215400da2d61ce42b8850d00d6142c8ae939b116a22bc31a8629222645c4006907f057a512c8b090ef07be0eec0db85cb18b500368b5806b259245cc9cd911307da45d439c85710a1a142c2fb86ab0bd20954a16804f0bce45848b7917122e620bc8b584e50e2a295c006871b22d9179e8b5806b27ba50b49f89157099e) (q (ReplayFast.packedGroup 6 0x49dc8b9936f001a4d14395907f27754d1603d81ef001a49dc8b9872b0a56017c8a8825505721d1c152809b064600f407a90bf21b2027c06f896113e6299c9a245f9801a01ec93b91730e5614ac9b7911300be45748b683ed22a209543a3850b0bd217e49df9157056a512c94d82a521de0d1c1a18345036e049c2c1841321b2060c2a183a512da25cc0128a9713e6009c01e892b1522458485f887709ca1bbc9d453bf80f614ac02f87470a1617a493b917307da0034395936f0ea224a452e8a95150e4cde9df917100f614ac93b917307da22ac8ba84cf085606dc877803f278d49de29585fb082d27be25d927692ff25fc231887394a227ba153c07b276e45cc15c805d04aa00344399175115a45c4385882f0e9621dc3f083e5054e45ba439c07b00ba095400687f710e61d2c8b786e10e824cdc43b53c3875605aa9a2d151001a4dbc3a5840504aa01ec00687f70fba455c8b7834726894ede02e82b9080d4ed6889807b1fca042c86c8229276708845ff53b18442027c06e42a78e820a9a9b7d3b300194cf612892ef06524cf29b6c20f01714da629e8568a67f042c86c532384a20ca43f0933e90e71f74471874b0dc221ca97ac6ad25e930768ae90ef22e20f7c1dd8c1ca5d71dd438252b780724c7494482a8a2db4d5483fd33b0ea137f612a840d256d2a3612a937f045129f64b58a5c943f037c4a4c09f217d18c619180de87f7095415382a507f60d02203c25526d901ee83f800d27ba01ea202c8b922e9074654c8a1e80f741fc03d915100a2003403d91510e5a10148b4907f22c200340ea8a8c80f7074420385e9080a45a403d915720fe0acc31842a989ca1c349e741d1880e17a4202916900f6455c83f800d22ba07640e8804b00a2013c02691512226436412a87470c0e0d148b982a907ca4bc43f441d1a2ba10148b4907f03b2003420381d10c0e4baa0e8d15d001a10148b4840720fe1d2488981d122e62524281806b22a20b5ca03888b1bf92526203800d080a45a48ae907f222607448b989490e86076403d915714fa1ca4396916f22a20d1c44582a894fb45b40064949a2ba00343a4825522a20b5ca03888b1689101e202916900f6455c83f800d12924c8c20391730e564da40348a7d281a45441f2825100a2503c1455369a646252403d915720fe29f48a88051001a41fc202916921de073c20392eba2e61cac8b64a7d85664fca203d3231292101c53e90ef00d2503253ec949264610148b4807b22ae41fc006874300d2226c975917122a21c2c39680510ea229f4a0a5323801a444c99191510e5a41fc2029169009e070c8b65323880a45a483f81c3129201ec8ab82b326dd2526202916920fe00348ae81d9129245443968051001a45a48b6d161151b00bc9d8931c93c745b48ba88cf22e107462f581d0929300343a4840500d61d1c29b850a880b01ec8ab907f001a10142f485fb0bfa45cc88981d122ba278c3f489f3129625cc4a449e387ca0fc48a882b3279125260dd93c283a30fb40e087e913e607423f4c72b13c5101603d915720fe1fa4202805128260acc8a844058fd241fc0068949222610149b491730e564c8c034800d281a0f94201915104a22a341455369880a252488980690fd241fc2039369276d1016006894b080a27cc8a88a670e5a4ed29edc4e509ed2a364d289f314ce1d4438588b322e1252683f894903764eda4a4c7e9001a252452289a3080a45449dd88a722e510164a589f314ce1fa403d9157001a095403587470566142c94d840515191fa683f915d0fd2074c03c907ea76f50bc83f47e980f6455c83f800d12961fa44f9804b00a2013c0268a6722a2444c86c8747068a142c96a8a8c8fd301ec8ab800d129625244f98a4514ce268c3f4806927b645cc3959355276e4544a10c7470a154f6e0068743043a4edc394872d22de4f6c8a8541784a20a2a3f4c949148a268c4a589f314ce003488993fb22a201ac3a387e90a162a365469172a7f7094439694348fd31d0c4a589f314ce01ec8ab800d00d6142c9db86dd0e521d548b787d7068e4a8c442889f0faa45d43ba87e922d94f6e1a392d4a6d35034a0b52d580ce0954206936893c7299c54892c28c630034290825525364fcc1f289e3222627cc0e181d1929625cc9e1407b83a241fc318807b27f6444c30381d5001a45cc395852125aa4bc64f9894b00f14b560068a6727b5278e5488a67001a0f9420291730e564b0a0e8d07f0c6201ec2f4800d0a420d7c3a4915d05b607640e891130c0e45cc96a93c922a2501c4f152d5801a17a48ae81d12226181c8b9872b03b214841f2896893c71cac4b4c929281507460068521009e4bc40ec800d0a42095494d807907ca07644a48a4513c6502a03dc00d20fe18c496a807b2826074488993f322a21cb44b4940f934a27cc533931d22c14fce12a940e83a3504c006852103864dbc8a8896903a2266a4b4c00d0e5a0944144940912d14dbe12a929b080a45cc2f593f280f74b54006907f0c6214841af874905aa01ac9fd911308064dbc4f9894b281a43bc01581cf00f5505601581cf00ed4dbe9b7800ca7f7003429081c300f2252c4f9936f94ce4dbc8b9872b27b71d443a9870b0fee45c44569174a6df299c006889b114245c48ba870b0fee1d5296ac00d0c62182c3a4853725a903ee07d8024a633) (ReplayFast.packedGroup 6 0x1ec1f293c90132016c951874704aa13ec0d4937f254d0c8603d91610a5645a428684fb001a1cb41f2807b013a016c15381ab02560612153c00d0e5a027403d81dd030b4adc877409da2260a9c8ae81bd054e457403d84052226003404e805321b21d1c0c291570b0245bc39487e106420fb48b4936f24ee45cc3a68a5d14c62a545398a8713c24cda1f6c2a722ba444c04e807b080a014c86c8747030a455c2c0916f06420fb2205c0e900490fb68b0800d0a2a15f2190d113013a101403d805d00a643641f280f52545061602e8255056a0d14152409da2c20a9c8ae807b0fee45a493b917322260fb4202874700ba102c286850b0bd20274a2582b522ae0c8486c8221099a0614215945b12e10c86202807b054e102c286805d0fee45a4a2582b522ae00fc006915d24ee45cc88983ed0e561d1c28585f726de1aac2f48fe50af61604338916f0bb24f2c3f087e8813b139400682a722ba01ec3fb916924ee45cc88983ed0e5610143a3805d0816143428585f7125217a412a8fe521de049c01c818312da25cc54b89f312562a4443b88750dde20bc0079171013a0c8486c93a9217e00f40128a8d026a08841d28c06864301ec93b91730b0245bc471938a86370c6c2348320929319842c147e98fd21d32494c4050e8e01ec02e82a70816143428587f70c6a45a23fbc2a7081628dc00645f98f8a2092153c07b080a017412a9113001a4edc15c91730e560a9c8b481ef0fee1d1c94d852b054a0f9452b809b0a160c8c07a90ef004e00f42f490d9024e458485f809f09ca037c4ad8961152e27cc4958a910bf24ea23fbc07b080a0ae402e82550fee444a153c40500f60ae412a9113054e01743fbc747054a014c07a90d8854f444c0df911300f610149db91730bd60ae412a929b07ca01743a382a5064600343fb850d22c25124877803f0e561c3449490d91292455c110818512de25cc53989f314c62a44153494980f6044485f8221013e061406d896f14e6257a494c07b080a017412a9113001a0d141a880e722ae45bc01287e1024a1d2c3f4ca7d03051016889915112d210148b481bf222645444b4800d0e5a09443f4850d22c21c34494907f272924a6889915112d224a486c800d00ae1fa48b0870d0a1a1cb412883f122e625248ab832720fe0a224a4c07b222645444b487e922c2143420291690222226c45090bf22e245d401a85c50d9224b69ec928d0c4913de27b93d90b7e4f948b8492980ae1fa48b0800d0a1a1c343968929021601ea494d1570b024c8c8b748738cb6118c4398a428fd310148b4807b00ae003439682510fd224a40f490ef024e24b48ab8a7100ae0944193818127260a22496c40522d201ec49481e921de4cfc09380570fd201ec110818112de29cc4af892c85531454154492d8222252406e4929880a45a403d805700be003439682511252455c4968a71a1b216048b787e106520a244d289f314ce29d43d786df0e9924b600680570e5a09441939459051124a603d800d0592026c085916121b2145449447f78fd201ec02f800d14ae43bc8b084e50e1a1454a1b440580f6017c006872d0a5649dc8b983f1125a29c48ab93a7134a27cc533936f001a1d343fb840494e301ec1648a57288924b603d805724ee45cc1f881ef001a1cb449690d90216455c9d389a5134227cc5398a67152225bc5388183024a049c877803f27ce4fb48b84a71801a01ec295936f00be1cb42f4850b0e7e45bc3f0874c925b01ec02b927722e60fc4006872d04a224b48ab93a7134229cc4b782211e4924b603d81ef0a56017c1648a57013604448778027217e049c8b0822109ca05fc9d4892d12d925a6889915100ae0034205896922d228de28a91608fd31fa403d4969a22645448ae83e9001a4e9c4cd8a9513ba015c205850d00f649dc20a93c5085625a40f590ef09a24fa49cd4969a2a245741f4800d00f61d2460f82d3267e0fa4006807b00ae4e9c4d08a7312de017c4b4916f0e7e142c2f48c2892d30fa460f833306f2310a2fcc6ef10ed102e2fc9169222600348ae840b22a2094439683e9281e4e523f4c5e90bd6105c8b9440b8bf201ec02f82550e8e102c15a929b054a0d1c1a287e90a161aac2c1866b111618223f4c7e9081609543a3807b00be0ad415283430bf245a4889915d038a4ed2494c4e500f60034013803f007a43bc85f812705524ea49998a0088171d1c2fc9169222645740e2800d00f6017c8ab840b1252142c2f48a3722e61cac1f68968946f1d1c03d805f0a16222c04993c89253102c3f4c09500f515f698c800c881700348ae85f922d2444c0e2807b08161cac2f583ed12521fa421489f3075625cc538818321de049401f816b0b7e188451a8a3714e629145318a8f2585102e8ae87470bf245a488981c500f6017c8b9840b0a16308c301888b25460c8c07a857d27aa45ba2bed0d922263f941a782310442302a205c5f922d245748b9800d22ae1d1c12a9113038a01ec02f874922c2025c045929b054a102c43f80f5277e22548b88c1d0b8a309c2be916f06b21f8497782e105d20b9c6168a5f18321c140128825152e1e640a88a03184a03549ec80b3217d15f686c917304aa4a6c20591131fca15f411893b2a77f455c006874922ea1fdc61687c510514d1601c82a88bf3444c9a285f8a77703d408f534580f6)))) (q (q (ReplayFast.packedGroup 6 0xa1251bc54f264928d64638831118928ce09589e0944b1d9445188af10761c12509ce1b1426330a50fc0bd0049286649284e092a71aa492b4929813e083c01880b9049a24a44a94a15897a495a509c6870431283e04f83331407037c9cf828893ff1b1c70d46258b8e18924f9d31f0d4a25224f6c34713d71d0415249e98d66131492b49e598ee304c11a8bf893c72fec1218c7893c3069c0d584bd0d66495a4edc0d925f50fee15983fa93a31cb49f149c980a24e5a4d2c20524dd266e3969322828b1c240a2498d840e2a324c5c2552571261e0269408901f1cd440749758fb650aa4b9c051188d1b9602b86e492e3204c9a9496f849e4bb22afd3070abd0986127826084cb093c132421183fe0842278c4e509e113ce27284f289f3139427c496d883a49b2113c201044d0a16128828485130944144428784a20a1a473c8c911cd23b646488ec91d3232447448e591922392475c8c911d525a628a934492cb27fc4ed496393fe261a4b0c9ff12e91c2e528870a92bf2944527495d94a228924adca51142925664f989e492af27cc4ab494b93e6252a2b8ca450ae125565228954929f29ec5094129952604a2499ca9313911bbe54c86ee8c032a6430045f7953217da497ca99141d1f7654e87dc92572a744e8492994e62632493ca8b143121de545898a90eb2a5c4a7457d952a15f2378ca5b0de11fde52c86f08cb728fc32d47e99482196a3eeca3b0cb51c2e521865a8ddf28f432d446393d6118a302c9ed08c518064f484628253259409445f792c604a2007c92f001d15f6493800e8ae324cc0074417840a50fa131c71304c5102e12992d8880b01a496344018e764bca09ac20902690bae12b82ea854b095415242a384aa0a8a10bc205042d0866102821884fb094c13e427b84a609ea13bc25304ed09e612982788543095415043a984b20ea213ac25304e908ae103822a8463081c1184229840e08a21f6c0671bf90c863588570843b1d0c10e42a780ce4fe2117c0632849061625f930e81f301ac951409d8d1e49f203dc47308de1042006c18700490026004807b013a003427b915d01f214aca2040f980f6027427b915d0e8e002402d850b0bfa5102006c00d00f603e48b0870d0a5645a428691510e5a00240d892b7263a43bc52f8a97140608bc8ae818500020c84145422f80f614ac8b481d7001103e68a880f922ba00343968251001206c403d809d00b608bc8b4936f0bfa142c1f693a50e7e042c1f2916f0802455a117c00d0e5a00240d8807b045e16048b791610a2a4c7495b8a5f21de2a5c501810b030a455c000933c845f00343968009036201ec04e805b21b20154153916107ca145498e92b714be43bc54b8a572566280c164821f030a455c00193a081f3454400481b100f6027402d800d0e92106c11784170a1645cc39f916f26de101486c94430bed0026004807b013a016c00680f904aa1d1c285821d0bfa45cc8b4872b0afa458428a92b721de00fc095840a8afb0034004809d01f21d1c10e91730e5601ec02d850b0bfa45a42f482550afa458428a931d18464adc53182b521de29cc01f812b146a009431085bf262602f408f457d801a02743a3821d22e61cac03d805b0a1617f48b484f7032e4f2495193cd22c103e600691510e5a002404e8fe500f603e42fe86010c0a45a4117915d03c61bbc86c857b0ce2458428a8c23256e111c877803f025615f2377c05500f602740f1800d0e5a002402d82a707ca458428a931d18464adc52e82c921de2a548ab92b312b20c9c10f80e2854f4dbc0068a37051508be04e860722e617f48b4800d22a21cb403d805b0e92106c117805521b20a9c2fb803f22c243bc28a92b68bef026c08582d2854f02742fe9169001a458428a82a6845f00349b7872d146e45b207cc00d22a21cb4128800900f6027402d850b0e7e45bc07c916926de0794117915d07da042c9d2915707ca100619487e127720a1a1f6c07b013a016c285873f22de00343968fe521b2100402a91570fc24ee462d422f80f602749b7800900b6142c39f916f082e45cc00691510e5a09441f5840521b20fb49b7807b001a26944f98a670e9a1f841174405801a1cb402a833326aa26944cf89f31516299c4ae874d0fc210148ab40f9801a454451b80f88bb321544614405880a01ea07cc00900f6027402d850b0e7e45bc20b9173001a1cb47f280f921b2015499e9157080245748b693a30e161c243ee89e28803016c0f182c9013600540d581a708024dda07cc00900f6027402d850b0e7e45bc20b9173001a1cb4128936f01f245741f5875114ba2a544cd83ed95ba0a1a117c10b22ad03e60f193a5087a308a004c07b013a016c7f2800922a209543a383ed007e04ac0ee802509f64dec9bf86b301f208ba2bed3850d1a05aa27bc2b927e50fb603d852b22d200248a8874707da00348b0850d21de171c9a28a03152e28cc31085e9256e45a48b090ef0b8e027403d800d0e561ca48b9916f276e4b5420687d3147220c444944058222287a0c2c09d025601ec01f800d0e1a139427b40098a1a01ec295916922c20a9c006872d07da1c3404e805b1fca13ec0c2803f02564dec0d584bd0516015400490d90b7e03e4989816b004a124c940428b8e5a094483f828a830b143403d852b22d24584006872d03090fb61909151013a) (q (ReplayFast.packedGroup 6 0x265c371932a8017014ca29896b0016036a0e5d215245e1aa488685c709ee024c0e5914903ea262428a926d247243ac11088b114b2178c6aa4989a42a48bc354910d0b8e13dc04980950076003c8ec828b05e2434408992270d0227fa354c4f703d21aa2340d215245e44342e38e170d02177c33286d289ef072c8a4922f1312489c0df84f69313072c8a4921500761c6412d922f001e476408990d106360bc40df932b1832263c4c9809728a625444e0917318691aa60e59149242a00ec38c800f23b21aa4913810d022643ac8688053013e0884178932b150e263a354c1cb229248bc8fc81c5242a003c8ec850f09ee025404984cd0d8e382450c8e1a89ef4854917850f03964524007824b020a43ac11086c7152e025c354424b8b0a485412d91d921a20c6c2b382f10a9e30da0e5d215245e003c8ec805b039645d48688105022643ac913850f0d8e13dc8fc84cd03ae3a4c4c489df24fa092c106821f253644340ee9288a53700ec38c916d076e4a36505893704c94a269c292b307560f942124e9380761c6494e92cb22da4f6c132910d0b7e0eac749937489ef078c90a922f244e143c02d928909ee46b2944c00f23b2291491c852d059e026a93ec4cd03ae09328bac00f23b2072c01d8719245e0bc4995898f1326265ca29895113824b348b9916d27b613d488685bf0a9e07749899227041a043405b809f21d545ce917800f23b2143c936922721d6027c2b980b724760cac1b4823501c1072e12d922f001e476401f803d0112021c88690d106360bc40e58c18a2e31c6490a516d8b8e4f6a749c1dd03c647e41db910c98af1c3490a4b4b80aa0c9c396943c94fb1fe43f08a3b9476489a188c31104e9284e286852d0a4e485491c9171244d24a651e921485930ca48b9428b8e324cac94893da83931cec38f941d054a09ec4f78278817327c4473400f822e489c05c922f039246b408590eb001e0174145910d0222434490a85111d2648e44a689310c3e514c19182bfa0fe452205cc9ed001d00c640f876e801f45b408b810b21d6489c0e491ad05164434018809f00ba02e4363922f0a5650842fe8a592292014c0938221164e003a05cc28b221a083c08590eb244e00c404f82a10171072649482bf022e489c08890d1039248bc145910d041e1b1c53e8a12857f24a4145910d059a0b2415f923923f245fc3968037259e45d20e4c52b1252045c088922721a207248fc82c9242a159c3aac54f1c290726145910d02224344107892903921d5415f809322fe2fc41db82170926315a3aac28b221a07240888929021643ac6118b4b00fa021c0f2875528724522632ca591b2124a6494927c947715cc91d4929925227b49174929856a48e445a92410516443408590eb0222434436588bb23f2072426889290543153c90a428b807e0a2c91781eb00be14ac04d8117059a489c91c82a1056b144490a42a180be00fc145922f03d614ac04d82c923f20ad48d682cd2472045c913839306f2042c8758a3b24764d2c2fe9149037a3192145c03f054245240ee805b021643ac08b8111244e43443638a7d01360b3415a82c9057e0e3c91c91ad23f245fc28d80550e5a075c387803322ea31bc1458a5f083a4b2c1324a7da44e1434296921514fa48e2150c2a124fb045c913526f8a2a4852150c2a124721b1c08590eb044205c4305805f0a5a4b7c355860914b2197c1f18daf13db143c90a42a18d8e042c8758221037e182c28d8c650b0a05c4085805f22de46b44f68747054248ec15287df070249bc27d8db0a4df017ca10809513e63262632c171056a0b240498097235a10548fc83e918c949b62878575244d45d615f917f0e1e1d428b9c581247545c6396810521a206dc3fc810b23b145be913921521d629148ec870d0e5a1d4452f929d146e45b608890d0a2d300ec9ed82650b7e4f0a522c72d1489293e90a92270fbe28f22b6c40301f2293c9e445678ace19842b644f3807213ca8b0c74701ea0a921a8c3510e824ad28aec12b27024dea4f5c35113d5293e1468103035106de5278a3682ff049c0db817ea2af16fc1d58168a2a32124382474b8ff21d2a889c479060b0c1485fc779217d43be4d6860481c70ba438240e181c6001c07050d986561eba85fc0a705d541fe02993e09fcb12dc26f4f258a9a4c9253aca750b2113ce2e384f29d2700e404f854f26d9286e234935e87fb0ff40d5458f940a249c363858e92af0f542ee40b98b1e02e44ab8a1a9bfb12d426e4a4594821fe45224c5b8d8e164a614c6b524ad309e3868750983b4a342784b238e1a0a2a51bc035146d2b763fc8752953b1c549ed46a999021aa46054a39844228e254cc2451b5d2a5e5ff86a9185528e651c80e2952b088460342a1845212f426082a0952712349244a91896e08a2547c4bd04512a361d081349517171c52140dd84aa0092007c0dd1646003a543d45301b9003e9ce800e93db0ad402e89ec94fb153c01a8a3714f7163c53ac927140929ce21f841494c70af43b747558456199453147538eaa1b743a946a98d5208aa538ca5d0e95299e02f92de94c708a4115846d08de199c09a92c494b714fc0564a598d6608aa528c54f09e9293e9448a3c948b4cec51e4a43947a1c3401c8a5f253a4f6a520c055281128fe3968288947b1c343a74a3b8fbe0ccc7494a39a73e) (ReplayFast.packedGroup 6 0x295e00790b5004e00b413c917e947327fc005923b001e42d483886f30e3e45fc01681cb129a46b24ffc00f216a09d628992148017003c85a800b04ea45fc01689ed235a08bc153806b21d6452449883c9009a0c8c03b931720fd27b691d800f216a2536112847b820e43aa112c73100a2028e1998075268e0a22005c47b001e42d40088027008a010c90a917f221a1c6439c8535001646b4028807712864a748b682a280171c6412784e5001e42d48379073045e24c4a0e82a721d60c8c1f29149009a049c03b894312824a7496592fb12d6002c27a93db04ca028c05081830d3e08942a585c3076221ca3a6c8bb0d03145c917465b8fce153c2c843ff8a6a003c85a805107fe01ca29ac00f216a06d40e78527a292187c91743ff9286250494e945307fe43ac2ba92270a9e13cc15143ff801e42d4028809f0666037a1fdc00f216a08bc49890eb0646013404f83c900e60f3ea2a89408793003c85a82b90683003c85a82a70c3e47e40ec922e86230a8c183c50d001e42d428e82c3a44e1ce401842b98376452215ac1cf054722ec9174275860e0f3c13a424b8e8e0a920f2c73b20e2072e03583fa824b04941848279270e1bcc37a83c907f60d0400c82a305d60ffc23c4125879e0c42007c1cb03ca017c01e812523f207bc2958113244e026c1679239001e476453e82b9235a1cb462b810521d629049318a5d056a1d3a0f5c05d01350796125812523f20ae48d6800f23b207948a48057059e48e439682c322fe434401982f112de263c9318c4703d5092e02f824b244e072c09291f903de14c408690eb03ca4524868800f23b2295c04d910d008213dc8bf424ba1a207948a4921509ca00d42a78681049643ac04f805300be07948a490d1039604948fc81ef001e476452b809b221a0104093917f049e0bc42be894d0175092e0e5812523f207bc0f29149001e016452b809b221a01040d9824b22fd079686881cb001e476490a81e50a1a14c429a92272472153c51b87f914e9109e493859083cb43440e581e5242a00d402d812523f2003c8ec8a5727564434020917f06360bc438c85f9132625441649227021a43ac05bc09f041e02da164c5850a9e159c6ec41e5824a47e400791d905860b3c15c917f247246b438782f10bf2263c4c9926313822904875810d244e1fe4164836a824b072c00791d9024a46b40f29239084e1cc491d861f0b024524875805707d20c9c51c44278a4e109a2fcc03305e24caa293c7070a4e45c48bf452783ca48e400791d9024a46b40e58041058e17e413d914907560fa428d89a1116a149a213c1e52472003c8ec8125235a072c32d914907d2146c4ce89a125964b4c3a6917f00820b1c38f827b116a0eac21392408e9b48540f29239039600ec13283b9115e48f232dc1e52472187c0e5403980720edc13245f98a6a010416393aa8a37015c1f4941683cb003c8ec8125235a072c3968a7d18ae1d3452e92631482146c87580570b02452491d81e50bfa0ca414383e52749146e3968a4103d70a2416490ea824b072c2958124837b288432d412594c20abc8bf85f9076e443401f81cb03d6146c1dc923d0bb605ac0959149024a485402e800f23b227fc91c8a7d284217a44f692270a221d4c52f8a5d253a25ac51b90d1020a43ac0de81808bf327fc91c8a61055e17e2530c51b00ba072ca25910d1d261d1c5304e9387760edc91e917f00822a5e392827a94c30174a0e82a50976003c8ec89ff2472146c20d81cb14c24eac2098467099a13646f74a61808217e690a85f922fd27fe02e81cb001e47648388535057a27fc39d944b22fe22bca0e910d242a1c6401d923d07ca0ef413288b5132a149e92092d3084f133c213451b8396149c28d8a3b915e48e228dc1cb242a0eac20d85f90a3645fa509c4cd085917e6386800f23b200ec13292cb14fa297c3a9874d0a221ca451d45278756017420d81cb001e476491e852722fe0f7c38b81eb0bf20af491c868114fa50842fe89ed244e485401d851104ca4b3c3a949eda29245fc00791d9022615d4868831b21d6296417881bd04423002340c52b039517e60e5852b2895149e20d81cb0a370abc020805d0a561d1c9e493ab054a0e7c25d8412839741c40e5917f0082017c28d8681142646b49e485270e8e0a944f782790e4a230c28d8527142646b421993c88a4f284c8d6800f23b21a0491c85f90a4e489c3fc89ed0a36017c0e5917f008209d413d82ed0de60a941918a1986d629843a94a138bf2149c340923913da284c8b745f9801e476402f8681247229f428d89ed1c3a169c412873f23b220942fc8581054a43ac50c91ac8d0327b428d805f039645fc0208253245e1c7c296873904f609e404d876f0b4e489c90a8a971c2a153c86880bf004a1b1c0a586811c352a5e067856693db146c0e5917f245e143454b92390e3e1ce43b785a713da489a61ac15d24a92a5e937922e950f062c09a451b839645fc917800f23b20abc16182c7235a47e491c8a7d150e146c913810d21d613345a54a87801e476404b81cb22fe0b1c91c8a7d245e0b0c8fc82af235a024c3a98a5d24c62904875810d0b0220940eb8c8294330c9c6f149ff858e010402e81c893131c7c13c4955a596297c3a746e394ca1d4a354c5b326e113de04f82f10066014c1278127041e02dc4a689550afa))) (q (ReplayFast.packedGroup 6 0x3c85a804f057209d4868923b000248e438785350682489a29ac0290e521f7c293ca8900e90d0600790b5009e0ae413a90d1005201d44a094530aea4ec487542b9801e42d400082b924710b0e0009239247601ac03291ad058643aa13ac0012472003c85a82750573146490a4275801e42d41a0800124720ae48bf870f24761ca413a91d90fc21d3c23dca65275a01e213ac00f216a09d4026847a84eb0d040009239057245fc387827524761ca400790b50a6a01da1a0c00124720ae48bf870f24761ca429383410a6b4eb49f545278362003c85a804f00a201348a491ad21d607540e9922f23f217f42b6434184ea003c03a90b4857309d400790b5068243ac0268075068243ac91d800124721ca44a093ad057224d453291d90fc21d3c36f90d886830d04886923b000248e4394800f216a042491387df038e149c03c4341808a094c13a923b000248e4394800f216a0d0487580a500ca00940959149009e01d49d68a650212293a1a0c2750a6a0d048ec4535801e42d4026923b000248e439487e100ea149e9d68a6512510d0600790b5009a09d403a82b9801e42d40268045000248e491d8941275a498c53282b9235a0b0e1998a3e857348ec00092390e520c2415582790e0e1d4213ac00f0a4e42d20f2c71922d9002e2ad894f0fd100060f2800b23b248ec00790b520e201942ba922704ea00040278051229246b430f8341245e147403c8943128a4a749658927242a0ae48bf81c9008a196c86842b98aea489c00790b50c3e48bc28e825500ca0d0c16190d1221a0294a13427583ca15d4913800f216a09d491d800b23b2003c85a82b9221a00ac29a80711282498c15f91ad128a249c4a192cb03ca15d4913806520e2485432d90d1058615fe8bf804503910b0e00790b500561c641328039077a0b0a15cc1e50aea489c00790b513fe149c00591d9247607942ba92270fce019400790b500ea25044a292631382249c15f91ad04aa15fc86880a500860ae4012812b229115fe150859083930ac40e442b982e248ec00591d9057e46b412a81e50aea489c3f380650e72029402182b9256a0a9401282b1025e0e9415d857f0826119423783190b22151406a457fa0e208542bdc57b0afd0afe3988a828573002c8ec923b03ca15d491387e706460db426684d323f222dc92041e58016476491d800f216a43ac19581e523f20ae493194530eaa46b415382be857307948fc87ab001e42d4026894100ea01c490a800f216a145c917861f05711eae00790b5004e00b4015917f221a164e162871f07a209ea0f2c00f216a0794293c02f2429079600790b50016476491d832b009a043c4a189412596498c49a8755235a149c2c981e50fae1f94200924122fe22a4373923c8eab1cc44b946e787721d522c9c00b23b248ec839906f0656003c85a804d021e250c4a089451382514c07080df014231fc3f287d70a4e498c96586a109621eac4748c47153e46b4200917f242a1c6413283b5075a1802293c00f216a013400591d9021e48ec4a2892712864a7428685250a52489c90a922f0fce4f642c9923d0d8a22a492041e58f621b9c3d9410f801e42d403881d90382149a005d23b129a002c868810f056e46b439881e50fc6283c87547e3801e42d42ba8275244d079691d810f056e46b400790b5001643444a681e5244e028c2ba90ea87f71514188c71909e9028e39880290145079608782c107f645fa087c00b0622043c0f247558e2e09920f2d22721a2003c85a92150ace144c3aa410f821e45fc00790b500164344014894d03ca48bc45d88af23f248f41dc871704ca265c9d681d31471079600790b503ca485400790b500164344014894d0fc6282c4a581d500ed1f8e188881f001e42d400590d100524f6491e871d060d0c46087917f062214341fdc00f216a002c8688029129a01d44a1929d242a0d0e38c8a50821f1ce438f810f244e207c3b7810f0623149491342c3a47a22c48fc410fa42a0b0c087800f216a002c8688029129a48ec2c2854f0ace01d44a1838d253a389427a87e30e2a4904454923c85871c7c90a850d001e42d428982c2860f1ce43b7410f8e3e003c85a800b21a200a413c82770022485408791ad0e760fec152941d06220c1c1a183ff873e104a087c71f04f2011c8869215001e42d400590d1005248ec08791f906220ffa087d23b0e62443490a800b21a2253400790b50836073451c894124c6146c1449149066643ac08792270ace153c612861f03f50c1e00790b50a260c1c913922f0e72101251cc00f216a00a403849eda5b610a24a6c00f216a014402691ad045e43aa498c00f03ca42d2112c12b0459079628b92148017045400541cb83aa48ba005c00f216a489c13a923b00160adc8d6800f216a0b048bf802d1299002e913800f216a002c8fc81cb235a08bc875804d13fe079491781d900f2250c4a0929d28a601ac498832301be000c11283c9a47a0c369ec9214844b003c85a81d900f22514493923b18b622a43f1924083cb01ac29492df079218d461141cba476003c85a80510e62041c87583330512267c9ce80df000609d4112400ba44e27fc838800b061a07948d6873b0395079600790b5244e27fc005830922fe00b4176805100ea003c85a802d12864b2c9958717116248f2005c00b1472295c0f289ed2359) (q (ReplayFast.packedGroup 6 0x1b949ed42b58002003c85a92150a2615b20bfc70f005a1cb4026894312824b2c931896f04ca261c51f94170736120c1968331028f279c4d382fe824b043c8d6800f216a43ac026910d005604948fc81cd00e2250c0bf929d2292051c36e872d2472187c9179215054300ac28b916c828f43ac00790b5009a043c8d6910d005604948fc81cd00e205fc8a4894725822504931894312ce4a7462391d9056a48e490a8147244e144c30f922f253645b4279917f0e0e153c16082a121a2011413c4147801e42d40e6802b022a43441078147061a48f20a3c5cb0776051a186c94d115222bc920922f0d92189215ad215024a47e400790b5221a00ac875804d039a01c49d68a6505690b0e47884c682ff25044b592631286094428d83e9024e1bac14289db02fd0ad628c8c268547476419383688543003c85a910d005604948fc90eb009a0734038894310ea0bb418490d1013e0a8405d42758ae60002092d10d024a48e408791ad0e5a003c85a802b21d601342c8827500e9049600790b5056a003c85a802b21d6013409282a300ed049609282a392620a8a092c943253a0a8c00790b5005622c41e4410f801e42d4875804d05861b8c91c810f23f21eac15388b1229248f4092910d036a0d2c8bf84010a1a22ec039922f12864a74186434b8e2e0ef4038899104c904963719239021e47e41a5917f024a48521a5c0470b2504963719239021e47e43d5800f216a43ac0268125132e4eb43a68074824b1b8c91c810f23f222c491e8717054e45243d5800f216a4cac0dd86e32472043c8fc82bb06960b0c09291d9000230b41b18c1b069e1b8c91c810f23f20a9c8a482bb069643ac11493b2821f0d2c3719239001e42d4875812523b201342bf917f005a043c4a18945253a4b2c43b86e7247a179c8a481c110f248541d583b70e324434340895502d1179e00790b503a6179a4c6c71922d1179e2bf917f21d600043a0812523b21b8c91c8879076e44340958067001e42d4016804d021e250c96586e7247a251c969834b115249042f383e5256a4acc0d5834f0fc71abc92b457f8dc648e41618401001e0494838806b0a4a0724022811c869748540d886e324720b0c00790b521d60134000802f069648f438a857f23f21f8c8bf807112864a749658265077a44340f6922f0a2e4f623f1c2bb0e821c7c21f8449283a004413d457f801e42d4017810f12864a7496586e722fe100428693d90c8248ba1a5c34b03621b8c91c82c321d604948ec88b123f21f8c158917f10f2003c85a802f21d6013409291d903620b0c3719239129a01cc4a1929d06964b2c3f182b122fe1c6427a8545116247e42fc90d126560bb44a2887722920edc886857f0086006406a8955841a088426682468fc7003c00088b10e821c743b7864103f115fe371923920e21f8c38c857e8fc70eac00790b5005e43ac02681b10dc648e44a68073128a21dc4a192cb253a41c49ed84f50b7e15144aa922f22da443402181c922fe4cac17687e327ae05b24aac6e31475253600790b50a2e22bc9174681801e42d401785bf0bb61a049ed47e3824a47643719239069645240d882c321d600043a0820d131a088412384cd06ce47e415d8d5a869706c43719239001e42d4875812523b200043a0804d20e2019c15391f90fc6507495a82b106460d3c1a5917f005a01c44a18945253a4b2c4e086e7247a21e41d583b7221a0784095922f099a0da412f82f121a2485428b93db0b7e1ecc494c479106b20d41d44879801e42d4016804d00e2250c96586e7247a251c96988a924821fd6267842c8fd3251c96984288fc70f9400790b5024a47643719239036243ac0269215005e01c44a392d3054e47e40d8940a8f67010c43c47b180ce100ca0e477b808e1c941eb827a8dc700042b98591001e42d4875804d024a476490a802f00ea4eb45328add244d196e51585ec8587003c85a90eb009a0b0c32d86e28b230004007859121691d5638785f88cb71f5c00790b5242a1464017865b00e91b8e3b492388cb74eb437142c380021f1400087410585149e38785268c630bac23c43418ef60baa092c001024a48e403593f0824b0004875800f216a0d042c8800f216a013405190d1024a45fc0168074824b00041a38741001e42d483882ab008a0a94092806723f2452490a81c1005e01da1a0c001068e1d041a0917f05560b0a1a0c001001e42d41a085918a3e15b62b992268683003c85a802d12864b2c1a091f90dce48f403580010ae6489c9d68a650ada22ac3a987f5248115b60008573275a29943a4800f216a48bc0ec87530ada14dc9a5456d800215cc91389472582250c94e85e90c46162c9929214868300041a3874105660b0e03582a485731c3c39487e112aa17e2051c029009a01d2000c2b92476000491c8729014609d69d68a65184e48520e5c2ad27e5028e0519149057209d4868923b000248e4394800f216a0b0c02891ad00f2072c91387df036e48520e5c747001e42d420281ca85870ae400790b504ea4344014807481470ae400790b504ea4344014804f277a0ae491d800124721ca49d68a65149e4eb45328001247248ec16187e101464762161c2b92476000491c87291251028e4a0945324c60d048bf800f216a013c15c827521a248ec2ba90eb013e028c8d682c30e8e0aac31882a48683) (ReplayFast.packedGroup 6 0x1d3624583730e99315e0659286984f14143824b238196085a56ec0cb1a4d2a764918a9b889e138254ac5a527192a26492863f0d0a29d2541c62f263d29f63d68a3a94eb1a9436a4a61871227fc2458a61190208dc52b8bf094c327fc53046d78d4a169434286d694c32494270844d1845275e4dc89d694731e7c46e49ff836208e4119823b13fe28e453083890d0a15fc49284e1089a330a533c44309c129866938a578d2615fa51cc9ed14721a1c77f4a4f921e137a51dca9b11d528e64ff857f13d927fe245849713db4ca44f6823f046a302a4f6cc6f0466366a4f5c237046a3bfa3d5c8c910de0e6c3d5498d896626324edc4b3091e263621c84dc92cf12bc2588d7492ab123c3bd4625898218924a9c4730631253605782109263058c92448f18b2623b243cc70b1549170605a85c08c5b1a8c31686d48f5727c4476477b86fa1d3625a84de8e9721bc47447178736279a2e0c4eb0dc617042ac46e3890619ec05a868182860842312c0f112a5188e22585e7871e13822e0c94f12f9164e5168aa48b231c9413b457f81964d7a2b6c4b3085e493a212c28d06a50f2638f8276876b12cc21b84dc86d31c642fc43518e3e010413c434f8a5a299a1a4c6e7077227b2198c04d00e10c360e68039132201e2007c06124b100060008581001d0b0e36e8288856b018c1a842a98e1e00b44a189412596498c4b78265147e120c16f824c84eb00b49a18754849b1cb40288a3f282e0e6c2538247867626e430241e18e5a1c3c3a54129805650549a082a8824b172c54e410f80c627aa007c2b5001e42d4875804d242a00bc03a93ad14ca043c0928c272471049600790b521d6013415a9215005e01d40928943253a04a2087c125056a003c85a90eb009a4854017807512864a7408791ad0e5a48e4094c00f216a00bc45d88b1245e4f6491e4125856a003c85a90eb009a485401780751282498c4a192cb253a13940928137021e46b4128906f20e241cc8fc8247049a0f9420a8411074a505c14281e102e20e641cf86dd0e5a0cb419893db247201a42df861f02d648bc13a80470b8243448bf809f04ca0ed4094424d848e0934161830d24ae1acc18642c383c20932151c72d2639078609282b5001e42d4875804d242a00bc03a8943253a078491793d9247a0da4340834f0256091c83880690afe09d602187b302da4a0450f424da3f20ad400790b521d6013490a802f00ea2504931810f235a45241f493fb247209348fc810f235a45241f4800f216a070412390eb04522a52123d1f9001e42d4875810f235a091c0e982a304ea45241f4822114b2301a13ac247001e42d48fc81d30546049409582b521d6013490a802f00ea251c9608069035617a42fe8275245d0a8e00790b523f2074c12382b521d6013490a802f00ea251c960894124c6049408791ad07ca105425e941702561cb491c80690c3e069c91785e904eb0f243114247a3f20ad400790b521d6013490a802f00ea2504931810f235a091c8a4841507d24fec91c824d844207e42948c64848f06c412391f9056a003c85a90eb009a48540178075128a21dc4a1929d024a043c8d6812b03c248bc9ec923d06d20d3c34083c90546093412484d1043e490413a83e5164622a491c42a3824a0834212816c84eb0004126927d09a2476492083490585091e8fc82b5001e42d4875804d242a00bc03a894510ee049426481d304ea127425984b705460834123824d044245242b6830d824a04ac03481a48547003c85a81d309920ad4875804d242a00bc03a894725a6250c94e8125021e46b418682a3247a4f6491781e122920fa421542a389920ad400790b521d6013490a802f00ea25144e08125021e46b41a7859122fe011c392877b04fa0bb41c182a28b230d3c15a800f216a43ac0269215005e01d44a1929d06d24f6c27a867b024a1a0418681d3128a21dc965906f20e64cac1328483075a1644123824d0d3608848a4812b03c205b491780430b8243442a482ef10e51646176834f001e42d490a802f056a43ac026807512864a741b484f50a8a04943408425016a05b49eb90d0869f0da415a800f216a43ac0269215005e01d44a192cb024a0eac1a74425801e42d490a802f056a43ac026807512864a7427a92cb024a011c021917f21a202d49954275801e109413a8120884b47e42648425061a043c8d690eb071e16448a4841504520fa41108d4e8b230ad400790b521d6013490a802f00ea250c965929d024a04ac0f0922f27b248f41b4877b0d0245fc13283ab02da010c2bfc2750235109600790b523f2074c26482b521d6013490a802f00ea251443b8125041a1234123824d09b208841c79149084a15b60f083c9245d109609290eb0442452409582b5184613fc27d89e087931b1c13a922686d30ad400790b521d6013490a802f00ea25049318125021e46b436e87190e1a311c8bf923923b20b043bd412988c604a497d434f84ca0f5c8bf430d856a003c85a90eb009a4854017807512864b2c94e8125061a011c8bf871927b6455c132430d856a003c85a90eb009a48540178075128e4b4c4a192cb253a049408791ad061a0eac1a7914902564c4c4c685bf22fe4f6c1eb871524790d3e0e083e908490c3615a800f216a43ac0269215005e01d44a0926312864a74092810f235a05a49c285bf2292))))) (q (q (q (ReplayFast.packedGroup 6 0x118c30289d513720fca4ddc98513752c96246898c8b471a1c2d14a758ab6193c366491f891a137231fc9ad20e5157e48e839109c10f8e3a68d610abe121c65584831b0a1a4c1f18d9b24e6247c6d7863f14ea36a4221848f09c2136425a9258923f123c48f8a9894eb1d346b0855f090e32ac2418d850d260f8c6cd848f24e618fc6d4837d24b22a622afc3e31b3624642af49678e4a1c8c46f463f87c6366c1208cab0c5b033494a455f8abe36bc31f83e31b36123c34788db10aa263442b8dab1b22361433a839b12ce36cc46484ab254618b46058d75089e37f24b3c4b924f918b63a68d6105be157c6d7863f07c6366c24792fd0f3a36c43bf868f11b6232434c88ff0f5a23ac54f923b0c0202bc0ff923c8abf18fc1f18d9b091e4bf43ce8db10d1e236c3bf874d1ac22c942af8db314ea35d44b382df2506263431688571b2236b46c2869d10de1eac95b81ff153e32ac5179295015e41ca53acd9b091e12d426f83771aa518fe1f18d9b091e2c946d4863f153e49bc6d7855f123e1a146d988db131a18b46c88dad0d3a21bc95b84b509ba22cc53a52b79aea259c94188eca54f12d41bf84dea5071eb42d18db0a4df4a0c6d988c924de36ac33b83e31b36123c48c898d1b2212ac9518c0b089e13841c78d52a5470f8c6cd848f123226346c8874d1ac2090430c8cab0d2649243bd88db026e35d441e885705be36141cd841f25130f0c4e289cd13ce257432b85d0a5070f8c6cd848f0972242c93ec4dd089a354a937c68b0e9a35841f18d9b091e493c92c926d90aa236a92ccd7511fa24744858db11b661e142c583630f5a1a644b38a3aa49f123c48c877a8c7f0f8c6cd89190c7d49061be9282a0e70b7c1b182fe8c7f0f8c6cd848f0e9a358431f877f0f0a23746d886850d2636bc655824118160e5492084e08c7f28bc4bc874d1ac2493c1f18d9b091e18fc83988db0d0a1a4c3458daf195636ac12086e3181611046c250738e9a35841f18d9b091e28bc927863f2482302c83986850d2636bc1208caaa0e71d346b0924f07c6366c2479073247636ba927c0af016a48f69438caaa47720f44e38a2f07c6366c3a68d610c7e106c9208c0b048232ac924813707aa48f46c25073945e25e4247891f20e648ec65580b50cfe084431f9241181604f409f8d85262a36aa920c44b1aa518fe27084dd06be12d431f82fea477123c48f9249026e48ea91ec93f07860d7c1cd84df0966364291dc83d03a221543168dab1b5a19ec2d885d10c1629d2913c49b11b9452629e8562a0e71dfc3c288dd123636c222cc47f127e27dc26a845b08b20bfc1e189ff926626aa49fca2f138e45221f1c3e31b5e090c49f874d13fe489c839522f8936086a839cd611b5e36c46a989051956024c22881f903f604ac0a981571b5648bc6d6860d0d2e16c4839522f964a065401280bd250d489e4ff83e31b5e090c655893f03621d349139273075648bc6a9809308a20e4c3b481f905b207ec16d92d502a609f439288c2a47302bc943522f87c636bc1218cab250e24fc1f18daf048627fc6558b25017a03146a98381012611443b481f903f60b64095828f0049489e1f18daf04861a4c65552158b4e48524ffc3e31b5e090c49f874d1ac2182c31a863b1b5a36ac34b85b113fe41ca90ac7c501ea160a8fcc4510ed20b6a8bac1370b9d41ce33a8cab036211fc592869309364a1c9399249015e033405e80c5026e05246d4802520e636c41b387850b161b345248a53145e07444fe830305fe174422d83b909a941ce592891511b6237442988490f1a142438249ff87c636bc1218cab11fa240c4828db31b621a4c24d88db11324e221f1c68507c518fe16f8d7487c724fc31f83e2927f1d3426489ed181609146d789ff18161a1c24d9073250e03349248d6108fe245c6d48137015e302c6b088db11ba1dfc41e862d10ae21546d68d851b5618442d8867b0ba2288c51389ad127e452617f845f078541ce2118d85122e2a6642b88da93ff13244f68c0b048a36bc343874d1ac20d9c490932c8e9b27fc3a684c922ea27b4605907315311fde2a191488f370a649be45718ae21fda3c8c79b0f221c128ecc4a511d145d64ff9175216a36ba490c9210b4545d63a689ff0486315c655474d93fe366c8ba8cab0e9a36bc1208c0b20ff0e24527c44f18fd1d364ff8a4f1b6645d46558d9b0916247c83f86850e9a36c446e8d7512ce1eb43d28da90cfe247c34288db107a23240ff8857131a18b442a8d851b2236b46d584850d3a16c4437814311da2a7c4bc81d10dde08442a485d4a35b03d41a94a4f93fe366c25c848b0712293a8bac9ff1b361a4c8ba517f9246299a8bac48b0afd45ce2c985f0a2e301a40fc5157818e455a8b7c2e106ea03d43e984c306b145a63d688eaa2af02fc012514981d202b2886c38504ce0b4256ec16d03f529861e1893f144d27fe53089ff046a08f488689eb15ba4a1a886ca61216a41cc4f64a57a52e0fda4ffca6113fe295c63750eb8932245c34288daa1a34d944744a5794ae42d631f93f694af126452b89eaa0ff1a1483f5073892e41ca2dbc5b7026941fe48d8a388b5f246c2d786d8a0e71a1c2bf49eb93d6345411e8d2687e70fcc1108334a0df1c8c13d4a6194c20e2463f4e93a50e1a4c18788dc98ff24642704c6584ce0f6a530c44f14c1) (q (ReplayFast.packedGroup 6 0x1f6c3b98041004e3e047a6871116d23dec1588f870a321ca452181451f06297c94e8f2496d30ca4398805128760a2206ed38d26f611ac23b831d041211c4105937f27362da406e835496d34dc4104820b26ee4e5c5b4906b065203747ff4b69a6ee2d84104820b0aa2154c5b49053065203747fc4b698412082c2d3802516d21f6c81f5397a6ee08241058f8b065203747bd5371a72e4dc47c4539b8cde198c2b5539785e20bd47f55393a7260cac1939000a72719bc33486630cda3e5c19492d0a6ff11ac23b831d0cde198c80a937f1ef94dee2358477063a19bc331937b202a3df49c6937f8ad63f7c17b8b610aa640329bdd38d08e211ac23b831d26f616041a9937f0cde198c9c982f526ee15ac5b08553272b3fdc1938f9aa7273dec7b88f79064e0bcc9bb538d8412082c9c3538ba68e01d29c3c25300492d86104820b16c200929c2d3850aa215347c053859f06154c81a537f8412082c012903d08d611dc18e82531fd63e24178866f0cc615ac5b0854f0ae641429bdc209041603729bbc20904162d6c012537185e63de29b7c20b04121ca412a802514873e040138041008e3d347b9851914861d3c2e58a651f1a4eb4392936f039a3dfc1568276a6df0cc42ba8f70a6cb0b7c46482ff028e269c92889b311da0fbc19b53158d16125498a427787a609da3ccc28d08760b620fbc4510ed207dc02382da8f1f1e3c3cc8704a6ab245424d86931d7a23744249336a6a7095c12a8352a68b4a1c0218a88a67f066c0cf8024a67b1a6446481ff0cf21bba313c5b30c4e177a1ebc3d725dd4cee1738358a66f1e5c3c68704a66721444308704a65b12f435781a104594c5e34b86991e35489e25e818f045147e63578191045542d6357819104593c9e25e819d04510c0e33586670c110bf6181845705f91a1e1bd86869e47166ca1949ed8d321a6c6d3492590165042343c28d06ad0f8e05780d7023d0d6e49283e306b61d3431f89ed0d0e2a54492835b07c61d3448b863e9dd30de40904ebd8936236a4f5c5b10c2217423a6c23b047a31ba31fceff047232021adc92507c61d3485a89eb06b608f498b863f106e4a1c06292ef1cce386a748c693244d399e049839323f12ece076812095131a4c544463fa50e02bc06680bd018a18fc41b8ebc8c7f399c7938f230f0a0d9c41e847f176608141d5869309362a2409b8149004a01f4996845911fa240446e8f290e4221243d387750ef24ba477483a9073611e41e184c3139618fc748532d8836107470d8ee903260a4c0fc889908294c5e1ad823d094627ac9839317250d4ca644284bf26471ac447b53179cce3c9c1b3847f176602bc06680bd018a3c8c3c2869309362a2493888db02923af447e802500fa4c5c26a89f7145e4ae41818e9104b6386c98cc45106f229ca98bc41b083a386c7748193052607e444f8414a61f19743309214a57311fc1b092b8a60f1a4c24d891511b50d6e4f5835b18fe3be2976c0930726048a1adc9eb1caa4bb41ad877f0f0a3c04979c6930936245446e52ef8e4a09f2976c4831d5620de349927086b72e6c72a89eb0d264a1c54480bd018a0524012883706b529ce14782d0942f10ec14982d0906f01f42d380ef02420e4c70444618caa151c2e7435b9dfe2e6c4f59287017a03143498a890292009424d821b1df604dc0578677040a3c041ad85390caa20dc7419073135626bc510895f08c223f436488db136320f42e848379df626c478186b1064219c441b85070b7926c634d84b111fe1184523925111d221942838efd10de3b640c9829914e511862c586770d361b3430685071df90d6e77f8f010b1601f433b869b0402156c5068a17136241cc74180ed06b61f7446484611e060bfc1af8e09051e4b6e3e9835686b716c477e819506b623f447f8f0325b3130c961c8830d5a23da1adc92f1492162c33b869b0d9a182c96181f886af0d6c2378356a59f1aac0c586350c114b1e0ab84169aa7124c6a952c58e920b6a961c4511c114b064418320a5730b7c17f52b7815e046a959c0d702354a8e0ca81f89b672a844744c7f819a4a1a544c49b249124863428920924b2494544844f18fe36cc1ca8e1c9b67112c2af89191b654a5622792839232137248fc44f123d49f624788dc92271a84258886f122549ce244844109b949be1b182df0f0a02d417f52598f5a3bae25886a111d5330e25c890b09b92a2649283e30e9a2a2448c8cc29dcf150c0564ebf896a0df426c4eb9815e0be2661c44f198612e424784dc9aa7055410b4cc39aa636143498cc29ca3162c51d4d53889e13841be835f1b0a378c6a98cc39c3608dc6614d53895a12343169249076a055475c8ee91dd63944773869b11fe354c92c4eb9a6be375c05784ad04020b7c6a98eb909060e6c0a388c91c3d3ae62568ebd1d7e3ae434d88ff24b3162c6fe4a8995122492920c4b524811bfe37d86fea4a70b7c0a3523d8806019c9594dfd86c629f2611d36511d9244e0be88ed24a6089a353c9130d4d249648c892507c6308c11d8dfca477215c1ed4dfd9b0a36c470d4db39b0a38726d8c6871529364622184dc9847308c6c2c44d0bcd354e3bf88dc924b0f8c6c289251b2213842268d529b571c8c13b4d91871e354a6c2cd8517e208dc6404d85846608ec6934d61910a23da6a9cc230466330a1f9c4a90402) (ReplayFast.packedGroup 6 0x40f47c4802700de3fac02381cb20ca14641e7858120d61f8439481b701b10f3e05b846b08ee0c7406e903d004e3e240378feb008e072c83285191f4a028c4a193ad253a299451b9051280a0bd62b9906a83973f1481e81cb0a26145c828905b0e7215cc2ba840520d63e947ec809f065601341e7836e839740f47e281cb12864a74092906d115e3f1481e82050cc619b482d85df09e6171c2a790510a4a399405a8d2483970bd406fc36f20b6187c7ec406f8aee0da44cb92cd275a263ca29806f01460d0c0e5406f8a2601bc82885730aea41ac7d2809f0656037a2bbc369132e4eb403c83310a26072a1b7c04f036a01c217ac1cf00f20cc428e81cb9f4a03662ba9050816f03742358477063a03643c386cf0aee022c331803f0cde15ac0e582f5016e154c73185fb1f82143c2b98fbc816f19b4331803f0bbe0bd4013836f20723ee405b93851cc639a430d8087186d02de38982f50bf2264c4a8810d016e3e6a05dc09f017515de06c81230aee0462367c46b08ee0c7406e80d90f0e20b4091878708d611dc18e80dd01b2072c17a866f0cc621d42a9856b040e358c1028cd708d611c411b82351cd6395c36784de90eb11ac23b831d01ba03643c38f61105b072c17a8205007e20b47dc820f011232e2416c6630cde15ac17a8e3e8fdb081466b803f008211ac23a808d059e30dc1ec813d1c8d072e013866f0cc63d34020803f0ad63e049b88f790fda3e1c0e58573270a22bc7b98f810cc619b47c285df0b8e39a20e5cf731ef23e04235866308ea19b47c683e10bca072a3f6c96f132e4b3479285731f051e1e06c857300da048a384c20519ae198c3368143027a39a461b86390bbd11ee9a0807486d7172c73442ad94da4b3427a41cb8b960ef472440d981b203740e5846b08ee0c741918027055a1f6c23d8f4d00823e049b88f790e220dac99592cb137d11ee3ed82f506d626fc53492cb12ea098c1b7cf6100823f8a156c66f0cc63e2c7b582f50ad638fc81f41cb88ee11c406c83590646037401381cb26e20ab4389932b132627041b587db0fe615420e5c47708e203641aa835901ba11ac18e866f0cc615ac0238323004e081c0e5836f0fb61c2423d82f506d626fc4e18a69275a25d40388fb9036206d40e68fd120461d8620193988e131f6c03a8943128a4a744e0836b05ea3e047b987110542049427a8f851f1a4e149b788af1f0d0dbe1918f8b207e0bd42a98dd90562419c3f685191431072e003836f039601e44a18945253a21d44e087091f164f0481f4709809e1f6c3b0836b05ea3e047b9871105421d1c27a8f85080a4e120e5c04f0412081c0d887090ec2069c027876103961e1c2fe81cd03b23f023b0c7db0ee63ddc3b08fd08f0f1f6c3b98f7f20461d8617a855325311c260278fc71fb607340e5902e86df001c23d836f207e144c2a8c57520a511ee7c085130aea3e0a1b7c7db05ea0dac4df8875017615d49c242ada6e23de47f687db06d626fc53489751fc505161048207036207340da8fe11f92100c0d240d981ba11ac23b831d028a4dc406c87db26721d847aa836f055a3f721b7c14526721d8423d8f5508d611dc18e80dd01b21f6c9b887870e8e4ad438482bb1fc215444a289c1099a0dba2a8c0270aa201d403c804f03b220b22a8d371004e19bc331850d14860cc40388f95009e3f242ba9421032e15a40048551186d290e0ec81c1105b3f9c30f8fc88e13009c7aa82db1fd2100c7e4804f0e1201d428c8fe28e131c243ed87731286251453489c10f124dec2a88f950aea00223c3ca431bb91d8623d846b08ee0c7406e814501b21dcc9b887db0e26098c4c989cf0f0d11ee99c846b08ee0c7406e814501b21f6c9b886630cd219bc3369245004e3de47a687132656263c931847b0ec23dec02882be8ec31dcc3ed8f790e26009c9958993139e1e249658a5f132e4eb44c7824f002e11ac23a937f1f0e1cec15d8f7f1f024e14272939714aa20b4382871d0ec23e341ed83b91c994e5e3978f8f259215d47c28f7103b20cc29bfc7290e9e14647c0447b88d611dc18e847b1bba3dec521ca4305494ce62358477063a03740a280d926e24ce47bc87130fb61dcc013932b1326273c4e08789270a04349bd8f70a673198c33780dd0ad611ac23b831d028a03643ed877326e24ce438982631326273c4e089750f124e149bd810d1f354dee195836aa6733f8c71fc55316d302246ec40d9a6e23fb406c8f8b0cde198c2b59339207d03663898f8b04c6264c4cb8951259a03622fdc2050bf503667c580270cde081433182070ad640fc2a98e3f19ae358c27a84f901b23dac01f808d1f8e04fc61b40d98cde19a4331866d0a2602ec82980d90aea4b420a2c0dd08d611dc18e866f040a198c023856b028a40fc7c58fc70aa60bd42fdc20f19ad0516331866f0ad60374020846b08ee0c743b987db028a17ec7a68b6904963dea2fdc2f50bf64ce62a98dd894871cec2d388248bf70bd423d824b1fed11ee1948dd2828b1f6c0238041004e09b452182f526f63d847dc81451fee0ab6194873100a20dac99c8288828b0ab415890232076073439485fb08f605122fdc47108ea143428f8521206a40e407c94210e8e10142fd8412a6f70bd410285530e2225d471f8cd71c8e29b419492cd09ea13e40a18fad1ea20ac428c8fc29487))) (q (ReplayFast.packedGroup 6 0x3ec42908051025240320dcc06f00e6404c10482070372069c10383d303df13ec1ad41b980de3f340f7860b0412198c336820b201a05947d885df0b8e06e4567802482cb082410286630cda059c4ab816483df3f340378073202607bc7f983cf879e0f4e28a900c879f1cb427b87510123297c532929d275a02447ac81c300f107be7e6901303de00fc9db8091201a3ec480e8a070a2a171c0dc85eb25ad07be80980271f9a182c334866d1eb214840e1900d03de1824a1085a10a6d07be03c8943253a4f6444d9018812300fc80689691f6101be039901300de40447be809103de3d641e4c519201907be01f900d1f62144410792a91f32021c102820701b23f340d9822117c50366104820701b10246039901300de13dc01390111efa19bc10286630792010401f83cf201a3f7c7d8900f0aca28dc2a78a0b126e099401b900903de0f4c09e8cc50122348a1e9cc25012231f21e4c073202601bc01390111efa3d641e483d300e913de386900c89e74eb4532840d8e561d421e9d3ad14ca250c94e900d0e1a28dc80787510e5215cc80b43c98412081c028804f1fe63f343a384050bfa06bc206900d201e40742a7872b251501be1058209202200941e482cf1efa09547f984050ae615d47e690171f32015c03743cf840e14c41ad43c980e6404c0038477041211ac105802504a6095437b8701062e3fcc396900f1efa19bc331900d0aca14440db87d70f4d02ee11b859480e708241058073004a11ac33183c9017640421e4c07304aa3fcc1298fdf08d6082410284710cc611d41e488db1162225c42a88572012104480e816d07d63ec41db8b7a8793403430582531fbe11ac33184750cda22a445b90190bba40241ed85c507722df21b5cb33046a2e92167c20904164b92039d00d004e001c38d866f08ee11ac331836b202201cc40387750e6a0f247ac8041007e0c5c7ef8fb10f4e1c642e385450aca13e42998a0b0ede24dc167803920110f2603980070e361dd4403836b0ae601b4808900d1efa198c336900f265e153c1e987a71f6201242ef82690b8e3882039c36b202240347be83c91eb2145c1e7900f0a9e0f4c7d881cf00e613ca1e9c517004e081c0238fdf0686282c4a5807900ea06c40ec81c300a240247e6923d1fe50f3e806836b20220f247ac8517202e009c0038f7d040a19a423883cf008e3f7c38c83d312864a7496593fd09ea4cac80c80b5119e407c47c8897203a238c667876d1a510f4e80881d500f10f3e806836b20220f247ac8517202e009c7be86630cda3ec402485df039e171c03c8943253a0a8436e83cf05623fcc4e483330aea3e621e7c205041e331a1e4c36b20224034003871b0cc619b401f8fb10bbe171c1e488150a660f3c39d8a62879f405c23b84711fe60d540868f99066602246f243c9a01a0dac808803f1f62171c33686630bbe3df4807932f0a9e0224710436b8e7240342728027002e001c38d8f7d08ee11ac23a866d06d600fc0238f59062e3f7c12787190792405c29483cf201e2054457876f114622ec5129019203a40243b8882f0e5e1b9c49b86f0879f144c1a18a0b0c3e252c7e6804f00e90f2638d866f0cc6201c3ba82770f4e14bc2b2436b800e0b2429482768593405c7d8900d08d619a4238866308ea19b445788b5114622ec80c85e5203e23e480e900907ba172c47183bb1d9909de00b871b08ea19b40f6c8070eea28943b740dd88d6198c05dc8af116a236a037c731141d001e037900d00de3df480a80dd08d611dc18e866f0cc61c442a9856b01760bdc7ef8041008e3d647d880072022145c0e782a100e74bc4505400780823d64013800700e613d4505894b008e3ec40208f590412081c03c81b1036a3f3406cc5fd034d01ce23b847108ea14642899013201e0f242b992c90c3e15d416282b1257e405c80e84191f3240247f9833307d639fa003c0411eb2011c2358475000e146480988bb04ee0f72003c0471f6201047ac802709ea2814505895112960364039800726d903660238fb10082071c7ac40bb8cc619bc2b5806f1efa40542a980dd08d611dc18e80bb0082011c7ac8fb101b240240e68c3703da391c1368dd884ef145c457901083db3ec41028cd70cc619b438481431cc639a428c85df0c564b7c80940d981b21c947d883d304ee391c16287092026146473140d99f62198c33690190bca0daa05dc6630cde15ac0378f7d202a154c06e802708d611dc18e8fdf01763d6402481ed01b20f5446f41ed9eb23f7c2a9871108ee11c423a82631bb2265c16d82d1259a1cec27a85130a2e403c808840525924afc20992b481b3154c38880d9036207b40ef90111f9a145c027941909e903662a98711040a05a42df84f9141624dc13140bb840a335c01f820f1f6102de103835a80df02dc2358477063a037481e806f1ed2010401f8fc526e2198c337856b1f1202ec2b990510a9e17ea05dc0b701ba01bc7b480411fd64dc481e8f8920d60da406c8993138202ec83285110fc241449bd81cb8aea3e9205dc0b701ba01bc7b480411fd611ac23b831d207a3e241b4899312a2009c9b8803f1f8a41ac06c84710cc619b41a781cb20a215d495f8fa505920cac05d85df09d63902164c5fd09ee3f620e5c6630cde15ac2a787ed0591036610382b920ca14b41ad406f816e11ac23b831d01ba) (q (ReplayFast.packedGroup 6 0x160c000802901b60d1c15580a31fd6250c94e8a02868f0d1c125400181b6028c9a3800081b7144c81e4001813e01347ff857d1fb200a42c2866f0cc602bc2b4847108ea028c4a18941253a036c19390151386505c9d3873320ca0004452840f14063fac1608dff0a9e40f2501c3432079270e1f483f1205a000445290650dd728dc81e457d9ffe00a402686eb0146250c4a0929d1386498ca0b83e50af9270e36e8a5120791bae28f851d20ca187c82d457d8412081c03481ef035d05e619987311405036e128945324c60a2414280db0dd605e42be45278a3e1cb4293495780b2042c0034951846e367204cc3d3013240d2492c205040e21d67078ccb105f08d46ac482da01e414c15f8ff8903b06ec2bb45218a32148481c47ed958a08cc58f424b80d6092a3c3c9ad13f11d56194944f057d07b638d801d08ea19b439a81ec8acb00cc08780ef1e9d043e06b8118821b1c6c3b740338a5e1d5404b810f0b3a14bc3aa80890412082c01986f7004900ce104820b004a001c297810f006611dc23582050cd211c412982550e020c5c3d38925102a206447c8355021a4e4c9bb8b6f16f22bb45b88565016a3e1c7c58f910a2a238c7c292771f1d1d56087852f006611dc235875504a60c5c59f878705e2043412a8f7b08e24d4c7b8832716811e1e1028ae704a63de405a859d16991d563aa810f0a5e00cc23b846b040a081c40e8041007e0c5c3f685650f0e3de47d5820f193e043404580871f2a0d6c11085151f9203647f347878a5e2074235847700820c5c3f6803f00661e1c1788f728f0f11ac23b852f103a010418b8033040a1e1c7c08755021e14bc019847708e2081c086808b010e3dc41ad85151f0a15cc06c8f8b06b23ddc19581b318351fb610282071a9232e4119808718311e1e17887ec8eab1e1c3aa8f87006611dc2358253002e0c5c7f482f110591e1e3c38573021d1e1e3aa8f87021e14bc0198787021a11dc238835904951e1e833847708e23ff41aa8329041208141058cbb004a00fc1078fc28eab043c29780070e3620542998306836f246426f410f8a5e06dc12a820904161e1c0db8755021e047a40ec209041600923aac52f036e1d5412a820904161e1e04480248eab06dc23b84710e4d159643a8f80836f14bc23b8471036e15941aa8209040a082c1038755004a2c545768b41012608cc55c4755840a081c04480871a9632ec1198c1a8acb16043aa42b9840a081c5888ab104662b9a0dbc755105e207401981b712a200cc297881d105e11ac23b83170f0e19bc331895706523f74178856505723fda4abc66f0cc63fb41788565207e0ae62a78b6916c106de2c08787036e3f741948fec836f06dc7fe8ff72002144415c41b7865240fc83385110ff21cb40db47879ef60ca47c5475588d611dc4178317103a00cc003895713864e4c3c389c9141e1d544cb92cd146e4e52507cfa3064e3ff24e4cfdd064e3e524e1c95708e211dc1a9846b105e0c5c10289c316b62bb405a932f16e1270e40e803312ae11c423b835308d620bc18b852f000e19bc1048663041615944e180251392283c1788fe30a223fa2507c0891ba5272633786691391270e238847706a614bc104820b138600924e4cac90b05270e04580891bc5255e23b846b105e0c5c40e8033000e19bc33486631ef63dc42c185651f02255c5648a451f0d26fe48388da92af19bc33185651f022b242888f8692a3001c2358477105e0c5c3c3487585e23f8a417c20b0412094c417852e903b14bc104820b103a094c417c041004920767c1852f006611dc104846b04160c5c00482f1103a20b40498025040a081c5898ae904662ad2416c20904162cfc012481d840a00fc0448fbd0fdb083c65c440d88d6198c3b7840d05a11e1e9978ac88ea3212446d43698a260da2397c849107517ee12a85fa8e4f092c8b083588e271c4c81c851320951c4e28b851d20691c467e081d91f691c26334866d05764fcc45286088d9f11c423a92c90c3e104a2fdc71b08ea19b43ba87051162229441d452f8a5e048a2cacff90a263fda2bbc051103a0afa2b5d0530a2640fa298c07906de073c7e5861f1ff50da61b49291068514be2ba811889f3397466a82371abd13ce7ad846b08e23dbc26d87e5099e3a321ddc3bb1cf1103645b88b111b50f5e02383d687a70f4c7b185111ec10f4e28c851f20690f3e2d38cf2824f3e9c7e38fdb130e049c0da900103060f9495a42a3a0ba501481c41e9809a013c7d084051f2506e606c8fd0813345ac51e4091838e01e2039c2070b420d6a037c775269900ce0038f7d00e6404c0378091201200cc7ac80290a42076403c8943275a4a74532900d0e1a4f64151931d081a40647f987270e524074390883104aa4bac80b403380e6404c03780911efa11dc23583d30132094c12a83171fbe3fcc16980330e1e1cb42798751167e297c05a929d09ea403204cc09900e6404c03783d3016d0266104820b01160092048c06f00e6404c7be82090416081c0dc809107a60d6c1e781e901323ec4107802509e7081457343cf80e6404c03783d3040e0d6c0f1c5a1024502460dc806f0c1601cc80986690cda13dc1e78ff309f240740f18fcd0c1202442869420812313dc048840c83c740740d881e31eb21484279807889f3114420343cf879e3f340f181df1eb2) (ReplayFast.packedGroup 6 0x3f42126c58500da04820fec14104c9078605d84f7049e01147ef900d0792010c7d8830d20121614036820706b6071c29b807912864a7409288b3203105fe12780bb008600441e4817f00ea01e4028804f03623eb47e580d9039e3fea0bfc24f017601140218017079202bc9d68a6506d20784028817e83c34eb45328943253a00047f98ff7054e3eb43fc87750e7e049451e90030e561c8480288310e0905fe3878943259609944b78483275a29944a0926303fa07842938a3f1e921f7c16f817f04990da67f18fdf1fba1c343fc872d0e9d02ee1e4824f0002082410580a107c2151405d853500ea250c4a0929d24c60da49928fe31fee094c4c3802500ca3e6a29ac2090416012c028802504a63f7205dc24f07920f842a280a100da096c16a8535017601d229ac0010a8a250c9d6929d14ca0da499281e11fed02ee10482050416081c0258051004a3fcc7fb8ae716221fe49928a05124e02ea1f0c0a10792093c03680010412081410580d505da0c4c16a83e112de265c9d6807500f2012c0d882b9857200921f0c0010416081406a831305da02847ef8fdd0ff20144396875500ea3fb44a093ad24c629944c38a3d07a10f26127806d000200ae013802f005a00ac05083c887a316047cd43c99fc63ee439181cb062609f41e882d886d315142b0900f264a40321a3c2ed01a90d162b09034868700bc8064307860e19a423884750cda20ec46788f6860f05bc3ba88ef05eb20243ea42b38792404a155c731057e0a24154c3331f310a9e7fe9001280a3fda13acff9064e3e7a127c03300ca01b408c41cb808a072a124d01f08e219a4458901d054e3f3439d84770cc619b4035824b117602842fd803306b2404430492bf00864aa409d85eb0d8a1b442ee8f3a845f08847eb4223832e07d20e5c723062609e209dcfb10b8e403206dc105021600ca014c8170e360c1a003c20904161c040124001800e00042d09050800f40f4103835b000e00440148f690a3200bc28b906520b602840348fff1fb2036c7f588bb115e40b483681c101bf0fa41a440db800e01a47ec801101423ffc0328fa50e72012c00090510092405405188bb2059028e19381c107d20cc49a3828480931c7c40f82c10edd00a602f80078146001c01490650002414410381170091028e014906500024144103811300933da41ad8519207900a60009051009200a40898f688053012401480a31ffe0004828903d08ee0824235847108ea082c2ba85731f4a41ac1ae83331bc62d0428b802520b6011402188af1fd63f1483683e1077a3782051c02900024144024903d08ee11ac238866308ea19b439d82a5257e028440f804500861dbc7f58fc50e3a41b41f085e5077a2822014c00120a2012481e802f01b63f140148feb0e32028c7ff82bb205a073401c8997275a0cc40e540a38092028c06d8fc500523fac80a800120a240f4028813b01be280493182bf05e9037e81e8719005e0a8406f413b8e3200bc4a1929d25960a84132905b077a22bc83640db814600048288477041211ac105804301b64e1c18c40db840a082c2ce80d48147000408a9050809300048288f89000e15d42b98fa520d6027c0518f69009a012415b81791ffd0126000905101463da439c92e1000e207c104846b040a11d410582070ede40f437b871d0e3e0094024835b0a2e416c45d86350c520f6c0b440a3822e001a050c2090416095403580248003028c7f5903d0e3200ec27285850cc619bc2b180db1f4a093c0008f891e9607f4102820b045e3da4289804d00ea074c4a1894505da4a74965887701aa0c449ed82650086152c2a384831f8a170c1d88141028604ec97d80a102420d7c0a382ff0446269c12486bb0fb908be23b846b040a082c01e8111063203520e9c71900764d0c99540db80023e2406d81072029036e05180011f121614337847708d60814331820b06be0c6406d856301a9036e0518feb00023e240828f69040e010c81e8fc50a261c640e3835b00f2250c9d6929d14ca0a8482d852920ca1604a02906a814700047c482090416094c02280250096028c0e98fff00023e2402285850cde0814331820b00be01940348f691f4a3f6481e8563005e03541849015064e291403a90651282498c14482850e660fa483888a52059028e051805f01b5074e03580db80023e24014c0452719000605780011f4a074c06d80291ffe018c00382ab0685036e1a380a381b63da2014c1d304a600047d285850cde198c057856904120814105802920ca019400382c1207a153c6628025008e028a014c3471ed200a4028834500e9074e1a38f69005200047a581fd1fd608bc832851f0e1e074c7ff80510a6a01d413a82a883a70d1c7b4822f20ca147c0008fa5015e018c0038343056640b40e98079068b250c94e86ea86870d14125422f9fd640f41a38f69005200047d2851306d20d0c80a8a0b045e252c7ff857d80a201d21a3c0011f4a02bc4ab4001868e00047b4903d0a9e1434296852b20ca416c2c78a36868f16143378663015e15a40008f690cd2035c81e854f00be001c2c1820908d611d4336820b068e009401f80411f8a3fac2be9065101e1c7483683e10bca0ef42e58ec08afb153c28880891c290d1e37b8bb1101e144483240a3841e3f12000c0af0002028c03580328147035c2c2866f0cd2)))) (q (q (ReplayFast.packedGroup 6 0x1b4235866908e2198c09d82d109b21b4c36389248277404480786690cc619b40b281df0bbe04ec36986c7178d059680882090cc6081c0d381650c4e3ec409d81cf159d06e6015900d012202da0a2cff308e211d4964861f0a52407420c8fcd07e22e32048c51701ba404201cc02b002200cc0218091201a00e42898517028a0b248084039802200cc02180911f6201147ef900d004e00ac00081cd0372402494d80392022013c30f8fcc839b02440088033201a01147ef871900863ec4013802b040e3fcc028807512860d6c94e852905424042094c73908ee11c4094858106a506e615d88b7080e092201cc039039a4ebc4cb41b589be22dc26c4183848608f45f1417f846e2fba04cc0dd0055024600880330086009c015806d00021ce4048827f0176026430f852904ee02dc2b593270aed02660288739008a010c01380170022000438d8713013205fc7d5807503a6250c4a082ed253a498c18882bf0a8a2b247e3417f8e2601440228027000201d44a18941253a498c15f817f054213d47f3905d0a8a074c1768ac882ff011400086dd0e320a247f683230253005c093c71b08d6198c3ba88070e0a0c1c3ea40998e2601440008fb91fc640e404c94150aee0d2c4a0903f2082498c3ba870510624114399897307a102460158091024e149405b41278056004401980450122049c0948027030606d40dc81cf00f2250c4a3929d25964b4c0bf902303ca3f820bfc0110066010c022817f0cda198c2ef802703ce3f8c2e381251fde22a4235866908e2198c26d86d11fe2133c3628f1083cf0edc01c86e7208222a43fa9048837340e47f390290e320c3201cc719007106d60088739000211dc23881b4830700ac00880330122049c000804302521ce423b84711f82060c7da81b5857617ec3934183802200cc02280431f563ee438c8fbd004e00ac00081d900f2250c4a2929d2596249c188932b0a8a0bb45648fc70fce316a0bfd0351f7a0024813929b209504a629480b6824f02440158011006601140218027040e3fdc7d68fdd0e3214c44a1929d22da3fec294835a81771ce40088033008a0824334866d040e205429292e1021a0b4422888a5087a22ec0d28608812300ac39c80110066011403680010a1a024428b80bb0b2a3fec40a810d01b322ec16840bb8a2e00ac008850d25be1ce401980450086009c000847708d611c423a80bb102a15cc2ba92bf021a03e415d888b07b21b3c2098fa11fce3f0482e9029032e0cac1db81cd188102ee28987131f7a002430f88bb0e323f54813836f132200e2048c0110066010c7dc8ff7012202660e780bb207102460088033008a3f8c0218fb90056143496f802708ee11c404887130e1215d495f90231f3603e41db833107ca1fa2048c61f1fa2013c1a588af208100ae036800108ee0814238824f0056143415980910a3e14641e98521068a02640088027008601142b98fb91fc640fc2ba83590e1e1f847cd804d06560f3c05d80710aee250c4a08ff7259625ac3a3942101f2099420285e907ca04e40c18fd0817706c40da81b881330004102820b014203547fb810905da0c4c3968f9b1fc625cc016926512dd0246015824f00020acc0368477040a11c41058207207600bc289904f0ac2024405080d51ffa04241898353141e0b542b98cbb1a96419c11985768123145c82c8513209e00bc286847708e2004402185731f86419c2ba8fa306b2013404880710aee25047fe896b0e8e508407c84050bd20f94a148fd6812306c40da80d91fad00ae048802b1ffa404c028903b005e01d44a09263057e419c2b9806d27fd0246015824f2076081c0508043008a3f0c7f48719061a0244815804f1fae1d840d881e700f241644a1929d05410246015824f207602840228fe90e32010c7e1802f00ea0c344a1902b253a04948b6906911664162015c24f00da000401580bb012202642b990348133093c04880990142010c022900d207e1f841b44099849e02ec048900d1fee02640288075201a4e4c0bf40918176093c00082050416024409380110096019409485610ae60354176831300ea074c7ef89c902fd04a680781291ff1049e04880bb024e15cc7fc8051028a15cc2c081299f3e4e2c4c3412781221c3405d824f00da11dc2388355024e3fcc807901700a2078402180451f620b5409490110a4615d41548de283c300042b08209040a082c01280d504a60bb40e98fde824f02649c98127009a01d40bfc941275a498c5328a3f054d049e7cb817f00a2266a04cc06d01ae05fc08487290fc23fe402880988123093c050804500861c3405d81fd01223ec47de94050ae63f1a048c0a1049e010c022870d03fa02ec03680911286250494e92cb24c625ac9ed8969024e16042b98120828b15cc807412780d60284022870d028a010c0368477040a11c40f48359049603e416d843b0806049c7ef900f20220994291814317e1049e3a381e100d650141519053024e148c2f4942083d3035c0bf94052551078602681e91f3d05fe33786690cc619b42a892d08177093c1e480bb008601140bf81e10ff209342c083690e1a1d4c0fec011040e297c532929d25964eb49ed807500f2013c0d881451f521d8406c8710828b07f40a24369840e3f8c7dc870f207e1ca43a78a5f14ca4b2c9d6803700f20dbc81181b10ec2) (q (ReplayFast.packedGroup 6 0x295202cc04304264f5c3d9404b825a20d2015c6890a7a1aa2013c05b025607740d54007846a3c22000c02700b2048402c847708e24af40258059000e00ac0138565000201b40398815012215cc39d82a5057615947a78f591ed60cac2798f5b1ec23d94235866308ea19b4050804311523d442ef83d91eda171c1dd407380da00ac01380071eca3d642b28f670ae63dac3f087290142010c7b08f510a2a2a2a036c02b004e00040038f65009601647a78f5700aa3d5c7ac85731ec23dac0398f670a4a01b2039c70d0a2a266a036c20904161c6c39c881501760094129840c809700ac01385650002158402c80071eca3d6423b820508e2082c008804b01aa0bb41898f5500e63d8428a80391ece263c05092631eae0d4c15f81271ed5016603280070056009c7b28565000219a4331820702123d8c36986c71ec2143c1ad853700da016405082b10576010c7aa8f5b25363d42036c46b08e206d44924059840e3d947b0850f06b61b1c104820504161dac0368025160a2ccc119823500b22b52036cf611eca3d642b286630cda010c0948f510bbe3dac2e387e71e7d01661298ba5006f112c1684027804e016406d4027800e0004013805f013219bc23b82090cd211c4331820b0066044c36980a1004a0d4c2c1803700da403481c8f9b1fee1b1c1938b7280db11c423b83530a22143c82c90111f423fec403832716e616345bb403788e211dc1a98205040e01b45b98b15046e2bb2013c05f016e0264104820b012e025415c4007804e017c29580990142082c10480250066044c167850b0bfa11c401b80070cde11dc334810506a6160c06e8fa3045e00041028663040e2c445718093155a090411f8b33163e2a5435382f4806f00cc23b8471040e04141a98077201a3e6c7fb8fd1064e00da03bc077040e14441ad407788e211dc1a9820700da3f547cf803784422c52013c02b01b214347b085291ece1c3408e80a1004e15940218f51008a3d5403b8f6d1eb204947b5940514be4b2c01b88b31eb5049606c852327fd04767b085291ece1c347ac85231ec61fe42868f570e5a291451e8f4f14ba498c2c080651eae1cb42868f590412081c7b5899b0652015c14384fb1ea60f940d740d98056036406e8f6681b302dc015856500023d847ac820504160f4c2b081091e9e036405080d51eae0bb41898a411eaa267401d92cb12dd03660158565000202dc1e981091e9e3d843868f5908ee08142388011004e010c02285731ea23d547b583590fc20cac1e780d904ca04f409c811d16960db47ab89bd0e8e50844b584050bd206047a9411d840e134c11a8f6f103235fa06cc207131e264c93189c114820db47ab84cd047e08d407c824b1eb610ec6014099802200f40194077824a0ef4946406d84ea403a01cc03b0e324caa015c24f0072028404c802b00a201342ca85751f2d00ae04c8039014200ac03b806d08ee0824238820b023a15d403285810b2a1c4c2b5802506aa0ca412980d91681047604c800100720284015873908ee19a42388353023a1dd44038573024e1f5438988b5259223da08ec03901420264286800100561ce438d806d0412082c09d811d00d2187c012871304a62054206413b800600bc7fb8f9b02f240fa08ec66f0cd2160c04c850d000200e4050802b0e7201dc38d806d040a082c40a85610ede0354176831305a222ec45b813b0a2e3fec82e811d0ea904ee7fb903f103a3f4208ed05d0fca418204cc02b040e0264292835a8133026403b8039005601b410482050cd2198c10582070142069c0128253023a06e409d903506b614a40b29038827702841058209004a094c09d802f00ea250493182bf0b02051209dc13b1fed06e6129806d040a19a4331820700a2013c7fc8fcb0c3e3fec0b2c6d303aa1b1c56a8b53160a2ccc168823508962e9208ec03901420474028804d1f2d04762388039014211dc1a98077041608240d3802504a602640158001023a201c0dc8f9b1fee0c9c0b28b6e8373094c01c80a100ee00bc03a894312824a74931813b0372151418884f513920b0a0dcc039014200ac000825308e211dc1a9873900ee1c6c036820504160354176840d03a627240b2c76d168104ee102820b1fba04ec0b281d2834f026401580010072028403b8477040a11c4105804b00d201941a98127272604740e58313058a03542a281b9005e01d44a18941253a498c49a84f5105a069c36e88a90512401c80086df0ff61eba0dccfd11fee40fc81187312691069e01784f50dba1c541449002824f007439c8126823b051408e9035105a00bc9c54145840a082c7f6903f005a074c03a82ed1286035494e83fa823b081410587e7023a0bb406a854502760afc213899e82773f747fb802d08f60c4208ec7551fba074c7fb4099806601b4032811c81230ac40e5407780ee02648088517201901de0488065007202847f980510056000403b90110a5207b480b82ab13460d0c7004077812201a47e681c308e200e4050847700ca0d4c00e8ff300a200ac39c80010e3619a41a18077201a250c4a0929d24c64f641559019202e1dd440387d50e0a20c445488f6812300e40508ff300a200ac1048205041600cc012834304a640347ef8719012207840a29011037204ec7e681c300ee250c94e92cb06224cac0b2c545068d04ee808900f04a6) (ReplayFast.packedGroup 6 0xf0a1a6c8550699280e2d885ce93a3215446b49c99f5e3ecc30043af876e0ebc87782f89317120c4c549c39266118a3acc7591d0212ac75143b187620be24e0c76d05b126f64de8178937f0e4449186da937b11cc0f449a387363b824cfc3a503d10d3631d88c681570d34055499b894e1eb434e87aa931725dc4be89e7135a261a4c4c04125dd261e22f83ad05f1191e12d8647117d25ce255886f26ce079a4b7c29906a51026204835292d30e9423c427b8e3e09ea19ec84b26b50ce619e845b0671255e0cb824b2861254e42c88c6928f16cc9c849358c7623021bfc37f096a136a498c31d0632011454b4927892a2a62492c8570d1e2222488c04500860f6226ec49506821372423c4b506fe06e2421c49508864a0a370c8470dc2210a473c4b5057122de23f82fa911f11fc17f488d945e0bfa444c4950f6e237a43bc3dd008e0f6a436c7b711b121a624a88630d16237a430c6410a6d09e613c804107b1171e2e38e0e90334f241ab47478eae1d1a3efc25704aa0d5207dc0fb103109e61ec87df04f120b614883568fa321bc47647cb8f961f44382481d833a066401247278e4e019c1a9481986ae4cec14c80248e4f1c9c1ac48098d1e0f5624a8857137d02de347879d016d0d061ea824c815702ac1a047138d263a44389877526211fe642b890704991fd62c985ec8fd316ec33845698d6615a23f3c5830a82309a3f0c4bf1ac11f7e1ec872507b91ee603481aa8b3714f42cd4369873e0da23dbc3db0e4610623d9c6550aa9017616982db00ba4ad23d7d0bf08f115c64ad855a85071a3c3ce88de839f12bc4d981ce84db0564136428185060a042b8432f894e4944495832f13cd1d3e25c874e8f370b7c17c47918c5249523c7c6af04611dae3208767118d1d8625787ad06751d6625384af1ded1d563b4882a8ea707fc4bf459b8b36160c3de878f0ac51d3e488853487ab0f54544474ba6c237323a3c745117d1cee2758efe8e7304fc7884733831a2962395c75910491ca69b08da28e4f1f44a0e83528e33064c3cd43cb88e60f2c18c4713828a4c4439e816e8e234c0c788470f90ae0272386c4b709b91c2624888610f462362375c0ff14b11b7e2dc887d109a109236ec79128011b4e1cf840e8d9f08b403092568d8b12440af80d1042d0f9e92881e681730f9c05c46bb953e079a353c6b1023a02ec47c432d925625da05cc4a707d60cb405c42a5831e0a9409d454b8d6608b42a59256854b104c3a282a500c608a2352c63503f119b645482d684e309c4092466980ba5072323c2db05a601749b5463f8b8a4792313c69d0585187e30892788bf726cc495833711c60fd22fbc171045917ae434886d14aa29c22f2c66911ed171e61584211c0511c635a84c508e1170e44888fa8b2b215c983458f8ca623a22bfc49511fa2a622bbc495122a14c22b5c48108fe33722b4c0ff24ad15963cf891502710cbe19788e68ac31aac11745278c82149a2a8c907254906b64838885035a236a2a5c18701fd024698887b501210fee1fd874506a909b613683de8793218c1e445358f82145219ac0d7066914c63ce92fc8a4f1db4463452589d61562291c259080514860c881028a3f0b9423c4519892209c442d83da839f073c19b400d831a003207fc0ff2701145635888f8865f117c19783f481f7040407d451184120e8493a44f784de05641ef44f5a34244f41f491ee89e726b44be44d9829e057c012447b8d12158a238c98b00c630a2230c47308d211dc071444b88e611a41ed442782960092212c3a3107510661ed83dd008e09e2206cbd70e09101e44192f488070e8401243bb911e0eea1fdc35507f60d62071d28101c611e21fec04513110f4e25083d287f7018ca0e43e1921a049a1e9c49f1d010f4623c928105ca1c121e7c01f03550f3647e92a4879318e42f143bd8d6a131447d43bb911a1c120fec68d03f90dbe2da85dc86db24349524369897a11e213ac49304e90d460ae85e286970dec1838822868f1ea419b43458e0a0ca414d841086870e7c154432990fe222438243138f6e1ef4382431184ce0b6a186c6ab0b050c1e3dc87bf0e090bd62578dfc82cb24040b240a380a2028a167c74d0c7d0b263238460858b015c4e842c3895e45a20e1c4b70385060634b8180857716ec96742b9891e4a52159c083142d0aae24c8e9285531244632428b80760a2a153c13107f90a8e02a8c468407080c2fb41ed8d4207b20f3c4ab03cd079635281e48273125409c411d8d620472150c48f19850a1e28b93fc84ef125c2bf42758d1a24c2127c48d0435040e359810280ef1c8c03b404b879a012a126c6931d7909261638350845f01aca1041fda4924d7c05292ac83db12c447441e9851a4df20f3c69d0e95079629e85990b05040e26081030461078606692c683ab1f0c0e9c90d262106860d08a8e839f494447588e70ca60fbc4f341cd81e6046a0e1c38909bd06e648e929e836b1acc0d3c0f324ad0606306927882f312ec2124165894a1eb41b28a3a828b1ad426288f68277063c25e840e8273215c46c4129891e12dc94a41278f824c42092c49112a60f6a08ec7cd110223ca06ec8831181036e44188f281b31a449af40bb8f8e1c1205bc59b26d1026644094228123131435a931111ee1eeca114077808a0c4c13e40738e4201ba036c8cb119a))) (q (ReplayFast.packedGroup 6 0x30767d1923e8c433074310470d8e1a0d6a7d8c00924560ee48f74fad845e222c9e4492d8b8a24b27d5cfab03b2145c8f24faba13a071410e907a9f53070410e91429f4f48fc8fd9181242e0ee401d86e7132a0874969914b1f4b07142164fa3a462171490b4fa1a6a21b82368c68327be1b427cfc48f11b13e6e0098011011e35827ccc39b14793e5e48c927c9eb7215c7ad4f9586ce13521f5c90707d53e4e103802a9f23123c48e85309f1f107426a4a9992322a627c6c4c311e93e2e3ce8f89922a27424f8c7a110be237a293c8c905be27c416143c988a2149a0aec15d0791308e24c8c229bc712a46f1499f8876267a136c44504d93e1e246870c8387122c0e14f8588ee00043bf846b06393e0e0168008927f120c49f47ab89561eaa7c0c06122b907de04681f69eff3dfc77d861918dd3dfe30e861718e51c762558e7c84e31c741384f7d9eee2ffc1208c9e9ef748849078513215d3de66038241194d3dde11b823b17c93dce29e85629ee31a6434d8d5c9edf329c0f38cb69cd3363c0f38da6963f39a458f4f6d8c8218d428540198032004406a4f6b845e0b62543c14b150d3da634c869b0d2e372a7b3c13703e13d9626384789ec7183477e4e29861a142a710c6770cea388270cce291c2e183470c4e298c2e184c71446dd8e0a0b9436e4f6193ee13527adc49511bd3d66236846507b53d461298f509eaf1a4c46f4f5581f20b621b4c20706d13d4e26c92489ea3095c18c4f4f8cee19d47824f4d8efe0002543c5bb150d3d2e25590d107f13d267a48c730c2a3c3a7a4c6190c1a31d2695c6790cee19d469543cb89220f2a79dc4952666237a2b1c68f0ac53c96249852307ba0f6c12984d89dd30e4c0904ebd84a6095416b495184a62542749c91101a939fe0648024930326043664a8787422a1a1e8c49107a1060e0c1823d0486327a58fcb1f046e2bda73cc14b035d39a611e824315c5399604380d5023d060e0c18d50884f010c213495184aa0b42369c6d312a2345a369c23d048632b20c1c237198105fe0c1817f030630241208ca8830709140c1417f847605fa2bdc0650e8600cc28585ff0af5018e03080630da5100e24982052502100c23c40d9819a0362731c49f07e9393634b85ec879f00641e74e498d1a09da62dc43f01261d7462d4e3f81e647e2700c01b002205b26fec0f3244d378e34f817d044d36ae83989a905852c960498ee894331a2c35884e311ae237498484650f9a23e24e8c68b13a1282625086a114110fae08e86b107d61e4c2714a09920223241b3847d05be0b0c54f8aa7145e29c44fe88b7075a13524edc4bd03691d6625284a31b9d118e07989e887d7283c50c846511ed05be1f586b125fe1f1c3e684b911ee118c102848d250205ba231cd8507d6069c25c82b91a490fae6c28df51b0a38e41f5848d1b0a118c50489db07d612346c281a70c5a1dec3ac8ddb1bce0d8c6ac8e031bb6388c6f382010d42120c3c287ad24724d92504cb2507d5276e6c28e3688c7032c1c48217254211bc18b831d008e41ba1f5c3eb1b0a37d21f5cd8507d62a6c0d38d2487d7361471c8d85034e276c1af838906fa38dc692875911922dec6ac8ccb1bb6379c70186a1090a0b7c3d6839b0f5629c42318e31153e26d449988ed066e21941f5844f0c6a23042478a3f107a28247154d259a4a332a6b0c63b02b607ea692cd59046630aa691c4b30571335e6e782331a89069e35984b7034d331614691ac99870e6c5384c7d83260a6420a4c658e361c8445f4c5b852a0b620b7c69302dd01ee21e828d00f605e2623c72304f930a613e87230ac5309e7018df5083a383a389c4c5040a126c9408712984b03440a9821698471e8c4dbc85311b10ede23288da85f30e6c24281ff05be129c19d8247136a26dc3248979145e275410882f9076e0fda5d8ca2f05f12e365eb87331b9904060808356853f0a7c20a4681890a1a025bec45103f11a0633e868096f707fc1008cb296ef1a2c2ee4b718736051a5b7c64106b5267e0c4899e96d349840f345f78d6617da5b0c2df1335262e0be8972875f07fc4c583af04212d6e9b08ea2969720f446b42ab85561b6a3e8c4ab0fa1295609e8a548b2316446d588d889b712cc26d4acf891e29062598a409533123c51f4a9788fa0f0a177c2ef077d163e1d281e8865f4944464858f065d2a3e0a083c28e6703fc399802495171d0c99a49eb828227aa538c2df0906180236dc48d1fc90e461c886da8f5f1bcc391805c83d310f40f44435883e0f0a1c1ca89268a05aa1bbce91049a126c10284b70e1a4a1c54484df086a012c1bb83830f5d0ece517860107660bea3a8c4990ea129b624c847894d311443b482d891f7241c51f43bb897e1ac41dd87c711f5299620f83f687771ac438283bb0f9a23ea448c89127a524c63cf893111b110461d3841087830e6c1e049498cba2522531c4ab0fa221bc0bb936694bf12ac61183f888eb11d49ad4a5d8f5223923e8c69d0fa129560a08d3694a309a404682da948b094c12a82d2948718d444588c49483246426dc43909b528fe345926c947b05dc4b94413874a104a51bc8550f21289624f84a51ded286604c8a178d1e285a4c4c2d313120b6249ac85512691ffe3a4877f0ffd285e3d0885311ad170e25f85c2941f1a3c97e88db0f261e848a84a098286) (q (ReplayFast.packedGroup 6 0x15e433886851d2227446638e2b0486383206fc0df03b209841f491df0fde4792130c6d9241216342c48e030da237fa0ecd1990fde464a06fd1350fde44ba04fc05100b23e7c3b2871b0ec6229439b809f01be478410e834f2262222c44186690ace1b6206fc1c11bae143c04f805100b23e7c3b2871b0ec6229439b821d069e222c44186690db200e48f4919d07d244e201cc039022e014204fc039038201446eb871b113a485c2878117245100e638d871f114a225c44e809f13be4b2c01c80df23f6460490b81d9247d037e01c87370eca014445287630e363e7c02c834f111619a4441821d0db21b843b28f9f00b2014444e8897114a1d8c38f871b1bae070404f89df25960d3c44588830db200e439b8669043a143c28d80df0fca09848f4857323ed09861f4915303b246aa01cc7370eca014444e8897114a1c1c3b1871f0e363e7c02c8dd70382027c4ef92cb069e222c3348883043a00e413287ef0ff500e601c826122cd00e6287803884c3479490e91c907720bcc130409f838201446eb80591f3e1d9438d871f0ec61c1c45288970e6e227410e834f1116220c33487db0a1e027c542893704c51f6e10e82f70db20994370d1e12262159e1f4919485ef479490e9167226a159c8cc42658fde1f643f891c10ae6471a04fc7370eca01441a7888b0cd2220c3b1821d0382375c02c8f9f0e361c7c38388a5112e2274287809f131e098e28d82f700721b643ec87f11c2a0fa43704039807200248ad85730fb6460a01cc03b0072098c13282f32186044c7d842f79bae070428787370eca01441a7888b0cd21d8c10e80590e361c7c38388a5112e227406f82f723023e9c1b3803885ef08743f282f7022615cc86785f922f9146e3c5851b2252451c0ec91148f17453c89681d9222d146e3f8878b1c29027e6eb81c10a1e1cdc3b28051069e222c33488830ec6087402c8f9f0e361c7c4528897113a498c04f851b0ff71f643f88e150db21b841f4878ba24610b488846e1a31615cc8c346d99bf62404703451b8e6e1d94028834f111619a43b1821d038201647cf871b0e3e229444b889d0a36463c8928e1522b647742b3c1c507d20ee4214451b843a1f6c2b3851b229a15cc89e4567a34215cc8d8451b843a015c28d83e909ea15cc8fe451b9bf60d94142409fa8a6498c6eb81c10a1e1cdc3b28051069e222c3348763043a016438d871f0e0e229444b88a3113a037c04f91fb230230748d7923f22960ee4267c8450dd2146a06fce1522b2475c88f91890076071406f409f8e6e1d94028834f111619a43b1821d0382016438d871f114a225c3f282f7022615cc2ba91a9228a433c8748057013e4d5a17bc00923d2489489c83b9099e3e920e0c05100b23e7c3b2871b0e3e229444b88a3113a070417b856724621fec8e745678fde1fcc8e942f785ee159c2b986d923a61f6c91a46d98fb21fc48e845679f66472a0e0c89d1146229438d87651f3e016402881c11bae045c08886d90ace1e2c37091e68f1716342c48e228dc3045c90f81170222488c2b390cb09a2154c70542f7a2ee48c48f8922d243e473c1dc84cf1bde04946ea82f1022643320ecc03b0dcd0706908920b0fe21fbc8e181172401014602c871b1146227402881c12422482c3ec87ef241a15cc90041c1913a228c45287630e3601646eb805103b21d9438f8707112e1b8417b8f7b0382144c3f790b08383429c0048f8307721b9c4c78995043a498c54091371082070437483490a360f949e4919a8dc345dc856922d005a087489f81c106920f941f493c923450bde44e88a3114a1c6c02c8dd700a2076438f8707112e265c857908121620ee401d87f104ca423c4c98995139e2a04370884109d61bb43c582f7022a41da4cbc89d114622943b1871b00b201440ec87650e3e225c017821d0ae63ed44cb87d91f5248dc1a483e51c39265e8a0923303820d241f283e9279246920ecd1f123ea1f643f791f30ae6479a028cdd700b21d9438d871f0ec61c1c4528897113a386c02881d90a1e265c6f9842d1f7937ce0048fb9210d265e85e90a90fb215cc85c442d807617141dc8fa10dcd076644e8897114a1c1c3b1871f0eca01646eb871b1c360144852909520fa428c3f887ef0772422c84f81d9132a4b4c54086e10c36183c21689971202220c09c8df8932f04e46f941d984c6045483a40518a3a145c4cb8fc100a2477c8f287d90ae6478a028c1d900a13f0690e92070fb215cc90c49978012459c3ec857322c9014601683b904ca0d244cb83e5275a4f247e0805100e13f068cc91930fb215cc8cb4e1b9c36145c8f09163242608740ec802d22620d241f283e92792465270dd0992166420c85085c5077200ec370935104c9385e27585ce9c2b46fc8db8e150fb215cc8dc4e15a37e46dc3f791b49c1347b42e291de9baf3e7c3b287631c1201643b2871b0ec6225c451889d13a2308c50b88d71c2e375c70a86850f0a386c4828c1c9c4b460c1dc924280b31d9438d875f0ec6225c451889d00b1387610e93c922860fa48d3463f8c7e47fa02cce910272274461188d9142e235c3428e1d199a37dc7168ddd1c4a38dc30b8143016a13ac87f805921913e7e38d8897113a3e7a7ded09d212e42643ec857321353ee63ec857321093ed68bb917b0fb245e27d9c7f124453e8e33586610bb9) (ReplayFast.packedGroup 6 0x37e24692a6815312340fe40a38c76178a04fc5870da501d60c1887480b305fc4f2805780ae08e41198d1c80af368c11f8cb280a7240c8ec40519246110c1bf40498e6a1d0416a403388e61022017c48b0716137a016c0931dd100a625c930a800b14f453740038062225c451889d0a1a00a40018005058e0b3415e91992366469c8aa918f00760ee4373821d132a446496981c5142500162868031114a228c44e80051f563ea48584005913a228c019800300521da42868031112e001401682b7234e145c844402d8052227444b80310a1a1da400188a3006600142ba802d015242f4849908700760ee402c86e6805b1434017851700ea48dc8d383310802250c8bd92cb0dcd001690e9199214a10042ba916721c600b419889910dcd000e44e88a3112e22940188029000a143439b805100a648749048003059a01247d590a522ce00b410e80570691000e00292090a1a47242ba90e300aa0c9c04f90a5043a44d41f480a3050a000ca28409f83ae487416391670772087489a857326361cc490d405787d244d2029c50d043a22744518897006200a4452800500a2145c286809f00a60b1c16080331f5641ec849857507d2015c83c8327050a2684969842b099a424a04fc89d1146225c0188029114a0014028851704fe48ac8a790bd0aea0fa40e282cd069e43b404f91dc80a722744518897006200a4452800500a2171438a851701be00ec1dc86e700a6263c4ca913d20f6498c5408575059a211486b91250dd20a8a06fc89d1146225c0188029114a0014028827f222e002484383e9038a15d4166834f21b6456c04fc57311160c9c1ab80931885014613f850d0e6e484491b922300a242c40178fa9043a15d48a1807507d2027c1a4804922f5014616382cd22f6474c01d821d0dce263c931914307d2015c1a482850aea0c9c02840058a1a161401982c7059a0af41a7821d0bd2037c0029211246e45ec8e9914300760fa402b86e7131e498c15f8285246a0c9c2c090e6800b143c90e916705ee44d44ee83e900ae07144b580050691037e8cc850f234d02a616382b12111014e0e2805280b326549698a1280a70fa421489dd00a6498c372405393be277453f9263099d014687381c521ad00a6014850d0062229444b88a3113a0144019803f00820d3c7d6888b0a1a08741ef85e300b202a40299166815314342879237221645ec70e83b90b963a9a02ccfb109ea37b2028c50d00a1014e2f19211243a440c1dc85c91be1014601c873700a100a601c87370a1a1dbc451889d005200cc40a80390e6e14343b7889d114600a4019880d103e00c43eb80530aea01d47d6821d009a016404fc517005e469c8e980a32285016690b921b233247243b9805880eb439c28b90e280a700e439b876f101a207c3eb889d216e424c85d821d0aea1dcc83d907900a601647d6908880b30cac398828927ea4362019c033214a42c428790aa806700cc28e8517241100ce9088513244500a601c87370a1a1dbc452889711462274014805f069e0874089809b10fa222c44186031c7e04442d781f509c200cc1898b53049a2c7a019c11109c219a40828e3f104e3c8c71483570fce19bc05484c72502084c18a8e64805300e439b850d0ede017c2d3809b069e38fc441888b10fa229444b889d005200cc02c80f50b0213842638827266e15ec46a928080b300a439b850d0ede169c08f40298e6e14343b785a70052203c085894911ad013e5a28b47083a2d0a01ac2c1006900c644e88a523ca228c8fa889723fe00c484e82871416252c017809f0afa464403a804f225a08743b683ec806b0c241fe4031813e227444b88a5114647d431f91e523fe00e439b8035237e01648f785330061016602c85e9069d016638a82cd0a5a0874014912d23f615340df8620806b229444e88a323ea00d48f786c7113a225c45288a323ea18fc8ff91e50e2a027c01a91ef00b243142a78a7b09e1016644e88a5006a47bc04f889723fe479438a88a323ea18fc01e805923f6037c8af803b27b228045038a0b24c62a0449b81c10eda0af48c881cb23fa0afc02b821d0f15072e931883f0b021ba415190e0838347fc06f915f00764f6450589371402498c39b81c12322072c8fe82bf00ae0d3c303878a8397201c296810c83830fb489686c7037e24b206fc2c70395016644e88a5006a47bc04f889723fe479438a88a323ea18fc3f9854d09e2281450389cf150201643c486ed108a0eac06f915f058e09ea06fc89d112e229445191f50c7e479404f828b00b30bb4179824922bd00d604f88a5112e22748ff91e50e2a00e439b853301be1dbc40a880d23f647f402c8553006a0ab44ba40df813e227444b88a5114647d431f91e5058e457c14582f100b1027e4528897113a47fc8f28715114647d401c87370a1a145c287909d23de15d410e90e1225a15cc02991fd006246fc02882c7057a457c8c882bf133a4b2c2fc805982264312028c5a70edd00c616680308073027c0e080511bae01647cf87650e361c7c3b188a5112e1cdc451889d043a0d3c01c888b110619a406f850f001200ec0ec826109ea44f491581c50691098636c842d22760fa48cf41d99bae070444e88a3114a1c6c3b28f9f00b2027c3b1821d007201441a7888b11061cdc33480df0a1e180c2ff889723de409c70487d923d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252e46790eb046a2cca4a1c0af0d0124de1c6811e8fe708fc3f9492d9e9a3d4248dc0f30b4a27ca31ec63d0a15225e41c889692232bc41218b82912f225c01b880f11f122a645488ad148923e641f8aa904862b5244bc017003a008444b844710ae3c9244bc8f90d1a225c38086f7049a126c48a88df01b21e9a47cc0230705225e01188550705217612a825709822172422c47d08fe2d723a9c69911d516be46482df0f5a073a2afc90317bd0fc63498218806f198c01b846504b2094c221923a806f198c25b80371622113433184b7006e12d458a8b130ea62c642598b110046007452781a5155a0fc41b1855f166d0fc625b84b31636107c12a844d230a291488d91bb07e2225c8de40378cc612e442285af006e2d5a2d7c663097212d45bc8b6b05be2e1c241875311f212e425a8b7916d60d8c5ef8adf004608ec1198bdb161a16bc1c148f9897212cc5cc8adf083e05cc011801d096e06941cd8201093a3f3c4f389c5078608cc09b8a89161921163318845149e12d455c823b11e3203c5b94037812600da422c8451192198c259849d101e23c452782011222330c48d48f1901e2e0c48c823b15362af2422c02311e2203c5278a9917060e0c42248f18d4223243a9866309661274011880f149e23c4488891b11f22b5456c8a99046e13d455448f987361c0437e86f70e0608ec20f840d137e23e248dcb6504762ad247cc2df11f124465c9823b157d23e6241820113ce27141e1813716a62a247bb48f1953e0b0c47e88ff11ab36145a948a58736149a3a9c80f107a198c25a84b3097212dc24e846512322a6446d824d0d1e1d4c5b28bdb17262dcc5c18b0516f62f1c5dd88c907360b7c241888192fe1b8a3a9c83d1232093400b80210cc6119446d868f01aa008c54c816d096a12cc25c84b7093a22043a98b8717322cec5bc8bc1161a2f34241839b04020b7c37180b5028625dc7ba89e68ea71d4c58c823715e11d4e4648483114a2ca45968b1b162a2b8c371839b05be1d4a452c237153608ec55448818cc612dc589823715d1198e12b8259091e11e4331800110eb1dfc7cb486d95ce2c4411b8b5290bb03c41a94845908a2bc201bc25504a600da422c2411579210658f836b86d62c123f7c207096e1fba41fc83f048a090457b483f960a08fc5d2470788a21c1a41cc451103f024c4a847e790de1f9a40ac43d0eda230a407c9170dad20363b48a448ff7065ca1847f3846a2ab23f8c25904ae081424d84788fdf123c94047e7873629923f2c88110f61f8e99b8f888efb1e343f188f90cba199c46e84690ef91f8e232846f11ba19843be408d811a09a416847db90c630d23ecc5570caa173a3c4c85705511dbe2ce93688bcf4a1c3b78ef50bce3b8c5cb87891b2e091463580c5017a00343c5c0f314b11e263b78ef50bce08f4771477386c24cc23b7c9171b611d4633d84eb0ab9179e48c81a71b2e179c635823b0ea1179e22785e71c091d8e37088f68ea336c477a473d8d6607f692b86cf03f91c5634789f1040e1acc00285b50a7a160c36c847a8b03220c42480bb0e2901be170858106ea0d4c93f806f062d1cde3bf93028e6313ac2aa47158d5a23ca383c09303f502ee3e680ba811f1cdc41c8704810b023c0428024814b236c32e866311ee4a0404c400f814a010c00746eda4ae1ba6232935e8dcf125442b886c868b1be4219839f0df61bcc1a246e589321d4461188dd0f2a1c12370c73d26011b663ba873f0e091b46252869d11e217d2342ca3f1f12119c23292f911ea1eec99b46838ed220a2337c5b10d2e17ba0dbc48f036d19a60c481930c0d18fe35885410f8e160a06dc6ad01b518861c083568b5f246c26785ae8a2329c44fb406389760b841cf89ef0a22082c7c28911004a018c4b744f98bb613e466e82351ad1181e0608e7e8c07031450f45ff9e9217fa037c72300dd17fe7888f170c2231da003c6d31b72001c69745f999ba1e146a145db8bb608dc11e8cd48bb732841218d5e8b97172c65082411801172e11b823b17cd17268ba8a888b8b03c49134599944228422c0c2e106ea0d622bec77f25e515ee26092b08af3163414382c28aeb1abc0ec45678d6a153a217c42f25b9158e34c82c28aa712dc017454f92164bfa2a6c37d159d14ce48c8138854f0a9c23c4527895e149a296c48f26b9147607a83568a371e1417a4517897a08b2289c51309a213348e64513a3de134c8da450f85921f7227ac59507050986220826083b303c40ec44f192164a7a267c24d0bb62a22216c095024110a6246840992322632200c0f113d10fa625c83e887fb12e415c43ed920e4ca21f4c90f123d0dfe4a78a4c86e71e74748435190ae2464126434f90ba18ec1a842cd81b2315c16643318f3e4bca18ac79d25e50c2624c879f11b10bde24c8a3885e70e548bf42f1921605ba176c4b710850b363d38e90858f4234845854d21210b064a78558857f215c15ec49507b90ade45182d6856316742b142ad812a07ea151c4b71b210a2e3b3882a8513111c13383de80a71a640294287a5ee1b32142c6830b324c7a13dc373251d099625b87e284c70e5454e4261872a1382124c65d2491084e1bc80f500f50766260925680a3122402841d7870a099c18d41cb929e15520e2c97b1442173a0e0c48909bd06fe11d823717f5044e37986f90f4d) (ReplayFast.packedGroup 6 0x1b5608387010dfa005c010830f12e250cc06a45fd90824d840da830f072d168e0da8840867b1e2c00e80230fde246c2fe89e0824f06d423289db0b4e0e341c98017004214c406a8950809f0e541c6839307020d7c5a08b3f168e128423f833d024e27d426a841b13b6207c0274127867a1acc1c9838116820e3459f82df072a2d1c23f86d50b4e0d7c9288915024e2d5c2d18b45039e079c3d48b510b0638fc4a58ab1048a2d4a2d1c9db067b169c36a85a3102625241c98b11072a2d1c37e801d047a08e45a98ab113e60cf431e45a387260e545a38b1112ea08f42d18b528dab03cc08383950d472484943884088ef081424b9280867b1a8c541862f10421b520d2c4c114d900ce1c0803281c74c243c84033834a1f1428286ab0fc603d41ab93c906ae18a444584bb27a20d643d8803308d211dc174833d01c64c243af88c28fc71f1412a851c834b1f143b4837b034a1f8c45089a18b4e20a2080c28f02011f8e0d2888710fa0dec3b48a450fc51e4634692ad0f2106969b086290d564f44283895306f61f140118017101a03ec22881a4932f24642478a0e8b1f1a3c46f40fd90521dd441540f781fa03dc012881d0b1d26563b4837b13270b6402082d28493092411641c980d607224c8c64103f5254e3458855122a3e243cb878d11b622f4233875726b61c12002c5b5000900e601c8952931f230400188c6930f2154983497f89363d5a374c22b04521974374496b802a00440d541eb808207aa037c4bb06ea4d4c0374969826e0842037c4bb05c20d4c14c849900de455c104896880df126425d82e11f0a4b8c037489188920afa3f2c6ad11211a1648387e510aa1a1207dc4bb01f519be306866e9297198454a47db8c561f6a151c489054500ce2368032925b107c7cc4891832e22423d7c4bb0f5d207e24a881e8ac723fc2b1477d92121df2047c259011d1fee21f87fa92231a2c51b442f896610ba486c68f13e1118623784608767179c68843af89060eca140c487075d02e619980b884a3094414045fb895617ea197c4a7065d073e46481ce91f3080450447df89062d8207dc7df01f51eae34e87aa91e3124c7a946dd86261b723d7c37919891c6e38d87ae91ab11544c342718e3609c245ac43f1485024648680908057167401582090a0e181c997430d8a7a167418648af896606e23b1c48f0972153e48587630a9d22a625c890f258521164548499125a2112454c4991295211612b82590fe629b241fc4650369202e40588371089202e23f848115d11fbe37e801d123638fc31e436b901617944078841098a25fc4c785e5101e2104262880b0fe60de43f7836b0f5a25aa3f7c5e51322203c3f780931d7a119440f883f101624443f983790e021bf442084c50faa103412988a9116a38948fe48a98bca264440787ef01263af43b68841003a07e40c892de907f005c0118855115e2b7240fc25904a648ea405c7f306f20e141af85e5081a2ea457b8b5f16da121c16f880f132221043f78ba5098a12f40498bad10162e2475e88c9039e1d243b68a77100616345cd47f38bca1fcc5a3881f1073203c41c481f8bca1fcc5a388d508ca1c0437b869318ae03643d388a911bd1fce3f9883f0fe6179447c85e5103d225e1cd898a8fe717943f988f110ba225c4078840912f315c44b855f962208f42af48f18bca23c410682430abe207e4c8881e91e31c0437e87d508ca23c437b899316aa2d5c57387ad18ae036459f87a7169a1e148ea4993903e106c4c9483990721fba40fc5e5112e207c4078c570fdd264e38086fd0faa179444b8c5706d646e44c8c80f08a21fba478cb4111e22bb462b889691e3090c478483f98ae225c5aa8367167d1fce48388d48fdb1fb43f9883e92eb2d1c5738235162123e65a38b5515ce0d9411a8b4110ba2c4246ac465059a179440788d51072169246ac80f059a17943f7483f95c608e455447ed8fda2bda3f7c8f9107e2b122f2c919091e0b343f78d8516222b9c11b855f901e2d4a206c8fd081a23542af8ba9091e1fbc1668b37046e2c222afc8d50d6e23f42af84630bca25d424d884092eb23f446a86b708c626442f2c7010dee095c12c848f054212e40528479113617922afc8d511fe23f42af848f0fde0b3459d82371619235620688fd101e23545d2440d91fa1c0437e86f70e0625d44c986d70819264e4ba84c90abe118c11e8b3692eb23f4482890112ea2f6c23184c913261fc44204993899211944c8c841059b1c0437b82cc92eb23f436b496f883a0e6c54b494b8f3e3d4240dc43307b5157e40d855f1751206e48288ff1759202e5d48b6d0f5a2eb226bc80b10360d5a18fc25704a6123c18b8036861f135c232825704a60e14187831f0196245c2d2cb4715ce090c5a9436b95da2c243d68b0c861f25bc26b830f0b4a315c420430f92de0c3c4a583850e021bf44b884d7003a252462b811b163e25d404a850b15060daa4bac017003a016404d852b13e5255e21f895692df131425e830f0efe252c1ba838509ae315c5a389510b0a16944b7897f12ea263e586824317b525fe584824317ad25d60b2869916a525be576896b84862dca4a8ca590dfa0074011811b12a206ac04a850a92a3005c00e819109f6026a4a5c4d708ca041c12b8253063e315c079894b163e245c582494b841a2c7c4a589171749)) (q (ReplayFast.packedGroup 6 0x2f740fe8b3504721a7c2eb8ba714561a34549813714d602bc24684b9101e09d45c28e4916ce242c150824d11ba137c20d883d0efe0d7c49f41fd8d6a131424d81fc882f079420b481d901e207459a823915322e9a40ec80f04ea2e144058b950d47126c25e86a290171a74255886f02ee17d420f839b14ad071e2cc855c8367203c4058b07103a16fc2f481c70365204e45988b911b506ce4788813036523c640784e5206e3d7c2958642838f203c4058b07103a071c409c67b1025071e34e84e509d206ec0e387030bdd1c5634e88c909ca40dc0dd8714901720742df85e9101e139440590370c8614ac7af867509ca13a40dd81c70e0619ba15ec433057922b65728af30a2f1acc28b480b8cea06ce34e88c909ca13a44058715143a06ca43cc923054521763bf92f3175521062e78839826e0fc20dbc395036d207640e880f09ca139c4208b3515ca2cf434b82450cea2c843168b2b10722174436d2390aad21764078b350b161d3c59c483989ca13a45068a111452288441c4845848a2be2420c80f1082118c5ee4841848a118c0d38bae907317bc0d9c1b30b9d20861ca92a0903f4fbc9438a89001e27a240ec2390d3e175c51581d1103a203c272823b17ba2c1c5d38a89121604dc126883d0ba520760ba8201101e1fcc11d867b160e204e63f8bbc8fe3139427484e70fe120360a185ce901713a427388c90d3a1f722dac4e90b691fce464869d0e291fc633d87ef8aae16642e7424f976e093c56647ed815e155a3f1caf90f97069c572471589d21c522efc53d0d5216cc105850702b6177a3bbcb0110de1dda3d8c82710920c1a32dcc7f159916d62da865a8f2305c43c5477793b62bca3b1c6a10fb906f60de85ce825f160407186710b7a04bc5444761a68a2a2494380bd029211da3afc1cf134d1cf646484e909ce1a7443c81e68e6702bc0e647158b6a1c1651585ee8e0728ac0e885ce8e032b1c5cf922f15f117d6274886f0be9055e5e5815716151bf609b81fa8def025408d41e197962c2c0f08bbe886f07e40f98437173e055c57c4645973a31fc57c45d789d205d42f745d38ba619142eb41ad892a215c0d642bd873e0af200bc5050d1a081428386a90a82150c00b45b589ce13a4377447b8d1221547d185dd08f616d43c980368dd7200c53c8eea8dcf180c50d80ac8dcb0524301409f813e0d6a138c37102f104963ae8267249a09c409282e5109a00da370c47f1f291b763bf88fd1d211b663cf88268a9f12e4247868f0a9d1b5e0d3835a855f4d841ad41eb855e07aa071c7210eee00da00bc01701c51b5600b899681ef005c07b46a7802e254a351c0170e791a1600b86848a9f005c2a74691802e1d8a015c0170055003e00b800e8cdb005c38a4085802e0212334c0170cd1198e00b86d88177005c05d463d802e1b82317c0170dc9160600b8580868b005c1a241fd802e07f2031c01700c5180e00b86028c0f005c30340a9802e02a22fec0171f35179600b88f08b4b005c36e45a3802e3cea2cdc0171ac1109e00b842689b3005c26c43eb802e0faa2b4c0171431157e00b8a8a8a97005c40e4477802e1cca006c01700190eee00b83ba881b005c375436b802e283a1a5c0170f950cf600b859a8627005c1894329802e1a9a18fc0170a950c3e00b856881ff005c07f4091802e024204cc01701310c1e00b8306859b005c1a54285802e0ca212cc017267d056e00b815a84af005c9aa4255802e4cda129c0172665079600b92ac824f005c8ab4117802e3e02085c017261100de00b8704804b005c0124023895e497200bc10b006e008c00b87f30fe1008e00b8023130e203422884f4806f042c00b8845006e20e2085c80f002e042c08b886d006e032c093410b81e6005c0858b47096e198a085c10b13d22d5c4648b53002e1bf412a8703099209140f284a50b4a2ac4065885d1016489c8fc8b3f16822d144498b5106c221bc0f390dd2036463455380b924bd042e00b8127168e042c08c4127802e0c7a085cb53099209142d28ab10dd2042c0ee865d0431042e92b822b08ca077410b40cd89260362010c2df0ec1007622486e6802f042c2d381271ee6007447e812702163a441c68017004203541ca86a301e603320f2cb5312062d5a093c127071a042a093c01d0e021bdc09387a707260e544908b53168e240c5ab83e1022d049e3ce810b881a0072066d287072a007447e81270d45013e06686910d6603cc376401d803a013c085849b0599045e5a38b11047a2d4a085c5fd009e1c0437e810b08c606d426087d504b20dac2d2410b8bfa007436b8840803b013c2f2801d0b3a013c38086fd0216041c066811712e21b540f286b31081045e00e810b019a06d42d182850fd9042e00e868f0b3a4c8200ec04f0bca241c027810b022e007412b897f04a62d1c1cb93610abd094e12a8253115a19b212bc04f02161c0437e825726c20e5c3ea825906d6168a12cc0f30679095e48b88408217095c12c810a822f1c0437b825704b21e9c1c4810b861e0e145368477040e25d200ec5fd003a081c102862e803b044402787010dfa4a1c31e928112e21d7c2fe810b022e013c00e475f82224a1c1b5463d82224a1c2fe8465036a18be4ba80930fd917f602785e4803b17f44a486fd002e00744f9852b01362a0c28542858dfa0074142862f0c79) (q (ReplayFast.packedGroup 6 0x161c319835a837b072c0548065101e2f440de81c715ad15f68fc8a89268a052407f41c7901e139427484e715124a1c91781c718fe04dc0578bc917b22ef412785cf1446253c2be855c85670e4c15941bd901e06f45d38239166a14063578500837b2a2409b88c9101e099459a82010d4218b454c880f09ca13a42738bc9049e06f20e3c80f17921a4c27284e909ce09dc5b38a89250e31fc09b80af177a093c2e78785038d153e4078423083a2b5c9338b948a2f3a44455897e84cb1abc13284b7250e2a24007822c8a031a4c079822b0dda4d1426ec0bd04b112d634984dc839702a403281ca882f16ec0cd814f1519072e0e58417120e12d220bc1cb082e12d663f8bc2882f203c3898417096a145a20bc1cb049a3a443908581082d12d612684b51d21105e5d0862d1771072e24d880f09ca13a42738545082e153c2e48e91049a28fc3bf883d049e140425a8bd1178a072c5e945c99232241c5d7454f882e203c2a7890717ba2f845ea858b0b6a2f3c2d988550c524e3c1228ae08b6b19dc27284e710da13942748a11144217222a7c4170936203c748824d147e1dfc41e85010e2612d428bcb31047a2f42280c545049e203c27284e909ce2f745e78be1039717342c581cb144512d63908580882f151440784e509d2139c9798987260e095c48a877f049e20f428085cd1446253c2aa84b517a2105c5ee4501978a105c5e744b58b0e12d408e8bd4896b105c2808bb4882f1eec06d40a9901e2c1c054867515fe19dc57e80651602105c7c98ae4882f203c583841708bb08f457c4417901e2c1c28b80a883c31ea407a830c815307840548af883c3203c583823d15ca0194580880f160e091471f8aaa8153203c58380a90d32232427484e703c212dc25a8ae515de080411d870b15562a942b18263161507864078b070f9608ec15c8aaa815301945808b0f015222a457c40a9961e118c22e8ae480cb0194054841715f207840948ae483c3019420b8af903c202a4100854f161e1fcc0be8d2315e5153e032841715f212e415c80a8882f203c0328b07047a0194572846300ca203c58380a9161e240c20b8ae515e6063c45641e1901e019458380a90a9e2be40f0823d15ca063c5798463161e240c20b445d901e08f458341e180ca153c57c880f160e19d457f8677015211740f089050b6a2c3c20b823d115916d631d84e5120e48422a7c065101e2c1c28bc67515322bfa26ec6b10d211176032880f160e19d457f86771f162bf220bc69d09d221bc3fa81e680cb02a4917806483271f74506855c82eb06240c9860280cb02a463f8065250e2a249a280bd0292093c20b845d165e207c07f8377001a2f3c5488b9111922e7c437890302e9117654492870dca04dc057876116561fc42c384ff164d105e5448149026e4d1440784e509d22f2459a85cf103e0ddc50e8bdd172a28a434e886f0bd9093e40784cf179219ec5de415781fe1ba2032c0a918fe055c20b84cf09ca13a49438a89026e1b942e780651439055e22e8c7f0152105c26781b109ca139c1279287151202bc3728065141a155c2ae858b0efe055c48e8e9080cb1a7c10084e909ce28a43ee80650bdd117663f80a9082e1174267c6750cee2eda22ec0a918fe105c0d8845d143a13942748a89026e173c11e870088bb1a7c10084e909ce28a43ee85ef250e2a24372806589ca019220bc69f0402203c27284e909ce2f245de9287151219ec37281370b9e287451487dd0bde019611080651f390dde91381b301ca009218fc4b7063d07f627284e909ce19d40de40a9901e02a456b8aab03fa19dc32d41fd83fa2b844078ad70d261ac43488ac7047a207c55741fd901e2b5c27481fd10ca393449c8aa114561a5c27388c902ea014c37788fd158e0804557824d11363e1a0fec80f15ae1a5c27284e909ce0ddc7268a2b03fa2b8446490430ddd07f64078ad709d20ddc726893914961a5c0fe88fd121624243668ac715b608f42c58aaf009e2b321bbc377082e2b8448381fc882f203c56b8697119221bc560841712322b1c11e89db155d105e24d84e509d2139c1268a3f107a2b442e68a1d208e1f721bbc80f15ae23f40fe8ae1120621bc47f8ac715822b6c259882083fb203c56b8713155e4c8c25c823d158d076e0d984bd0d1a08a492b81990cce180c3738416836703ac79341758d2e13a472685b5127211746d940a983b605d40548ae502ee2bcc25e85f6815307f40ed81b302ea05dc054824502e22c8428b8b8a815305d405487ec85570aac36640a982e212340bb84b7152208b4032865d015229ac5c8810714810aae1bf855683b707f434b81b309d217bc5158a3112c208ec2a7881d11fa19143f684b71f0e1b6c20d835f049a3a443898377055613745449287107a1dfc09b80af03b61b0c2678b7f127e2d8a267c4cf0e2a2d623f6ca99165d191640e81b303fa153c27486970bde28ac49782450d861b2c27284e7250e1fb4322481d836607f42a7823b09d21a5c2f78a2b125e13942738245250e02bc40e86450cee155c2c5885d0ab9207631684e90d2e17bc49c8aa1108a2edc5959287151202f40f2881f01d63c9c40e4845a50e02bc34984e90d2e17bc515892f09ca139c33b88750ab920765e181e7171d175e24d88fa8a9f2bfc54c884489bf1ac42a741fd8366203c5838bc9103a) (ReplayFast.packedGroup 6 0x2f7446481ff09d2139c33f87dd12ee283450e837d00722f621bec80f03c22e9c005826509ce13a40b08bdd119207fc33f8231094a1c2c55288eb0f5a2dd40c9d361032500e6005867f101e13942738915007108c6132880f03c22e9c0b08bdd1192002c0ff84e509d2139c47e890117b208c45de867f0fba25dc5068a1d007300e45c281390aca1dfc5b380b50ab900e6005867f101e0df45b382f706121a2c41e803917910df6005867f101e139427380b50dc615745e4827b8efe3e22118c80f02c22f740f08ba712022f6447e82651192002c0ff84e909ce3e2c347879d1792249c46b867d170a20f43ee823084cb203c0b08bdd0d421a7459a8e3f17a1093e5d88a9e84671cf45ca41e1901e078454c8bc883c3002c40781e115ae069c1198b348463287401c41e1901e07841318215923205ba0f0c80f089e002c33e816117ba23240ff84e909ce12240948b350d421c2c55282631d7e2f645ba82c311fa0ae452788570a66188c23683890f6d058640781e1174e12e4421816083c3203c005823508c62cd20e5c909076e14d20e3c2350015064e11a8b34809f1ed43be40298c5600a201cc00b09ca13a40a185d480531a242ef400b8016203c5838c7f101e002c01c8b35040200a45e48b07009e139427484e7177a093c0e58bd10c221a7c56b81c717ba1fe448383e9170a09347488193174e212442987dd0cc64ba45ca817d083a3f4c81281df1511071e407800b00522f2402781cb17a2184456b8039166a1a7c1278bbd04022c1c27484e71192071c3858193154a23f448a8eeb03da079c5ec87ad10ca2e545ba843f250e2a2463e86e48397002c4078b0700722cd40e58919174e08e4283928715121b9456b41cb8052093c005880f177a00e459a8bc9160e064c0e3812f17b9071e10084e909ce23243b141939d221dfc126883d09ca13a42738a0d143a15742ea80af107100e6407800b160e4a1c407800b00722e9c407800b00522f24583804f04ca04a40c94039901e002c014803915ae203c0058bc9009e18445e88501160d00e6407800b160e00e410a9271170a1acc9338b950736153c0a48043026e02bc014881f17ba071c4079267172a10340b8819112e62f420e3c80f00162f2458384e509d2139c47e8901049a3a445ec883d0efe1e745de824f0aba16642ea419397a2184456b4161921e1d3c0b741518d5e09641184029901e002c583849b153223ec5d38bdd002e2f440148ad7007205440b08163170a08e44058b35172a1acc07f8a148073203c0058a89160d00a6005880f245e2c1a005c04f0d7e013c364800b038e2c3c3588193009e182c0e58af9097222a4227890f00524c3458083290c1a00e457f41cb8016071c5878463047a2b920e3c00b038e2c2c27481cb1602078457287e326c21ddc577878b0f5a05c436841e18326002c02781cb1602184c57d80950c1a2bfc34c88c9038e2c2c30584e909ce0804258873d0dde08f45798a9f15f210fc21b88eb058617f40c487a915de0df407d41cb8d32232400581c71616064c27284e909ce38fc572820109621bbc3ee8a9f141a23ac1618aef03c22bf42c585570aaa08f4057877f0f0a2be413d8aea838f002c0c9804f038e2bec3098b011c7e098c22e8ae4838f167c02784e5122a1b1c904419380162aac005804f0c2a2c0430e84fb15f5019648188ff1755002e23d8065009e071c0e584dd12061a6446484e509d2139c9438c5718fe02bc2678245159a2adc56881930c2e24545658adb0f0a162c00585a1206513765cf8619158d072e48c8d85156618645a741c780ca013c30581cb15124a1c26e81c70dca113c03e917089bb072c9438a89009e182c372807d032a07e4228844f1691072e032804f0b9208f43b081ca88f70194027847b179e185c3068bb509f62f5223dc065025d0c7e3019286855723bc31e412f8d621a4c1028907049a3a4408e884910a604ba032c04f00ca126c47d922f15c2185400b8bd480cb16fc0278a9900ca1c0434c80650556182c00b849b26061dfc9178ad30c262b2c18f8acd0b16059411e8abb26c22aba18fc90d0b2e13f423d42ab930e48bc56d40659532126c3468615048a08ec9a293631742019459041fd907e086a0e5cb310c1a2cba0e3cba10c1a2e7a0aac155150e354c301819500fa07ca0dec2df004502a624b8b2280cb1abc07f822b09ba1bb2027c1bd00ca071c1558ad3009e08ec598404f80ca071c1558ad3037a072c05481fd009e2ee20fec49b0d321394273867703fa2f4c47f858b0b6a1b3418f8bc483fb126c3498699119213944c38595122a2f145c0814103fa411c81b890310263e1c5d042ab838e072c0de80a90bda099434c88c9151204dc1558201047607f454c8ad085574a1c057869911921394273862d165619dc2f78193123a2ce42c582aa83274a1c05784e509d2139c748877f208e064a2f7d287015e2a2409b88fd0d9609343f88855165d17b60e381bd015217bc2f645f789ca13a433a85ce8bdf08f41228501155d17b60e381bd01522b1c11d850116410c7e524892f0e6e15520e3c1c7039606f434c88c9015201942e48ba115124d149178137178a07f4100831f1661172654492870a0e1b920e3c1cb037a02a4032823d038e1d8459841c78d322324272857d151248bc63f8137165e2cac0fe90370b6a)))) (q (q (ReplayFast.packedGroup 6 0x1a9c5fd47b58942178426a8be706be0d94093811f0b4e2fea380c78b036a119423686f10e011dde34c89fb12be4c1427d8bf08ee705945fd47018e02111c5f245e188fe1dca28dc5e102fe146c11d8d731b3a1ed462b80e31abe241c48a89ed0eee369a3dac5e10f6a05fa28dc5e102fe31c46228c090d361ed428d47b38f66173a28dcc5701c630cc483891518f6146c63c47b591fa038e35580170d262a249a28e91049a249c0b588490d7a141407145e18a0217843da82410d6e1cf468b86770f751f0e093927a8f771a6467387bb1a3e158c552895f0d9a187427d8d148f7703cc2d38915088a1bc467c81691a32050488447b58a0223f40798241265a1adc39e8ce71a0e23fc68f86f10b4e346407c844519f205a420f814121aa43c487e832708a60e4c87b477d824e24da2f0cc71188a4cb4631846318f606d423285e10d3219dc3be891518f2158c552895f0d9a182c27d86bf1efd1df60798c7b0d32311499686f10efa31e42b18aa512be1b343d1c4fb1efd1df662285a701f24684872832718420e4c8e645e181e6232425388fd11fe31e42808a3f0b4e17845f78c7318660b7c3b18c55088b04e436f89270f2e0c4c4a444178d5e105c22280c5017a03fc12c822a888b1abc20b815f02ae096407f84448eef146c6d24763890e07fc1cd88808e7b348439bc46300b1057e249815f042d1cbe1b188008ddb3c2c47f8f0c888b495c23784450dd9011e13e8047008a0fc2331d3790cc5182645088b90c1119163ba8735100e1f521d4c01504d20ea22e1c68b0d510546114819b02a2150c3224573856a0b62295c6ab0ae6170a294c5290a563d52024c2d500924ad238ecc5f0476362a2fec8d90bfa23020b0c8c502c2231a104c2091331099e133844b24f51c568f3834924411c4e47f8e1e82c31c940b040c3804a030c0564435873604f421a470b8d161f6a380c8570e010216543844901091c061ee887726251bee03493d08b471a3c2d146f18c521afe2d986be8ddf19e433a8d188dd3255c3b488b4834b0b840d246d18f3e3e222f0cc230612212428285a48a831a2c2a085430216056c2f046bf90aa2dda35ec2090fd106164838184870f099c1c3924c87530ea437d941c86e30b841b883168d23225445083dc8cb71294257871c8c8b067c12c9359015917f643e84f0888b19840564083888a0dc4133808314e503460ca85fc8187030c06846338cea18ca31ec6750cee36d2319c6771e5d18c61988da48617110442188570a66293c1858f588c23161c98244078f86101a2fec18b004902163198025010a4a8a2fbc5630b160a1a2fac86514ba0d5a2f7c26724f60c6c467844a8bdb4bdc2b1401b803600440b545eb9c6623fc71a45df992e186479e412d803e04b4318430fa5de01dc4bf42258d66089418745b593a224d43c982848b3f126451f45998f0a156219ec53d10660cf229ac7c10a6a4e2408e877d08ca21ec04c8255136d165e611809886ff0dfc2ac455790920c4a1d8ca2f08fa128416f83b114e1034606880248aab4d8474444e989d23c6447f8f1a83571ac40d5412f893623ec09743a7920e0e9a2a7c49b0ff223ec0b5413382661ee2278c7a30f2a00da1a1c43d10ae0d0a274c90512063d1221bc76908a228d446384371189139e147808314d109260c381490491139624b8c2489bb219417c44db8f5a008a267d2d5118909463b488be8017002c128448b801617aa036c00b00d911ee005941e88bb002c378437d89160df221bc9890e8a0a34449440d83ca49221ddc4b9121e364207dc7a901f50ede05a92b8868312e42784329923a0d0427043018efe0f6c12d83008357241c61188f710f60ca2098c13100ce06aa1d3c11d0c5d0e2e12d88b686fb0e2c132c92309b508ce48a9062841f241c1e4406590b2212c1dd40398eae0952005c00b0072090412184e909ce0df4032820f158e2ebc34c933d14561e2c07992271c7e05c45d085f51715083e1be81a700cb002c01c8241048608dc03284e909ce2c8459e8aaf074e1a6499e8a9f0586239c58b406591fa002c01c867903fe139427484e70d921b2c12186bd06fa08cc46487dd141a28741328065076e119451f8531173e2e742fb820f0aad0ede00580390486090411b837d046623fc0da83a684cb002c01c8237048609041be823311fe0e9c13281b7896e06da1d3cb21155e098c59c437d801600e41208243046e118c59083fd155d09960948ada8467002c01c8241048608dc5d78b3d02522b82118c3a70e5d078631a86df0272215c2248255038f221c46040a587aa04e424a88570cbe19743cb878d014a0264236883b11e61eec12a41938d4e1e5c3c68161910e21f401b40398016203c0f08ba7007208fc56b413b815e1dfc3b740b985ce152a04ec59d286500e6407803916ea002c0f08193174d00e64078039177a002c0e3867d17923e2c5ec81e1174e215404e8b6706ce08c4132848102c22f7425288c903fe0b0c3d6852705be2a8c5538399004626e44fe83370dc209fc05c823508362e5409d8b34838f203c01c8bbd0462099400581e1174e05845ee84a5119207fc27484e70e162a9447587a9038e2cd41198b7505862f6435980f31e4508ce40781c7166a08c40b08bdd001607fc26090b517a2171411941c7901e07840e38ba680730994407800b02c2) (q (ReplayFast.packedGroup 6 0x226c13246db8456009c08c44d789ae2044748403f897a495c114865d007d06a60d48265047617cc1c98d508be7169c48a82570eae10e63de882884cb00cc0d49317048234841208d1b0c2a05fc4ed878b1a0e05c40f3886f154224e42f941a9847600cc1ca8439091a248c13286db09c236140d48d570c2a1a4c409914302ee353a21cc39504760904019892322fe138421c88a08e4f03c43938102914322840d38cb7194a24b465348a1834e32c2447c49b111d00fe0d981db0332180c4d28119007e0862419c49b122a165451f93451065226e4ed81b50f1625ac232888f922a165451f8833a6ea2a22416cd8313d6367a040c0ef010120664ed8d068fb708ec0f38ca68f4708ec6d3478f8f2e1e341424407872a22ba019c0331136101c4198c708d071a1c148810505a9101e12284068a3711fc23e8e46880f226c019851b047615d46ce43f18b1a3be21d4c919124d06860d0890511fe31ea0d0cc9d120631e2019c51b26c200ca0a8c78f0336067c09381a1040e12645368317075205421bfc38107e100ce28d80330f46226c604837f1206241460b840718290dfe341837e8f7728bc447437f80661e8c44d8c170d321eec60a858b02fe4a1c62b80af18021e1427d8c0b002e303c275837f0c211e8e019851b047a23143d188fd0fb631e447f92d918f51f6e47e89550a351e8e462823d0066226c0bf87db18f2315c9438c33015e1e1400b8c730f461a6c33b86cd149224bc47285588f771eec0bf4081810204823d9c7b31cc2241473a47b3920623fc72f468786f61efc4164683a582146a318c4bb269d00ce28d803311fa4b64019889b118a06122ccc8b904ad0fc63e286831031061611d88aa807b23fc7724033848a08ec44d851b007a00cc6d292c10b1619dc4f686cd0c3a0612019c03d113608ec33b851b080e27b434380330d9900f601e889b047622b4524892f03a218c46d2858b0cee146c27d80171b363dfc6cf84eb07e24a1c6af80af0b310fc624d80cb06ea49fc1f8877f026e1eca318ca49138e363c3eb8631130e16549838d5f1b3e360c41e841f114120661c080f510311a1e2c3818589f6366a01ec245007a08ec456889b0cee1a1c6d2858b030a2a2494389ed017a1b3430e86191b36367c28181e480671864019403d848a00f214dc49b0d260e0412b89150f7e1d5c14d8357105204249af403d949224bc11d88ad113600f42c58c57250e357c05787850ab2005c6cf88e589d607ba01ec23b1136146c01e8da485d32b243d382e906a9237e21e8379051a025c4e048c5915a146c460c38104ae245445cc7bf0eae2682456c89b02fd22ae4558903120a3742455cda511fe369a031c43300c500ce0198d9e8d0f146c01ec38101ea1f142d38121023e13ec3438507007a026a450c39b09062a3a44dd24f0a35225607a87c51031224e07a806e910f090411d8cb68db3047c090803d01a9146e28d88a90db122064408c0d046e2fca440c241047632b243ec785108b162c43f89af20e51b6628d81a70a36211443e8c0d046e1b62422c51b10fa090411d8845195921f628d81a70a3621f44408c03046e21145f448818a3621f411d8241108a328a43fc67712be256c53a487d90fa211428d487d8a3621f443f81a70a3521fe43f8881123236145f2488190fe08dc48c8d8517fd21fe120823b034e19dc65a8cb70b16158c47f8699154a257c3668619153232ba43ec51b10f7248c6c281b7108a3df243acbfd046e305a436c699050e2392413c5a70626209a36cc84517e5155e1848c230aae1b6240bc8570dbe14cc221917f04aa205c44388be904b12bc4648cc28c67261c319424b80ee2092035c24b00d6049c3fb831704d2009242ec07f0241070648e848f10ae04e42b281c10886216623687b69097212401b48459232038a139c12709e20c7418d82e526b209cc01b4839847636023f4cdbb0b1a36a228dc7e90a360914419c23d048630342808bf281874d6406143a980220ea2092c4470249146e2a2851a8cc71bfc3314435890a10d2187c045061d165e48385968fcf114492344e786f6139a0f0c91503c100861b180208a6b12ac3f343bb921214d2052c907014908c643f823084e312241dd41c985c209c2050c0a103910d1625d83448fcf05dc3f340638922018a27ac98709e916064838580903b035c011480b89321e7c46f451b8fd2146c2c3858b04860914405891509f6038c5f8480b89f6320a3f8c4a1094a128c6c047e98fe21fa40bf4807922a201a3f4c7bb0fd1201e36f81390a0a09523f8c80718e209043f848078a36161c28084fb0fe731bc1208d148fdb232438047e98a361f6c3f6823b0fd11fb612087ed0fe3140468b47ed8b16140468f47e391c21f6c120823b0fc6207c3f4cd9d0b1636923f1c6b70e791f6e638858b18f1160642985808fab19e433b8cea8db3245436c4089920e036a024c38504d2022402447cb8b4e25223bbc6770cea3212397c36118791c0616f87628c531e1439741938c52064c7c4428b8b5a0a2a28dc51b048a08f4380817f181a300c62b8c010eee305c34c87b5182a1eee48a80e28f6b1e140b24777920e038a380c5010e0117b62f693048e03146c122824308c62ff448186990f16067c0cd8be901e64cb45f6870117d6107423e839b0f6a27d43bb9251065e2fd416188650c52) (ReplayFast.packedGroup 6 0x3672198c9030dd906a60d380df005e00cc28c8331035223fc11d8dba83531a64017823b03522202198c23b1b6d06a66c981e7125a05dc4378aa11b0e24e413a861f1b69037e19881a90c66037a198c0df03521b0c198432983ce05dc2aa40df805e1cf439088fd035200bc019890304761a4c24d88db0df20bdc41e80df124e261c2a98ead1e0a00fc4f587431db5037e01781a90e42240c11d88fd0d260bdc01986f90652037c6ce47438a6a25945134721805e1c8439ec24504763c340db8dbc8e4306a4198c59506610ca66ce839506510cc6019802f048a08ec37c8721066200fc0db8edb125a3ab2390c23b048a00bc6ce8d87072a24b40dc84b31b251be637c8db6852b0a544c446f9836e3c1a0d4c245035200bc12081b71a2d0a8e47e82a2872304e442b84950aca110c421839110b106a6440802f848a06a447e8185005e1a4c24d8927147e14a6544934526ea1e2a017c52903521adc01788ff04821cf2017c529005e090468f42a7854e12dc0d54529834e061601781a911fa19dc01981850a52126c748824d107a1c8425a823b1512368462b81371abe1e9c3ba87f9147e4ba46c18d9f1b1e120c4f5841f07362982362c48d0ef514a60c2817f06820e3c7be4185805e06a42948185035223f411d8d851ab914a60d4802f0df206140d480330a5219dc47f88fd049a20f424d823b06a22a646c58dc313d62874495898d0a6a1b12294c23b0a511be60d4802f0476221c47f86db848232d2362cd9711fe3662294cdc911fe372a017c3bb0a5200bc32bd345111e1e2a01fc2570df2126c25e8205007e2a2409684f4807f03c41c0803e8aa712dc4104533a52e187a017c5290b2a00bc2948533035223f433b8033047636846d38d83260e261c41e8d9f13d6287449585351b1e169c0398d508a6706a433b80330a660bcc06fc48d11fa263406f823b0c2a0e544108d8509c2127420d8a99260e2a2441e81371aba35346a48d4b1a9e3554464848307360b7c944453391fa361411d8d568a5300bc0d488fd006614a40db93170a66154c493931504a209046908d191a0e21bc0bb861f12722a843e887a90c6303cc3e545538a66185401981a9005e14a40db931711fa09046908cd519f2276c683886f02ee14d420f839b13a627645318a2d0f52187c2f88d190cae28fc412846919ce0e042bd40fd8b4e01ce3b48393087a20a441580fd0f2e0a1445f884900e62622299c0330a5206dc3ed45298a5205fa128c49510ae04e4219839f0f2e1e343db828504a114a60d488fd048208ec6c28c9e892f2164299421790de06020e0c407072a2a640288857088607043b488c70a52190a017c1a911fa00cc35b802f04821b242a9879f0662167c2b28cf902d234641c6828b02821fcc32184eb21fd053e24b80cb071a112c0af821704ee053c32e80ff0db500be0d488fd0f3e1264748856502fe00bc1c68d8508de24c20e5c49b0d2624240e588dd271220c43a18254820f041c9434117892e032c08b41a9848a06a22b3c36519bd06a60d48463035218c40bf87f90c6205fc019823b1b42185434b81a90cee159c3f186cd149207443624631835212d411d824106820e3c64f40a7814e18c2362c49b120e28fc126883d047620b22b3c3bb03510a9e35a84c50d9e4fbc4f48207091e159c15080ab054d045e9f789e912d6045c10b406386ea018a0d4c24503511796173863081ef1a4c24980f68a3f4a1c05e85e483b703c408181db03320e0a225c0cb092e1b1410b81b3029e1e8a1ffc39f097a081c53682e30922147c1ff40f78b2a215c07b8f5a86f711cc23483dc86d302bc2a4884082f3276c0798a5926c61ee207bc36908661de495d844a817310f41bd828d132a03dc0bc80b913791e8e9ac83688e3b4dd4209816a844b12f411242bd90ae0af2112d345044a2a2231bc137057d155643791728a9b12345204519891e1022132c637102906a60198265035203cc3c58a8900d228ca0d4c1a904ca14643d181a70066493c7b486770a9a162c2aa86150d9a292451788390476315c6b692870f0a0b7c1b180af05fe120c1a88d8c8aab08ec6e5454d8476374228cc265035219dc01986990a3220642a6871d0b16155430a86cd148e49442b181e7102115562aa858b0d3219dc35b85630f5a2a8c552893b12be18a43668e5b1c9217fa38ec5e71e32079c437892d02ee2a8475a893904ea187c789454d8d3219dc2a6858b0e3a185411d86cd1b1e0f9c52348198a3206a401989db0d3219dc2a6858b0e3a185411d86cd148e49442b18d7301ea35442fac379051a17d403d481386f20a6403f82d08e3b08ec6d0454d8476369228cc265035208ec2a681a70d3219dc019871d0b16204c30a86cd148e49442b18518902700cc38e8813249e35ea409c58b0d3219dc2b187ad15462a9449d895f0c521b346b386191c9236fa38ec5e71b92079c437892d02ee2a8438e893904ea06046e1454d8852099228cc1e7249e35c21ffc43310ae146443b82850a960ffa132c2650a9a069c1208d208a9b153430a869704ca06a433b81a70482347c2c586cd148e49440f3881890234d8473e454d806615343edc2411a3515360d38265910e00cc7b481a904ca05fc33b823b0c2a090465a858b0d9a291c92887db0ac6153465147bd95323a6a132c241047632c20d4c1a90066))) (q (ReplayFast.packedGroup 6 0x23f406d8d3d02fa134467884f905be0d9c23f85f91606128c1008d01073601d40498451016634dc005867b2572051c4d389af0cb23d74495895b0aba1d4403c896d09de2504438806c816715a447d834d08ca2b2428a400b808201d42288093023a002c09b87e7289a07c2005cd3d1a6e16c433d8d0f1a020e6c34f811d19e213e416f847f0946080400580b11f6e21cc2a490fa8017340468784f919e217e470092b5001602c62288074801734f469b85b1016202cc057817d06ce002c4c18de301ae0e1c285400b87360b7c2518201145e29c410188b7119623347fa825f00150f4667884f905be241c08e80db1a7a05f41e88d0110ae4c5403a8d3708920f24693858909d6263c904840522690f461b3847f0946080420e839b0dc227d44f39021206211441cb43cb8efe20f495c89ff12dd0e9e0a5815900490e1e2d086f686bb020c3e1431b8fc22214974843f0cca19743e787c9046200dc4298c6511ad0c5e1b28de685c70b8c3fb40dba586220c06d85810c6a119445e8ac911b106ae6118499023a06ac1d3846d062e138c42588d8862f197c3ca84f111a6165c41d42f79cba02d468e42f18f1603cc034934b1291017e4a4934b0032017c08d404f809e41ca020c80f008109c63c2847f1b55075e0eb872f18f1075e1b28363186502e63c288f8809f1e1c2f04041809e010448e8d851855013e0208c8901721e7c63b838d18ae2fe448a82f70d16323402784d30aca0a2c62e81691902050c0d4c4eb21e9013e62b8059009e326c17b865d18ee0e343cf827118d20bc42668c2b03ae06a462e41d785ee19741848207071a1e7c38483cb10a20e1c0eb846f24ae0f44084875b10550bc617b868b191a2fe41c6856518ba05a40a190f8809f013c2cb814484e312f40d99257045a03940cc854b024e0c6c1348c2a83530e6c1c685a70f1603cc0b781710efa25cc0cd8c92817331dc05c84d3099623f40208c8904e24d840d44295879e1b620d4cc3b08fe313c16f81a917f207fc33f80b513b631a41788c9b11920a5462e849510ae04e43bf92b9028e26bc1cc893d042204dc1ee844718550a5605a81ff07361d8c14a814685e302944f493ef2622051462e80d702e21ea426e429584f632320d4cc3b250e2a24748824d0b2a095c05781370efe06a44ff92b884e331dc05c88fd1876010402c928715123a4412680af026e1dfc1eb859504ae1d5c0d489cb135a4ae46278c2b07021a0a0d4c75718ba20f44b78c6918560e4c21e8294817331dc020827106460bc41b68c9b017231a418b81030aea07640b88c93035219744378aa1124e27544b68c5c862f01041c0859900b102e614d8059017230aa178c915008109c663b8c3b189e0d8416f84a1008232242d3891504e2326c46482f1203e0c5c634835d036a1e2c079865708ca1b645fc8a3f079e3234222876318b90d7602c84c709363a4454484f50f1a04b218bc5a704a201cc61542f180820e4c615427188c6072c02c416f81de2172020c04104e20e2448c8a6702dd09c6020924f18763264627836305be32243c2804105e22fe40ff8487016a41cc4d392511366069c60984ad04e2326c46487ad0d4249640a3833711da23f413f886507de05bc2178c6885e330ec627804104e2326c020835d0d42010417888fd06a205ba178d287017a02bc5448c9919121e1417a8dab0b12120c6408c5d09fe1362138c27105e10106020831726c2016218bcc57097d010625f854f18ae016463b8c99189e326c62b8bf90902126463b89db036a31a423680410836171c20e878918b901063c581b508de03cc48084a106ca13544fa92510c4e324c0cd819f024e30ac3fb838504b20c5c02081188a9f12fc62b8736897f326425f854f193631dc6448c3b0f0a4d846098059094a24049438693015e189463485530c663d6c28f86910b8e1b844fa925103ce141c6494691888e0404147807f15920b62319d287015e1a4c63b8785094a240462e841d07361b844c589f7192624bc3558017191a0e0c35e84fb0a721d4416746258d42240423f83671856155607a85f50f5e2a7c16e888c8aa70de4615454f8aa212fe63b8c3b08fe32641b38c89189e0b7c2a79251097e326c48087ad24b2073c60989db18d112fe25f84631825153e63b847f19321e144d39073015e02d49438bf8897f313c63b8c3b08fe32646448785043e016425f8c9b1202154a25fcc3b18ee32646448785189e11fc3fc849b250e4d1454489071d22093462e80af0a9e04dc182883d20e608244d584bf126625bc63445538d4248e46d5452d988621bc62642eb97da21bc5fb401380260baa208c4bb051a10f414284108a474c3c493414f882e053a249c27f22190dbe467836f09e1100e5f78c73028631521decc1b06ca30821aec1a718250cc60d38c0c844b0d7413f8e62835308940f381a918d108966498625189906a63128c42822f0e3c29640ab8926131435a811727de1b3c4f483cf12d6148c20184d901564c4434883bc82bf4fbc0d989e90332180c0af80fe82c7058c06f881f02c6037c0178245047612d46ce416381be00bc231888081bf00bc06f8163048a3c320b1c02f01be08ec0d38dbc81bf037c01780330d3206a41988225048a09047838edb1a2e1854496832915123ab42d881631e09089601781a9048a090411d8d17044a) (q (ReplayFast.packedGroup 6 0x34f41cd841d131501c62288379012618d40fc81fb032a062c093837105b609a40b6404d81ea168459240438082002c035804309ea350c11a874a80870104005806b00e24d8402084f50ad611444808379012635a4659804d06ce1e1405a867f000203d40588b250b0a1684157808f1b2a02e40f38dc70c6a07ec09b8043042203544be8543129e170c0368dc081732a7c5518a2f12760bf4402825b2589023e1bc80930f322274109407180d613d42b5845112020de404984a5043e1a8411a84f90bf20d9c00080f501622c9405785850b42155451d82af1a1e1ea41ab827f00e234f431a81f903f6010c06a85430b8634dc2b784eb239223448e240718d4205f443781e71e962a7c22f87ba809b24041bc8323012635a41b3909301ea2c9486f85a101c20134157939d23922514276807080d7024c05c8c57070a01ac6a1823509c501ae05c83850932315c049806b09ba0e14049841506ba11440498d95011e18d40fc81fb0256065409382b6811f1eb41b28093070a114413588e102de371c42b8125062221bc15487950c8a023c8ed441588a20e14049834306720d740b7cd8902de371a19cc1970d4905be62b8cb30f5a0d9448083850932189c55189b9127605bc06b833904fe270416c835b0e921624401416f9202189c54f89790d3a048408c8585015e0594340877f26063702035c901070a024c252823519e20d943d6925915462a9c49d89fd08a2152c16e845709aa01ac687841d1a0204943ff831080d70e14049845124b22a8c4dc87ad043e0adc0b785810ff6222c15d806a82df11441c2809302de048409380d703120ce40fc827f0c820b6420a800306b516062c285a10dd61d247b5454ba4b22a8c4dc87ad0d42008c19b80d704fe048416c85850e921baa15bc385012614ba05cc4a5119202e415b856b0a9637347508e711a8602d433f845113b63bd42c088fd1d4239c416f81b51c7e1e2c2328a3f1e7e1d8c76988570272165e1e48113289916060ff81b51c7e11b47a181e7153e25e441282110c6e3b4a2a5c56b120211441db855d0a96390c6788e81016a19fc0da8e3f0f1611b474f817110de079c54f8aa112f22754108896d026e0afc73d454b88a215ac049854b0cfe153c2a98569920206d471f878b08da11bc7368171031a189c4378a9f154225e44ea896d1c960afc1d38137129a1fda2a9c7ad06ca24042a9454b920215ac2fc8cdd0a961a743da8dab0b0a1cca2aec9010ad635f46b48cb31b2a0d943d68552876f276c480856b094a35f46b48cb306ca1eb43c282df016a0edc6d589a70d3a26cc6e3833704fe1fea2a9c2df0ebe0eda2a7c9011ca61e1405a8dab0d3a38fc77943b78f0a0eda2a5ce3f1a790ade9438a89106e4d140a4831f017a0c3c0e38b8d250e02f45448149268a20dc15b84770a9324042528d7d1ad236241b287ad08fe0b7c20e81cf0a4b27d421742b788ee365205cc8e1043e08d405c88fd1202350c1029287151220dc24d81491d22093415b8305106a3d9205cc2350402129405c8ea11ce2350c23f8361106e3b4c15b8ef5104a10747b040b9846a1a8410f8093017215ac67884f90bf20d943d682df0f6a36ac0118585015e4aca05cc6a1094a4a1c544883702920c7c05782b7017209c423e839b083a10bc4c589f524a249642838e9e84e3392c1388e7a8173394c74080b91d5113d69438a89106e0c3c03c86e489c70d746e644dd9afa0d763c580f3030e06340938118856f4a1c5448837061e1b940e3c451012605d414981f9056e1052041c499038d007e42b808306ba007c14444d9950e0d7200fc01f074d0b6e08c80e70b3509ae3b2826b05b5133610881370fce07ec77f863b0999002e020800b09b206ac78f44d99e3e154426c431b920e0c6a26ccf1f1e3a3a2c0978d1d05ee383c33f8e5d090e1e1483989af127a084409b895b120e11443f380b309a73bfc266c06d1e210496224838501260492265c1030b8a13040788187031a1c9c0e4c127016102361ba828d133e072421d808c855b18ec15644bf9a8608d46e64125824a0c42222c0af00da0d6a217c6e109aa0d9472143ef88fa28bc30083ad116d002e005804103560fba0e3c635038d023607680e7011a00921f7c3ef1b9e1e2c0798187031a049c1718477010e04641c28e3887df315c11a8d44838f071c2fe43dd812a49a21ebc19712ae18d404981f886bb0dd4170835c87a304dc44841ab920e06aa040c5a10101002e0058f4708c637347a3812f04bf08d46a140b181260de408c400b80164d8400580410162154412f40b18aa235143499287151249c4372830f1c7201e603e93188017010400580790cfe12042318ea31ce606d44ed84a1016a1e1423684651dee4ae44d78a2f127a27dc108813701621b8447e8a3f1e82050c4488ed48163106c20e82bf1da901e623180788017002c058825f846a373a058c00b090219fc1068041046a13e46be80b50f0a4ae44d7893d12b60844483825f1b8202c4059425f826e050c0368d891b5e1124101c0951321002e02080790406002c6594203808204bc03ccd451d4639cc9438a89245e1e1405786e51e824ae44d7895b00da13fc794406d8b121492005c04107da04bc68783d111fa134408e80db1a7a05f40058857262a01d469b84490792349c275944d224d002e687804107a2) (ReplayFast.packedGroup 6 0xbfc36e85e082af010400583bb02ae084c11a891504a209b2139c5a725da00b40748e9284db37f46c4426b81ca024c1d381f08427084c11a8dfd1ad1084e1d584810cfe07fc250836105be02d411a821311920a0410c89b513ee178447e843f02de08c413586e312ee279c1cc8d59097a0a92135cdfd1b8108c61c980931cce1da48608a6900ee09fc1a3882284330d8424081ff12f20ec41084213846a37f46e741578082002c0ab804102a634040b6c91504a1055e0ab8cdd02a71a4c24d9249250e05d437289151d221e343cb8257087e054a0abc15702d905be21f8f890f1e24d20b6c3ab122a03f4665415787561a4c24d9249250e0c3c37282b312ae1a4c24d9249250e1b9403e80af026e48bc48a8e91049a1dfc41e92b913562884715867b1c6216c42e8860b0171054e142829e824b25b44eb9382824709fc665810f8726024c534410192da0cb437140c39cce309a005c00b1e1201040618db9020209c407980c7010e04641c28e2282033cdc2318f3926c212944808e6b06ce11fc74c82df0f5a040477881cf134e27d4217841b083a3b14711885704da06d43c5846f1eb2003412d8eb90fed040693392270d2a2072061c00b1e123cdc020821f0402030c79c89010d42001c62b88371cd63b1428d81011de20e6c2938e9909ea388a080cc57106e4a1c54486e5061e071c71140c3835615440058e6b043e3c240208e9907da3bc44838007250e2a2441b8e91049a02bc09b83cb1d89029e1ba82e10995023e06580ff02ae0634061408d9c7e39b2038c10101620aec093404382a60862005c0430016383a035c0bf024e034403e81f8803f1684090400b8086002c020806b18ae12641c28d1d011e02349b08ee11b46007c75980711e2e029c47e859f1e22043c3d480f502dd043e3e88913153e035c4bc89430161029e437817d1d660e6c22886a1012607b47a58a9f154a09fc4bc898505a2378c06b80b1015e01dc3408710811f010c020800b00d60e14049808f06ba368a047c0431e3a002c74587ad095e010403583850932315c04986a108a2023c47e859f1e22029c770810f1e2e18d404181f903f6215c4248195031605b4139875d14a1043e350817d10de1f4448985b11542035c49c81210be216843078efe814f167c7888093070a11441358c571a3a19fc24c8ba307ca0d0c19c8c5b1d663c5c3178485028616c432f823109e200dc46c877105ca20f418c831d04b602bc108897712f649444998a2111da0f1c2ea886710d610ac277895908b9023e02084510d4212bc62b8d1d070a024c92c8aa5130a023c77080a71e2e18d40fc8171032a062c1138127021d029e92c8aa5130a2a7c049838508a21a843d685e902fa21bc6f180d7024204640578581064e3d2c22a839b014e3acc3bf8124811f496455189b9153e07444bc84af008211443d68c571a3a19fc24c809306860ce40478eb31e2e3bfc24281230efe4c0c78884eb0c1e16c440641238082024c1c280a7015e14ba047c43b070a024c2d0808f0242115c24280d7067e124c759408f8b42020409180af024e08440c48f6680d701ac74587291cba01ac74584f51a3a121c33f82f71e3a1e141bc8001012612c43508451011e3b840538a9f1306084c78b863503f207ec0b88137044e084406b897d164a253c2c2855b0a7201342e184d284270de42f487d11bc61ea406b816f86ae0a44147804d0a15029e228867f12f224bc266408f9a3a0de478e8e5d0f0a024c25d88df051a1e6477f87650b120ba404788fd13a204e478885c11d65023e78e837901260bdc72e8785011e000425d843b051a267c3cc82d10e3e0ba48698019008a009413e840b014d01ae78e8e5d0f0a1eb40358da302de347417b848720e6269c92889b30042035c91391f91dc21f4478b416f80d61d846d1406b9cba3c741b182df0f5a12bc3c288c904021a840358d1d05ee19fc24390731b56051c4d389af11fa0e64928893d08a223b41088865026e24d415f8f110dc63aca035ce5d1e3a0d8c16f84af11924a1c544883702920c7c0578eb3061e120c0e389a3028d010e0058041008638dc035821326c2356462b816e84d31684216421380d6315c1348213083635646fe8c27055f215c27b8271836a1e2c2378187031a003409387f684d3315c1098317120212946ac8ccb1bce120426a89f524a2189c71f8e308427087c03a40e1894a2da2035ce3700d603849b08d5881c303840b7c235199503860358a89106e052418f80e1184e380c480816f1c960e6c4c585071cd905be48084a50dc227d492881e70a0e38c2070ca8902920c7c03e9287087e31f405c8899113e0932035c06b01c205bc1db856b1996379c33f8e3f120212942a785530ad239b420d8627249610ba0b7c3b70ab903869438a89268a052405e84771ab101ae1cb83171202087c350823500d615ac67884f90bf21eb40b282df1b5616141f1802280d71a8410f8901094a4a1c544883702920c7c057827100fa11f403580b9184e10bc4fa925124b2379a05cc43f02ea07e2035c5170c821dfc1ad858902ca379a021c00b008201ac0218c5726c212fc0359361011a126462b8379012612944808451003e01c405c8d95196636246e384810736107443781e712e62a7c5508171138e27540f883f5026e09fc1df825b05a102e611a8d0f1a02))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac407a809c84e705340ad860714b509b6264825587d6002a127c60726d1084e027849b04260364735421389360364097836708fe084c0278f39120212941278db913b63bc421080e10dc23cc44fa85750b5e3a62127c2390427126c26480d9001504163d085a2813b1f4c04e404f89921514005804f020a08fc6a14209888e093a082c04f1ce211fc2648545001606c4349849b020a37345449287268a04dc05782091dea108412a88fd049a249c51f883d1da64dd44b7810304263a8212ac04f04123bd40828dcd103e3d1c2648545001614047a1886f125a05dc34e81e71da62a8413a89390c3e3cfa104c04f020a276c6e641058992151411c800a809f13242a2800b009e04140edc23f19b9041602784c90a8a002c0828e731202076c7298421047235a412a9361094a2404721842f2496082212ac42108aa11f451e8e4b082e39b2104c9010c4e140473641db809e13242a2800b0472276c6b4410589921514005881f047235a2027c4c90a8a002c23f836704aa0414512804f034606ec480823f1a1e108426a80e113ea34f42d7857519e106ee11f8d448347132402b404f820a09543c284c90a8a002c0d181bb26c24a1c057850112020d9c23f804f1d023a7c21080e0809f240423f804f1b56108434e8ef283774a1c0578a89026e1e1477b842116b61a4c23f804f042623f41268927107a25bc76a41a384aa041451283670f0a11fc2648545001608e46ca8dcf0842240426a80e113ee371c49781d1002e37040d184fb1b5d068e33d806d0c36042432a83688213162439841078a923652082c9db020a13242a28057001504161b387850992151400581b10936068c25e86a301ee076c1c18a89250e06641048229060a041c0828109058e06ec88f41a38d2609543c284c90a8a002c0d8826d0472373c48080e3002e1aac139839f10ae10cc28f888903460a4ca184273a50e02bc9a28a89111606c41c18d8926ea16ec2118609009e1c7425d8d7c84db09541b3878508fe13242a2800b04724a1c6e78dc7015e240434e8dab1afa15546ac425588c613242a2800b03ab04bc02b416193b60162027c47f009d011e24d869312ce011a080c36506c239c207cc271010e0d72061c915184601de1848849104d01160058041018603e448a810102c2399c2918d8901e20764058865d008a01dc97788d682c324541c0826d0892215c09c801d0f2e11b423983a304aa0c1c3a38354820308d407689150a46340207cc0f90186002c1b68a250702010423e827303fe04047298e730736232411a8d69020614840b88e6d10de25b44e989d50c022a8416e81d50fa1040613980c3001603e402080ed06da24541c081611c72380c03a852100ea38c408184c10e4e21bc0b88469020228fc715416186da2454733876908a209ec31a8161146a1bd43c682cc84f70e040498a6905220eac2738f6d086d09ce020800b018609ec076c6930936492494382570dca1efc076827284f7332c48a838109ce024c733876908a229a41488f6d118e28d43928255059909ce14e862084db4d846c4424f8732117c24a830111b107563d4857a824735140ea8cb281f3002c061804101f2048c66585c5105d048e1c080930ed21e6207cc3810d26126c92492870dca01f407682990242135c31040c380160104061812301f2379a0abce811c860864678847f0736107412781931d3a1b8c0a1897b12660efc12d8156849f3a04721821919e224547518e9f10de08d46be824f04623a72127c2351afa1e440804219a68a20dc9798c4702af399c6f341238082054c67882351bfa35f2061c0410016055c10c80410016055c091827b090219fc0ff83bb04da2324250836105be02d448a80c3089204e43bf82ff028e26bc1cc893d12d20afa061c3bb04da09ec13980b505be0d84240820d046a362471f8ecf051a030c268825b049e079a146c86f1bea0e4c049845114d243048de801926d509ce05a82df06c2120410681ff119212847548495122a112409c877f028e0e64139801c84f70a1407c8cca84db39cc76a8495106e351405a89150892215c09c892703c228fc3b5877f1e823ca495c84eb046a26bc6e7895b0ab21614079805e8247055c020800b02460862118c83f147d08666ed80f98726024c07c8a68824711f41d581570942010400583bb06c20b7c09181ff0cfe02d413688c904320a044da89f70bc223f41188e0307361d8c0a3877f1f1238aa118c451046109b605a81ff05be0d8423e84a10016010477b839b083a09b43b1814704f63d02136ce3907261144805412385be0d8423e826d051a0a7c47e82b31a1e32cc1cd841d024617ec4d389c505a20f0417d883d0efe20fc46c42d184b6399c66542b785be0d8425089b513a60cdc4718e62856711f41d58693093649249439307026e02bc187883d0186399c109896f1c050a7e16f836108fa128414f8d0f1966107409185e101c227d469e89b3066a47e214fc3ab053d0a3613683ab043e131c14682050d26126c924928725e64c1c0a4830512510a3646482df06c211f4687839b083a0a3214fc6930936492494392f3260e04dc057830f0efe20f40618458851b048c1f942858d26126c924928704ae1424372426d88fa351477b869309364924943841d026e02bc109896f107a4c1a109c2df06c2272c4e389ad13ee) (q (ReplayFast.packedGroup 6 0x6c400580e30f5a0fac78f40e3809e368c72e8e8b01c6005c0d8800b18fe01d40d8800b18fe3474243868f0126202478f8f5b0d421dfc2bf811385be0d8c01180d705ea044c6d540e381c64d84071813b802e06c40058c7f0275068e258817d10de4d9c3e8418b812649aa089c585256d038e00b81b1001604cc0278e5d1d160b7c1b18eb3002e06c40058c7f1a3a121c0ff868f1b4612b40718f1f11921eb40898ee10736266c1238f1700ea035c31a809308a207e40c5824e82e710fc19c4113802e06c4005859d009e3a2c0718f1f0f5a368c35084ad1cba0b7c1b18c7f1a3a121c0ff868f022610fc149863b11fa496401185271546035c1cc89b9066e09fc0b9840f03f207d4237807d04e505ce334811f8236047c0498396822706c4005859d1d163c7c3d68e5d06c63acc68e8f11022600844da89790d0202bc9904113887e06c4005859d022619a499041139b46088406b8d1d1e2219f40d8800b0b3a3c7c4648e8b095a397416f8eb3022616743319148822744ac8908281053a0e5a071c0170362095200bc01726c2013c74581731d66044c77080e31e3e005c63b8e5d01e61e2c0d18f17082e066c0e78f090d1e093a0e7ce5d1a3a121c3d682df06c60bdc06c867f134e26bc0e7893d11fa084498a873883471e2c0b88f1f1d161eb434e886f0fa22a7c5508a2f1272187c788886904ea0afc68e80d91e1105ce00b9361009e044c770839b18ee107c72e848301c63c7c25588c9002e3a2c1b182df0f5a298c78b86af02e63c243478c7f1a3a07fc12380d70456066c12741739cba0b7c1b188c90f0a14040a3ce5d1a3a0bdc0ff81468227276c00b40e388c6005a06cc48724dd005e0278c7700ae368c34981a31e3e1a840898ee1002e09d428f892711fa141c7888c771e2e17fc2d88328802f31dc77081731e3e1a8424d80d91d6607a478b801718ee126c75981e91e2e3c2420f8a89268a3c440b593750b761aac071860909f61cec89341e990de14d449689d911fa28b451f861f1e2107561b192528227013c63b805709360364349820503aa12ec0f4839f1eb6500c08987a704a61c8c40d41e9809e31dc02b804703aa4a1c05e9345151207a40f28e0f087a204a0f4c16b26ea0e940f48e0e83ab013c6d181a31e3e1a8472e8c7700ae126c06c8f090f0a4a1c0578693040a3a2c0ea8eb3073e3d6c182847906c610cc42b89271eb223f412d925913520bf20eacf1f0f0a4a1c057849b0d2631dc24190731b5626ac47e8a21147e236c0718f11107a3c5c33d89ea8347013c0ea8c7683331a3c168413388c60b32083c8550bc504062088036811b1a3c1d4404f811a013c083874a809f02340278f370202041c6e68c7f1a860b3411f8c98820f02340278f3718fe097a080c08d009e0fac79b408d809e084c0838e6b19ba02340d1823501e2040c0c681870c0e02c46ed408d809e041c735868f042633742b58e43020206647298229026602341688e4a811b39cc480841d01c2023411ac23f187508a623181a3820e084c0994199820e013c735868f04260fac0cc8133899213e2085c59d0215041e109804f020e068c1038235055603c4114819d0d1e0b6c7ad87a102661abc172413383621a3c260813285cb14f418686710b720d2a16dc23f1a8a343c6808901125a15d469e42ab846a041c109856b07a608a411f8d451a1e0aac48084210a490b467ad82bf81e61acc2ce866328650aae1b38d4519e2343c48085ae845308a434782350346041c14881b1098a04ca114c1070426013c0cec23f1a5d066625e80f30d6608a429e859d0b0606740cc86070cc61dba11ac9db0347041c10981a2820f041c9b0823484db02542d4811a846b08d460981070992002c10984c90277167407a82be820f09b411a84c900161a3c109856b0276041c15582cd840e1a3c29e81b501e61acc2ce8e3f0f1650cc2328671030e1bfc33685bc85570d9c6278c9b18d20b7c48085af134e27d4155841b083a31747ad88570efe0b1e45b825b1eb206d2083ca2506ce15ac6098b7b1b9e35f46ca88c912021eb408382df0b5e12544d389f514ee0aac20d8d591eb6215c049877f257222dc40080af04b616141ed811b0732035c123413b93b604ea155c4d526621294751413b858e09b411a84c900161a3c1098d7d02763624218839f05560f5c6e342ab892a0b7c6e7890106ce189c54f8a2f055504ee6be82df1b9e24043ac8b7b0992002c1b3856b0276371c16689f509aa106c03a809306710b366be8dcf0f5a24043ac9251136623ac19d869501ae0a7e29e829e82770b7c48088c906ce1a743138527153e2a9c51789fd09aa0fbc09d88d4858f1324109816082671acc103853d01e608a409986708133241c50b88fb0c7621544e8846708ca4be43c98099006e23d439a88bc846b13240058235042603d4264821f00b2167415fcb2500e90a7e35e824f8b3a0c343318507049d08d613684a304021324005868f06ce084c2b582351a8a33c448086a10f5a0b7c161852700462a7c553839901ae167451789fd09aa106c14f849505573d6c42b877f07160f6a14fc4c9043e016411a83671a0201d446a829d81264ada149c43f142e16d2148c6ad0d1e14f42ce86bd0a0e0a36303932084f7378c4dd938282172434358868f286618fc3e682ab0176042c23a8004813b) (ReplayFast.packedGroup 6 0x11bc3788eff024e05a478884eb0c363b9c12c90fb220243fc22988bb009105360d58012809f05340058017009d053600581b100261264211814d0f3e0e3462b89150da22364145816914aa08fc0ce414d802e002c21181570362004c24c81ab00ae08fc0b581b50f1605346a1839b08de240451e8d3d033e066c0938ccb05c60e14955825880ef1e7c03b419d9a5e34dc693861b09d643fc45990fa82af002c00b815682ef005c02c415793b6015a0a6c00b0026315c0dd400b8026002c0a3c38d01871e7c061413f8d16213c405400b80260114009804120fe002a09ac09503c503ae8fc8a8701fd0036006865f0cba08b4115846d01d603fc2138134808b033c3d281e8802f315c009c017002615dc02240fd810e0032022c013002e01140d880fd123a205c0e040fd808a03f400980171cba16540ed40fd8026005c48a8391008a005c009859501fa067478440fd828e011407e8017122a004c24a8a3f02ae04fc11f8f10827f02d424381ff029a12ac4648017122a004c49386730cba215c09f821112ee25f44d6823f03b23a2c16f89e70412383a0abc0fd008a05340a38017122a004c493865d02721dfc24a8a3f0b2a215c68e8d3703b2055c4038d3c82af33c41b082df084212ac34e886f02ee187c5158a31145e259445b83f704b6332c1cc9372829b06c400b80130b2a05b40b58ee0828f01140d88017002605162ca8058808b005c48a8013124e215c02081e108921dac022805f8b4e0bc2022c0170026245402082610b2a001c00b80130b2a03f40b68915008209840a284ab10ae11243b581e1124e125451f80451b463c5c7888eff0d4205f443785b10c1e17c451889630b4e089c06b805e828b3b840228ef081fb005c00980a50b2a351407e8145036e08fc78f4145814a165466b40fd8026005c0528f39122a010413080451e3d03961cf9227031e06cc21880e5074e07c404982788097012c889409187021f1428e4013802e245404880130f3a16ac1278dda8027004c00b8263012239740d880451cd5024600b809101fa04963ce868f0b56452207ec013002e098c75981b1008a3b12048c017122a024451f8465036a024400b80130c761a9c7c4877f1f161a140a68915147e11a4232816f032648bc1318b7b01fa368c7848f171dc20e6c0928e8b070210dc61381a30f520fea092c39b0962232424182df104a1eac0a389830656378a07ec0130352005a048c017122a03f4048883f0a61024600980fd0906005c48a826301223c447848dfd1dc20e6c0928f1f02ae232425582f71a3a1d8c340814305ba0b7c4bd8e8b126628841c084c104721c9a092c013002e098c770891506da207c0e9814508e227a49f78e8b05ee34743d4886501ae03940b8800d05f2021c1af8a691c1d024600980fd0906005c13181b1008a3cac11a8ef1083a0e6c24f82191a5e07fc0a18125029a232412a80910a42040c798817110de25b44e98979138e1804177868084ab232424f839b083a120c16f89e7138a0efc12d8e671c45049624f891506da074c0a289e927de3a643d4886501ae05c41b08124846b37f400940fd802e245400980fd062a1e742d58235049f0e4c3aa423584c601d207ec483002e2454009826301fa08d47888f091dc20e6c0ab8d1d0dc6050c4bd89331442383c11cc67b04c61da42288e6704b60f1441e83c9118e3bfc305863509d6173c2d88f16846b03f4009801704c606c402280070433004c00b826301da0acc10c40fd802e004c13180fd0026005c0a981a984c606c4022800682af004c00b8263008e399c707414d8026005c13181b11e3e011479c412d81ce4cea091c3a5029a16da04bc6ab0d7a181a048c0171d16055c74c4013802e004c0db809102663492048c013002e00fe48e839509c2093412b88b10469004e009803f1cba076c61d403f802600fc7598c5d009f08fc680403f802600fc00b8483025a024463b8ee11a3a04f404b8f1103261a147c58f171e3e3c2429a832d009d025e48a81ff0736120c1dd8f1f119212ac12a8f170aea3a2c16f89e70ec627147848239086902460968013007e005c0b58915012208fc1188091043e34dc04b8cf1024615d412a8d3c812f024452a8169122a10741cd849f09060b7c1b083bb1a8a232412f845307261da44e48faf21f20adc4f3827f138a0efc12d82d5012e093c6938d37035234ba12fd0f30726332a12ac69d0a6a21bc0bb8532812324541cd849f090601045fc868f0f3a285c7c5825303fe235c0488c8d189e20f464d814305be25bc46489c282d731a411f8d0e825b0164009c0171182005c32b801725e61e344c393070936081401f83bb098e2a24025812d08f2004c0b5403f802e101c01f4253922a0e04347879d0b56285c3d888d684731a3c3ce8b4a807f00fc07ec0fd1c1d00fe0b080fd002e0c5401f804104723562127c9150d1e1e742d58f8b11ae20ac0b48a55116243ca11ac5a7087103f600b891501f9013e68e82f70cfe084200bc235002e013c78e8213002e013c0998f1c846b005c02782151e3908a629e82b083d31a3c3b741cf8dfa084200bc1e9002e073c109c443091e210c42b849683eb03d400fc097003d07a610a8016839f04cc00b413b904a2a7a099c9191b09005e00b93610276005a071c0691cf1005e00b81b1001604cc0278e8b002e))) (q (ReplayFast.packedGroup 6 0x396054801d01ca05240b3c1a71ced05260b381a70291059e24a868f10ae0f540b34149988a00bc74240e587c20074072887918823e4406f40e5803a02a473b8c450aee037a00ec463034e052400e80a91d6a3adc07285630d322a944af819d033e39140478cf90cf2068c756858b1c7e03cc13886cd1d62031c30983871d55068e075819c833f12bc0a680eb1d59067600e80a918aa037c63f819b848233e20a4c14904c60074054814901e6169c0168dee8293069c00e80a918aa049406f40e59d6a23fc75b403585a6264c623401d88c602a40a481a7001a112402f801d1a423c8433c81b5055e03ac072846d1e1a121c06c80b5135e24f41e88210803b017c06293170892048c00e88fd092a215c07986b3036a1e2c15780eb08da11bc7ac8187031a0d3c0cd889110ee11dc2c281dd0a861fdc0908583006a21849a5401d8f1606d423680eb08920abc062805f10ae04e42cb801c83373d3c257819b033a2a944af86cd0c1a3c4c782814d1cb106762b181e71dc5066e2578f191e0e053472d4191895e347c66a8d1702a323fc0a6c3630299053e30686131df505260548149034e05445f7819102a22fbc0668c7118f6053c2ca8199986612bc63c81d70299053e13a80cd1e9e31c435b84170bfe31d40a7844b18f2318c3d6858b10de21b20c8c5950341052605486b7029223f498a82a3124e1a3c01980df03124c5c63a85ff18f631cc2b285b102da318c43786310f521fd43e841498cf2083405486b702a2052434c885705da064448a856504a2201c98a8c6318ea31cc2ff886f03ce16c43fa419181e612bc34c84950d6e31e43d68563154a257c0b3803318e231d42c586cd0c2617fc3f988690efe28ec1af801f077905460b1868f092a081c07986b302a20b420afc1e718c505260d38c7a81cb069c73040cb91fa032a055c6150c1a3242054c0ab01520394121876119c5039605480ab048a3102054c46301ca02ac0af80a9048605240c887611a09064671f86990ec2340c67f85630b1606d46fe878b154205942328cf702e224e43bf886f03024c0c67e41498ec233ea054c0e50156090c079878b0b4e061c0c6802d063e32f2047c0a904ee13940a48661011d03f60da846f0f1607343fb80fc82bf03ac072c463094202ac12180e501be31845f58c591206315c6188361029a195c62f414d8d321eb43c28e5081cb090c0558c7f048a2faa055c0e502be0644055800d02460d3c231824319de33946768cf510de240c0f38aa112721e440c040ab8322090c0a680ab02c62fa20a6c0df17d231246268c5304ea19dc34b8903029a1654628858b0d9a291c928805313b614b20c8c0c50065057e07580cd01ca090c1228be8829b053430a86191d350536625860d1899048e25e839f244e10c40c782a5036609aa072c46301c902ae0af80aa81ef0d842b340e58992039407b870f024605340c4c1630341048e072812318ae1c3c0a6815782c6055a091c0f701ca053462b82430d321c3c1ff816300662fcc1758bfb17ee19dc2c587ad02ca21b43bf860d10d22fd207bc56501cb03dc41b812301ca241448182431a8d039641b80e50486351c670836505be215c22480c5069e350469d86970c1a19d40758d330b161e143668a49145e0b1a072c243092a039441b80c502d62a7c5508a2f12720d3c062844910ae12540728837036a1e2c236846f1eb205c40c6889104b60e9c3fb80af03123364669821719b5062623f83610f3505ae2b183b303ce34fa091c0f700bf24540f08857124e11243b5805e81ef132407b88fd120605ac09181a082d7125429881630b2a055e1218bfc81ef03dc0ab82430332058c0198c8b187e2ff464e8c9708fe09d43c29287192202bc306884482af090c2bb81630b2a2ff207bc15704861a6424a885702ce058c019816b01ee25fc943877f015e062423f8dab257232541d983e7134d062634c8c37187a05de2c5816482d71a645f98be717f6162c3da4167857e163a0abc24302da15dc48a859510ae058c019813917ce2fb45fb877f08fe0d8416f81e701c22a7c5f2841b145e1da41c9864705f50546347833d0505053624881b504e211b40ac826f08920f62098c5ab005903ae71f80f30d661e2c0c3818d0261031631a80ea801b49c46a980c5017a0032075c0eb02b203ac0c8808703e504c62ce860728660e1c9a5412790de079c2c981808247037c065c68f124d01fe0c68a9080ef048408c85ab01a901be2d3837e80af16b4430404f8cd2048c3034049a56e0bf200bc1890825005628885e08027005400881ae8017004c0228017034e002c027801318ae383c11f8cca802f004c0248389002e299c48c8048809f005c00581b100260e1442b844705120aa413383a10196031c0b3931510d2218c1c285ef0552049c1d1807f09e20a5c8864049801606c40bb40178026005c1c48919184601dc10a40178016005c0098049009e0dd417081b100ae081c07884c1034a0d4c0a881310205015e0d88058809f004c00581b100de03c402c40498016004c0ab804f1d663c24770841f073601243cf838d002e3474242813d1f1224547888309051620f477f83c309d6186c4e6895d0ba501260ab804f1d163c2400b800b1dc2015c0a68f1f1d66107c1cd8f1d0f5a298c78b8d1d027a06c400980f30f1606d427d819f0336) (q (ReplayFast.packedGroup 6 0x1544116803703520d3c137826b089201b406a80e706b6185c09881e103c5039e1c080950b5a2ecc12a406d806e06a41a7826b0d6e13e40368182815b09646d3406d84de112412f809306f201340fd81f906b605642c68617260a04c452481e3125e034407380ad015e1b4c3c2806c84df32bc1218d9e84d700dc0d4860b0c6a19040f1822d02630d6c12f8267154a257c366809f0b1a03541c080f502622252133ce6904863dba130c59d1649097e34c89ed04b3090c65b4255870202542d681fb04aa048206accb504863692009c01300324abc06a40e783f2046407380d083c7078c6d0425581ce0e9a0c2c3ab00910436017848908863afa06ec1d7040d01269b0800c806f00dc3fc821f006e012424a823d046e1a6c35b805910ae0f5447d8907101202940d681390892197468c80dd0da6347c6838d1b0b1605f430686cd148e28a40c08865117e2b244794085813a1b4a024c3ab0542242c2208955005d00de11e823b043e0eac0d48037019a20dc13a802f18e231ec0198c73020206140828c62806f06a411e8237043e1adc02c84f91a420d3c68c8037020a341c0b686b7043e06a427c83ab00b208f411b8d21069e346401b81051a0e08b407282df10ae1254224839f07b6096c34d8d1f010a163c3bf892501260b0c3d6836305ea2a7c0118585145e035c024410582fa049a042c23d046e06a468f86b7043e01641a78d1909f2348401b860d0d360eac36981910b160394366822d148e0f9c6834037847a08dc35b821f00b2215c24a83ab010a346c36f81e1021a04142c787930a0a00da086c23d046e347c35b821f00b234643698785021a094630b823f86b601340c1410d847a08dc68f821f0da6162c35b80590c6a3464224869b0d9a291c5249251125e07b443280f509f61414461835b00da13ac057920b0162043211ccdc30c1a372201cc495122a215c46d865f11b222fc2128038845b112424a822d057908d62b09214845b0e7c38c83a704161792115cc97120631d2113cc171206302210ccc110c26302a055c0ab0bbd085e607860d1821085625884a918d9040642b897f040a125425d839f08660f6ca018723068a10cc1cf8857092a040420c40ad85ce039c29f80c10159041637986f50209084e24a88fa83d319e433b8bf28273241c09c41678702216c4268461060e15ea0afc15f18f500be0ce800d005e110c48c81e8805f00bc35b80c502fe16543fc8c5703420664250823d181a305460b814d180100be0b3824504761adc062802f1b39082660381e7182d0666638819918f50236046823b03b708dc5fb408d982209046584083810a0bcc0418085033a0034046823b046e06a41858c5717ed02366e4808d1b6e076c104830b1acd082610484410b161e1441b8cb103ae1ae417a82a11b95082647e88ff24e612e46e54207994232dc65a84af029907a627083890351020e04281e90882246442b8083035107ce2c68cb7195e1a642f641e9810a023401941bb8db63052042c00d010a032c0dd823d0486165465841db805e30420ddcda1046e165468d4185830a31d20bbc163190d032e065808503c200ca0aac5731051032e2bb8084814319e433a8cae810b003404281bb02ee032c019815511fa215c126823d014106ee48281db09d236843fc81ba83b7032c01981550066112447f890511fa215c0ed824d037b08dc6904155889223f4455885701b90216006808502aa05de78c823d1b910556042819d001a05540de823d0d3606ec42b88370ff225fc0b181d3192e1dfc0bb8c86837b36840de883703c7090c65841bd82c630420aac085033a00340aa823d019a06ee11b8d1a82ab36841b2849510ae1c3c404858f1ace3da46e5877f05be11fc3d682f51b56008c2c680af019a05fc06b83871b590216006808503c606ec11e803302aa06f20f1c00d010a06ec11e81bb019a06f61218cb4837736940dd803302aa02820ddcda5019a028611b8d1e810b06740068085014208f4019844910ae1c2c0ed815504861b4c6578cb709f61a642b1835b154a257c3084085833a003404281bd046e00cc224869b0d6e215c38581bb03b6001c68c8d210b164964552895f09f60776982835a837b0034050c6b7018a2a1c2ce868f039a03bc14640858d6e215c0dd817f150e1c2c22486350142367c6c784a7037a001c0ed8da70ac605345528d5f12be13dc03589ed0c220b8c042835a83b7241c06e41bd901227b40de41d7890e1e1405a8844837b0734148870f01ae369c0d98d5f0f5a06f20e9c16318e90736355868f05220a7a0e0c58b07e106ee41b80cd006506ce0d9836506c235aa0d9cda506c6357a0cec00d01ca35bc11e8e7702663782072c0e5001a067418581a98266084a0d2ca991c81068e54c8cec814318d442b849508920e7c44587fb10ee0f6c05088c281bb18d406e41558c6a05520cec19d047a08dc41b8ce6833b35cc12188371945039600680e51ade08ec62040e5801a03940b38c03046e0d445f44167811a058a091c56502d9039600680e5180608f462240e582c6003435b80c5819a0162054ccd106ce33ca00ec4950a610036054801d01ca059c0d380c5024600346738e7d1d1219e42318e8f033a052402f8e8c82931a5c47f8149033f0a1c0f3419d818a3a24224860b0c26183474183dd1d0d05262c580eb1d09) (ReplayFast.packedGroup 6 0x28a03fc5b30c5615042e1403188c600c203bcf071d2e098c2938f32806301fc31d80c5006203ac03b80a901c22a641218e4e81c303ac0188077015201fc31d80c504864d8407080f7095e053408c8a991dc503de54c8e7c81c304a476d40a980fe18ec06281fd19a602a407040c58b8a0312070ca991a0d02a603f863b03fa12949b080c519ca342c0a68119076501de018807f0c7607f40808323018a344c54c82431dc900c603f803100ee02a454c8e3f1cb502a6121807f03fa38fc66d4077806201dc34c8049073612ac03f863b090602a40ff824326c203342938825153e23a443289470c762a643538f18819b16fc71f87bd1d1102a6018807f03fa02a454c8e3f1a3502a601880770092120c1cd83e500fe18ec0fe841d26c202a42f089f524a20cbc43286a71c7e05aa054c1fd1c7e33ba03bc03100ee38fc737407780fe00c403b80a90202051413181931e3502a603f8031048601de0fe8e3f1a8100c6075807f03fa02a419184a7001a00c443780e100ee090c0d381190cf21a5c03f8e571cbe1eb42c5886d0c26395404a80f3036a1684232812126060d7c3bf8a3a80ef079c55089d510de0e6c2538a9919aa11f4066841d01ee01dc1fa827f021d038601881e7153e232403f81fd01520c8c006839b094e18ec2418a7101c207fc0a48263122a417c30986c71a2a16b482a414980fe07f405484a7064600341cd803103ce2a7c4648a7103fe120c07080eb034e0642018c07f03fa00c46708a9904863982018c07f03fa02a4075803102320516191800d09060e6c25380eb0486069c086c67903fe3c3479080b50f0a162c06c81d5135e19642b840318646003431d81fd1a662a64690841d0bc227dc4fd8a2f12be04346a389150d4e00c41a68451199d043633b86970f0a162c95c86cd015e184c07983871a5102a69b0807f0b7e02a466881a5048638f2054c10126c203ac3ea804900fe00dc054810d02332454118410d8202079c024824309064d841cd8aa113aa2a7c4bc886f095601fc31d80eb0f16069c0b88e8501ca0fdc05a80950836073a054c48303ce2a844ea886f0c7616fc0d18ce7019a25b41af80a902e23e2465d81f7188e399a062c43f0189040603f9361153248bc747824319e903de23e80cd048603da07fc4a7073611f420e80f7019a4cc42888ce081e311f406640e59d1e3a3474186130291026e241884480ff1d8404d4043896e12341249345063e03fc03f402583b2040c078865d0cce06340c386030dce010c01240e39a42079c68340c5897a0312052cea703ce3b3204dc463014a038c121809b034e38fc787409b81c6090c05280e5034e07fc01b8eaf26c2276c7438edd01361aea072c1a71e29038e0528d3b1c7e34d407181a71a31038e01b8cfd19b2120c9b089db19da3434070c361019b107407040a581d634ac0668243034e00dc05280e3119203949b081b51c7e276c24e8f071cb63a243808ede81cb00342908eb081c7029471f8f1a814b07fc34b860d0b62029446480490286276c3c58171024e3b6c72786e312ee25ec4bc87dd1442292416486cc814b16c430686970bd207fc01b8f0d1cc23adc371814312ee25ec4bc8a211492029436686110a8e162c78187dd1e42190411940cd834e276c9b080eb1a56033407981b51c7e12746a08d2d19b633bc0a68d3f0b4e00b466440cd80921a5c30680f30f1605c408080e513ea291c366812719a61614071858b019a00b465f40cd89060ecc68f80cd19e504066708d131a4233d420e85e113ea0396514866e81c7120c6758d171a1603361b0841d266103160c7818b03f20a9404383a506ed029678a8a031e350186136811f0b0a018204dce59104a3b7203bc3611971018636693051ec500de01b86790cea19dc030809b019a018403b86b700b20eac086409b82c62fcc13a8c8480ef0eac0718061875601dc00680370ce649c433a867900c20d3c01b867324e206a43774061847a018203bc03724824d8433992710cea19e4030823d069e1bba030c34f195d00de03081a90d6e00dc072814480b7090c052805317f9009e078810309820e044b583cf00ee1b6402d80270b5a026c223868702ce0f7c1bd81eb06a500de03080c50066058c1d5802f035200dc35b80e5182a304460680590b161a5c13a82170d9a291c92881010ff20822072c0610756038e9b0802e818b0eac030802f03521adc9b080c4811703242d4808b02350296121824505d62ff204fc61d0c2631d2030c3ab009220dc030406d8b0e1fa2030c061035a027a030c061014a027a030c0370352027c1d5806d0106056434b80e50d6e13e406a81b300c20d6c2c680e310121b4a071c6cd149a24ec5248a2f05be075c3c2862919521ea445b844910ae241c28a825b1eb1018604f8809012a112432081f9075601b404185e903f6052c0d780610352027c0098119072e215c107409f806e06a41d5806d0106056434b80e5015a038c1ad857901aa05b401b81a9075601b4041869702b202b407280e306b615e406a8267154a257c3668577013d038e01b81a9015a038c0b68431012a0eac03680e5095e00dc0d480830d2e1adc27c82df01aa06cc3d6814d00461b4c06b826d018219a40f884ff074d0566306834f04dd038e04a83ab00da020c2f48641089207ec07181f881cf363c1218ca680db)))) (q (q (ReplayFast.packedGroup 6 0x11ac00280bb0f42452200acda51952075c36984850cf207fc056825f0af2149c1ad839b04da00ac6c740018062000c65480371b06121433c8da51abe013400a80290da61e142c580b503060de405880010032013c52486cd06424b6c34b874500fe0312027c67912f2084409b80a28053027400ac031000632a433c8da51abe0134056825f031a1b4c3c2858b016a21fc3668aa514921a2c49781830ab60de459285390002168435480c50bea04c2001c015009a00c435b84f9047a090c36380d500521b4c3c280031946081c02789f713f228bc49d92b90c5202bc3d4838706b6184c04480c4809f1adc01884f9047a03541b3847f006e02a4998841d0306039c44287e5018a184c1ad806504c9000e35b803109f21e141b386c7047a00dc054804d009e000c4fa89f924a224ec402806900f6014c18d80ac80f71d243058865087e1762034c6c706ce000c4fc893b100a1d2440087a913ea24ac928823d0c16039c1cd841d00d2130c48388fb1f1a11a4432822480d308f4056826700a6031443286ab27a2244442a81df1185013e11e84a5093e02b418d80e6800708f4370841d0306039c46f809306f21e641ad800300f500a6018823d01aa005435c8243006e02a435b84f9009a00a4651804f13ea49441618061813202b2027c36708fe08f43059331083610740c180e70126062c19c8669018a09b4309835a805300c402680e106b6184c014402b89fe013a00ac04d006200dc35b84f9015208f412180d500561b4c0308ca3040e01a4250823d0ca2194c34b80c50fca039c1cd841d002901a62c587850cee0d9c3668a4d14a624ec4fe88050bc21d2420d89070699018601886b709f20d9c0268061018a18ac35f406180621b4c2c586b709f21e1433b804d0bd21a5c3668a4d127620143a481830c7611440498379016207e43cc8012805700c411e8243006e013434480610c92192c360818d1946167429e802b023e03140648c29001200dc01880a90d6e13e412e8183048606c431d809910aa114407f871480c300c4026818d00c20d6c04a86390b5209b4090853701820e5c16582ad03f201a40ad40618062090c11e80d5031a328c026802b018a1a5c2bc818e805300a4062404d82d6042401880370d6e13e405480850d32018411b826f1b4a01346b9856302ce2a7c55286d312f2257c08080af023e09b42c281dc809b00c40848061046e3694137803701521adc27c808b0c2e0d6c07086d30f0a1b8c4be894f0099022e01b80310152018411b81090d6e13e40b681870da5018604286990d6e00c427c80370152120c08486ef01ee34646548d1f0402022c673836305be06442b187ad0a4e2a94011839b12be08840e68d0700c20314334860d223a062c1cb408b810a00c40848d190d321adc27c86ef031a1b4c1288d1f0b161e140a486cc810b00dc01880a90d6e13e408486ef010a080434d82371a32347c0458ce7095a064c36981130b160b7c1b1848310fa1b340578a49070e04641ad41938212021411b815987d63482045c109010a08dc2a88d20810b00c405680310d6e13e401b80a9021232a41378da5010a35cc0b386d301ee056430b860d06b6031435688830115059e37184f301b1022e281826d0116030430380d12835056601881090d6e13e401b80a9010a35cc6d28ca903ae0fac369408584de02143068158810b05b40424109806208f413781090227183430b81ef018904260b5803102261b4c11e826f01421adc27c847f048600dc05480d50f0a162c0c98ca3040e0b7c250887d02ce02bc366811f0c9e194432986970b4203141ad852b0212039c38b8a0c832708f401880d50b16064c366869702b2097a0c9c6b7006213e43c28149949224bc026c04d0305044e018823d04de03dc089860d0c2e03141ad809504da022c0c180c101a22df2089c03102920fac01b803101ee1adc27c823d01aa090c0c68ca3032612841b380a108fe02a4056825f03e623242b187ad0d9a16741ad8a9f154e047c04a8a2f13fa02bc09081130dc223541cb87eb14e21db482b4193847a291c9288563031f0fac056418d8062061e130818282331e140e8892f030d03de07b81191a5600c401b86b709f202a436981450906182c0b682010d3608dc68c8d1f0f0a162c3668a49125e07440c1804d19ce0d8c16f84ad10fa02bc1c3835b030f042427586550cb20ebc2e6404d81620134222416d995209bc06a878503ae162c2e0823f1ae503de07b816b806205162d3814481ef00c411e80370d6e13e408c86d3048634ac30580d50b1603dc2a88ca302ce1b3434b86350189059e250823d0152294c4fe86e1083a0fb40734159a582031207bc6b7006213e408c86d3047a03543c2858b04de090c695860b01ee097c10385a10d9a328c1ad8a4909d624bc2ac80af0162060a070c5a901c104661f581188297399c3b4824a80e724540394119824a0464018814b046e05620a5c1670296347a0b3c23d02b303540a5c58d16dd04660188119029316ac0a2c02d03050466305859d006200dc05480f70dde27b43668a47149249444bc818301262c9408d80af020208dc6908d1f24b2339a080cca90d0209ba07bc23d0486028412f80ad01aa1b3452392510586328c070cb25030502a60548d83046e33e2062c1e3046e08f468d40a9847a090c65240a390aa) (q (ReplayFast.packedGroup 6 0x425a862d0266389c0828dfe80072a2494386e51ed21234316844f149e24640998ebf022a01340014055806e000425a848d0c5a00c42048ea51b0e3b0476181051d8d005622782030c82025470081f9025606ba004c00104c600c4000844f05423da42478037123204cc2c88ebf0812005410082370046015436a859d001213f41ad858d1a8e34e469f8105076501566988d0b1a6634b43ef8cea8013120c00491ef075a00ae65d8ccf0a4e3332011cd0519fa33fc0828cf6802b113c150848f1d7e102409989190142008c6a68015089e123c09989190daa356c2c684fd0e19008e7b486cd148e494401180030b3a00566568db71b7a36ec6c98d7703fe1f7a001c483001241548f783ad1ab635742938d4a800300ac00a80310006395c000922f15124a1c02a8e588057000494380af151204dc9a2922f00ca005401880bd0dca00ac31a80d100a6140c03d402b80022a2494386e500fa02bc09b922f00ca0054018802b00d2095c0a987571dba015c0304069805601a40008a89250e1b9403e80af026e48bc01b804700ca0054018807f00f201b203fc0af1e263b8c01d8b6f017101e625880af029a13fc1ad803b00f100ae0008a89250e1b9403e80af026e48bc01b804700ca0054018802b04ae399c3ab805700f70d6c01d8e0c805701a40008a89250e1b940578137245e00dc0238065002a00c4015806d825e01b2015c07b00563c3a03dc201020a3abc78987df00f33a1c03c8e0c80db00ac78a406980022a2494386e5015e04dc9178065002a00c40158d9e80cb000494380bd000600549179345006e011c0348edb00ca18d406880531c15019600180151e0a0194783406995124a1c37281c71c1501960188015000636740008105025e3c3200ac23d0029018601d835a802b000400a80030062358c9178a89250e359402ac137015e1b94015c03b0055014e0498b7c802b000454492870dca141c00a403b8cee161c275861700762924366864f0c9a1fba01dc92f03a21f6200ac03b0029013e24f8f8e807704bc0004015802a0a140004015800248bc11e8003006218f40008f69006e011c54492870dca005402686cd007636fc309802a809b13fc036835a80774c14015401595124a1c372823d148e494400a8dc51b86158c6bc80791aa9005652481d1148e494411e8a89250e1b9403e81370c7a00546dd8dd1047237240f385b11b2e173c0ba843f09d62dbc0fc401595124a1c372823d002a1634015c4ff06b5005654492870dca02bc09b8f69036200146db8dcb0f6a35ec03c8d56800b0d9c52989fd149207445178a4724a211fc2d8860d0ba2173c41e897f0efe0bfc17e845b00761b841dc834903ce3632001cc7f000300ac00080f5009a000c00a8031006e1adc27c80a9046e35cc0278685046e07fc4f680050159013e36983bb016a08dc0808979149225ec510897704de050c33c81ff13da02b430888c906b613ec062860d0b62143c366404d824a00ae0188001002a000c11b80d501ea35cc35b84f901d203bc01b80a900561b4c0b38d9f02b6028a015c0310002035c00a8003046e035407a8d7303661adc27c82df07d627b426d8da68007000c1dd80151a42005466a800101ea339c16f80030b4e00dc0188ca901ae01340c14003802a00ac68b8d1f0b16000407480ef0006013c04980151a2e19dc0188ca90d36000406b845107da241c2cd8d0701b634640628de30c1a2602027c0310305000e07a8002809b12b4087802904fe1ea419f925b1dd500ae0928031002a000466a80d719521a6c07a8ce71a3e0d8c16f84db02b1005612180148047362c6c685630339005611e801500461f040264023802a00c4650800101ae097c056802b19460d8416f80230f5201362d38031006e00a40c1402b81ea000200ac015006232b465a8ca1006e3294000802b01ea328c077836709420b7c2c5878507da039c20e86e113ee27e44838a2f1276047445b8805256a060c12d87490126114416b402b840e03d46514015824a0052014c39302964bb200ac031047a00541f5825e802b1adc01884f9047a03541b3800101ae03d465182df09b60fac65b4001806205140004005895e18ec353891510ca05bc474813b01cd000e67381911a4100060008003009a00c411b802b0052001467381911a4200541ad80950b4204841cb8855041d00a601880290057000c00082370062013400286d30056339c0c88d210306241c22880b2805708dc68f858b0cee154434d86cd148e494411b8d2103da219401580c50c561aac37d850500fe082c0ad8910805708dc690869b01c617d40c140058006000411b804d031a00ac69086b10b3a50cc085846b000a02ec3d0822880571adc01884f90006000411b8ce71a3e0d8c57a80370152120c34d8201009a149c029839b0b0a1634683811f00560d6a000c0010c1600c40018ca9006e360c24286791b4a357c026804f1ae6015436980b501b226bc49e8211026e041a02ac0310006013c6b981b300021b1c35c8ca9006e360c24281ff1b4a357c58e804d00c2014e16f87ad095e158c29382f500462a8c1cd839d0f061e044dc893b066e200c02a872d08f62674a0b404f80620004014c04d047e005630586130d7e0312000c031000636946af80371b0632a402680011ae6075c3698689002a1ac42ce94330216) (ReplayFast.packedGroup 6 0xe3433c93030efe01347088a7d1c25013606680e51cf9003e0008067001e019c07a826900d6000407c8d9d00ce45bc4f68da71b3601346cf8611148e49444498d8f1cd212ac0318da0809b0004026863b0932028c2cf868b2606056c284836e80cf0004022800101f201ac6b98d9d000203e402680030cf212640d58da713da030c6d282c30b162a944af86cd0c16019c6cf930500e318346cd84fb1b41019e1618aa312761eb4981877f0ffa35443a4809308a20b6402980670b3501ae121800280ab196c74784a71dc9013e13880c701f9011e3cf868b027e202c42f85a506261caa015c20d046e0352001c003028e0002011c0d10055000e000907f0005005e2318d20801f033c2ce80848007000462b800303560002001c023002e000c3698d1f1a4227b4654800f1a36011c6738563154a257c27d804e808f00041ba80f504d232a42588047009f0d6c30886f11a31011e0008071148d003e69084b10b1619dc000804719ce158c3d68aa512be1b3430586130c1a345468c85a1012a1264981877f14760d7c660813502421c1c0078052808f162c33b800106ea03d402386cd0c2609a468a4047948e494444980e28047005c00186d3047a035465b825f008e008c658805519460d942b18aa713fa013c0c18ca7012605ca02ac0550c1603d400086b700d601d2038d2511126018a035c0b108a21c1c02980c7025601aa031c0f500020dd4474875310ca1ea415d835727920a3c0e4405581ea00041ba84a50b1619dc3668a4724a223a43a988650f5201c40c140238b1608f412f8cb70cee00042f480551946158c0b28aa50efe257c24c86cd2606008a02ac23d00020dd407a80550c2609a465540558b1608f412f86770d9a291c928889304cd011e0008003047a035400b86d30d6e32940238cb10196136403a40478b1608f412f8cb70cee000402386cd148e494413382c300c6328a023c5e90c26008c0ae8caa8007000404780f9070a33040008271010e03cc063811b0b0a0e1c07c838506be38fc4ed8463011e000c00b80471a8e34fc07883b2808f0004001808f014e015433b8cc90d2e022c30986cd148e294c92889fd008e0b0c65d40558002023c0018d2d00aa34cc0f38d0a811734246948ce906ca03c200bc0010a8a034c00b408586ea4eea041c1bf037501fe01981d280f73df469240798ec2195a03bc9150aad013e23e804e80db00cc0bb406986f207d2020c7770081019601881e8805f0eac01740618756020a02bc1b101bd013605f82e2806306c40b140178d6e005c121804d000e000407c83851c15005e00086b7002e00c402680071a2e34c40538ceb00aa158c2318d3280ab00040538ceb06ca11f455389fd009e276c685404d808a0002023cd2108fa33d46898365009d00c600180a8802f00041d58003008a1b4a001c0a7001900060008a990006098c00040038006005c018869b0002113c2468ebf0c5a0fa448c8e910572293c099877f093a0d7c6ee8ddf1ba637643d68e508063000c00b8001026608dc65c40178006000401881331a91005624188c905be2dc2001c00104c6000a004c0bd0c1607e40688e18800700240018001089e182c5278a89250e1b9408891708013011c00a801700020024454844f0d36080424781331d7e08dc6668483199e32fc4528cba808f011c0ff8015002e000424784830062113c454800902663afc6ae8f711a9e352c1cd85271ab5011e01880010266327a00ac001000600c401b848f0266102400a8e18804732c43068cae802f00dc0188001008e008a004c635089e05cc0cb888b0ff612cc1118095010e005c2b092e6800700041318001000622a4000800300122a2494386e500fa0654015c44f0d4900260048003009a120c34d82010002123c01b844f123204cc31a8ebf0b2247d48bd83ad046e00aa026c009008f000401b8133046e32f2004c003000222a40188001000600dc01184830002123c0188037089e246409986351d7e164482f917b23ea0eb46ad8d4b1aba3dc429340038002098c01b80310002000c0048047096a3da4026805500ae04cc7194057800212d424781330812179c0be8e2d024e38ea02ac483250e02bc33b87850b1621f43668a49125e07442ad8655151204dc247844f123204cc75f824d13623792026c4b5091e01347688ecb1dae102408285e6809b2a2494386e5015e04dc25a86770f0a162c43f86cd154a2924497855b0caa0134764803b09fe3aea026c6cd149207445448137091e2464204824d13620292023c023008e04cc6ad404789064a1c057887d091e113c0998ebf1a95008e0998d4c801300240008003006e008c0998047046e3322023c001091e113c15c813308120a8475f849d008e013411b8d38809b08dc1d981051a8d011e34d86770b161b345248979008e08dc0d1814d1a75011e3718cbf020a333a011c48f089e1024150823700450026000848f000600c401b80090002113c1508001091e000c0188037089e0ae42048ebf093a00540238caf1b86075c6bc4047808e32d46e88d970fda35fa023c7850b16037465185c11ae900266528d8b03ae113c75f819c80070004131800900aa00c401b8001096a3da43168047091a000c100842900ae01347968f2f1dda113c3ef8ebf1d29015e241848d0c5a13247778f35089e0e6c75f8076809b))) (q (ReplayFast.packedGroup 6 0x20cc0c4403b88c600ec0029361057e08a201dc125000900de2d5879d122a093c660401b98fe001600d8037096a00140008341071e3dda01bc01b249e00dc00d8005000200cc018803b0082246454c8d85008e01346458c67020a3212026c04f042a00bc02692871d2202bc3bf805b18c2327461f80ab0135016e02d81511831016e6358105191d013e6298c43020a312a026c237043e06fc2e58bfd02a22fa2023c0050002315c7bb404180020014018803b042a00dc10f8033189a01b40468c97192a315c0a88c388077146400d403780360e540028001006208dc423802f006e17cc5f5403780360e540008005043e00cc01b85f3011900de00d8395123a138420d81b9096600041a08005006226fc9498897183d006e0008005043e1adc02c812f000a08f4000803100fe31ec638801b043e1adc02c9287151202bc09b8041006e31cc082803b18c61d3446f8c2080830de46104037800a087c35b800100b2126c9b19287017a2a240f2823d006231c401b8c7918ae30cc3c28c7b015e4d142c5801b00fe0204167861310fe2a940af80fb1dd500de00d80010062001411e8c7b0002001411e807f043e1adc02c803109360a6c48a8a3f18c60414639401b800200c4002823d043e1adc02c8c4518ae06640008005047a00c4638821f0d6e016424d9287151202bc09b8915147e095c639803b09fa1d32002c0310002001400d838f034e2ffa00dc01b26c2001400d8379006200045ff401b806e011c00080330062013c00d804108c6303460482171806305423e809c8083006c2eb8046803700040188037008e00cc02680410036303410b8c03182e3da404c401b800200bc0198a89003603cc519878a809b00040188037008e3924045808f181a30046018c17182a1fc40a84037800200c40028393008e01345ff8001071a00dc294404d930e011e000817f26c20004018803300ca018c02d804702fe0134231807680c700040bf9361000200c402389e300d6013c026806300e2019c25781510109019e0008031006601d4033817e808f00141c980010062007e5f282431841001600080330062011c0208005003e12340d38c0d1822085c34b809f00d21dec60a858b0d9a291c928854d180e079c4878c16813f00040188033034e304434b8217181a010460185f3182a162c3668a47096a49442b18c16803f00140008031008e0104019801f181a3044607821717c61a5c04f8c150b161b345238a49068249444bc8c1703ce0b0c6038c030ada224c60286e31801027e0008031003e00cc0238217182200144238be3181e00bc027816902860d040dc891d182e12cc270910b1ef2229c437910e803f069c002c0010062011c02080330d6e007c6068c1100b2302460782170d2e027c0348c150b161b349438a8918ae02bc09b8037180204bc0024069800200c40198091045e01a45ff409f800200c40198217181230340278c0308fa17cc60a809da50e315c057887d180102662fb8c14803f4d8400f408798e62fbc3718c32803f011c00f8001005e14a200fc463000200c4019805b009a010400f8077806200cc03a869700d6278c2fb807080b701d435b85ff0c1a090c5fa401f8002007c2c2807700b5011e54c8087008e000401980310d6e4d846068c11182a016460486970b1602647248c0106ce1e1413a8c050d1a12940788a3b180e03d43d484bb025a0d641ab846905321032043ca99000200c40438c03008e305460686b700b2302472484a11802054404cc5d7182d021e02381a708c6021c047c49b000200cc0bc408b806206646224087800200c403589e30b16007a042cc3304862f9a03acc7504862fda033c499000200c4035804d13b61e2c98181710efe019a035cbf3048631c2033c69700e212bc018806b18f22fbc631858b0f5a29f40ff848513360c94033406b848601ac2c58bfa80e300c40ab8c7a80d7090c3b94067806600c4035824318f601fc631886f00cd01ae5fe8bed05d6019e1cd8a5e808f011c3a780470bae018e000846302fd01365f482431889011e54c8047000201344c3805b8b0a00cc0bf80f313b60a543c5404d930e007e00f804c808f016c2d68046803f0004018817f00c6090c079801f1841018e000803101e6007c5f2405b9c9200c4000805b00c61b5c2c3833080c7018c1218c710b0e1fca031cbf30b0e2fc202dc0011c9201940198031009a0df449181c3011a086460b8f69033e3de2027c02f001a3012026c00100ca00cc018817f009a090c3f9807f262e027c3668a4724a2276c0af404d800205fc032803300622ff45fb8bf117de1a6430986cd148e49444ed805a8003000483f8002801f070478585871e01000e00782370005003e00081ab009a0004035800f008a3672007c06b009a013c6cf89ed0002003c1c68da506ea35cc6d382c3154a257c00186790b16184403886cc809f013403589ed0002003c1c68da506ea35cc6d382c3154624ec3d6835f093201149818d9d0efe162c400404d8002003c1ba8385071a000c23189db0f16013c71f81710b0a1684121804d262e19e4031806700ea3c6c77e8f0f0c2e15e203ad3170cf2053c3668a4724a2158c70940679e423c6477181271e25018e7448e7d1d1e049c743404d9c7e118c001800f06be00041c2837513b606d424e804f0b0a090c98b85a108ca) (q (ReplayFast.packedGroup 6 0x2412988fd001a003c019400d8776002412980570026240c003822b01da0032009c009000e094c03f800911fa003c004804f000e23f40378d1b0b8a08dc6d0400f80de18d445a87fb032e222c3b38303046900260078009024a00ca007c01311fa0eec00486e9001e18d40c1810f08a21da42678052802738fc004400f840a15f424d824d1d224a1c54484c700950026092800707760024481800f047a372a007c00707760024481805704561d84006c2431a8100261dd800700ae08ac00482850189002600383bb1e0e015c1158147000e0eec47e8e891e3612bc46480611d62396c16f87610b4e276c0da80f31a363b7c232802d0ec628fc706400791fa001c4aa800f120a23fc004800d000e4d84009400f8012003c0068011000e4d8401540119a8e240c68f400d879a001e00680070022005c47f8009003209040048007001a004400b88ff034e21d200ccbfd047632dc25b8117199d005e004800f001a001c0d380828023001c25c8117002200340048f7c801b001c47e800d002e188c0078009034e23fc0268237199d005e00388fd0c46003c0048011002b333411b8d5a8023069c003400d87fa001e003800f00121adc02c800d120a23fc00b824108c60682006c9e30482091468f4007801e002400389051206090c11e80d508c6351a003c00911fa001c00688ff00224ca4009c1bd015900466fe8006801b001c00780091a3e37f401540078d961b0c364800f001223f400682371a3e23fc69081ab046e341c0be821f0d6e176c35883eb000e004467c81390426215c22484951a3216c400987a911e61454432846d030222443db8a2b026e0f240e88e171a29004e2248ce71a3e0d8c0be801301ae005413483c9072d005668c811d1a2a13ac00a8019240a101489940198b621f1c56487a7117e1c8c43283df030204dc3814015918e2b249064013895a09ea008c23707d6004405984511981004611b8d070736339c256821f0d6205f41008d1900221ea44798865030228c44b189651bc60ccc1fc40118bb6120c683839b19ce347c1b182df0bd2004432085a1209a44dc123801301ae047a008cd190d6e001c1b182df1a2a0464515866e801b1b2c361800f0012003445580e71ae606ac2538ca903fe035435b85db090e0b7c1f58007016a03643c289af135a24f44ad82110ab604dc32c80a30c0a04041cc88910151003600888ff001a118c747400d802223fc00681ab01f20e14709400d801e004447f800d0012118c02a803d0f6634841cd848701d60432008c00f1dc6004407c83851c2100460078e8d094e002468f800d11fa397c16f846301d606d479086ed08ca232451f8763008d003e0078263002201440174011828e003c42385a711fa00240078263036e101c7be8395089a1da41278829006a1d0402e80350e3609f400892b4801f23f4007801d001217a435b81230aca0054017802700b1005600788fd003a4c5422488570ed600241dd801f004a240c0a780390aca048c35b86cb046e061400385db06b6367c6c780b509d6169c2f490c72402477c00a80190026228c9b5912f2406464c0bd82c4804b090c00e803118f608dc02f80ac803f169c00488fd001e4c5400f89031a32007468b803117de215c224876b1a2a13ac2c380390246341c02f8ca902fa0874897401f801e00241dd8d21075608f402480ac801f003c48183bb001223f4365824504862ff42d38ccf07261144289400f804a003c00488fd147e119435b81b500b1003e1dd80410b5a051c3b3850d004a1adc00481690fae23f43658059001e3efc7dd910700521e741278cc10482007a014c5e90d6e17fc3778697006231c45f78c7b158631546398c33010e16c44bb802914521f7427789db0f1614ec631817109160602020c5e90d6e009432185ff001205a4365800f0b4e4412007c403001e066a012c0250c7623f434586a71f1221542ee878d0cca1e5c51f846b0cd6157a012c125004a16b43b3809510c100962d3802511fa051c020809307261144039876902aa00b2020c14f00121bbc1dd85e9002a38342d8805b1baa010c0208e0a80b70034054404386b63be47558f031d064a146fe88c905be1d8c76c4029828600a2020c14309d600a60e286e2804b00242d381471982043c039802d056a00a200ac22f0121003e09e81411a31002647e8041001e18b425a80570012361461688ff185d002647e8e910082003c3168c570d262a4c53580af09364d1425a877f004a48bc0218837076a188c372844f1536247c03e835f093a13fc004804d0402018c032805b0e260052032cdeb11fe37a2031cdf911fe37da02dc2011c421a5c00a88ff1c4e377c7178e0705be04642d8817d0e0900566ee8e05002a38ea026cd5b11fe3572007c041001e04bc63f8188801f010447e8e910efe093441e8c7f245e4a1c54480af026e1b94097876109fe22ac11e86ed008e3d3c007814f0099010601f8041047a013e47e828506e6072c02b85f307263082020c1cb11fa0dcc02b828500f2089a012c8fd254a009447e86c50082230411e88aa8083230447e8e910efe093441e849b0082009436281a118fe086c9438a890dda3d3c05781370dca13fc007814f008e01362d885d106b6288c27582c0808f3c4c47f8f14808331fc02b403d807a3b8a012c8fd0d8a0094200810318fe) (ReplayFast.packedGroup 4 0x80f0016001c000800309921adc01d801100b1000e0018001001a083435b800900b1000600380008007000c003800f1f220012007c0030022001c01b80048007004400181a7000e000435b8009826601ea001c0030022001c35b8d1f000200145f78059030a33e40098d07125a346c2ba8ce70ac62a8c4dc800f19aa008406b800880271adc003800102c1000e00380010006004400c8d20801b001c01d4009801a0732001c463025e002400386b700060162008c0070035003e00380450009002600384df0009001e00488fd1b0a0024003800f006618b435b81a700f5003e004800711fa2a6c00981290022003c0268237199e23fc00a4013a68a4a1c05e811100450046004800704c621ea003c009000e003c00888fd1b0a17aa008c00f0012001c1318f91036e015c608803f03b5003e00488a9000e003c25a82a70119003e1fe8008801b1a3c05b853d0a0e025a004c00f0022002412281a1001e00444818905001a0024121823d1a8e15f445540118012003c00981a10312090463f80108027003400780090026004471f80168023004447f8d20802f08dc45540138b920032007c00d001e0fac019400f801a23f496184650112003c39f836a801f003447e81ab01b50036004800709d204bc23180c48013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42992 : (runProg 6 (evenMask 217) (s42992,get4 s42992 0) p42992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h72 h80 h98 h99 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s42992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2864,Z6434,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3632,(R Z7741 u98 98),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1392,Z4922,Z1392,Z1392⟩,⟨(R u99 Z2230 99),(R Z5356 u20 20),(R u99 Z2230 99),(R u99 Z2230 99)⟩⟩,⟨⟨(R u72 Z174 72),(R u124 Z3030 124),Z6799,(R u72 Z174 72)⟩,⟨Z953,Z3847,Z953,Z953⟩,⟨(R u29 Z1503 29),Z5016,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z5527,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3273,(R Z7253 u98 98),(R u103 Z345 103)⟩,⟨Z1120,Z4167,Z1120,Z1120⟩,⟨(R u99 Z1799 99),Z5122,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2517 113),Z5713,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z534,Z3460,Z7560,Z534⟩,⟨(R u72 Z1237 72),Z4447,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5234,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2738,(R Z6062 u98 98),Z2738,Z2738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2886,Z6491,(R u65 Z29 65)⟩,⟨(R u16 Z729 16),Z3710,Z7800,(R u16 Z729 16)⟩,⟨Z1419,(R Z4941 u20 20),Z1419,Z1419⟩,⟨(R Z2266 u60 60),(R Z5383 u20 20),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),(R u124 Z3085 124),(R Z6843 u98 98),(R u1 Z206 1)⟩,⟨Z983,Z3883,Z983,Z983⟩,⟨(R u29 Z1555 29),Z5058,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5577,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R u124 Z3307 124),Z7339,(R (R u72 Z404 72) u80 80)⟩,⟨Z1147,Z4211,Z1147,Z1147⟩,⟨Z1838,Z5147,Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z5749,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z557,Z3503,Z7611,Z557⟩,⟨(R u93 Z1286 93),Z4531,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u72 Z2063 72) 103),Z5262,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u126 Z2777 126),Z6142,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2968 u60 60) u62 62),(R Z6558 u98 98),(R u65 Z64 65)⟩,⟨(R u16 Z790 16),Z3738,Z7848,(R u16 Z790 16)⟩,⟨Z1451,Z4966,Z1451,Z1451⟩,⟨(R u124 Z2288 124),Z5424,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u72 Z277 72),(R u124 Z3101 124),Z6971,(R u72 Z277 72)⟩,⟨Z1028,Z4075,Z1028,Z1028⟩,⟨(R u93 Z1593 93),(R Z5077 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2450 16),Z5618,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z475,Z3351,Z7379,Z475⟩,⟨Z1175,(R Z4258 u20 20),Z1175,Z1175⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5182,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2614 113),Z5846,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z573,Z3547,(R Z7644 u98 98),Z573⟩,⟨Z1329,Z4618,Z1329,Z1329⟩,⟨Z2138,Z5293,Z2138,Z2138⟩,⟨(R u103 Z2821 103),Z6206,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z2990 126),Z6650,(R u65 Z125 65)⟩,⟨(R Z905 u20 20),Z3795,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1481 29),Z4990,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2315 109),Z5463,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3211,Z7127,(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1070 93),Z4119,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1657 u80 80),Z5101,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2492 49),Z5658,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z503,Z3390,(R Z7523 u98 98),Z503⟩,⟨Z1203,Z4334,Z1203,Z1203⟩,⟨Z1966,Z5212,Z1966,Z1966⟩,⟨Z2667,(R Z5990 u98 98),Z2667,Z2667⟩⟩,⟨⟨Z595,Z3585,(R Z7692 u98 98),Z595⟩,⟨Z1358,Z4719,Z1358,Z1358⟩,⟨Z2185,(R Z5327 u20 20),Z2185,Z2185⟩,⟨Z2847,Z6358,Z2847,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2868,Z6450,(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3639,(R Z7747 u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1400,Z4926,Z1400,Z1400⟩,⟨Z2238,(R Z5363 u20 20),Z2238,Z2238⟩⟩,⟨⟨(R u72 Z179 72),(R u124 Z3034 124),Z6817,(R u72 Z179 72)⟩,⟨(R Z959 u20 20),Z3852,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1527 93),Z5024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z5536,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z383 72),(R u126 Z3292 126),Z7271,(R u72 Z383 72)⟩,⟨Z1133,Z4174,Z1133,Z1133⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5128,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2523 49),Z5720,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z541,Z3470,Z7573,Z541⟩,⟨(R u72 Z1241 72),Z4470,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2042,Z5242,Z2042,Z2042⟩,⟨Z2757,Z6082,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2891,Z6506,(R u1 Z36 1)⟩,⟨(R Z771 u80 80),Z3716,Z7811,(R Z771 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4946 u20 20),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 Z2271 124),(R Z5397 u20 20),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z3089 124),Z6860,(R u65 Z227 65)⟩,⟨Z988,Z4050,Z988,Z988⟩,⟨(R u29 Z1565 29),Z5062,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z5593,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z429,Z3318,Z7348,Z429⟩,⟨Z1155,Z4218,Z1155,Z1155⟩,⟨(R u99 Z1852 99),Z5156,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2576 49),Z5782,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z561,Z3528,Z7623,Z561⟩,⟨Z1304,Z4538,Z1304,Z1304⟩,⟨(R u72 Z2069 72),Z5268,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2787,Z6170,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u126 (R u124 Z2973 124) 126),(R Z6566 u98 98),(R Z87 u98 98)⟩,⟨(R u16 (R Z799 u8 8) 16),Z3759,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u124 Z1455 124),Z4970,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2300 45),Z5436,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u72 Z286 72),(R u45 (R u29 Z3121 29) 45),(R Z6994 u98 98),(R u72 Z286 72)⟩,⟨Z1032,Z4082,Z1032,Z1032⟩,⟨Z1606,(R Z5082 u20 20),Z1606,Z1606⟩,⟨(R u16 Z2454 16),Z5632,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z486,Z3357,Z7390,Z486⟩,⟨Z1183,(R Z4271 u20 20),Z1183,Z1183⟩,⟨Z1931,(R Z5193 u20 20),Z1931,Z1931⟩,⟨Z2628,Z5907,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z577 16),Z3566,(R Z7651 u98 98),(R u16 Z577 16)⟩,⟨Z1335,Z4655,Z1335,Z1335⟩,⟨Z2152,Z5299,Z2152,Z2152⟩,⟨Z2828,Z6238,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3012,Z6662,(R u99 (R u65 Z129 65) 99)⟩,⟨Z921,Z3811,Z921,Z921⟩,⟨(R u93 Z1486 93),Z4997,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z5474,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3234,Z7163,(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1083 93),Z4130,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5105,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z5667,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z508,Z3420,Z7539,Z508⟩,⟨(R (R Z1222 u8 8) u20 20),Z4354,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1974,Z5217,Z1974,Z1974⟩,⟨(R u124 Z2672 124),Z6010,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z605,Z3591,Z7707,Z605⟩,⟨Z1368,Z4907,Z1368,Z1368⟩,⟨Z2189,(R Z5336 u20 20),Z2189,Z2189⟩,⟨Z2851,Z6378,Z2851,Z2851⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2874,Z6466,(R u65 Z19 65)⟩,⟨Z696,Z3674,(R Z7753 u98 98),Z696⟩,⟨Z1408,Z4931,Z1408,Z1408⟩,⟨Z2246,(R Z5369 u20 20),Z2246,Z2246⟩⟩,⟨⟨Z183,Z3044,Z6824,Z183⟩,⟨Z969,Z3857,Z969,Z969⟩,⟨(R u93 Z1531 93),Z5041,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z5546,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z391 72),Z3299,Z7308,(R u72 Z391 72)⟩,⟨Z1138,(R Z4190 u20 20),Z1138,Z1138⟩,⟨Z1830,Z5134,Z1830,Z1830⟩,⟨(R u49 Z2528 49),Z5733,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z545,Z3489,Z7587,Z545⟩,⟨Z1245,Z4487,Z1245,Z1245⟩,⟨(R (R Z2053 u8 8) u39 39),Z5248,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2764,Z6098,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2921 113),Z6531,(R u1 Z40 1)⟩,⟨Z776,Z3724,Z7826,Z776⟩,⟨Z1442,Z4953,Z1442,Z1442⟩,⟨(R u124 Z2276 124),(R Z5403 u20 20),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z257,(R u124 Z3093 124),Z6868,Z257⟩,⟨Z1019,(R Z4058 u20 20),Z1019,Z1019⟩,⟨(R u29 Z1569 29),Z5067,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5602,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3324,(R Z7357 u98 98),(R u65 Z446 65)⟩,⟨Z1165,Z4231,Z1165,Z1165⟩,⟨Z1862,Z5161,Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z5802,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z565,Z3534,Z7629,Z565⟩,⟨Z1315,Z4554,Z1315,Z1315⟩,⟨(R u45 Z2084 45),Z5273,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2811 u39 39),Z6186,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z2979 126),Z6610,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3763,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1459 124),Z4975,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2304 45),Z5444,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z290,(R u126 Z3198 126),Z7029,Z290⟩,⟨Z1036,Z4095,Z1036,Z1036⟩,⟨(R u16 Z1625 16),Z5088,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2482,Z5639,Z2482,Z2482⟩⟩,⟨⟨Z492,Z3375,Z7493,Z492⟩,⟨Z1193,(R Z4290 u20 20),Z1193,Z1193⟩,⟨Z1940,(R Z5197 u20 20),Z1940,Z1940⟩,⟨(R (R Z2652 u20 20) u60 60),Z5962,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z581,Z3572,Z7669,Z581⟩,⟨Z1347,Z4675,Z1347,Z1347⟩,⟨Z2159,Z5309,Z2159,Z2159⟩,⟨(R u103 Z2832 103),(R Z6254 u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3019,Z6682,(R (R Z162 u8 8) u20 20)⟩,⟨Z927,Z3822,Z927,Z927⟩,⟨(R u93 Z1491 93),Z5003,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5499,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u72 Z334 72),Z3246,Z7219,(R u72 Z334 72)⟩,⟨Z1107,Z4138,Z1107,Z1107⟩,⟨Z1733,Z5110,Z1733,Z1733⟩,⟨(R u49 Z2505 49),Z5675,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z512,Z3428,Z7543,Z512⟩,⟨Z1228,Z4386,Z1228,Z1228⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5223,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2681,Z6030,Z2681,Z2681⟩⟩,⟨⟨(R Z612 u80 80),Z3596,Z7713,(R Z612 u80 80)⟩,⟨Z1380,Z4911,Z1380,Z1380⟩,⟨Z2212,(R Z5345 u20 20),Z2212,Z2212⟩,⟨Z2855,Z6398,Z2855,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2880,Z6482,(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z3691,(R Z7763 u98 98),(R Z719 u80 80)⟩,⟨Z1412,(R Z4937 u20 20),Z1412,Z1412⟩,⟨Z2255,(R Z5376 u20 20),Z2255,Z2255⟩⟩,⟨⟨Z187,(R u124 Z3081 124),Z6834,Z187⟩,⟨Z979,Z3875,Z979,Z979⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5047,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2385 45),Z5554,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u126 (R u124 Z3303 124) 126),Z7331,(R (R u72 Z400 72) u80 80)⟩,⟨Z1143,Z4202,Z1143,Z1143⟩,⟨Z1834,Z5141,Z1834,Z1834⟩,⟨(R u49 Z2532 49),Z5739,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z550,Z3496,(R Z7596 u98 98),Z550⟩,⟨Z1254,Z4510,Z1254,Z1254⟩,⟨(R u103 Z2058 103),Z5257,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2772,Z6122,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2934 113),(R Z6542 u98 98),(R u1 Z44 1)⟩,⟨(R u16 Z783 16),Z3732,Z7835,(R u16 Z783 16)⟩,⟨(R u124 Z1446 124),Z4960,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2283,(R Z5411 u20 20),Z2283,Z2283⟩⟩,⟨⟨(R Z269 u8 8),(R u124 Z3097 124),Z6878,(R Z269 u8 8)⟩,⟨Z1023,Z4066,Z1023,Z1023⟩,⟨(R u93 Z1583 93),(R Z5073 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2442 16),Z5608,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z465,Z3333,Z7372,Z465⟩,⟨Z1171,Z4239,Z1171,Z1171⟩,⟨Z1871,Z5174,Z1871,Z1871⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5810,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z569,Z3540,Z7639,Z569⟩,⟨Z1322,Z4599,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z5280,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,(R Z6194 u98 98),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z2986 124),Z6630,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3773,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1473 29),Z4982,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2309 45),Z5457,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z314,(R u126 (R Z3206 u125 125) 126),Z7087,Z314⟩,⟨Z1040,Z4106,Z1040,Z1040⟩,⟨(R Z1653 u80 80),Z5095,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2486 u80 80),Z5653,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z499,Z3382,Z7507,Z499⟩,⟨Z1198,(R Z4311 u20 20),Z1198,Z1198⟩,⟨Z1947,(R Z5203 u20 20),Z1947,Z1947⟩,⟨Z2660,Z5982,Z2660,Z2660⟩⟩,⟨⟨Z585,Z3578,Z7680,Z585⟩,⟨Z1354,Z4695,Z1354,Z1354⟩,⟨Z2175,(R Z5318 u20 20),Z2175,Z2175⟩,⟨Z2842,Z6274,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z3024 u60 60),Z6747,(R (R Z166 u8 8) u20 20)⟩,⟨Z932,Z3829,Z932,Z932⟩,⟨(R (R u93 Z1499 93) u125 125),Z5008,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2333 45),Z5514,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u103 Z341 103),(R Z3261 u125 125),Z7237,(R u103 Z341 103)⟩,⟨Z1116,Z4147,Z1116,Z1116⟩,⟨Z1737,Z5116,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z5708,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z524,Z3452,Z7548,Z524⟩,⟨(R u72 Z1233 72),Z4418,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5228,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u113 Z2714 113),Z6046,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3617,Z7725,(R Z616 u80 80)⟩,⟨Z1386,Z4916,Z1386,Z1386⟩,⟨(R u99 Z2220 99),(R Z5351 u20 20),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2859,Z6418,Z2859,Z2859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2865,Z6438,(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z3633,(R Z7742 u98 98),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1394,Z4923,Z1394,Z1394⟩,⟨(R u99 Z2232 99),(R Z5358 u20 20),(R u99 Z2232 99),(R u99 Z2232 99)⟩⟩,⟨⟨Z175,(R u124 Z3031 124),Z6801,Z175⟩,⟨Z954,Z3848,Z954,Z954⟩,⟨(R u29 Z1505 29),Z5017,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5532,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3274,(R Z7256 u98 98),(R u103 Z346 103)⟩,⟨Z1121,Z4169,Z1121,Z1121⟩,⟨(R u99 Z1800 99),Z5123,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2519 113),Z5716,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z536,Z3462,Z7563,Z536⟩,⟨Z1238,Z4450,Z1238,Z1238⟩,⟨(R u103 Z2027 103),Z5236,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2747,Z6070,Z2747,Z2747⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2888,(R Z6494 u98 98),(R u65 Z31 65)⟩,⟨(R u16 Z732 16),Z3712,Z7802,(R u16 Z732 16)⟩,⟨Z1425,(R Z4942 u20 20),Z1425,Z1425⟩,⟨(R Z2267 u60 60),(R Z5385 u20 20),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),(R u124 Z3086 124),(R Z6845 u98 98),(R u1 Z207 1)⟩,⟨Z984,Z3884,Z984,Z984⟩,⟨(R u29 Z1556 29),Z5059,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5580,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R u124 Z3308 124),Z7340,(R (R u72 Z405 72) u80 80)⟩,⟨Z1148,Z4213,Z1148,Z1148⟩,⟨(R u99 Z1849 99),Z5148,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2555 113),Z5756,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z558,Z3505,Z7613,Z558⟩,⟨(R u93 Z1287 93),Z4533,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2064 103),Z5263,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u126 Z2778 126),Z6146,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z2969 u60 60) u62 62),(R Z6561 u98 98),(R u65 Z66 65)⟩,⟨(R u16 Z793 16),Z3739,Z7850,(R u16 Z793 16)⟩,⟨(R u124 Z1452 124),Z4967,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2290,Z5426,Z2290,Z2290⟩⟩,⟨⟨Z281,(R u124 Z3102 124),Z6981,Z281⟩,⟨Z1029,Z4077,Z1029,Z1029⟩,⟨(R u93 Z1594 93),(R Z5078 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2451 16),Z5619,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z478,Z3352,Z7382,Z478⟩,⟨Z1179,(R Z4262 u20 20),Z1179,Z1179⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5183,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5853,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z574,Z3550,(R Z7645 u98 98),Z574⟩,⟨Z1330,Z4619,Z1330,Z1330⟩,⟨Z2145,Z5294,Z2145,Z2145⟩,⟨Z2822,Z6210,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z2991 126),Z6651,(R u65 Z126 65)⟩,⟨(R Z906 u20 20),Z3797,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1483 29),Z4991,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z5464,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3216,(R Z7136 u98 98),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1076 93),Z4122,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1658 u80 80),Z5102,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2493 49),Z5659,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z504,Z3403,(R Z7526 u98 98),Z504⟩,⟨Z1205,Z4343,Z1205,Z1205⟩,⟨(R Z1971 u98 98),Z5213,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u124 Z2668 124),Z5998,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z599,Z3586,(R Z7693 u98 98),Z599⟩,⟨Z1359,Z4904,Z1359,Z1359⟩,⟨(R Z2186 u98 98),(R Z5330 u20 20),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2848,(R Z6362 u98 98),Z2848,Z2848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2869,Z6451,(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3641,(R Z7749 u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,Z4927,Z1404,Z1404⟩,⟨Z2242,(R Z5364 u20 20),Z2242,Z2242⟩⟩,⟨⟨(R u72 Z180 72),(R u124 Z3035 124),(R Z6819 u98 98),(R u72 Z180 72)⟩,⟨(R Z960 u20 20),Z3854,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1528 93),Z5028,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5537,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u72 Z385 72),(R u126 Z3294 126),Z7277,(R u72 Z385 72)⟩,⟨Z1134,Z4175,Z1134,Z1134⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5129,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2524 49),Z5721,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z542,Z3471,Z7574,Z542⟩,⟨Z1242,Z4471,Z1242,Z1242⟩,⟨Z2044,Z5243,Z2044,Z2044⟩,⟨(R Z2759 u62 62),Z6086,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2892,Z6510,(R u1 Z37 1)⟩,⟨(R Z772 u80 80),Z3718,Z7816,(R Z772 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4947 u20 20),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2272,(R Z5398 u20 20),Z2272,Z2272⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z3090 124),Z6862,(R u65 Z232 65)⟩,⟨Z1016,Z4051,Z1016,Z1016⟩,⟨(R u29 Z1566 29),Z5063,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5598,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3319,Z7349,(R u65 Z434 65)⟩,⟨Z1158,Z4219,Z1158,Z1158⟩,⟨(R u99 Z1853 99),Z5158,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2577 49),Z5797,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z562,Z3530,Z7624,Z562⟩,⟨Z1307,Z4539,Z1307,Z1307⟩,⟨(R u72 Z2072 72),Z5270,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2792,Z6178,Z2792,Z2792⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z2975 124),Z6602,Z88⟩,⟨(R u16 (R Z802 u8 8) 16),Z3760,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1456,Z4972,Z1456,Z1456⟩,⟨(R u45 Z2301 45),Z5438,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u72 Z287 72),(R u45 (R u29 Z3124 29) 45),Z7009,(R u72 Z287 72)⟩,⟨Z1033,Z4083,Z1033,Z1033⟩,⟨(R u16 Z1616 16),(R Z5083 u20 20),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u16 Z2455 16),Z5634,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z488,Z3359,Z7391,Z488⟩,⟨Z1187,(R Z4274 u20 20),Z1187,Z1187⟩,⟨Z1935,(R Z5194 u20 20),Z1935,Z1935⟩,⟨(R Z2649 u60 60),Z5935,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u16 Z578 16),Z3568,Z7660,(R u16 Z578 16)⟩,⟨Z1342,Z4659,Z1342,Z1342⟩,⟨Z2156,Z5302,Z2156,Z2156⟩,⟨(R u103 Z2829 103),Z6242,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3016,Z6674,(R u99 (R u65 Z130 65) 99)⟩,⟨Z922,Z3813,Z922,Z922⟩,⟨(R u93 Z1487 93),Z4998,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z5476,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z331 72),Z3235,Z7165,(R u72 Z331 72)⟩,⟨Z1091,Z4131,Z1091,Z1091⟩,⟨Z1723,Z5106,Z1723,Z1723⟩,⟨(R u49 Z2497 49),Z5671,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z509,Z3422,Z7540,Z509⟩,⟨(R (R Z1224 u8 8) u20 20),Z4366,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z1975 u98 98),Z5218,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2673,Z6014,Z2673,Z2673⟩⟩,⟨⟨Z606,Z3593,Z7708,Z606⟩,⟨Z1369,Z4908,Z1369,Z1369⟩,⟨Z2199,(R Z5339 u20 20),Z2199,Z2199⟩,⟨Z2852,Z6382,Z2852,Z2852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2875,Z6470,(R u65 Z20 65)⟩,⟨Z714,Z3675,(R Z7760 u98 98),Z714⟩,⟨Z1409,Z4932,Z1409,Z1409⟩,⟨Z2247,(R Z5372 u20 20),Z2247,Z2247⟩⟩,⟨⟨(R u72 Z184 72),Z3051,Z6828,(R u72 Z184 72)⟩,⟨Z970,Z3861,Z970,Z970⟩,⟨(R u93 Z1532 93),Z5042,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5547,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u72 Z392 72),Z3300,Z7312,(R u72 Z392 72)⟩,⟨Z1140,Z4194,Z1140,Z1140⟩,⟨Z1831,Z5137,Z1831,Z1831⟩,⟨(R u49 Z2529 49),Z5734,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z546,Z3491,(R Z7589 u98 98),Z546⟩,⟨(R u72 Z1246 72),Z4494,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5249,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u126 Z2768 126),Z6106,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2927 113),(R Z6537 u98 98),(R u1 Z41 1)⟩,⟨(R u16 Z778 16),Z3726,Z7827,(R u16 Z778 16)⟩,⟨(R u124 Z1443 124),Z4955,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2277,(R Z5404 u20 20),Z2277,Z2277⟩⟩,⟨⟨Z266,(R u124 Z3094 124),Z6875,Z266⟩,⟨Z1020,(R Z4059 u20 20),Z1020,Z1020⟩,⟨(R u93 Z1580 93),Z5068,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5603,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3325,(R Z7358 u98 98),(R u65 Z447 65)⟩,⟨Z1167,Z4234,Z1167,Z1167⟩,⟨Z1863,Z5164,Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z5803,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3536,Z7631,(R u16 Z566 16)⟩,⟨Z1316,Z4570,Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z5276,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2812 u39 39),Z6187,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 (R u124 Z2983 124) 126),Z6614,(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3764,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1460,Z4978,Z1460,Z1460⟩,⟨(R u45 Z2305 45),Z5449,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z293,(R u126 Z3201 126),Z7030,Z293⟩,⟨Z1037,Z4099,Z1037,Z1037⟩,⟨(R u16 Z1626 16),Z5090,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2483 u80 80),Z5643,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z496,Z3376,Z7496,Z496⟩,⟨Z1195,(R Z4294 u20 20),Z1195,Z1195⟩,⟨Z1943,(R Z5198 u20 20),Z1943,Z1943⟩,⟨(R (R Z2653 u20 20) u60 60),Z5966,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z582 16),Z3574,Z7672,(R u16 Z582 16)⟩,⟨Z1348,Z4679,Z1348,Z1348⟩,⟨Z2160,(R Z5313 u20 20),Z2160,Z2160⟩,⟨(R u103 Z2833 103),(R Z6255 u98 98),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3020 u60 60),Z6683,(R Z163 u8 8)⟩,⟨Z928,Z3823,Z928,Z928⟩,⟨(R u93 Z1493 93),Z5005,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5502,Z2329,Z2329⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z3258 u125 125),Z7227,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1108,Z4143,Z1108,Z1108⟩,⟨Z1734,Z5111,Z1734,Z1734⟩,⟨(R u113 Z2506 113),Z5693,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z518,Z3430,Z7544,Z518⟩,⟨Z1229,Z4402,Z1229,Z1229⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5224,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u49 Z2682 49),Z6034,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3613,Z7714,(R Z613 u80 80)⟩,⟨Z1381,Z4912,Z1381,Z1381⟩,⟨(R Z2214 u35 35),(R Z5346 u20 20),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2856,Z6402,Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2882,Z6485,(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z3696,(R Z7765 u98 98),(R Z720 u80 80)⟩,⟨Z1413,(R Z4938 u20 20),Z1413,Z1413⟩,⟨Z2257,(R Z5377 u20 20),Z2257,Z2257⟩⟩,⟨⟨Z191,(R u124 Z3082 124),Z6835,Z191⟩,⟨Z980,Z3880,Z980,Z980⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5050,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2386 45),Z5566,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u126 Z3304 126),Z7332,(R (R u72 Z401 72) u80 80)⟩,⟨Z1144,Z4206,Z1144,Z1144⟩,⟨Z1835,Z5142,Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z5742,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z551,Z3498,Z7605,Z551⟩,⟨(R u29 Z1255 29),Z4514,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2059 103),Z5258,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2773,(R Z6130 u98 98),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2942 u125 125),(R Z6546 u98 98),(R u1 Z45 1)⟩,⟨(R u16 Z784 16),Z3733,Z7844,(R u16 Z784 16)⟩,⟨Z1447,Z4961,Z1447,Z1447⟩,⟨(R u124 Z2284 124),(R Z5414 u20 20),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R Z270 u8 8),(R u124 Z3098 124),Z6880,(R Z270 u8 8)⟩,⟨Z1024,Z4067,Z1024,Z1024⟩,⟨(R u93 Z1590 93),(R Z5074 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2444 16),Z5611,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z469,Z3335,Z7374,Z469⟩,⟨Z1172,Z4250,Z1172,Z1172⟩,⟨(R u45 Z1879 45),Z5177,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2605 113),Z5838,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3542,Z7640,(R u16 Z570 16)⟩,⟨Z1323,Z4602,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5281,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2818,Z6201,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z2987 124),Z6634,(R u65 Z116 65)⟩,⟨Z883,Z3774,Z883,Z883⟩,⟨(R u29 Z1474 29),Z4984,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),Z5458,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z321 u8 8),(R u126 (R Z3207 u125 125) 126),Z7094,(R Z321 u8 8)⟩,⟨Z1041,Z4107,Z1041,Z1041⟩,⟨Z1654,Z5096,Z1654,Z1654⟩,⟨(R Z2487 u80 80),Z5654,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z500,Z3384,Z7511,Z500⟩,⟨Z1199,Z4314,Z1199,Z1199⟩,⟨Z1948,(R Z5204 u20 20),Z1948,Z1948⟩,⟨Z2661,Z5986,Z2661,Z2661⟩⟩,⟨⟨Z589,Z3579,Z7683,Z589⟩,⟨Z1355,Z4706,Z1355,Z1355⟩,⟨Z2178,(R Z5322 u20 20),Z2178,Z2178⟩,⟨Z2844,Z6278,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R u124 Z3026 124),Z6778,(R (R Z167 u8 8) u20 20)⟩,⟨Z933,Z3830,Z933,Z933⟩,⟨Z1500,Z5011,Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z5516,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3263 u125 125),(R Z7238 u98 98),(R u103 Z342 103)⟩,⟨Z1117,Z4151,Z1117,Z1117⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5118,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2512 113),Z5710,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z528,Z3454,Z7551,Z528⟩,⟨Z1234,Z4422,Z1234,Z1234⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5229,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u113 Z2720 113),Z6050,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3618,Z7726,(R Z617 u80 80)⟩,⟨Z1388,Z4917,Z1388,Z1388⟩,⟨(R u99 Z2223 99),(R Z5352 u20 20),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2860,Z6422,Z2860,Z2860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2866,Z6442,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3635,(R Z7744 u98 98),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1395,Z4924,Z1395,Z1395⟩,⟨(R u99 Z2233 99),(R Z5359 u20 20),(R u99 Z2233 99),(R u99 Z2233 99)⟩⟩,⟨⟨Z176,(R u124 Z3032 124),Z6802,Z176⟩,⟨(R Z957 u20 20),Z3849,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1506 29),Z5022,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5533,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u72 Z380 72),Z3284,Z7265,(R u72 Z380 72)⟩,⟨Z1131,Z4170,Z1131,Z1131⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5126,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5718,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z537,Z3465,Z7567,Z537⟩,⟨(R u72 Z1239 72),Z4451,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2030,Z5237,Z2030,Z2030⟩,⟨Z2750,Z6074,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z2889,(R Z6495 u98 98),(R (R u65 Z34 65) u97 97)⟩,⟨Z741,Z3713,Z7809,Z741⟩,⟨(R Z1434 u20 20),(R Z4943 u20 20),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2268 u60 60),(R Z5386 u20 20),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z3087 124),(R Z6847 u98 98),(R u65 Z221 65)⟩,⟨Z985,Z3885,Z985,Z985⟩,⟨(R u29 Z1557 29),Z5060,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5589,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z406,(R u124 Z3309 124),Z7342,Z406⟩,⟨Z1149,Z4214,Z1149,Z1149⟩,⟨(R u99 Z1850 99),Z5150,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2557 113),Z5769,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z559,Z3506,Z7614,Z559⟩,⟨(R u93 Z1292 93),Z4534,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z5264,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u126 Z2780 126),Z6150,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2970 u60 60),(R Z6562 u98 98),(R u65 Z67 65)⟩,⟨(R u16 Z796 16),Z3756,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1453,Z4968,Z1453,Z1453⟩,⟨(R u45 Z2298 45),Z5432,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u72 Z284 72),(R u124 Z3103 124),Z6991,(R u72 Z284 72)⟩,⟨Z1030,Z4078,Z1030,Z1030⟩,⟨(R u93 Z1595 93),(R Z5079 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2452,Z5620,Z2452,Z2452⟩⟩,⟨⟨Z483,Z3353,Z7388,Z483⟩,⟨Z1180,(R Z4266 u20 20),Z1180,Z1180⟩,⟨Z1924,Z5186,Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z5859,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z575,Z3563,(R Z7647 u98 98),Z575⟩,⟨Z1332,Z4651,Z1332,Z1332⟩,⟨Z2150,Z5297,Z2150,Z2150⟩,⟨(R u103 Z2823 103),Z6214,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z2999,Z6654,(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z907 u20 20),Z3799,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1484 93),Z4992,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z5466,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u72 Z328 72),Z3232,Z7151,(R u72 Z328 72)⟩,⟨(R u93 Z1077 93),Z4123,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5103,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),Z5662,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z506,Z3405,(R Z7527 u98 98),Z506⟩,⟨Z1210,Z4350,Z1210,Z1210⟩,⟨(R Z1972 u98 98),Z5215,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u124 Z2669 124),Z6002,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z600,Z3587,(R Z7696 u98 98),Z600⟩,⟨Z1360,(R Z4905 u20 20),Z1360,Z1360⟩,⟨(R Z2187 u98 98),(R Z5333 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2849,Z6370,Z2849,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2872,(R Z6454 u98 98),(R u1 Z15 1)⟩,⟨Z671,Z3671,(R Z7750 u98 98),Z671⟩,⟨Z1406,Z4928,Z1406,Z1406⟩,⟨Z2243,(R Z5366 u20 20),Z2243,Z2243⟩⟩,⟨⟨Z181,Z3038,Z6821,Z181⟩,⟨Z967,Z3855,Z967,Z967⟩,⟨(R u93 Z1529 93),Z5037,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z5538,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z386 72),(R u124 Z3295 124),Z7285,(R u72 Z386 72)⟩,⟨Z1135,Z4186,Z1135,Z1135⟩,⟨Z1818,Z5131,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z5724,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z543,Z3472,Z7576,Z543⟩,⟨(R u72 Z1243 72),Z4474,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2047,Z5246,Z2047,Z2047⟩,⟨(R u126 Z2762 126),Z6090,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2893,Z6514,(R u1 Z38 1)⟩,⟨(R Z773 u80 80),Z3719,Z7824,(R Z773 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z4948 u20 20),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2274 124),(R Z5399 u20 20),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z244,(R u124 Z3091 124),Z6864,Z244⟩,⟨Z1017,Z4054,Z1017,Z1017⟩,⟨(R u29 Z1567 29),Z5064,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z5599,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3320,Z7352,(R u65 Z440 65)⟩,⟨Z1160,Z4226,Z1160,Z1160⟩,⟨(R u99 Z1854 99),Z5159,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2579 49),Z5798,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z563,Z3531,Z7625,Z563⟩,⟨Z1309,Z4550,Z1309,Z1309⟩,⟨(R u72 Z2075 72),Z5271,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2796,Z6182,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z2976 124),Z6603,(R u1 Z89 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z3761,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u124 Z1457 124),Z4973,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2302 45),Z5439,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u72 Z288 72),(R u45 (R u29 Z3125 29) 45),Z7017,(R u72 Z288 72)⟩,⟨Z1034,Z4087,Z1034,Z1034⟩,⟨(R u16 Z1623 16),(R Z5084 u20 20),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2456,Z5637,Z2456,Z2456⟩⟩,⟨⟨Z489,Z3372,Z7394,Z489⟩,⟨Z1190,(R Z4278 u20 20),Z1190,Z1190⟩,⟨Z1936,(R Z5195 u20 20),Z1936,Z1936⟩,⟨(R (R Z2650 u20 20) u60 60),Z5954,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z579,Z3569,Z7666,Z579⟩,⟨Z1343,Z4670,Z1343,Z1343⟩,⟨Z2157,Z5303,Z2157,Z2157⟩,⟨(R u103 Z2830 103),Z6246,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨Z141,Z3017,Z6678,Z141⟩,⟨Z923,Z3816,Z923,Z923⟩,⟨(R u93 Z1489 93),Z5001,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z5494,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3237,Z7171,(R u72 Z332 72)⟩,⟨Z1095,Z4134,Z1095,Z1095⟩,⟨Z1725,Z5108,Z1725,Z1725⟩,⟨(R u49 Z2499 49),Z5673,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z510,Z3424,Z7541,Z510⟩,⟨(R (R Z1226 u8 8) u20 20),Z4378,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z1976 u98 98),Z5221,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u124 Z2674 124),Z6018,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z607,Z3594,Z7709,Z607⟩,⟨Z1370,Z4909,Z1370,Z1370⟩,⟨(R Z2210 u35 35),(R Z5340 u20 20),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2853,Z6386,Z2853,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2878,Z6474,(R u65 Z21 65)⟩,⟨Z715,Z3677,(R Z7761 u98 98),Z715⟩,⟨Z1410,Z4933,Z1410,Z1410⟩,⟨Z2249,(R Z5373 u20 20),Z2249,Z2249⟩⟩,⟨⟨(R u72 Z185 72),(R u124 Z3079 124),(R Z6829 u98 98),(R u72 Z185 72)⟩,⟨Z971,Z3866,Z971,Z971⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5043,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2382,Z5552,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z395 72),(R u126 (R u124 Z3301 124) 126),Z7315,(R u72 Z395 72)⟩,⟨Z1141,Z4198,Z1141,Z1141⟩,⟨Z1832,Z5138,Z1832,Z1832⟩,⟨(R u49 Z2530 49),Z5737,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z547,Z3493,(R Z7592 u98 98),Z547⟩,⟨(R u72 Z1247 72),Z4495,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2056 u8 8),Z5253,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u126 Z2769 126),Z6114,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u113 Z2928 113),(R Z6538 u98 98),(R u1 Z42 1)⟩,⟨(R u16 Z780 16),Z3729,Z7829,(R u16 Z780 16)⟩,⟨Z1444,Z4956,Z1444,Z1444⟩,⟨(R u124 Z2278 124),(R Z5407 u20 20),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z267,(R u124 Z3095 124),Z6876,Z267⟩,⟨Z1021,Z4062,Z1021,Z1021⟩,⟨(R u93 Z1581 93),Z5069,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z5604,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z455,Z3326,(R Z7361 u98 98),Z455⟩,⟨Z1169,Z4235,Z1169,Z1169⟩,⟨Z1864,Z5172,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z5806,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z567,Z3538,Z7635,Z567⟩,⟨Z1318,Z4587,Z1318,Z1318⟩,⟨(R u109 Z2115 109),Z5278,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2815,Z6190,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 (R u124 Z2984 124) 126),Z6625,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3765,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),Z4980,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z5454,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z298,(R u126 Z3204 126),Z7045,Z298⟩,⟨Z1038,Z4102,Z1038,Z1038⟩,⟨Z1628,Z5091,Z1628,Z1628⟩,⟨(R Z2484 u80 80),Z5646,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z497,Z3378,Z7500,Z497⟩,⟨Z1196,(R Z4298 u20 20),Z1196,Z1196⟩,⟨Z1945,(R Z5201 u20 20),Z1945,Z1945⟩,⟨(R (R Z2654 u20 20) u60 60),Z5974,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z583 16),Z3575,Z7678,(R u16 Z583 16)⟩,⟨Z1349,Z4691,Z1349,Z1349⟩,⟨Z2161,(R Z5316 u20 20),Z2161,Z2161⟩,⟨Z2835,Z6262,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z3022 u60 60),(R Z6721 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z930,Z3825,Z930,Z930⟩,⟨(R u93 Z1494 93),Z5006,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z5505,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z3259 u125 125),(R Z7228 u98 98),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1111,Z4145,Z1111,Z1111⟩,⟨Z1735,Z5114,Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z5698,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z519,Z3439,Z7545,Z519⟩,⟨(R u72 Z1230 72),Z4403,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5225,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u113 Z2708 113),Z6035,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3614,Z7717,(R Z614 u80 80)⟩,⟨Z1382,Z4914,Z1382,Z1382⟩,⟨(R Z2215 u35 35),(R Z5347 u20 20),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2857,Z6407,Z2857,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2884,Z6486,(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z3707,(R Z7767 u98 98),(R Z721 u80 80)⟩,⟨Z1414,(R Z4939 u20 20),Z1414,Z1414⟩,⟨Z2260,(R Z5378 u20 20),Z2260,Z2260⟩⟩,⟨⟨Z194,(R u124 Z3083 124),Z6838,Z194⟩,⟨Z981,Z3881,Z981,Z981⟩,⟨Z1553,Z5053,Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z5567,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u72 Z402 72),(R u126 Z3305 126),Z7336,(R u72 Z402 72)⟩,⟨Z1145,Z4209,Z1145,Z1145⟩,⟨Z1836,Z5143,Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z5743,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z555,Z3500,Z7607,Z555⟩,⟨(R u29 Z1261 29),Z4519,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 (R u72 Z2060 72) 103),Z5259,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u126 Z2774 126),(R Z6131 u98 98),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2946,(R Z6550 u98 98),(R u65 Z62 65)⟩,⟨(R u16 Z787 16),Z3735,Z7846,(R u16 Z787 16)⟩,⟨(R u124 Z1448 124),Z4962,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2286,Z5420,Z2286,Z2286⟩⟩,⟨⟨(R u72 Z275 72),(R u124 Z3099 124),Z6882,(R u72 Z275 72)⟩,⟨Z1025,Z4070,Z1025,Z1025⟩,⟨(R u93 Z1591 93),(R Z5075 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2445 16),Z5612,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z471,Z3337,Z7376,Z471⟩,⟨Z1173,Z4251,Z1173,Z1173⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5178,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2612 113),Z5842,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3545,Z7641,(R u16 Z571 16)⟩,⟨Z1327,Z4603,Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z5284,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u103 Z2819 103),Z6202,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z2988 124),Z6638,(R u65 Z117 65)⟩,⟨Z900,Z3793,Z900,Z900⟩,⟨(R u29 Z1475 29),Z4986,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z5459,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R u126 (R Z3208 u125 125) 126),Z7116,(R (R Z322 u8 8) u39 39)⟩,⟨Z1042,Z4117,Z1042,Z1042⟩,⟨(R Z1655 u80 80),Z5097,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z5656,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z501,Z3385,Z7514,Z501⟩,⟨Z1200,Z4318,Z1200,Z1200⟩,⟨Z1949,(R Z5207 u20 20),Z1949,Z1949⟩,⟨(R u124 Z2663 124),Z5987,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z593,Z3581,Z7686,Z593⟩,⟨Z1356,Z4707,Z1356,Z1356⟩,⟨(R Z2183 u98 98),(R Z5323 u20 20),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2845,Z6350,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R u124 Z3028 124),(R Z6796 u98 98),(R u72 Z172 72)⟩,⟨Z934,Z3842,Z934,Z934⟩,⟨(R u29 Z1501 29),Z5012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z5521,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z343,Z3264,Z7240,Z343⟩,⟨Z1118,Z4155,Z1118,Z1118⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5120,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2514 113),Z5711,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z531,Z3455,Z7557,Z531⟩,⟨(R u72 Z1235 72),Z4442,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5230,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2731 u125 125),Z6054,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z618,Z3619,Z7729,Z618⟩,⟨Z1389,Z4920,Z1389,Z1389⟩,⟨(R u99 Z2224 99),(R Z5353 u20 20),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2861,Z6426,Z2861,Z2861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2867,Z6446,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z3637,(R Z7745 u98 98),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1396,Z4925,Z1396,Z1396⟩,⟨(R u99 Z2235 99),(R Z5362 u20 20),(R u99 Z2235 99),(R u99 Z2235 99)⟩⟩,⟨⟨(R u72 Z178 72),(R u124 Z3033 124),Z6805,(R u72 Z178 72)⟩,⟨(R Z958 u20 20),Z3850,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1508 29),Z5023,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z5535,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z382 72),(R u126 (R u124 Z3291 124) 126),Z7266,(R u72 Z382 72)⟩,⟨Z1132,Z4171,Z1132,Z1132⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5127,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2522,Z5719,Z2522,Z2522⟩⟩,⟨⟨Z539,Z3467,Z7570,Z539⟩,⟨Z1240,Z4466,Z1240,Z1240⟩,⟨Z2041,Z5238,Z2041,Z2041⟩,⟨(R Z2756 u62 62),Z6078,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨Z35,Z2890,Z6502,Z35⟩,⟨Z750,Z3715,Z7810,Z750⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4945 u20 20),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2270,(R Z5389 u20 20),Z2270,Z2270⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z3088 124),Z6856,(R u65 Z226 65)⟩,⟨Z986,Z3886,Z986,Z986⟩,⟨(R u29 Z1564 29),Z5061,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z5591,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3317,(R Z7343 u98 98),(R u1 Z408 1)⟩,⟨Z1154,Z4215,Z1154,Z1154⟩,⟨(R u99 Z1851 99),Z5152,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2575,Z5779,Z2575,Z2575⟩⟩,⟨⟨Z560,Z3527,Z7617,Z560⟩,⟨(R u93 Z1293 93),Z4535,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u72 Z2066 72) 103),Z5267,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2783,Z6154,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2972 u60 60) u62 62),(R Z6565 u98 98),(R u65 Z69 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z3758,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u124 Z1454 124),Z4969,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2299 45),Z5434,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u72 Z285 72),(R u124 Z3104 124),(R Z6993 u98 98),(R u72 Z285 72)⟩,⟨Z1031,Z4079,Z1031,Z1031⟩,⟨Z1604,(R Z5081 u20 20),Z1604,Z1604⟩,⟨(R u16 Z2453 16),Z5624,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z485,Z3355,Z7389,Z485⟩,⟨Z1181,(R Z4270 u20 20),Z1181,Z1181⟩,⟨Z1925,Z5189,Z1925,Z1925⟩,⟨(R u113 (R u99 Z2617 99) 113),Z5865,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3564,(R Z7648 u98 98),(R u16 Z576 16)⟩,⟨Z1333,Z4654,Z1333,Z1333⟩,⟨Z2151,Z5298,Z2151,Z2151⟩,⟨(R u103 Z2827 103),Z6218,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3011,Z6658,(R u65 Z128 65)⟩,⟨Z920,Z3800,Z920,Z920⟩,⟨(R u93 Z1485 93),Z4993,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z5468,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3233,Z7157,(R u72 Z329 72)⟩,⟨(R u93 Z1082 93),(R Z4126 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z5663,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z507,Z3413,(R Z7530 u98 98),Z507⟩,⟨Z1216,Z4351,Z1216,Z1216⟩,⟨(R Z1973 u98 98),Z5216,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u124 Z2671 124),Z6006,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z601,Z3589,Z7705,Z601⟩,⟨Z1362,Z4906,Z1362,Z1362⟩,⟨(R Z2188 u98 98),(R Z5335 u20 20),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2850,Z6374,Z2850,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2873,Z6462,(R u1 Z18 1)⟩,⟨(R u16 Z682 16),Z3672,(R Z7751 u98 98),(R u16 Z682 16)⟩,⟨Z1407,Z4930,Z1407,Z1407⟩,⟨Z2244,(R Z5368 u20 20),Z2244,Z2244⟩⟩,⟨⟨Z182,Z3043,Z6822,Z182⟩,⟨Z968,Z3856,Z968,Z968⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5038,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5541,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u72 Z389 72),(R u124 Z3297 124),Z7292,(R u72 Z389 72)⟩,⟨Z1137,Z4187,Z1137,Z1137⟩,⟨Z1829,Z5133,Z1829,Z1829⟩,⟨(R u49 Z2526 49),Z5732,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z544,Z3488,Z7577,Z544⟩,⟨(R u72 Z1244 72),Z4479,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5247,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2763,Z6094,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u49 Z2895 49),Z6518,(R u1 Z39 1)⟩,⟨(R Z774 u80 80),Z3722,Z7825,(R Z774 u80 80)⟩,⟨Z1440,(R Z4951 u20 20),Z1440,Z1440⟩,⟨Z2275,(R Z5402 u20 20),Z2275,Z2275⟩⟩,⟨⟨Z247,(R u124 Z3092 124),Z6866,Z247⟩,⟨Z1018,Z4055,Z1018,Z1018⟩,⟨(R u29 Z1568 29),Z5066,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z5601,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3321,(R Z7354 u98 98),(R u65 Z441 65)⟩,⟨Z1161,Z4227,Z1161,Z1161⟩,⟨Z1861,Z5160,Z1861,Z1861⟩,⟨(R u49 Z2586 49),Z5801,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z564,Z3533,Z7626,Z564⟩,⟨Z1310,Z4551,Z1310,Z1310⟩,⟨(R u72 Z2076 72),Z5272,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R Z2810 u39 39),Z6185,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z2978 126),Z6606,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3762,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1458 124),Z4974,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2303 45),Z5443,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u72 Z289 72),(R u126 Z3195 126),Z7027,(R u72 Z289 72)⟩,⟨Z1035,Z4094,Z1035,Z1035⟩,⟨Z1624,(R Z5087 u20 20),Z1624,Z1624⟩,⟨Z2478,Z5638,Z2478,Z2478⟩⟩,⟨⟨Z491,Z3373,Z7396,Z491⟩,⟨Z1192,(R Z4287 u20 20),Z1192,Z1192⟩,⟨Z1937,(R Z5196 u20 20),Z1937,Z1937⟩,⟨(R Z2651 u20 20),Z5958,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z580,Z3570,Z7668,Z580⟩,⟨Z1344,Z4671,Z1344,Z1344⟩,⟨Z2158,Z5306,Z2158,Z2158⟩,⟨Z2831,Z6247,Z2831,Z2831⟩⟩⟩,⟨⟨⟨Z150,Z3018,Z6681,Z150⟩,⟨Z926,Z3818,Z926,Z926⟩,⟨(R u93 Z1490 93),Z5002,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5498,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3242,Z7207,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1101,Z4135,Z1101,Z1101⟩,⟨Z1729,Z5109,Z1729,Z1729⟩,⟨(R u49 Z2503 49),Z5674,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z511,Z3427,Z7542,Z511⟩,⟨(R (R Z1227 u8 8) u20 20),Z4382,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5222,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2677,Z6026,Z2677,Z2677⟩⟩,⟨⟨Z611,Z3595,Z7711,Z611⟩,⟨Z1375,Z4910,Z1375,Z1375⟩,⟨(R Z2211 u35 35),(R Z5341 u20 20),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2854,Z6390,Z2854,Z2854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2879,Z6478,(R u65 Z22 65)⟩,⟨(R Z718 u80 80),Z3679,(R Z7762 u98 98),(R Z718 u80 80)⟩,⟨Z1411,Z4936,Z1411,Z1411⟩,⟨Z2253,(R Z5375 u20 20),Z2253,Z2253⟩⟩,⟨⟨(R u72 Z186 72),(R u124 Z3080 124),Z6831,(R u72 Z186 72)⟩,⟨Z972,Z3868,Z972,Z972⟩,⟨(R u93 Z1534 93),Z5046,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z5553,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u72 Z398 72),(R u126 (R u124 Z3302 124) 126),Z7319,(R u72 Z398 72)⟩,⟨Z1142,Z4199,Z1142,Z1142⟩,⟨Z1833,Z5139,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z5738,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z548,Z3495,(R Z7593 u98 98),Z548⟩,⟨Z1249,Z4498,Z1249,Z1249⟩,⟨(R u103 Z2057 103),Z5254,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z2771 126),Z6118,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2933 113),(R Z6541 u98 98),(R u1 Z43 1)⟩,⟨(R u16 Z781 16),Z3730,Z7831,(R u16 Z781 16)⟩,⟨Z1445,Z4957,Z1445,Z1445⟩,⟨(R u124 Z2282 124),(R Z5408 u20 20),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R Z268 u8 8),(R u124 Z3096 124),Z6877,(R Z268 u8 8)⟩,⟨Z1022,Z4063,Z1022,Z1022⟩,⟨(R u93 Z1582 93),Z5072,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z5607,Z2435,Z2435⟩⟩,⟨⟨Z459,Z3328,Z7370,Z459⟩,⟨Z1170,Z4238,Z1170,Z1170⟩,⟨(R Z1870 u98 98),Z5173,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2603 113),Z5807,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z568,Z3539,Z7638,Z568⟩,⟨Z1321,Z4595,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z5279,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2816 103),Z6191,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 (R u124 Z2985 124) 126),Z6629,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3767,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1470 29),Z4981,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2308 45),Z5455,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z300,(R u126 (R Z3205 u125 125) 126),Z7067,Z300⟩,⟨Z1039,Z4103,Z1039,Z1039⟩,⟨Z1641,Z5093,Z1641,Z1641⟩,⟨(R Z2485 u80 80),Z5649,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z498,Z3380,Z7504,Z498⟩,⟨Z1197,(R Z4310 u20 20),Z1197,Z1197⟩,⟨Z1946,(R Z5202 u20 20),Z1946,Z1946⟩,⟨(R u124 Z2659 124),Z5978,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 Z584 16),Z3577,Z7679,(R u16 Z584 16)⟩,⟨Z1353,Z4694,Z1353,Z1353⟩,⟨Z2162,(R Z5317 u20 20),Z2162,Z2162⟩,⟨Z2840,Z6270,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3023 u60 60),Z6724,(R Z165 u20 20)⟩,⟨Z931,Z3826,Z931,Z931⟩,⟨(R u93 Z1496 93),Z5007,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z5510,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z340,(R Z3260 u125 125),Z7230,Z340⟩,⟨Z1114,Z4146,Z1114,Z1114⟩,⟨Z1736,Z5115,Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z5701,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z522,Z3451,Z7547,Z522⟩,⟨Z1232,Z4406,Z1232,Z1232⟩,⟨(R u103 Z2013 103),Z5226,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2713 113),Z6038,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z615,Z3615,Z7723,Z615⟩,⟨Z1383,Z4915,Z1383,Z1383⟩,⟨(R u99 Z2217 99),(R Z5348 u20 20),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2858,(R Z6410 u98 98),Z2858,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2885,Z6490,(R u65 Z28 65)⟩,⟨Z724,Z3708,Z7798,Z724⟩,⟨Z1416,(R Z4940 u20 20),Z1416,Z1416⟩,⟨(R Z2265 u60 60),(R Z5381 u20 20),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3084 124),(R Z6840 u98 98),(R u1 Z195 1)⟩,⟨Z982,Z3882,Z982,Z982⟩,⟨(R u29 Z1554 29),(R Z5057 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z5572,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u126 Z3306 126),Z7338,(R (R u72 Z403 72) u80 80)⟩,⟨Z1146,Z4210,Z1146,Z1146⟩,⟨Z1837,Z5144,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z5746,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z556,Z3501,Z7609,Z556⟩,⟨(R u93 Z1281 93),Z4527,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2062 103),Z5261,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u126 Z2775 126),Z6138,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2967 u60 60) u62 62),(R Z6554 u98 98),(R u65 Z63 65)⟩,⟨(R u16 Z789 16),Z3737,Z7847,(R u16 Z789 16)⟩,⟨(R u124 Z1449 124),Z4965,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2287 124),Z5422,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u72 Z276 72),(R u124 Z3100 124),Z6951,(R u72 Z276 72)⟩,⟨Z1027,Z4074,Z1027,Z1027⟩,⟨(R u93 Z1592 93),(R Z5076 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2448 16),Z5616,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z472,Z3339,Z7378,Z472⟩,⟨Z1174,(R Z4254 u20 20),Z1174,Z1174⟩,⟨(R u109 Z1906 109),Z5179,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5843,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3546,Z7642,(R u16 Z572 16)⟩,⟨Z1328,Z4607,Z1328,Z1328⟩,⟨Z2136,Z5292,Z2136,Z2136⟩,⟨Z2820,Z6203,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R u126 Z2989 126),Z6649,(R u99 (R u65 Z118 65) 99)⟩,⟨Z901,Z3794,Z901,Z901⟩,⟨(R u29 Z1477 29),Z4987,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z5460,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R u126 (R Z3209 u125 125) 126),Z7117,(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1044 29),Z4118,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1656 u80 80),Z5098,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2491 49),Z5657,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z502,Z3386,Z7521,Z502⟩,⟨Z1201,Z4326,Z1201,Z1201⟩,⟨Z1950,Z5211,Z1950,Z1950⟩,⟨(R u124 Z2665 124),(R Z5989 u98 98),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z594,Z3582,(R Z7689 u98 98),Z594⟩,⟨Z1357,Z4718,Z1357,Z1357⟩,⟨(R Z2184 u98 98),(R Z5326 u20 20),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2846,Z6354,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R u124 Z3029 124),Z6798,(R u72 Z173 72)⟩,⟨Z936,Z3843,Z936,Z936⟩,⟨(R u29 Z1502 29),Z5014,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z5523,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3272,(R Z7250 u98 98),(R u103 Z344 103)⟩,⟨Z1119,Z4163,Z1119,Z1119⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5121,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2515 113),Z5712,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z533,Z3456,Z7559,Z533⟩,⟨Z1236,Z4443,Z1236,Z1236⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5231,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2734,Z6058,Z2734,Z2734⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3620,Z7731,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1391,(R Z4921 u20 20),Z1391,Z1391⟩,⟨(R u99 Z2229 99),(R Z5354 u20 20),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2862,Z6430,Z2862,Z2862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42992 ok42992)
