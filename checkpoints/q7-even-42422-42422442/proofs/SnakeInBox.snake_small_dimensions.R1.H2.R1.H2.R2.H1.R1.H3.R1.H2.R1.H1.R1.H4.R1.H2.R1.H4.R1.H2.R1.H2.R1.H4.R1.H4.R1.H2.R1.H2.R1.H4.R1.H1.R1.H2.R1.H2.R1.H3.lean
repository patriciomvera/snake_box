import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s24925 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783718705078321192) (lf 57349) (lf 57349)) (node (lf 134702859493557) (lf 9150593962542034059310) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728667) (lf 1044925280483049480) (lf 1728667) (lf 1728667)) (lf 140204310421687)) (node (node (lf 25840603750411) (lf 105564391079976) (lf 25840603750411) (lf 25840603750411)) (node (lf 1126003272882405530) (lf 91269867290632) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7315726437) (lf 8560027921910960783380) (lf 7315726437) (lf 7315726437)) (lf 9445872513900345000124)) (node (node (lf 1843393) (lf 13422461000) (lf 1843393) (lf 1843393)) (node (lf 15503909063) (lf 1130511268676403222) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 1153049059096592422) (lf 1925227) (lf 1925227)) (lf 3522845)) (node (node (lf 15637749925) (lf 9150449838557864919070) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 1098986071620747332) (lf 1728595) (lf 1728595)) (lf 1657386792527921232) (lf 3260777))) (node (node (node (lf 1204363) (lf 963869287243235380) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 7527136373262611120182) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353229) (lf 1062950674377408520) (lf 16980353229) (lf 16980353229)) (lf 66528440164409)) (node (node (lf 99516339626131) (lf 11543412780) (lf 99516339626131) (lf 99516339626131)) (node (lf 1040439) (lf 138004682096648) (lf 1040439) (lf 1040439)) (node (lf 15906676901) (lf 1153029266813255702) (lf 15906676901) (lf 15906676901)) (lf 141304358969537)) (node (node (lf 99517145063557) (lf 16643981396) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 137999715794980) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824868412175078228012) (lf 1153049060304551992) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3277113)) (node (node (lf 15906218155) (lf 7527091329569755938856) (lf 15906218155) (lf 15906218155)) (node (lf 103367511432038939215151126) (lf 138004547862608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577880243) (lf 3252619))) (node (node (node (lf 13221666949) (lf 95667980976156) (lf 13221666949) (lf 13221666949)) (node (lf 66524279136309) (lf 8855337980866691924032) (lf 66524279136309) (lf 66524279136309)) (node (lf 12986944728738600517712) (lf 140753863868424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303956283625)) (node (node (lf 100615985488019) (lf 136351119769646) (lf 100615985488019) (lf 100615985488019)) (node (lf 680003) (lf 138004547862540) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 7305793448880598712356) (lf 16577798375) (lf 16577798375)) (lf 3260675)) (node (node (lf 88859811120682653817520134) (lf 139654620758136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181279307) (lf 1062940781927301158) (lf 7181279307) (lf 7181279307)) (node (lf 8855504637150434525356) (lf 140750776565830) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211591)) (node (node (lf 16174669997) (lf 9298059825442386935848) (lf 16174669997) (lf 16174669997)) (node (lf 66526426882133) (lf 1099005862830047336) (lf 66526426882133) (lf 66526426882133)) (lf 136905641320629) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (node (lf 136901614297257) (lf 9150548940839411433544) (lf 136901614297257) (lf 136901614297257)) (node (lf 843811) (lf 140753326931980) (lf 843811) (lf 843811)) (lf 2089211)) (node (node (lf 1269899) (lf 112162400469046) (lf 1269899) (lf 1269899)) (node (lf 125907840311429) (lf 747682760227078164) (lf 125907840311429) (lf 125907840311429)) (node (lf 108807456308923179341512744) (lf 9076861023945032040484) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162383)) (node (node (lf 57727112241189) (lf 7084306415907579953182) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756131049668) (lf 1130533261190987832) (lf 129756131049668) (lf 129756131049668)) (node (lf 140203907735727) (lf 1153056759033544792) (lf 140203907735727) (lf 140203907735727)) (lf 3391835)) (node (node (lf 12148170899) (lf 7379562415175108132908) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570696) (lf 140754334679156) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 66528440148023) (lf 13422362691)))) (node (node (node (node (lf 286739) (lf 1116985077504344104) (lf 286739) (lf 286739)) (node (lf 134702322458773) (lf 8855301945472603127860) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 828753594659684360) (lf 1810525) (lf 1810525)) (lf 9372063017957968363734)) (node (node (lf 1215997190170861578) (lf 117659019165736) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12685058205) (lf 107762541953032) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 8560117993903508357140) (lf 7852630117) (lf 7852630117)) (lf 8523800687)) (node (node (lf 1351843) (lf 138551887888456) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 1044920335768289302) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1153055656166457382) (lf 15906726091) (lf 15906726091)) (lf 3260709)) (node (node (lf 11745468587) (lf 9371954882630858309662) (lf 11745468587) (lf 11745468587)) (node (lf 1089988771729391762) (lf 138001997496390) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16175194345) (lf 3244397))) (node (node (node (lf 1089541) (lf 918839888039215168) (lf 1089541) (lf 1089541)) (node (lf 135802102669463) (lf 8855337975369133785142) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338135) (lf 140750642249736) (lf 6510338135) (lf 6510338135)) (lf 66527500640313)) (node (node (lf 98966516703378) (lf 136350985551916) (lf 98966516703378) (lf 98966516703378)) (node (lf 1581121) (lf 138005219033096) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 6789149506826970382372) (lf 1892455) (lf 1892455)) (lf 141304224751841)) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 140748495478820) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 1153055657374416952) (lf 139104127639725) (lf 139104127639725)) (lf 3440961)) (node (node (lf 1062952877763674276) (lf 7527136365566029725736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311441649815) (lf 1044953871208480856) (lf 119311441649815) (lf 119311441649815)) (lf 66528306159669) (lf 3424633))) (node (node (node (lf 1006706695) (lf 109961632350236) (lf 1006706695) (lf 1006706695)) (node (lf 35737953542185) (lf 1080969471202066496) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457315920) (lf 90165322481676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 136905641238713)) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 85222083428366) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 891802891542118436) (lf 16040911047) (lf 16040911047)) (lf 3482023)) (node (node (lf 100616656707719) (lf 9371657643955939688476) (lf 100616656707719) (lf 100616656707719)) (node (lf 1925323) (lf 1098969578946330662) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 9076861042636729712710) (lf 1957999) (lf 1957999)) (lf 3342663)) (node (node (lf 1581231) (lf 9150503887250951602216) (lf 1581231) (lf 1581231)) (node (lf 66526963769429) (lf 140754334580840) (lf 66526963769429) (lf 66526963769429)) (lf 136905641205941) (lf 11275624488))) (node (node (node (lf 1188989884648439812) (lf 112160789856286) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1116994424628740264) (lf 8855401037858544992332) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1925349) (lf 140748628738062) (lf 1925349) (lf 1925349)) (lf 208915598835820)) (node (node (lf 12684861589) (lf 136351656640566) (lf 12684861589) (lf 12684861589)) (node (lf 1026930679425286276) (lf 972862741596012564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 1153056755543883812) (lf 136904835915977) (lf 136904835915977)) (lf 3293455)) (node (node (lf 31338833158153) (lf 9297915704756752678942) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845511) (lf 1130538758749208632) (lf 16040845511) (lf 16040845511)) (node (lf 17114718439) (lf 9076897092324469669996) (lf 17114718439) (lf 17114718439)) (lf 3408225)) (node (node (lf 16308920467) (lf 8855337969871575646252) (lf 16308920467) (lf 16308920467)) (node (lf 1558297154291384394) (lf 882786895388639240) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 113039213253971786519593014) (lf 688195)))) (node (node (node (node (lf 1138821) (lf 918828892922937388) (lf 1138821) (lf 1138821)) (node (lf 9002839869819446395028) (lf 9298059832039456702516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321693) (lf 1044926379994693640) (lf 6510321693) (lf 6510321693)) (lf 9372063017957162926262)) (node (node (lf 10134659219) (lf 138549740404776) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 16844980232) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 891794095449096212) (lf 7852564517) (lf 7852564517)) (lf 1153061709118619870)) (node (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1098963531296833558) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 9002893914660080746552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227943)) (node (node (lf 15772016811) (lf 7084324435803647606824) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 1130533262130511942) (lf 64327135043605) (lf 64327135043605)) (lf 17248952557) (lf 3342703))) (node (node (node (lf 4630585349) (lf 1135012667535679552) (lf 4630585349) (lf 4630585349)) (node (lf 828762948696850582) (lf 9150548930943806783542) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 17114603743) (lf 129749620490248) (lf 17114603743) (lf 17114603743)) (lf 136905775554793)) (node (node (lf 1237015) (lf 100067235512366) (lf 1237015) (lf 1237015)) (node (lf 17248559293) (lf 138001057775628) (lf 17248559293) (lf 17248559293)) (node (lf 7047274535) (lf 8707610890496253411364) (lf 7047274535) (lf 7047274535)) (lf 9482770506746634698944)) (node (node (lf 8412526040113757855906) (lf 131956428636256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119310502125765) (lf 882796796832153638) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091597) (lf 8560262135479863541828) (lf 139104396091597) (lf 139104396091597)) (lf 3547567)) (node (node (lf 11745452199) (lf 8855301938875533361192) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068487) (lf 1071975468972752984) (lf 135804653068487) (lf 135804653068487)) (lf 66528305913909) (lf 3391869))) (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (node (lf 11511056563710617616424) (lf 8855401031261475225664) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 17248821465) (lf 972878680487821324) (lf 17248821465) (lf 17248821465)) (lf 141303956054201)) (node (node (lf 963857191810515078) (lf 117659824472116) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115943860034904130) (lf 16844980238) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 1062939679261327396) (lf 15503777959) (lf 15503777959)) (lf 3211529)) (node (node (lf 6715398561535624495238) (lf 7896071240443822080028) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 140754334040102) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541573222) (lf 1108015258624950352) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3424597)) (node (node (lf 16174653609) (lf 8855401018067335692328) (lf 16174653609) (lf 16174653609)) (node (lf 12691900407449987481672) (lf 1108015261108060268) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 1135043461982863540) (lf 12080930868))) (node (node (node (lf 1188989886728839172) (lf 131951999451166) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1548459) (lf 10401972232) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 140751984590862) (lf 1990887) (lf 1990887)) (lf 141304224719085)) (node (node (lf 2080563215) (lf 112163071557696) (lf 2080563215) (lf 2080563215)) (node (lf 12027736542807803314182) (lf 1071941933398343700) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803273) (lf 8560118003799113007142) (lf 136905372803273) (lf 136905372803273)) (lf 3162391)) (node (node (lf 10920940896786378440740) (lf 8264925058224903012382) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15973728458) (lf 972885282054144068) (lf 15973728458) (lf 15973728458)) (lf 1974385) (lf 3514795)) (node (node (lf 64325255864357) (lf 8265105209906579554348) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 747680004065902600) (lf 2056413) (lf 2056413)) (lf 136905775538359) (lf 16643981379)))) (node (node (node (node (lf 1138823) (lf 819750800632234030) (lf 1138823) (lf 1138823)) (node (lf 31339772698647) (lf 1116991671688134708) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241755165) (lf 882806686598234120) (lf 6241755165) (lf 6241755165)) (lf 66528440393817)) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (node (lf 532511) (lf 138004279394312) (lf 532511) (lf 532511)) (node (lf 15638241477) (lf 738672807629848598) (lf 15638241477) (lf 15638241477)) (lf 141304359002353)) (node (node (lf 88255274414891845003001860) (lf 139651667968076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745223) (lf 140754333909014) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930637) (lf 140749837041720) (lf 68727060930637) (lf 68727060930637)) (lf 3457321)) (node (node (lf 164929764360204) (lf 7084333443002902364200) (lf 164929764360204) (lf 164929764360204)) (node (lf 48934106488855) (lf 140754334302278) (lf 48934106488855) (lf 48934106488855)) (lf 16577896691) (lf 3277173))) (node (node (node (lf 2483200005) (lf 117653516222499) (lf 2483200005) (lf 2483200005)) (node (lf 1107986125593821334) (lf 9150666024534118629430) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2089183) (lf 140753058463752) (lf 2089183) (lf 2089183)) (lf 141303956299993)) (node (node (lf 10256632915856606773254) (lf 11677630510) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2105537) (lf 16844980236) (lf 2105537) (lf 2105537)) (node (lf 7986798663) (lf 828752496758816804) (lf 7986798663) (lf 7986798663)) (lf 3187075)) (node (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (node (lf 118760746303684) (lf 972868789379727398) (lf 118760746303684) (lf 118760746303684)) (node (lf 130307497500845) (lf 9003074065242245660740) (lf 130307497500845) (lf 130307497500845)) (lf 3260741)) (node (node (lf 130853629149350) (lf 900812290088566824) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798002144061571222) (lf 140754334449752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 112434676557187077582258228) (lf 3506557))) (node (node (node (lf 4764917767) (lf 139648446742556) (lf 4764917767) (lf 4764917767)) (node (lf 106115288719541) (lf 9371954901322555981888) (lf 106115288719541) (lf 106115288719541)) (node (lf 827459) (lf 17180524556) (lf 827459) (lf 827459)) (lf 9445854497302812229816)) (node (node (lf 7896026205551422750854) (lf 138550545711156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681115943859833552900) (lf 129752774836238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500755017) (lf 140748494864420) (lf 66527500755017) (lf 66527500755017)) (lf 3326217)) (node (node (lf 8486322024707295297670) (lf 9298077833243826683932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 1130522266074546232) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 9076861052532334362712) (lf 16175194347) (lf 16175194347)) (lf 3211609)) (node (node (lf 1974441) (lf 8264925065921484406828) (lf 1974441) (lf 1974441)) (node (lf 1117015867454570696) (lf 1130537662861443182) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2023543) (lf 12886237248))) (node (node (node (lf 42334217805837) (lf 94569274638376) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466523) (lf 85222083428360) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 140753863868430) (lf 1925283) (lf 1925283)) (lf 141304224522429)) (node (node (lf 1581215) (lf 131954281152576) (lf 1581215) (lf 1581215)) (node (lf 15503794375) (lf 1130494776001740822) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 1153030367398641702) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326231)) (node (node (lf 12416524455) (lf 8264961087021922041886) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192781) (lf 1062957274601717828) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695761) (lf 3309923)) (node (node (lf 101716973740181) (lf 7896026214343152943150) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056415) (lf 747687700647411720) (lf 2056415) (lf 2056415)) (lf 136905775440087) (lf 864780749122306076))))) (node (node (node (node (node (lf 90117) (lf 819747502097350696) (lf 90117) (lf 90117)) (node (lf 101716973625493) (lf 9298167915131978907694) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 1062939679260966920) (lf 2056395) (lf 2056395)) (lf 140204310323415)) (node (node (lf 9961448981879698046982) (lf 109962437656616) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953559221) (lf 137999849668616) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1153011674492731412) (lf 7852597349) (lf 7852597349)) (lf 9445872513899808129212)) (node (node (lf 123158188507292) (lf 117661166649416) (lf 123158188507292) (lf 123158188507292)) (node (lf 14430036103) (lf 1130512368188047382) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 9076861025044543668262) (lf 7449976939) (lf 7449976939)) (lf 3178789)) (node (node (lf 128105521160357) (lf 9298023791147809767454) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839167571) (lf 1130537660042870852) (lf 5839167571) (lf 5839167571)) (lf 132507192107241) (lf 3309929))) (node (node (node (lf 1335435) (lf 963870386754863158) (lf 1335435) (lf 1335435)) (node (lf 101717107957911) (lf 7896071254737473241142) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832738461) (lf 1098979471933243400) (lf 14832738461) (lf 14832738461)) (lf 66528306077785)) (node (node (lf 99516339626117) (lf 117659287601196) (lf 99516339626117) (lf 99516339626117)) (node (lf 385055) (lf 134150821412872) (lf 385055) (lf 385055)) (node (lf 16443547845) (lf 140747555340310) (lf 16443547845) (lf 16443547845)) (lf 141304358904033)) (node (node (lf 125906229469349) (lf 16912449620) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 1044925283906158628) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 9076861034940148318264) (lf 139104396091627) (lf 139104396091627)) (lf 3309881)) (node (node (lf 12684992677) (lf 8264961092519480180776) (lf 12684992677) (lf 12684992677)) (node (lf 119311441748167) (lf 138004682096720) (lf 119311441748167) (lf 119311441748167)) (lf 16309182643) (lf 3277175))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (node (lf 35737953558569) (lf 9298059838636526469184) (lf 35737953558569) (lf 35737953558569)) (node (lf 12986944728738600517712) (lf 140753998102536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303956283609)) (node (node (lf 118208171532435) (lf 138550143057966) (lf 118208171532435) (lf 118208171532435)) (node (lf 1614019) (lf 134150821412876) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 882795692287361060) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 139654889193596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679563) (lf 1130533259983028262) (lf 1679563) (lf 1679563)) (node (lf 9298240007368015970476) (lf 8560262136579375169606) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3227975)) (node (node (lf 12953444521) (lf 9371846801737359360040) (lf 12953444521) (lf 12953444521)) (node (lf 53332287348809) (lf 1130537662458789992) (lf 53332287348809) (lf 53332287348809)) (lf 139104664576181) (lf 10940039198))) (node (node (node (lf 108862792450183) (lf 100066161770526) (lf 108862792450183) (lf 108862792450183)) (node (lf 136902151184565) (lf 9372026963314640552008) (lf 136902151184565) (lf 136902151184565)) (node (lf 942187) (lf 140747420631054) (lf 942187) (lf 942187)) (lf 2056435)) (node (node (lf 1286173) (lf 12214501430) (lf 1286173) (lf 1286173)) (node (lf 1026932878649893058) (lf 1130494775867523092) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108807751456828358694338600) (lf 1153051257985663012) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211535)) (node (node (lf 31338833174537) (lf 8264898036627138740254) (lf 31338833174537) (lf 31338833174537)) (node (lf 129757137707210) (lf 1071957876786708536) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194287) (lf 9076861061328427384936) (lf 16175194287) (lf 16175194287)) (lf 3539291)) (node (node (lf 16308936883) (lf 7896071249239915102252) (lf 16308936883) (lf 16308936883)) (node (lf 136354476007624) (lf 140754334695542) (lf 136354476007624) (lf 136354476007624)) (lf 69826975260759) (lf 13691543628)))) (node (node (node (node (lf 548883) (lf 1144006675268616232) (lf 548883) (lf 548883)) (node (lf 6936804533563976614036) (lf 7527172400960118521908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321749) (lf 891803990382395400) (lf 6510321749) (lf 6510321749)) (lf 9372063017957968363702)) (node (node (lf 1215997190170861574) (lf 123156577386536) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16980091061) (lf 138001863180296) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1153022669609173012) (lf 7315693637) (lf 7315693637)) (lf 141304358953199)) (node (node (lf 1368227) (lf 139651399532616) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 1130531059885998102) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 1153056755678101542) (lf 15906726059) (lf 15906726059)) (lf 3309861)) (node (node (lf 11611234443) (lf 9372026940224896368670) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610181) (lf 1130522267014070342) (lf 64327403610181) (lf 64327403610181)) (lf 17248952559) (lf 3211631))) (node (node (node (lf 872488965) (lf 1008911880586788928) (lf 872488965) (lf 872488965)) (node (lf 135801968418983) (lf 9371846809433940754486) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523620447) (lf 972886377069330440) (lf 8523620447) (lf 8523620447)) (lf 13872496543863466164280)) (node (node (lf 98966046916740) (lf 138550008840236) (lf 98966046916740) (lf 98966046916740)) (node (lf 21475369016) (lf 17181138952) (lf 21475369016) (lf 21475369016)) (node (lf 7449944167) (lf 747687703466000420) (lf 7449944167) (lf 7449944167)) (lf 9482770506747171700960)) (node (node (lf 125905692565637) (lf 136353804124246) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 140754334023716) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900154029) (lf 7969885260326791331908) (lf 130307900154029) (lf 130307900154029)) (lf 3473729)) (node (node (lf 1433647) (lf 864783493069537320) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 1130531064315183192) (lf 135804250415255) (lf 135804250415255)) (lf 68727597867093) (lf 3449251))) (node (node (node (lf 1543577607) (lf 112160655638556) (lf 1543577607) (lf 1543577607)) (node (lf 66524816023605) (lf 1116998268757901376) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401323098192) (lf 1062939679260966924) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 136905641107641)) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 138001057775630) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1153030367264423972) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 127005875314855) (lf 8855193845887406506012) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663115) (lf 1130537658029604902) (lf 1663115) (lf 1663115)) (node (lf 62129856929839) (lf 1153055658313941062) (lf 62129856929839) (lf 62129856929839)) (lf 3490125)) (node (node (lf 1974447) (lf 9371864816135868874792) (lf 1974447) (lf 1974447)) (node (lf 66526963769417) (lf 1071986464089030764) (lf 66526963769417) (lf 66526963769417)) (lf 139104664461493) (lf 11544059948))) (node (node (node (lf 9740205152082650513412) (lf 10603888670) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1116998273120780456) (lf 8855446073854818779212) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990885) (lf 140749836845070) (lf 1990885) (lf 1990885)) (lf 208915598835804)) (node (node (lf 14832345237) (lf 138550679928886) (lf 14832345237) (lf 14832345237)) (node (lf 1026932878448541828) (lf 1044920335634071572) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803301) (lf 7231952430489609371686) (lf 136905372803301) (lf 136905372803301)) (lf 3178773)) (node (node (lf 57728185999397) (lf 8855211861385427648542) (lf 57728185999397) (lf 57728185999397)) (node (lf 130856783528134) (lf 140754334187576) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 1153055660864077932) (lf 16040911023) (lf 16040911023)) (lf 3440993)) (node (node (lf 8929043885775664726162) (lf 8265060173910305767468) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827037) (lf 891794094777597960) (lf 1827037) (lf 1827037)) (lf 113038991888536552793096246) (lf 14362001475)))) (node (node (node (node (lf 1204357) (lf 963864889196724268) (lf 1204357) (lf 1204357)) (node (lf 9002857884217955877012) (lf 9371846808334429126708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369941) (lf 1062940778772611080) (lf 8389369941) (lf 8389369941)) (lf 9372058511608756486326)) (node (node (lf 14161191059) (lf 139649252048936) (lf 14161191059) (lf 14161191059)) (node (lf 9298023808193998979228) (lf 118757658394632) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778560549) (lf 8560262109091584475156) (lf 6778560549) (lf 6778560549)) (lf 1153061709118554334)) (node (node (lf 29140078370853) (lf 131955086458956) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 1130537656955863062) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 1153029269094957112) (lf 1941613) (lf 1941613)) (lf 3260711)) (node (node (lf 8633859947400709554314) (lf 7379472340983537303592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632852) (lf 1130534361642156102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248952553) (lf 3408241))) (node (node (node (lf 1409392645) (lf 963880284506996808) (lf 1409392645) (lf 1409392645)) (node (lf 1107986675685277862) (lf 9371909859828724056118) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827031) (lf 17180524552) (lf 1827031) (lf 1827031)) (lf 136905775554777)) (node (node (lf 30238650327059) (lf 105564793733166) (lf 30238650327059) (lf 30238650327059)) (node (lf 1581241) (lf 107762541953036) (lf 1581241) (lf 1581241)) (node (lf 7986864231) (lf 1153012775078117412) (lf 7986864231) (lf 7986864231)) (lf 9482770504547611443392)) (node (node (lf 8412490009117514285188) (lf 136354475212896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 1130511269750145062) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091565) (lf 9076770969544670511172) (lf 139104396091565) (lf 139104396091565)) (lf 3178821)) (node (node (lf 16040452267) (lf 9298023796645367906344) (lf 16040452267) (lf 16040452267)) (node (lf 122609976533143) (lf 1098997066737025112) (lf 122609976533143) (lf 122609976533143)) (lf 68727329169461) (lf 3416479))) (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (node (lf 11511308765289750364200) (lf 9150548936441364922432) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1153045214564942040) (lf 140749836845068) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 136904835801273)) (node (node (lf 963870386419851410) (lf 123157382692916) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97926090784102505085681668) (lf 118757658394638) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266164902) (lf 1071946878650286116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227913)) (node (node (lf 8486322024707362447522) (lf 8265006121918684200988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 1130511270958104632) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503521126143666995246) (lf 140753326932048) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3539285)) (node (node (lf 1581229) (lf 9371909852132142661672) (lf 1581229) (lf 1581229)) (node (lf 136904298930391) (lf 1130538762238869612) (lf 136904298930391) (lf 136904298930391)) (lf 1117027414004498612) (lf 12080144436))) (node (node (node (lf 1006739467) (lf 136350046027806) (lf 1006739467) (lf 1006739467)) (node (lf 1548443) (lf 16844423176) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 140753058463758) (lf 1892547) (lf 1892547)) (lf 141304224719069)) (node (node (lf 14966579351) (lf 12885590080) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 1098963531162615828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835670185) (lf 8707691956389057855526) (lf 136904835670185) (lf 136904835670185)) (lf 3227927)) (node (node (lf 11342766245) (lf 9371729702649489375262) (lf 11342766245) (lf 11342766245)) (node (lf 15973728454) (lf 1130522266879852612) (lf 15973728454) (lf 15973728454)) (lf 62129856946281) (lf 3539297)) (node (node (lf 64325255864341) (lf 8855446056262632734764) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 828744798566531080) (lf 1810587) (lf 1810587)) (lf 140204444672231) (lf 16912769148)))) (node (node (node (node (lf 1204359) (lf 918829992434565166) (lf 1204359) (lf 1204359)) (node (lf 65424767508519) (lf 8855401024664405458996) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369885) (lf 101160438923272) (lf 8389369885) (lf 8389369885)) (lf 66528440393785)) (node (node (lf 29139004465171) (lf 105564659515436) (lf 29139004465171) (lf 29139004465171)) (node (lf 1040449) (lf 129752774836232) (lf 1040449) (lf 1040449)) (node (lf 15638241445) (lf 6789149499130388987926) (lf 15638241445) (lf 15638241445)) (lf 141304359002337)) (node (node (lf 88255274414894044026257412) (lf 14362001492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964745) (lf 747687708499165220) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930605) (lf 8560262128882793775160) (lf 68727060930605) (lf 68727060930605)) (lf 3457325)) (node (node (lf 164933992292388) (lf 7379508369780556333096) (lf 164933992292388) (lf 164933992292388)) (node (lf 65426915254295) (lf 138003205521488) (lf 65426915254295) (lf 65426915254295)) (lf 16443662547) (lf 3309941))) (node (node (node (lf 4630683653) (lf 1135039058432458864) (lf 4630683653) (lf 4630683653)) (node (lf 1515577) (lf 9372026953419035902006) (lf 1515577) (lf 1515577)) (node (lf 1826975) (lf 1108015258624950280) (lf 1826975) (lf 1826975)) (lf 136905775456473)) (node (node (lf 10256777031044682629126) (lf 117659421818926) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 565315) (lf 127553751547916) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 8560118002699601379364) (lf 7986798631) (lf 7986798631)) (lf 3195139)) (node (node (lf 56628540203047) (lf 138554572243056) (lf 56628540203047) (lf 56628540203047)) (node (lf 127556839325892) (lf 1130522264866586662) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127393965) (lf 9076861041537218084932) (lf 139104127393965) (lf 139104127393965)) (lf 3293509)) (node (node (lf 11745468585) (lf 7896107275837910876200) (lf 11745468585) (lf 11745468585)) (node (lf 1777753) (lf 1062977065811017832) (lf 1777753) (lf 1777753)) (lf 112434528969722038816768052) (lf 3539325))) (node (node (node (lf 4765048839) (lf 92369580261406) (lf 4765048839) (lf 4765048839)) (node (lf 101717107974313) (lf 8855355999663247949896) (lf 101717107974313) (lf 101717107974313)) (node (lf 827427) (lf 140751984590860) (lf 827427) (lf 827427)) (lf 9187586568371679461560)) (node (node (lf 1286299) (lf 139650057355316) (lf 1286299) (lf 1286299)) (node (lf 125907840344261) (lf 134150821412878) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 8560262117887677497380) (lf 66528037642281) (lf 66528037642281)) (lf 3195149)) (node (node (lf 1384489) (lf 1008892084881096732) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 1044936279022436408) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735783) (lf 1153051261475323992) (lf 140203907735783) (lf 140203907735783)) (lf 3277145)) (node (node (lf 1974465) (lf 7379508371979579588652) (lf 1974465) (lf 1974465)) (node (lf 123159866687688) (lf 1108016360619688046) (lf 123159866687688) (lf 123159866687688)) (lf 69827109511283) (lf 12885450816))) (node (node (node (lf 9887652997285959254020) (lf 95668786282536) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2056371) (lf 85222217662472) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 140753998102542) (lf 1990819) (lf 1990819)) (lf 139104664527037)) (node (node (lf 1843359) (lf 136352327729216) (lf 1843359) (lf 1843359)) (node (lf 13490512007) (lf 828747553654112278) (lf 13490512007) (lf 13490512007)) (node (lf 9150634525732254580904) (lf 140748629082150) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391773)) (node (node (lf 15637749927) (lf 9150404802561591132190) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 1130533261996294212) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662171752) (lf 3342691)) (node (node (lf 134702322573461) (lf 9371765740242601426990) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 828752495148040200) (lf 1826971) (lf 1826971)) (lf 136905775440055) (lf 783715955963707422))))) (node (node (node (node (node (lf 155653) (lf 864783498371137576) (lf 155653) (lf 155653)) (node (lf 134702591025317) (lf 7379517383576880857140) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 1098968476816801800) (lf 1663131) (lf 1663131)) (lf 140204310323383)) (node (node (lf 1215988393071165446) (lf 112161460944936) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16980123837) (lf 101165472088072) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 6789149498030877360148) (lf 7047258181) (lf 7047258181)) (lf 9335178535360133824700)) (node (node (lf 303139) (lf 131954818023496) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 972862741730230294) (lf 15503777927) (lf 15503777927)) (node (lf 1630363545496281162) (lf 1153051258119880742) (lf 1630363545496281162) (lf 1630363545496281162)) (lf 3195173)) (node (node (lf 15637881001) (lf 963857187447930910) (lf 15637881001) (lf 15637881001)) (node (lf 16309215443) (lf 1107993270875504708) (lf 16309215443) (lf 16309215443)) (lf 16175194349) (lf 3342697))) (node (node (node (lf 1335443) (lf 963877534855512118) (lf 1335443) (lf 1335443)) (node (lf 101717107859607) (lf 8855301946572114755638) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 140749836845064) (lf 16980353181) (lf 16980353181)) (lf 66528306077753)) (node (node (lf 810733704834072708) (lf 123156845821996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1040431) (lf 138005084798984) (lf 1040431) (lf 1040431)) (node (lf 16443547813) (lf 1153040261929697302) (lf 16443547813) (lf 16443547813)) (lf 141304358904001)) (node (node (lf 125905424130181) (lf 17046683732) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745221) (lf 1062939682415673380) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873101) (lf 1153051259327840312) (lf 132507057873101) (lf 132507057873101)) (lf 3350935)) (node (node (lf 15906218149) (lf 8855256902879259574312) (lf 15906218149) (lf 15906218149)) (node (lf 122610110881991) (lf 138005084799056) (lf 122610110881991) (lf 122610110881991)) (lf 9224480056519836713138) (lf 3309943))) (node (node (node (lf 107763146588293) (lf 100066027552796) (lf 107763146588293) (lf 107763146588293)) (node (lf 66524816023607) (lf 7896125303430559924288) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585320401457348696) (lf 140747420631052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141303956283577)) (node (node (lf 118209782145171) (lf 139649654702126) (lf 118209782145171) (lf 118209782145171)) (node (lf 1630403) (lf 138005084798988) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 7969876235535350530084) (lf 15638257831) (lf 15638257831)) (lf 3326211)) (node (node (lf 100617059377319) (lf 6198817663272125448220) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772262603) (lf 1071947981182058534) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 1153040265150922822) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260743)) (node (node (lf 1433769) (lf 7896125290236420390952) (lf 1433769) (lf 1433769)) (node (lf 66526963769431) (lf 1108013062084804712) (lf 66526963769431) (lf 66526963769431)) (lf 139104933028069) (lf 10603749406))) (node (node (node (lf 40134925950983) (lf 105563719991326) (lf 40134925950983) (lf 40134925950983)) (node (lf 136901614280873) (lf 1080976068271833164) (lf 136901614280873) (lf 136901614280873)) (node (lf 106994141370981130044981282) (lf 90165322481678) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056427)) (node (node (lf 156136825397268) (lf 123157516910646) (lf 156136825397268) (lf 156136825397268)) (node (lf 918844288368394372) (lf 1130504671472320532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205487591464) (lf 1153052357497307172) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244303)) (node (node (lf 57728185999399) (lf 8855193846986918133790) (lf 57728185999399) (lf 57728185999399)) (node (lf 129757137707204) (lf 1130534360702631992) (lf 129757137707204) (lf 129757137707204)) (node (lf 17114718443) (lf 1153052362060709992) (lf 17114718443) (lf 17114718443)) (lf 3318163)) (node (node (lf 12282388627) (lf 8855301941074556616748) (lf 12282388627) (lf 12282388627)) (node (lf 778333) (lf 17179967496) (lf 778333) (lf 778333)) (lf 69826975031351) (lf 13690830915)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783720904101576748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857885867424759972) (lf 900818887158333492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321741) (lf 91264834125832) (lf 6510321741) (lf 6510321741)) (lf 9372063017957968232630)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 108862053597192) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 7305793440084505690132) (lf 7315693605) (lf 7315693605)) (lf 9445881521099734106334)) (node (node (lf 1400995) (lf 13690896460) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 1062934734277804054) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 7305793459875714990136) (lf 16040943819) (lf 16040943819)) (lf 3162407)) (node (node (lf 15772000427) (lf 9298275992726942973982) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 1130531063107223622) (lf 48933972254741) (lf 48933972254741)) (lf 141303419347177) (lf 3244399))) (node (node (node (lf 1409359877) (lf 1080969474624847936) (lf 1409359877) (lf 1409359877)) (node (lf 135801968418967) (lf 1080963973643927606) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 1098987168514752520) (lf 6510338079) (lf 6510338079)) (lf 13872496542763149099064)) (node (node (lf 810733704834072708) (lf 139649520484396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559225) (lf 17181925384) (lf 12953559225) (lf 12953559225)) (node (lf 7986815079) (lf 7969741127546529169444) (lf 7986815079) (lf 7986815079)) (lf 9482770506747171700928)) (node (node (lf 125906229436549) (lf 138552827412566) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 828753601303609382) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091621) (lf 1153030369411907652) (lf 139104396091621) (lf 139104396091621)) (lf 3506497)) (node (node (lf 3154436111) (lf 7896071247040891846696) (lf 3154436111) (lf 3154436111)) (node (lf 135804116164807) (lf 1062968269717995608) (lf 135804116164807) (lf 135804116164807)) (lf 68727597867061) (lf 3187075))) (node (node (node (lf 2617319431) (lf 10469670940) (lf 2617319431) (lf 2617319431)) (node (lf 66524279119913) (lf 1135012667535818816) (lf 66524279119913) (lf 66524279119913)) (node (lf 141302345474265) (lf 140748494503948) (lf 141302345474265) (lf 141302345474265)) (lf 141303956185305)) (node (node (lf 118209782145159) (lf 112162266251316) (lf 118209782145159) (lf 118209782145159)) (node (lf 46734412161093) (lf 107762541953038) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 972867685371740196) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 100617059360903) (lf 7084369465202851627036) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 1130538757541249062) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 140751984590928) (lf 62129856897071) (lf 62129856897071)) (lf 3244369)) (node (node (lf 12953428137) (lf 963862685006069800) (lf 12953428137) (lf 12953428137)) (node (lf 12691900403601495457864) (lf 1130534364192292972) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1135043461982863588) (lf 11678277678))) (node (node (node (lf 9740205152082650513412) (lf 117658348077086) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1116998273120764072) (lf 1117015860944044116) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1876131) (lf 140750642249742) (lf 1876131) (lf 1876131)) (lf 208915598770268)) (node (node (lf 990895282651873428) (lf 139650191573046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 1130531059751780372) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 828753596270444582) (lf 136904835899593) (lf 136904835899593)) (lf 3195157)) (node (node (lf 57727112224777) (lf 9150359766565317345310) (lf 57727112224777) (lf 57727112224777)) (node (lf 14899822790) (lf 1130512371275055172) (lf 14899822790) (lf 14899822790)) (node (lf 17114718383) (lf 1153056760375722092) (lf 17114718383) (lf 17114718383)) (lf 3473761)) (node (node (lf 1482805) (lf 1008900880974118956) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 81369229328392) (lf 1810643) (lf 1810643)) (lf 140204444672243) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 1080958479508570156) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424645268) (lf 8855355988668131672116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820701) (lf 1098969576328445960) (lf 6241820701) (lf 6241820701)) (lf 2039929)) (node (node (lf 12013723795) (lf 95669054717996) (lf 12013723795) (lf 12013723795)) (node (lf 532535) (lf 138003205521416) (lf 532535) (lf 532535)) (node (lf 15906709733) (lf 9076861015148939018260) (lf 15906709733) (lf 15906709733)) (lf 1148555360443678942)) (node (node (lf 29139809902597) (lf 136353133035596) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874311) (lf 1107970730551590934) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722712141) (lf 1153030368606601272) (lf 62129722712141) (lf 62129722712141)) (lf 3309863)) (node (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1130537660177088582) (lf 1761367) (lf 1761367)) (lf 1990771) (lf 3457393))) (node (node (node (lf 2483134469) (lf 1080976071694614604) (lf 2483134469) (lf 2483134469)) (node (lf 1107986675685277846) (lf 8855446061760190873654) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 17114587351) (lf 1044953867785797640) (lf 17114587351) (lf 17114587351)) (lf 136905775554745)) (node (node (lf 47830836371475) (lf 109962840309806) (lf 47830836371475) (lf 47830836371475)) (node (lf 17248559289) (lf 138001863180300) (lf 17248559289) (lf 17248559289)) (node (lf 7449927751) (lf 7231952429390097743908) (lf 7449927751) (lf 7449927751)) (lf 9482761497348356702400)) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906183) (lf 1130512369261789222) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590605) (lf 1153040265016705092) (lf 139104127590605) (lf 139104127590605)) (lf 3195205)) (node (node (lf 16040452263) (lf 9371810772940340330536) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 1130537661385048152) (lf 135804116066455) (lf 135804116066455)) (lf 112434676557187077582389332) (lf 3441021))) (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (node (lf 11511308769138242404392) (lf 9371909865326282195008) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 843877) (lf 972885277557686284) (lf 843877) (lf 843877)) (lf 9445854497302812360920)) (node (node (lf 963870385950048390) (lf 131953475846196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681079912863791333380) (lf 127553751547918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1098968476817162276) (lf 1908841) (lf 1908841)) (lf 3260681)) (node (node (lf 8486285992611741450374) (lf 8855337961075482624028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 1130512370469748792) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182190) (lf 140753863868496) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3359063)) (node (node (lf 1974445) (lf 8855446054063609479208) (lf 1974445) (lf 1974445)) (node (lf 136903762043081) (lf 140753327317100) (lf 136903762043081) (lf 136903762043081)) (lf 1135041812513980596) (lf 12214362166))) (node (node (node (lf 111062084173963) (lf 138549069316126) (lf 111062084173963) (lf 111062084173963)) (node (lf 2056381) (lf 10401988616) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1108015258624950286) (lf 1892515) (lf 1892515)) (lf 141304224719037)) (node (node (lf 122056462254230) (lf 117660629778496) (lf 122056462254230) (lf 122056462254230)) (node (lf 12027736550504384708614) (lf 1107970730417373204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063176) (lf 1153022670817132582) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277079)) (node (node (lf 101716168335525) (lf 7084369466302363254814) (lf 101716168335525) (lf 101716168335525)) (node (lf 130856783528134) (lf 1044942876092203076) (lf 130856783528134) (lf 130856783528134)) (lf 62129856946257) (lf 3162467)) (node (node (lf 64324987297813) (lf 9150593961442522431532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 891795194289242120) (lf 1827027) (lf 1827027)) (lf 140204444672215) (lf 17046683715)))) (node (node (node (node (lf 1335431) (lf 1135002771931029550) (lf 1335431) (lf 1335431)) (node (lf 65424767508503) (lf 8855446060660679245876) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305037) (lf 972878680487821320) (lf 15101305037) (lf 15101305037)) (lf 66528440295513)) (node (node (lf 46732801187861) (lf 109962706092076) (lf 46732801187861) (lf 46732801187861)) (node (lf 450607) (lf 138004547862536) (lf 450607) (lf 450607)) (node (lf 16443613413) (lf 7305658333195195957270) (lf 16443613413) (lf 16443613413)) (lf 141304359002305)) (node (node (lf 99517413531813) (lf 15033172052) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 828752501791981604) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 8781623057767711047736) (lf 62129722466349) (lf 62129722466349)) (lf 3178809)) (node (node (lf 164933992292364) (lf 7084369471799921393704) (lf 164933992292364) (lf 164933992292364)) (node (lf 65426780905495) (lf 138004279394384) (lf 65426780905495) (lf 65426780905495)) (lf 16443662515) (lf 3162487))) (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (node (lf 35737953558581) (lf 9298276005921082507318) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587295) (lf 140753326931976) (lf 17114587295) (lf 17114587295)) (lf 136905775456441)) (node (node (lf 10256777044238822162438) (lf 123156980039726) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 581699) (lf 138004279394316) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 8707691955289546227748) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 88858040197222780681601030) (lf 139654083887216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127557845983430) (lf 1044926383417786406) (lf 127557845983430) (lf 127557845983430)) (node (lf 9298240007368016167116) (lf 1153051260133146692) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342661)) (node (node (lf 12953444525) (lf 8855337967672552390696) (lf 12953444525) (lf 12953444525)) (node (lf 53332287348821) (lf 1130533264412213352) (lf 53332287348821) (lf 53332287348821)) (lf 112434676557187076642734132) (lf 3383707))) (node (node (node (lf 11208417415) (lf 94568603549726) (lf 11208417415) (lf 11208417415)) (node (lf 136901614297269) (lf 1080973869248577608) (lf 136901614297269) (lf 136901614297269)) (node (lf 942183) (lf 140753058463756) (lf 942183) (lf 942183)) (lf 9445854496202495295672)) (node (node (lf 1302683) (lf 105565330604086) (lf 1302683) (lf 1302683)) (node (lf 112713432342661) (lf 138005219033102) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487820872) (lf 1153040262869221412) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244301)) (node (node (lf 31338833174565) (lf 9150593952646429409308) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472097464516) (lf 1130531062167699512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 1153052360986968152) (lf 16175194343) (lf 16175194343)) (lf 3293529)) (node (node (lf 1080969475363537064) (lf 7084369473998944649260) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 136354476007638) (lf 1130538762373087342) (lf 136354476007638) (lf 136354476007638)) (lf 66528440377399) (lf 13422362659))) (node (node (node (lf 9887797112474035109892) (lf 98967321215016) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1400987) (lf 137998775795720) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 6789140490831622602772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9445872513900345131228)) (node (node (lf 1581213) (lf 138551351017536) (lf 1581213) (lf 1581213)) (node (lf 127008023060679) (lf 1130504671606538262) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 8560262118987189125158) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473693)) (node (node (lf 128105521160359) (lf 7896071241543333707806) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513262256791060552) (lf 1071964473856475204) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1657386792662171728) (lf 3178857)) (node (node (lf 103916265447589) (lf 8265006131814288850990) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728715) (lf 90165322481672) (lf 1728715) (lf 1728715)) (lf 136905775308983) (lf 864780749256523806))))) (node (node (node (node (node (lf 90119) (lf 963862690173468712) (lf 90119) (lf 90119)) (node (lf 134702591025301) (lf 7379562419573154644020) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956932425629850) (lf 140748494503944) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204310192311)) (node (node (lf 1215997189164187654) (lf 11274977320) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12685058221) (lf 138001057775624) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 1153012774004375572) (lf 7047258149) (lf 7047258149)) (lf 2089087)) (node (node (lf 319523) (lf 136352864600136) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 1130522263792844822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 1153052357631524902) (lf 16040960235) (lf 16040960235)) (lf 3227941)) (node (node (lf 1044936279962468516) (lf 9371909846634584522782) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16309182611) (lf 1130538759554515012) (lf 16309182611) (lf 16309182611)) (lf 141303419363561) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 1080963973643788342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135802102669479) (lf 9298023804341949300790) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232406172) (lf 972885277557686280) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 66528305946681)) (node (node (lf 85771907383428) (lf 131952938975276) (lf 85771907383428) (lf 85771907383428)) (node (lf 1040415) (lf 135250333057032) (lf 1040415) (lf 1040415)) (node (lf 15369543845) (lf 9076861016248450646038) (lf 15369543845) (lf 15369543845)) (lf 141304224751857)) (node (node (lf 99517413499013) (lf 123159664394326) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 1071946881670430756) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639757) (lf 1153052358839484472) (lf 139104127639757) (lf 139104127639757)) (lf 3408193)) (node (node (lf 15906349229) (lf 7379562412976084877352) (lf 15906349229) (lf 15906349229)) (node (lf 135804250415303) (lf 138005219033168) (lf 135804250415303) (lf 135804250415303)) (lf 2007157) (lf 3342711))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (node (lf 66524279136297) (lf 8855355995265201438784) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457348688) (lf 828752495148040204) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905641238745)) (node (node (lf 100615985488007) (lf 100067638165556) (lf 100615985488007) (lf 100615985488007)) (node (lf 1663171) (lf 135250333057036) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1153029267752779812) (lf 16577847527) (lf 16577847527)) (lf 3449251)) (node (node (lf 96218610196615) (lf 8855148809891132719132) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 1130534359494672422) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 1153049061244076102) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293511)) (node (node (lf 16174669993) (lf 8855355982071061905448) (lf 16174669993) (lf 16174669993)) (node (lf 53332287332425) (lf 1130538761970434152) (lf 53332287332425) (lf 53332287332425)) (lf 139104933028021) (lf 13087522846))) (node (node (node (lf 1188972292462395396) (lf 109961766567966) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1116998273120780468) (lf 1135019264605585484) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 140748494503950) (lf 1892581) (lf 1892581)) (lf 2072701)) (node (node (lf 156136825397260) (lf 131953610063926) (lf 156136825397260) (lf 156136825397260)) (node (lf 8412634141899923931268) (lf 882790749048438804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 1153055656032239652) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260687)) (node (node (lf 57727112241161) (lf 9150341752166807830558) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040681671) (lf 1130537659237564472) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 9076870070726705397868) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 16308953267) (lf 7527172396562072010796) (lf 16308953267) (lf 16308953267)) (node (lf 778323) (lf 17179983880) (lf 778323) (lf 778323)) (lf 113039213253971786519593046) (lf 1335380)))) (node (node (node (node (lf 1106053) (lf 864785697394393132) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424759956) (lf 8855337974269622157364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389402717) (lf 972868784883023880) (lf 8389402717) (lf 8389402717)) (lf 9150697582724241866934)) (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 138001997414408) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 882786896194338836) (lf 7852564549) (lf 7852564549)) (lf 1153061709118619886)) (node (node (lf 1466531) (lf 117661435084876) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 1130533258909286422) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 7969876246530466807864) (lf 16040943787) (lf 16040943787)) (lf 3211559)) (node (node (lf 11745452171) (lf 9372080983420424912926) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610133) (lf 1062958374113345606) (lf 64327403610133) (lf 64327403610133)) (lf 16175177961) (lf 3285391))) (node (node (node (lf 2483101701) (lf 1135012670153392192) (lf 2483101701) (lf 2483101701)) (node (lf 135801968320663) (lf 8855401025763917086774) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 140750776483848) (lf 1843423) (lf 1843423)) (lf 141303956300021)) (node (node (lf 98966516703364) (lf 98967723868206) (lf 98966516703364) (lf 98966516703364)) (node (lf 1581245) (lf 85222083428364) (lf 1581245) (lf 1581245)) (node (lf 7047274567) (lf 8560036937906308562980) (lf 7047274567) (lf 7047274567)) (lf 9482770506747171569856)) (node (node (lf 6641602578041397330052) (lf 139652339056726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745161) (lf 1130504672680280102) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823949) (lf 140750642348100) (lf 132507057823949) (lf 132507057823949)) (lf 3522881)) (node (node (lf 61026049777679) (lf 8265006128515753967656) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 1130533263338471512) (lf 118211661586583) (lf 118211661586583)) (lf 66528306044981) (lf 3219847))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023593) (lf 1144019866924777536) (lf 66524816023593) (lf 66524816023593)) (node (lf 17248821469) (lf 140748628738060) (lf 17248821469) (lf 17248821469)) (lf 141303956185273)) (node (node (lf 819742003734659206) (lf 12080283700) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734143692805) (lf 138001997414414) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577781927) (lf 1044925280483409956) (lf 16577781927) (lf 16577781927)) (lf 3178761)) (node (node (lf 127005875298439) (lf 7379562406379015110684) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 140748629696550) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 140753058463824) (lf 69826572574767) (lf 69826572574767)) (lf 3391829)) (node (node (lf 1417385) (lf 1080956277062533160) (lf 1417385) (lf 1417385)) (node (lf 12691900407449987498056) (lf 1130537662727225452) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 9298276040563618513076) (lf 11677491246))) (node (node (node (lf 1188989886728839174) (lf 123155906297886) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1548467) (lf 9298276029010826690656) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 17180524558) (lf 1925351) (lf 1925351)) (lf 1711436585663037532)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (node (lf 12027664485213765386246) (lf 1062934734143586324) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835899561) (lf 7969822193439333613606) (lf 136904835899561) (lf 136904835899561)) (lf 3277077)) (node (node (lf 57728185999369) (lf 9297933719155262193694) (lf 57728185999369) (lf 57728185999369)) (node (lf 15973564614) (lf 138001863278660) (lf 15973564614) (lf 15973564614)) (lf 9372026984762366017710) (lf 3490145)) (node (node (lf 31339638464533) (lf 1080958476085788716) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 140747420631048) (lf 1810635) (lf 1810635)) (lf 136905775538391) (lf 16107044931)))) (node (node (node (node (lf 1597573) (lf 1135001675037114412) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 1080962874132299828) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 140748628738056) (lf 8389369933) (lf 8389369933)) (lf 66528440393833)) (node (node (lf 14161207443) (lf 98967589650476) (lf 14161207443) (lf 14161207443)) (node (lf 532527) (lf 127553751547912) (lf 532527) (lf 532527)) (node (lf 16443580645) (lf 6789140491931134230550) (lf 16443580645) (lf 16443580645)) (lf 141304359002361)) (node (node (lf 88255274378863047984037892) (lf 138552156323916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 1130538756467507222) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 972878680488017976) (lf 68726792478765) (lf 68726792478765)) (lf 3326247)) (node (node (lf 59926403915789) (lf 8855211866882985787432) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254343) (lf 1130538759688732742) (lf 65426915254343) (lf 65426915254343)) (lf 7986913395) (lf 3482023))) (node (node (node (lf 4630618117) (lf 1135019267223158860) (lf 4630618117) (lf 4630618117)) (node (lf 1107986675685179542) (lf 9371954895824997842998) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14967038111) (lf 140751984590856) (lf 14967038111) (lf 14967038111)) (lf 141303956300009)) (node (node (lf 47832447049751) (lf 112161863598126) (lf 47832447049751) (lf 47832447049751)) (node (lf 17248559289) (lf 138001997414412) (lf 17248559289) (lf 17248559289)) (node (lf 7449927719) (lf 7305739405685070168100) (lf 7449927719) (lf 7449927719)) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906181) (lf 137999850012710) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127590573) (lf 1153049061109858372) (lf 139104127590573) (lf 139104127590573)) (lf 3227973)) (node (node (lf 131403384971431) (lf 7527172394363048755240) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 1130538760896692312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 112434676557187077582389300) (lf 3473789))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (node (lf 11511308769138242388008) (lf 8855446067257749012544) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 942181) (lf 140750642249740) (lf 942181) (lf 942181)) (lf 9445854497302812360888)) (node (node (lf 963870386419851398) (lf 136351522422836) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926681115941660810297348) (lf 138004279394318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 1107975676206120996) (lf 66528037642343) (lf 66528037642343)) (lf 3293449)) (node (node (lf 8486322021408760414342) (lf 918820091528314908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 138001057972280) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735787) (lf 1153049062452035672) (lf 140203907735787) (lf 140203907735787)) (lf 3424599)) (node (node (lf 1581225) (lf 9371954888128416448552) (lf 1581225) (lf 1581225)) (node (lf 136904298930377) (lf 1099009161364930670) (lf 136904298930377) (lf 136904298930377)) (lf 1135043461982748852) (lf 12885426211))) (node (node (node (lf 42333143932939) (lf 139648580960286) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466539) (lf 16844439560) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 140753326931982) (lf 1990891) (lf 1990891)) (lf 141304224653501)) (node (node (lf 1302685) (lf 123158187999296) (lf 1302685) (lf 1302685)) (node (lf 14430052551) (lf 747682760361295894) (lf 14430052551) (lf 14430052551)) (node (lf 9150666052579048063144) (lf 1153029267886997542) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293463)) (node (node (lf 128104447402149) (lf 7896026205547059920926) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 1130531062973005892) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913489) (lf 3195235)) (node (node (lf 101716973740197) (lf 7379517380278345973806) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 140747554865160) (lf 1827019) (lf 1827019)) (lf 140204444672183) (lf 17047249022)))) (node (node (node (node (lf 1597575) (lf 1144009973803499566) (lf 1597575) (lf 1597575)) (node (lf 65424633159703) (lf 9150593965840568942644) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 1044936275599491080) (lf 16980386013) (lf 16980386013)) (lf 66528440295481)) (node (node (lf 10182981059645083369476) (lf 112161729380396) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 450591) (lf 130852286480392) (lf 450591) (lf 450591)) (node (lf 15906676933) (lf 1153022669743390742) (lf 15906676933) (lf 15906676933)) (lf 141304358969585)) (node (node (lf 125905692598437) (lf 16107044948) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852101) (lf 90170356006948) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792233005) (lf 1153040264211398712) (lf 68726792233005) (lf 68726792233005)) (lf 3211577)) (node (node (lf 11611234469) (lf 7379517376979811090472) (lf 11611234469) (lf 11611234469)) (node (lf 103366625961301253300994070) (lf 129752774836304) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577880275) (lf 3211639))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (node (lf 31339772813353) (lf 7527172407557188288576) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 140753461166088) (lf 1843297) (lf 1843297)) (lf 136905775325369)) (node (node (lf 10256777044239291965446) (lf 131953073193006) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 614467) (lf 129752774836236) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1153022670682914852) (lf 16040927463) (lf 16040927463)) (lf 3227907)) (node (node (lf 88859811084653856798556166) (lf 138555109113976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557845983428) (lf 1130531060959739942) (lf 127557845983428) (lf 127557845983428)) (node (lf 9298240007368016167084) (lf 1153055658179723332) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162439)) (node (node (lf 1433773) (lf 9150485872852442087464) (lf 1433773) (lf 1433773)) (node (lf 48934106603593) (lf 1130534363923857512) (lf 48934106603593) (lf 48934106603593)) (lf 139104933028083) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 95668115193886) (lf 13355901063) (lf 13355901063)) (node (lf 136902151184567) (lf 1144024264971288648) (lf 136902151184567) (lf 136902151184567)) (node (lf 843843) (lf 1108015258624950284) (lf 843843) (lf 843843)) (lf 2072827)) (node (node (lf 1269907) (lf 109963377180726) (lf 1269907) (lf 1269907)) (node (lf 125907571875973) (lf 698140415546802196) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751488355205487820840) (lf 1153049058962374692) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326221)) (node (node (lf 22542605918217) (lf 6715371534432717832222) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960038027460) (lf 1062950677531951160) (lf 120960038027460) (lf 120960038027460)) (node (lf 17114734831) (lf 1153055659521900632) (lf 17114734831) (lf 17114734831)) (lf 3342681)) (node (node (lf 12282405043) (lf 9150404810258172526636) (lf 12282405043) (lf 12282405043)) (node (lf 136354006221000) (lf 1130538762775740532) (lf 136354006221000) (lf 136354006221000)) (lf 69827109511223) (lf 13423108168))) (node (node (node (lf 9887797121270128132100) (lf 100066832859176) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056347) (lf 90170355646472) (lf 2056347) (lf 2056347)) (node (lf 1876069) (lf 738671708118220820) (lf 1876069) (lf 1876069)) (lf 9445872513900345131196)) (node (node (lf 1843357) (lf 139650862661696) (lf 1843357) (lf 1843357)) (node (lf 118210990497927) (lf 882790749182656534) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052578913616040) (lf 1153040263003439142) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490077)) (node (node (lf 12416524453) (lf 8265006123018195828766) (lf 12416524453) (lf 12416524453)) (node (lf 1513271052884082760) (lf 1130534361507938372) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 1657386792662138960) (lf 3211625)) (node (node (lf 103916265447573) (lf 9371810776238875213870) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056403) (lf 972867685371379720) (lf 2056403) (lf 2056403)) (lf 140204310421719) (lf 963857187447529502))))))
set_option maxRecDepth 524288 in
private def p24925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51427b846b05dd3b4615e856f08ee0bbe17783950c113b3e7618cce9d73010475c4ead809e3aec03586d70eca1c5476082171d9632ac7568ec49d9b13140bd859309ed3b2e08384bd02813b060278ebb00d61b6439287491d8238446554ec9898a373a763ce7b19a53afe75d8ebf1d8b335c25c8e149d7f3afc655804f1d7601ac36b87650e4618ec7608217044e32e412a82a91d8612d46698cd908a21a2c2c386b29d873aec70a44438f661da42214ec1898a042c6d64ead898a042c7564ebf809e3aec75eceb100d53aee014803119860b0c24c8eb9866e0ba275bc1070432380e701806e9d6b0af408384bd02820bcc10b83950c1d38666648ccd009e335c70c8eaa9d671d1c74a813e9d4f33247538cab009e01bc758c6d91d5f1c943a48e109d4f33240278ccd00de1b6439287491d56335c262810b1d4e3264756c22f1b593aae15e84b9072e0bca754c63719b13a9e664804f199a01bc36c87250e920af41cc82ee9d4b06d46e24ea3836a0552750c1ed04a502e604780b887c311441f0472f999a3a4c3974e679cce1c5a397cccd19720acc47d8cd90556114439789330e621dcc1f24e9f843218940f98de11c853a76007801f0f253a6e0c388829d233a441ee4e8f82ce12c430a806d19b21b6436b87250eca1e1438a84e10ae215cc7478cd29d33003c00d820701553a5e159826a9d2b1d9438a4e938ca233621aec3f706b93a462288cd89d1f041c0a08e69027e085c66b81ab1d1b131c3458e211d1711dc2b74e898902138a743c4e31d0b383c741cdef0ef93a06338853f08ee173273fc2bb091e39f61c582d69cf71a2c66c4e79857a0bba73bc4ad02de17ac129859503da174a73ac599094611f2739c38d05ad39c61f182f707b939be16187929cdb012c05e800500d939ae018806c9cd3087c7214e678e4a1e1426f4e6586120cc427184851985398e31486231972081c66a4e61805e00ac6244e5f8732240a72ec4b9073a0bca72dce35009e39663c1806d1caf1d9436b4e55892e191c27d4e53892e192427d4e5180a201cc0064de5820a3792721c1071c85393e083821b02ca05046fe84e49c9b020c388c7111c971e843724e4987520c1a723c00f01a139160838163027e38040364e438962015c0a04e418b3218d430742158f1e1bd2108c21504de084271fc43305ee0eda6c8c0611b2138f621c855f0d19035e1f883eb0d21034e06b801b01a538ee2fb868e9c7309242eb4e37895a120c2cb84dd0efa1eb43ce85e88baf235c12788c88ba30d0c1b645478bae11ac2e845438a8e11a42a1471b8f2e1c6a71ac4af09c538ce3178cd89c63129c09b4e2f88ce11a42b74e2d8e4a1e12715c49f09fd045e0828035032e045a714c0910155389e330865f0d5d38966c182810b4207aa308c5990ba5183630684710c21388e26781589c43131c345860a9c3f19846c148cf871e233a70ec10d0316009a70dce0f1c3337e40374e17954618645494e15809e37ea709c21b0281384625e8e0f857a0bc2706c2bd00b60bca705c7090f331e3c3cc4e0983be0a02703c041014d381608584cb08f9380e0a08e018eea1b3a6ffc7af0da137f63ba877c9bf70af4178806b1bf31cfc3d5c7ad0d9d1d463d587509bef11f4331859f080d37d615e81070e1a1cfc0a085e105e537ce02082e88f5312fc27b411b820a362c08d46c78d8e1ea26f8c2bb05a937be3d6873e9bdb0fcc202835e9bd7041408b459b8cc6166a6f4c2bb090a0c8416a47078dba1c1a6f3c1a10501166e2cd84069bcb07bc24380390231378e242832509c53786129870d0f5a1c726efc091014d377621e86929bb7198421a86070d21376628f866c8e5b1dbc3b8872c8dff105c28c86fe8d0710843414dd78cca10e42b28692815f197c34086830b32127423e40a98152004c0574dd580820b9235ec00d0d7a1aea6e9c49905c5374624d817709f1373e085822502fa055a6e6c75b0da9372e0858179044a055a6e4c6450d65371e1d383069b8b042c262817b02a9370e2f5845709c5370620380970711079e0f382809b7f077c1194dbd808202aa38fc7050e3d36ee04880d48d2b198434a47218f1e1c826dcc2c30212010c0134db7893e0d6c17546c38d861e6a6dac4a700860b9a6d9c7650e751c163d787049b630e541e64daf841202aa6d6c17b02ad36ae013807581c201d20d8c1b105011d6e3c7875a9b5310746d3c34306bd369633081590996133c34a4da3899e055a6d0c091019d367e6c684469b3b198421c856d0d25366e08584d102b1366639b86dd8f421b726cbc7390ddf1e3c37747898f421e226cac65f0d05364e3d787349b2313440ab4d8f8ece1d563de87549b1b1b2c3b447578d8e1d5a6c5c73b0eca1c2a6c4c7350f5e1d62347c6610d1d361e39a87af0efd13fe283853e89fb13f423384fe9b0b112c3dc4795898e182a2becd770a361edc2be86c98d921e526c1c10d021e0a026c0c65f051e14ec3424d7f89b615fa6bec5ad0cd51bee3d986fa9af70b1c16484069af30f041c1839287430e0c1d04d778836146c336418983be062414382809aeb106c0724d738d961c9a6b8c389080d1ec620d866a8f27128c17447758f5a1c32366c6cd0e5d1ae635c877508c91bfe2be866d0f261b2e3d987b088971b2c37f4449882203921f2c44b07ca11226b7c34906d5) (q (ReplayFast.packedGroup 6 0x1de608581568e7700c41c58e7f0b6a1b0e361873a8e831d043bc8e7d199a1e6e0ad8c6500923ab4661833309321e6a756c03100d21b443d787351cfe3b8a3cdc4c31d9e13e23bcc741098633440ad8eef199a3bdc66180311d5a335c77a8cab009a058c65c87791d9e13dc24b8cd50c32165c1c58e7f0e761d943cd85bb03da09a23bcccd70976041c15d8ccd042e3b3c27b8469092e335430c85971cfe1cec3b287790e2a1e9423281430bd2140c0d586870ade334a77aceef1d9a3332756c15b1dee330c0188ccd1dea32ac026816319723bc47564ef58986056c0858ef502ad3bde2618333093213ea766cc6500923b3277acccd045e32640258ecd9d9a126424b8cc319aa3bce0188e7f1de337fc0344ecd9d9a3362777c74102b60cd4775cecf09f91d0666487411dd6131465581631d893bae1788ec59da232e2178c04f057a056c0b18cab0216055475281ab19a6319425a82f10e7e1d0c3d687a10d9e1b940348003010d39f63268cd88e833324668815b017e32e473e8cab1d8a11c423384bf0982334c2818cd7097a041c02782bd1dd6333475587410e7e1ebc3d687770d9e11940348597005a335463f8eed840e174a775c04f1d633aec7584ec582b639f465584bd1d8a333474b8ee9842e013c6d88c990452335c755873f0f5a1b3c03480311986126476c4db1809e0af41cc8db105e53b6627b8ecf8b263362762cebb1cfa32ac0278eb19d6201a273ec04f057a042c2628dcf02ae326410b822719ae39741ce8db18e7e1d143d6878f0d9e1bd4002c069000a02f205fccc9009e0af40ad81631956042c26281551d4a06ac6698c65096a0bc43a187a10dca01c604380731891002e667800b092a3b1405f8ccd00e2185473e8cb90c9233547678cab009a01bc36886d90f5e1c9439a875f1b613b3e31e8cd70986373c0be8c990736222417b88829cfb01c430a80bf199a125400086d10db21b5c3d787250eca1cd43af87151db232ac083804d1b623354318861119ad36c62618db10666330c15d80311cf936c616283071d9e36c2771ccd51dbf190466c4ed9817e333403880010da21ebc39a84c3092a15440bd84f90666330c0188cd905760b5c1c5864119a901c60388ed79972384e2c784c3092a3b8a177c4951dbd01c61778cd700021b5c3b2871500e232ac313c107009a184625d8e1280e302fc666800105de335c31084c302161844313400180de000403846278da21b5c3d787650e6a1c8c12981ed0aa2130c24a84f50666330c0188e7f19aa3364338854685df02fc66684c3092a3b64655804d00de1b4436b87af0eca1cd438a872305de32e47568cc30666163c27a42ef9dae189c026810709861254129814103da12dc1778cd31986160c772c33309e93b8611381569db302fc6668ed90002012c0388c990da20ed411787af0e6a3afa76cc0bf199a130c24a806f0da21ebc39a855109ea0ccc66180311cfe3b62313c4950c4e3b6666c85db19a902fe26182c5066a0c1c1d483a71932335c025806f0db21b5c36787250eca1eb43d387230de23b6430a86531972087405f4ed9892a3b9a762cec5195633247308ee09d8b333c7728cc9009e3b14666806f0db21c943a48eab1db13b166648ebb0c763b12773c55109e93b96667800b098a12540bd8dac9d730b0c75c4ee3830a13da770c4bd1c293b7e0be8dad8aa213da308c2171b59176e2cc858d8ce217322a8c58d19b10516307822f1931002e6678cd1028a002c66685db195601342a88cb900de3b4476f86d10f5e1cd43088185137d3b7e36887af0e6a3b7c308c3330c213b7e2618edf19ae186466a81851ca53b7e30a8ead1986126476ec18509f53ab615d803105ae39fc1c682ef19aa081c63f4551809a002c66684c3058a01bc36886d70f5e1d9439a87150aa23b7410c821b1932335c1da8eac9dbb041c0a08edb89763b667548cd68aa3002c666804d00de1b443d787350dae1d9438a8551009a1854310862719b2335c66a8599092e3b4c76bc21704323afc76ac3b519313b4e08384c3028212dc66985870d1613d417b86089da3193c66c45db8bb63342767c38b071e330c6f98c7e9d8306441404ebf89860b14183860f066616646618ea719a9176e2ed8cc3066605ec44145db8062176c0388dff9bfe1cd2756c631060e33541998cc31d4f00c473f45518aa2184666185db857600c416a835518911546199890685df00c473f8cd5092e1842005c4c3058a0cd418383a9074e326466b804b00de1b4436c86d70d9e1ebc39287650f5a1ddc3c887a70e2a1c8c378800b1956041c25d821f0281002e26182c5066a0c1c1d38cd707523264085800b042e08746c8817d1971002e26182c5066a0c1c1d38cd7075232641ca800b017e32e4329817d137d02fe26182c5066a0c1c1d48c9900960e9c66b83a3074a0e545908b1f04aa094c05f80bd055207b4077808f18fe0bbc2f584b319a60d9c2038cd908a203ac08142ef8b2a165c66a8647092e174a005c10b0c2a002c65c817d02aa13f40d585710ac6334c28184b30aa5002e30a804b0c3602f466a8cd90016002424b84f50ae2161c6698503096615442ed8464828b333c6648ea7199e013c75d806b0dae1d9438a8ec1042e3b2c65584c51d7e185436c87250e920af47568c991cba335c76784b519a6336434585871da2) (ReplayFast.packedGroup 6 0x32ac5fe807b008e06dc0c284b90e7e1eb43678bfd1b63398403444b9999a3324755806f19ae334c26085891d5106de7588cc8829310bc229400397fa01ec768805d193212e46668c6500f605f42628cc9008e00741cc8b21163e052405d800318fe36c4134815303f207fc0d58281036e334c75dceef00dd36c610b82271b62335a25cc07b0ca63aec02e8c9902fa13146648047003a052615e8b21163e01a436c87250e9239740378cd719a6089c134826b02a60a0c0db828103f2078c63f860f072a02ee016814880f7332403d804719722ff46558e61017501ee5fe8cc900f6011c02e8c99199233345fe8e61073205260a3806880f732e4023807b00ba32ac75d80bb82c63af203dcebb19720af40238c991e0632ac03d86150c76191c66b8cd509720e7410e8e5d0b2e3b5a03dcc651932011c007801b01763aec03486d10db21ebc39286db0e9201bc66980a701c63124039807b00fa06541a68149066e330c1aa8cd10de3125428385830a81052607f83e281773aec0238069098a0af402386d10db21b3c3d787250f5a1cd435d87490de2397466b80bb066e330c0a383951e09051e36c87250e9239e205dcc7f011e319426280470fba3be40068e550b3205240a3860f116a0e5404080ba9e0b31fc7828cd5091e0e4416b4f05892e16642e985cd0c1e077c145820a9e07058c0368e011e013ab624c849719863ab466a4f0184323b2a005c00b17f91d6615d87588f4b042c6c8475d8c22165c2f58f030e2d1d661c6803b079a1d643ae87af0eca1cd43d282d708ae17aa762c05b1d890bc602d82f10c213bf636185ba9df7023c1c680bd079a1be4392875e9df331fc65c8cd5042207cc4654ef585860ba2779ce0f1ddf021c72587429dd3130427b4ee78f5a1bc2766ccc3030a3bda177c4c302fa3bdc661848b05de334275ac4c308fe05ec75a8ef71d993b9622d84551dc708640a04ed78e8e3bf42f54ecd9d9a334276ac22904d53b362458cc29d8b3aac3cd86109d870d0c1b84611820e1842757c21b04323b5466b4ea989ee13f424c83389d2f023c05e4e9583da07fc1008c7f19aa0e44047809e9c0706147754dc789860b1419a8e4888e711cc23a80269b5b0af410f8e5d1d961e6e74a87468aa3126477242f19d5e1c5a0a2c2c509820cd46e340bf99a601be25a8e0e8017333c005806f017e05146d68cd0828b02fc037848919aa191c3248ccd1972058c65584c50f360bc466440bf80de056c23f80bf09863bdc2a884f6817f051466b806f017e32ac0b18cb9009a056c22a8cc91c063be423884bf19a63c040ad81631972380c2c784fd08fe0cdc661848f19aa163466c4e0399ae013423f845b08aa2c846688489091633546618ed908e212fc6698e03199a3aac3a387650e2a3bec10b8e969c27081c1344e0385860cdc27e85d31ba617342c9828b0d05051603780bf1956058c65c815b08fe115459084c11dea13dc27d8cd10b261624244848b19aa330c2cc8337066633346648ee91c82182c21a8692817f01bc0ad847f021613140ab84f709f6085c0a28cd7017e32e46e78c991c061546661848b0aa23342701c337066633346d88cc8817f3b346668335017d0516262810b00de056c0ab8ef5044e334465c848b017e3bdc661406f88b611540378ea919ae05146558ec5009a086c70141459c263344037814519921544262847f02f613e41998cd9198619042478cd49beb0d6420341459d52335c6fa8ccd028a3afe6fc80009d533aa40374e198bda11f2709c06f09123b8a0a2c04f1d5501be22d8455028a38647098cd71d8632ac026806f0dae1d9438a814104363b5a70dc59d0501384e22a847f028a386470d8ccd08b63b0c655804d00de1b4436b87af0eca1cd438a8141042e384c75f8cb9076a3adc64c4ec39c32130c0a2847f1d6b05ec777422b84560a0270dc4c3066a3b9a128c1ed0552094270cccc9009e115470d4df588aa3b0a0a2c45b08aa33442458cc3028a3bdc1998df5199a3ad466b8e19009a3bcc6554e1980de1b5c3b287151de632ac0a0821b1c313bce0be8cb90c42241a75ac4c305860ccc1838ef7076a3264025817b19563adc70cc185197137d619982c31ba60d0c1b1841d07c50516668848b19861154664804f028a13142608cab19ae386475d833700d61b3c3d68df5120d05160278cd10916330c2448cd508b211547798ccd00021b6439287491d56335c2cc845908aa1b6436b87250eca1d2438a82f31d6a0e541cc814519553bce0278ebb066e01ac36c87250e920bcc111c39507bd002e667822300151d0619984f884471d041118dad9b5a3b12756c04b1de536c625c8db09b5b12540ad8163195613142c784f918ca012473e8ccd05e233241998ead1985088e3a0849502b6088c2618dac9e071c943d342238e823bd466b815b1992013c25c8ef908de131425f8cab19a6058c65c82231e03333475587470eca1c5474b8107042e3bee0a18de7835e3192111c15b02c632e474b858f09fa0cdc6618ebb020e335c25c804f057a12545908b1f042e3bec0d581430e1e1c5c3d787250e6a1d2416a8e5d069a32642a08223034e379a77dcefb19b13bfe3d7877708c919ee29e85410cf6379a77ec7650f493bee5908b1f056a077413681a70342382277cc49502b636b277ac49502b61304777c58f09ed))) (q (ReplayFast.packedGroup 6 0x13441834eb5800613340a28eb51cca12ac2588cd31d7232aa75ac0031d6a3b3410b822f19a632ac255858d820e05022aac6d70eca1c5436c87250f0a3aa416280031932163476c8cab00c213442aa830719ae12b47324ed9820e12c477145559d52133464c8bfd0b1a1b6439287850da21ebc1628003163e018418383311cca330c22f8461095600c466981b506d2319407a85550d762304439892b016a0204006458d8dae1d9438a86d90e4a1e1416280030c2a189430f8cd519ae336426685991d6a3b3410b8cd31c8612ac6558061060e0cc4661848509c215cc668849d0b193b5e6b88c7e9da7089c26781531da306d41b74e918c2a3a4275cc1b51d713ace083806f035e3aca754cea919913b3e11384cf0c1e054c2d081b1055a09aa766c0030c2a189466a8cd90b321a2e34586089d7f000c25782bd17fa013c75f82f29d7b1eb436780009cfb39f439286d9009e333a75cc05d021608bc7114ea997fa3aa400040bf836a02fa75ac0030c2a1894307859919a93a8610b8ea09d532ff40278e9f8db21c9473ec749000639562578e0e9b871e143d38dc29bc3000c197810b1b221b8410b8de1193238b639286d90df239b26f0c7a70f0a000c10b822719ae12b430e8dc2800b012c6b880051d2d373e6f184e31986120c66a82071b791b8608586e09b8f042c6c8822719ae0e6c4444d71805a01b2667ce6100d91eae1cc82f28f23017c183478d858a000c5908b1f11060ca466180411baa0ba41ed846b08ce1e2e20e830700360d0c2178d708ebb000c0308e9d19563a7c66a46f3809a1bcc0858caa8e9f000c30b8cd519b2081c15b826c8de701340258cab19321b861128d908887110c3a745558c7233622a9c4af1d0913d62cc84a31dd912e62678ee089671eac370444d8ce214f2111c6d91c5a138204fc00316422c7c30b8cd919aa1134251840706860b8a005ce2d0db100262b686948007333c0058ed117fa333c00183090012056c77540098016333c04f80030012326402f8dc70971002611180090016333c04f8003043e335c25984b9999a0c9c76644b38446085c0058ccf013e130c0018309074e183c2358edc84470024026800b199e027c26180030612088c7298ef709fa13ec66a8cc308fe11ac24a82bb064e33446668009020e333c04f84c3164216242c98cd3097212dc2818cd70282165c38b84650e4a1dea177c05f1b8d088e667818500150516162805f076a0c1a004ccab17fa002c6678ed1013e018466784c30016373c64c804b00060c240be8e5319aa042c0ab822719ae165c10b815503560b1418383951dee13f427d82ef198615c42b184950576334c66884b30a06154c3c5878d0f5e1e843bb86f30011002e04f82c500060c246678bfd09ea002c0078e7d199a0c9c111400b89ea2ff40058cab1972333c04f84c3058a000c1848307072a3abc2aa8cd50eba335c0a285fd199a0c9c66184991be631fc10881f3118d15566678edf09eb002c6558cb917fa027c6678de100be326410c84f5092e33542aa8cd7046e186c47445558006333c24c8cc3064e333424a8cd108d632e464c800b195608646328163009a027c26183a70c121a1c7638107096e06bc28181410f22155227accb917fa027c6f0805f1932002c655821918ca058c0268107199e130c001830909ea15c42c4858f19a6334425b81af0a063aa40a04de1801632ac65c8bfd199e027c26182c500060c2418383951d5e378466a875d19ae0514666832719863b3c2a8475d82c6013425d861b0eb9378604f80030612333c26184971d9e13d2005c09f199e0184752800b17fa027c66784c300060c241628061060e33341938cc308663952005cde117fa002c666809f199e000c1938cc302f63bda758c3c7124139561b883431ba5002e667809f00c232e4261800306120b141838395028a371c66b8c99043a012c75a817b1d4a3bdc27e8e5519a6330c2c78cd5057633442cb861b0966002a04fcbfd013e003c00f8cc900060c2466783110447330c24c82e8813f3324001809f04450dce1a18406813f378404f436f86de0fdc1b94de19cfa333a2ddc48f072216ea17ac16304363784308409f85ea027a756c0871c071eb437042f5999e000c1848e02813f3324001809f0447333418d8bfc813f2ff4664809f195612f402d8cb9057a000c1848ccf0622058c661849918ca3ab427a84c119ae184438b87250e92088c17a4ead897a016c08385710b12163c6698cd1035e140c09f8ea98aa61e4638b87250f211e7e24c8eb8813f333c001830902f637140e584fc8017140c2f5879f0f4e1ebc39287770df2002623280090179001637a878f0da9000e667800b008e000c030805f195632645fe809f1d521854329863d0c92333466b8cd5043e12ec1cd85970bd61e8c3d3878f0e4a1b5437c80049d53027c5fe805f1932130c7548ccd030a3ab476c4ea9866a380a25cc3a70c1210e4349409f80c232ac5fe805f1932011c65c84b91db6027a25cccab1972058c64c8219013e12ec25b8cd719a6162425c8ccd0aa2330c018806d0da21b5c3d787650e6a1c5473f8cd519b2125c2cc8ed28aa3130c2a844b989860cd41d384f508d639ec304409f82c63ada03dc08f071a00ec04f4003999e002c03d8ed100050f361c783cc8007333c001800a836f11bc27b40038006) (q (ReplayFast.packedGroup 6 0x56665c8ea900060b54666862900162ff426a8c990bba335c0ac82ff00c232ac0c38eaf137e17f44cf41598016000c16a8ccd197218a47548bfd1932177466b844d099a0eb41d881c3058a2c8458f85550bd2115425584b109ce334c6558571036a05642fe86070ade143c286822b080e336415786790d5917a60018de70eee330a2aacbfd08b71e0c227c7650dae0002226ccb9000613540858cab030e3abc40485fd1005070e65c8ea905aa33345fe80030c52002c1ca8c7f1ae21b6436b87250eca1d7c3c287a70e2a0f341e78cd5087e113c1da83b300be335c2568611089a138c74484e51956085c22b8cd10ae2042c3d284d102b217a40e1869519b219c4358444f80160e5416a8ccd17fa32e40018c7f1ae21b5c3b287151d5232642ee8ed9000a335c655821702161e9403081c51c45002e16a8ccd17fa000c2278555199e002c66b84ad08b60244419805f1b8e36ec6558217020e01340a087170e4a1e146e7483388b6000c0058cd7095a333c2aa844f05aa33345fe84d519920cf40278eab072e1d1c4198a6113761d9413087831b76378c271800f198611fc174445b8016335c667844f05aa33345fe8c7f1b8633246e38cab009a15540018bfd05aa333463f800b19ae12b46b886d90e4a1e142718c4908b61b5c3b28715089e333c6e18cc91b8e32ac0a0821708b21b443d786bb00be00b406a808d001a01cc6324dc782f21b826e1c04f1d5637e46b8400b999e113c5fe8229001631fc6dd804700be39f4664400b889e333c114855517fa000c6e18cc9099a017c7208dcb19aa32ac24184b1009a138c0058d709b87013c74f8d70999f32642278dc7195615545fe82d5199a012c6e18cce9c670cf472f4dc3800612c436c86d70e4a1d943c2871509c639a42418cd71b8633526e3c2d5199a113c00184d502f2371c664833d073226ea2aac44f05aa33345fe80030c2a18743118cd719aa33642cc8555195612c40268e33193208a47208e21099a334c6648eb318c938ce001861d19ae188c66a85551956013430a8dc31ae201b463f803109ea330a6e1c0030aaa32ac25886d90dae1c943b287490e2a390c10b8e41099a33243d5c2bd0f55155626782271c81113e16a8ccd17fa000c26a8cb90c521554162844f1956061c258804d1b863a0466b84cd1c653a065fe804d0c2239ee75e870c9c67000c6668de7198638cc732c7830eca1b5c6674e338f921dda6f3c0311cb2378a6e1cbfd089e32ac02680030962155416a8ccd197218a463f8d710dae1d9438a861119ae13346f3444f97fa3ad45fe8ccf0006370c66b84ad05aa1554719805f058a13446668cb90c521b6439287850f4e138c74484e508ae33442b8844f0bd3042c0da850702b215bc10b86870bd1113e0018cd7095a1e14271848319aa13942b88e8919a211fc5908b1f19b20ae43388e650d6210bc2278dc106860d2429e4dc18b363702732c4390d2938ce16a8ccd17fa32e40018c990096177466b8dc3195612c475b45dd873617726e1cbfd0002000c26a82d50aaa018416284d1060e0cfc0858ccd197218a45908b1f0db21b5c39287650f0a1c8c6f384550956139c6698571036a0da41b38e23042e39ec129856f1b8607b42348cd90c5e33540f98c7f008202a405582eb084638b604984069bcf1b5c3b287230db21c943c2800309c63a2423f848319a233542cc8cd90c5e19c43078ea10b9d370e74586088eef010400184e31d1211fc2418cd119aa166473a82eb0a4e38cc2e6455585aa33345fe8cb900061354664833d0aaa32646e18cd70eee3a6a6e1c04f000612bc3148eab072e1d1c39f88330eca1eb43c186cf09c6378c036847f198600a417447779d720dba2aaccc905aa33341cc8ebe85ab2ff40018ea905aa0e541d383a919ae32642ee8cb90eee15543c9c217043e32ac0bc87a48eef000c5fe82d5072a3aa41d38cd7075232642ee8cb916422c7c30a861719b233543bb8cab1cd2087c38687130f5a1e3c36786f51cd91dde15a810b00c213440bc8d9102aa08840d8820104d9177630f821d0aab38b4226c4ad1b850b567548bfd0aaa0b5402686f302f232aa16ac5551d522ff40018de719320b54748844d19ae12b476b805f000636ec10b82251956041c0a087170e4a1e14766444d9d223aa46f38c9900be15545fe8003099a08a47208dcb1b7633546558c7f090612c401684e31b0e3b7a16acea91bce326402f8555058a2ff400186d10db21b5c74087af0e4a1d9465587770e6a1e1438a81070962050410b8dbb01aa31fc009802d1dbe335c16a84e31cca11fc24282e919850b5616280030bba185c66c8cd505aa330c198879285ab000c15d848505aa1194270834d0a0215c428a8cd1093a113276fc05f1b7631fc00184cd028a39041988cd51986120c76ec3911db70aec16b4ecd89c639942418cd50c960f7a6f3cecd0aaa000c36b87650e2a3a046558107096239a409f8e4319ae085c31f860d1cf6379c6694e818db21c943c285551d520b140018b21163e042c03084d102f20c1c6c881550662089c11081b50362330c66b8cd3090a12b42708e650ae215cc30a861719a2336466a849d034e3a022aaccb90aaa3b360008bfc8aab2ff42aa8eb5809231922aacea9058a000c36c86d70e4a1d943c287150aaa017c75a8cd7095a187c3088e651956) (ReplayFast.packedGroup 6 0x36d21d6c4211b01050613b823281d703ac6ef40bf8962041c05f8140873b0fbc1b842e99cfe36241e842d78ae6137216ac4ad017e39a2156c7250e2d08ae0b28ed884030d0c1b141ff898e1a2a0fccdfd09c105662838d6e82a310d434a40e982ca187c30880bf9bfa138a038c10b045e368a023ce8509c1001674184e08007000c5fe800502b605bc65c8047009e1bcc664404780062ff40028167195605bc65c815b16422c7c023806109a2055c0388c7f03fe03a40544071800a056c5fe800302de32e40b38cab008e01840058cd700e2333430e86e119320e6c197810b09a212b46c88217163e2c840ab8e971df61be466187250ebe1e9c1e685eb19aa165425182010baa19d466c407180062ff400281671956056c023806109a205bc65c8b1f1642055c156807103fe3a4c136407180062ff400281671956056c085804700c213440aa8c65035605bc65c8d91042e1b8464c82c518fe023c05f8309060e0e5405e86f50f1e1b9c03840bf97fa000c002816f1972056c0b38cab008e1b8464c808f005a31940a887af0d7602fc66183310fc21f747288c4882a300b43688068817f000c24282bb17fa00b4002816f19722c7c590815b02ce32ac03084d102ae0ab43708c990e6a1bb416b8e95072209b43258cd4817706ac04340478006332425782bd17fa0c74023839505e61cfc3d686cf1b61027e39f87ad0d9e01a2023c00317fa332418e800502ce32ac085816f1972056c023822500ba054405f87430f421b940018bfd000a059c655815b00ba042c0b78cb9044a054463281ab01a603bc045404780062ff4664831d09aa32640ac80031932027c63f8bfd000a05bc65c80bb1d32335400d8cc902ce32ac0ad8b21163e011c6de81f903fe06c41158cd7073a185c749892a8457042c11384cf02a5011e5fe80031932332418e84d50676240c023839d19ad02ee05d8c9882b338cc66641578216055c0aa8221036102ee5fe8003000a05bc65c809f18fe332415e831d02b6059c655800b19ae39743a2878f0dea0e7408584d512060cec02080bb02a2085c05e808d015609743a7892a8177000c5fe800502ce3b44655409f80062ff4664800502ce32ac085816f1972056c04f8ed319ad027e0018bfd063a0e7405d404780062ff400281671956042c0b78cb902b62c8458f863f1d9d002e08584b8800b2ff4001800506120ca418e832f1986332466682c30016011c026804b195632642688e4880172ff400180050652330c161832f199a0c74664830916422c7c005809f00823754174847f08d611b4233849f0946334466a8159072a0e9c1d48cd7193212b43c986170b2e17ac3d1878f0e261e0472184df195615cc0bc80611d46334a0acc78b07b5027e0058bfd000600141978ccd063a3324184809f0752336432883e0813f2ff463f802d0016000c002832f199a0c746648c99011e027c1ca83a719ae1e4c05e86f50f1e1b54033409f97fa0014005809f0476000c5fe832f0e5d027e001832919860b0c1978ccd063a3324184861509b2056466b861719aa128c74e83d905d20c1c217801308e20e2404f415985861334183806118ca32ac11581070c2a050409f8217035e3b1c306400b97fa000c002832919860b0c1978ccd063a3324184815900820ba4233800b19320ea43c8400b97fa000c002832919860b0c1978ccd02b20c2402082e9094633546ea831d199232e40058b21163e0b541ca83a5074e0e8c66b84ad043a165c2f5879d0f4e1eb4392871d0df20d0c12980bd080e07b4046842301590b565fe8003000a0ca466182c3065e33340ac830900820ba4233831d199213541838061030e1e320acc00506122ff4001832919860c74664832f199a32e41618c7f005a05641d4805f060e13342688cd719561844115c70d0f5a1b3c033415999722ff463f80050612000c1948cc3063a33241978ccd001632640478159072a0e9c66b84ad043a02f437c86f70e4a1d943d387230bd6165c66a84a319b2190c73b4159800a0c240018bfd063a332465c8c7f0652330c64c875d0586135418384cd09a2335c11b8187043a21fa005c2c30006189430f8cd519ae3a741d384cd060d00165fe83ad1956013400183ad195612c475482c502b2002c16a8ccd17fa00141d88c7f089a32641d783b30456000c7328de2889b0ec463f8bfd05aa333400581591d520eb46558005000612c46f38cc30aaa138c2418cd51cc201b436b87650e2a39a466b863509e90ec65fe82d5199a002c0ac8ea9075a32ac002800309620e546b886d90e4a1d7c3c287a7079a0f3c27184e519aa10fc22b8571076232641da8cd70bce1a1c66c82b51b910ec65fe82d5199a002c0ac8ea9075a32ac0028003096235c436c87250f0a138c624810708b21b443d786bb005a023c7288c64800b0e5400186150c3a188c66b8cd519b20ed42cc8c99000a31fc73184f5198612140188e8f19a2127433885ce875b3aa40ac800b072a0b546668bfd02f23782002c599000600b46b880050da21b6410b87af0e4a388439a878519a612ac1d68cc307623344240857309c10ec625185da875b0aec2428e7283870b0c6f9415997fa3ad465c8ea9058a0b546668bfd000618a400581c302b20ebc1da83b319ae12b46f3822b99863994020800316422c7c2718e8908fe33441758db71be9)))) (q (q (ReplayFast.packedGroup 6 0x335624881048177023405d4b1f9aa2317c61d8d3b06c20c8c58f408d811a33846a883091876317c015880900ca359c03586d11b2602f466c8d3a817b124c3a6408d9876317c0158065011a02f425484c31a9220246fd8c3a817b354466a8d3b011a02f424d8c3b18be00ac404806506a201ac36881d51b2613dc6f8848f1ada19046b44cd5811a02f424d8c5f00ca359c61d8cd519ae33661998d49096b12d46694cd783aa13e266ac08d18be019461d84a909863524669c02b1c290236184808d01763562668c4c309f102f624d8c3b18be00ac099800f008634ec6688d03199e02f2668cd67096e317c4048065199b33343678775027e06bc63a4ccf99a630ea666cc3b193300ac033471f8e3e094a404cc3b009231d23afc77b0d9d1c8e26183331ca51b9e24c8d3a82af06bc0358e01027d02ee3af8d6c80cb359c03280bb1ac61b9c0ab8c5e8dcf003c0098011187633540ad8c3b1b720ff467081691a45055e05d8d630052003c05e8d03187601340ab806889f7130c329833509f5055e3678e0318ea30ec0268073035e021a05ecc3b1b8a31d40d5804900e601a475686ce817700a40078c3b02da3384021803f1a76325462f8329017632646a440bb890a30ec194816d19c205bc69181671a06056c5e98bd109a231d40ab8049034607f403481310da212946c98edd1ad101960ad8d6718762f4c5e88c5f0176019467080bd1ac6059c0b7831d1a06348c6668d48817b0194670815b18762f4c5e886e71a46058c681880900c202f2373c15b07fb30ec0468d590ca6335c05ecccf1a91023661d832b1aa1019661d80650612317c0ad8bd317a205b40af81691ac6340c691810b098a0f6463a8ca700e633446a482c500c21e940ab81550e46085c13881ab072a10cc04386e719ae085432980bd077202341fe8daa99af30ec77b8cd59a76334e1918d5099a330ec667c3171aa102ee61d802b02b62f4c5e88c991a9231d402480690da21b3c3438e030176358c0b3816f02da340c6918ce1199b018426881571993068c0fe812e817730ec0398049199233840af8d0300c202ec6e24cc9987600ac0ad849b0266065403f834d05ce34ec661c3511aa10b9e19982e69973193c6b64cab89a2055264ccc49187531fe09a813303fa31960cf8280989312d4027802b013e383a5fec5931ad92c8610c887e963f0d444db4a6180ae08642c649bf83be08d2481c4670265222624d813290670e3476d42578e3e095a404c4c509361de40aa8135031204ca401c4a702651f860828ce0801b00ec15d808f001a01ea3eec4331d851ef62c58d6c8f67366403f47af86120cc469d8d510aee1d121b2c4b102ce04fa1b0c36107de0d92169c03b05a51d2e3a5873a8f5707b4054475980b21eaa346c0ef0205188631087588bd7165c73f85eb0d1a1ce23d6c4450d0a1da2075c1df0415022e2678154811303ac38c40078116001c04447a787f610141b647a3895e121474347a192720f14494479d887e040a3cdc4bf092a160c27b4797892a13da3c9c34f1bd11d8e3b1837e85a70e341694791898218c427b478f890215e426e422b80ae08aa3c6c3bd11110b5624282d48f171e1427340b5816a1af2002ce0f0aee00123c3c5990c5e07fa3c2c77d0ef737bc2f4459f8b3e0b223bbc4810af213823b8c4830c4a138a39dc0370e751dbe2478eda8ecb10ec07a46838d06021a3afc64d0ebd1cfe10c873e8d07392c34147638d161cda273c4e708aa13923b0c49f04011c3630f870c8ebf164c27e475d887a03d23a7c34700e91d361a88df08e97361c3a24747878a240a3a2c48509c11d0e26483068e7f17a433ec79b0cf91cee1a88de887eb0fd41fe836c8e6b0d2c0134711810e1c4409f4731836a132c0aa471d87d61c72397c42f0ba10036377800c8e4b1344183472389860c1a040c0810d791c761f7836c8cf7127433d47199af637020abc17902ad1c5e193873a8e1b12c47274701809a391237cc31d1cb503a625880e88def12d475942f5809a0bd237ac6171c6d1bce0858da48ddb015c77246e9858639d2372c64b1dd91b7e02d8dac8db70af472e46d980b63c0208cc2a91c710416082811885a30aec16842d385760b4a16cc2bb05b1050e0838142827b041c09e42f3857a0bca09fc107027d1b5e39887008d8b1dc43b746c18ee21d2a33fc7250cfd1afe39286de8d771c9436c46b78eca1d1a349c7650dd11a463cb87188d0b1ecc34245058f7a1412346c78f0f451a2e3d0874c8d0f1ebc36d46818f5a1a02282c7870a0911963bd846487d31d8c1f446858ec20fa2006c6c100191a0e35f800c8d031adc006467f8d8a0032037c05500dd19f602d8eca8ceb04247184117891a045a31ac6611c7917a602d8e108bcf197c34145dd82d637922edc2c31ba916961618dd28b2b13146e845558cc616920c9c10d03251446330868c89eb198434844d98cc21a4a0aac10b02a9054e085815281db036c0764137821204da09ac109026904c608481308267042409942e585860b92175c2c305d512e6332851088b3197c340444d8cbe19fa1c4c65f0cf90c1e162830683d7043c0f542c985920e22097c109025d03d606e80f487c3197c34242e785860b9a171c2c305c501c602e8070801310e40044145899a05121ecc05d1d910f463308ddc876701846cd43b18586) (q (ReplayFast.packedGroup 6 0x30ec01886530c92356473f8d6880cb115461d809f1a7600c40c18c75009201ac3688705035a019c0448d030962358c2308ce11bd6065425486cf0eea019410b813d035616240c281dd06ce097c27b41ad830630ec63a8049013e34ec018806b0d9e1dd40448d030386085c0d6813c8387060c61d8c750092027c69d803100d61b3c70181ef038603bc62f80730109088625886291bc507be6918183187631d4024809f1a7600c403586cf0eea1b446c980891a06329c3768df11986317a0e1c0670122060c61d8c750092027c69d803100d61b3c6f780891a06033c069805f072a352425e82f28307027c6678d3a813f027c62f40b980ce02246818c3b02be058c0b38ce11a462c7c6b1409f813e358c0338041017239bc6b484830112340c61d816718ea01cc01580491dea0b94253834d19c2060c36883a500d5060e61d802b0d0e1c1403e810501c61eaa05cc0891a0630ec04f8d6302ce31d418481350d9e37bc05c8d59066211da05cc0891a0630ec04f8d63096231d40b38309026a1b3c3ba80490b1a395c3c181830172348a0c1c0891a0612c461d816700ce010410c8629194e138c0488487090633846d78d68817302246818c3b18ea012404f8d630962059c09a86cf0eea163410b8e570f06019c1e782b309c618543118267040e35a204fcc75187600ac03380891a0601243cf8d590172352425e831b0306027c110418380ce12640e140b980ce1264020808186663bd2033c0891a0630ec63a804900ca325401681831a46058c03386d10d9e1b540408d931c061c8465380b908aa12a425e84b11a92358c1778d5907fa34ec24c833318be01cc2c480870aa213e409d86150302094c0f78ce087fb00b419388328173022468181831a4630ec63a8049192a00b40b180670d9e1dd40d6813e81031b3c77387750da2041c5308219011e117c09e80810171060e64a81831ac602246818c3b02ce00b463a804919ae01ac3678775035a0d921e7c47f090e120c6708d911ad1060e0448d031876060c670815f005a31d40248067030a0ff403285890d9e37bc3688d930112340c1e784778bd235221e7c3cf1ab2194c19a84fc879f30ec01683cf08fe126423b43cf80ca12fc3d484f90c920ccc6b48e7f1a75060e032849b030616241e74477906634ea230c03f163d0f3e65c87a8844330ec024822086d31c84129422186660c246c44175894e010c17540b5890e088a044c065099631d461d8bd317a206d4044815b02aa054c00c800f016a16246b1816f02da348c670822119920a040cf80bb8a1e064a05ac065036a132c0ad815500c2352461d80b508d215bc21c84f502ea358c05d849b0932338469d8169005e348c15a81dd032a354462f835100e61ecc05e417580ca06d4265815b02aa003c0a98c3b17a62f440b7816d1a46338411082b5199231940ee40b580ca06d4265815b02aa0174030800f02a630ec5e98bd1016a358c0b7816d1a4633841108c7e816b352415e8ca702b630ec02480bb18be00ac039808d80d21b443678def1c06383c73c808508c202d2044c065036a132c63a80891ac63a940bd858900c201740a98d49194e085c05d808d0da21b3c36a8d930e0a37bc390817506ce1ea430a8d49187631d40248e0f1cf211541cc8d59066e194c32686471a76348c38e8d6900623b6c1c482530b6622421b3c0650b1230ec23f84690936125c2b78ce11ad210e40178deb020a07c427a81951a460ad40ee417580ca132c0da817b0b1230ec2ca84f919c211fc2348497005e37ac082856f1ad2065421c81f103ba335427a40bb98760c2418886e709f1022663a8c3b01120e94046cc3b026a317a044c065036a132c61d8c7500921b3c6f7808919c205cc05d408998760e9403287bd00ca06d461d8c750092132c243802f0da21c1408281ed02ea348c4048d690bba32540468d49076601841628e570f0613545e98bd106d20d9c23b856f09ea13946ac862909ce0f3c3a1833f0082128c702859d011208d2272c6430a8e19cc20383a30b36139223bc47708d21ebc2e986431ad91ebe234847700ca0d9c1b48e570f0613545e98bd11ab218a427383cf0e860cfc02082eb0baa108420384e581260b221e7cd510daa1d6c3688d93072a0bdc1e783791bd2312469d408d8d9e37bc0468c3a82eb30ec3678def00ca06d42658179017705540308d49011b0c7472a406598ea02346b180bb19c2121c66c8c5f1ace019461d80491b0104d6015804900d502ee6b3808d1ac6366c05d8d591b32395c3c18cd918be359c0468d630956019461d874509c234ec23f804319a61ebc6a440bb9876359c03281351a06013466c8c5f017631d209ac08d1ac6359c6cd8d991cae1e0c66c8d67011a358c25580650e8a13842728d3b08fe120c31480431ad2348c10281750269366e2bb8d509b333364032800118751ebe3d78ef49b23010c0bf8205026936267078d489b03354401584ab0aee088e111806a9adf129c0218ef499b302346b18cd798760e961968d5087470e941d1840699ab0ad46914ccd835e0d92002c4ab000931260208e6e97fb12641734b1f8306126c1018134901307c466a408d80ca359c4048c5f011a05ec68184b71999055e2498df0817712dc0158156811b019462f8c3b1aa2023405d8d5906562c7c24c8d67189235242618bfd09f1) (ReplayFast.packedGroup 6 0x2a142d28335152d117e0ad80cf08e610141fd845f066a1c4222fc15b019e11cc20283fb090e0cd622f833506d911ce3a68a7f1502057454240cf82b6033c239849509f6359c69b447382b6033c007813d011b10141fd808d0d0505e65a2815f164d0386594815f169d033e0ad80df04e60fcc070817908e606946dc8cc31bda35b42a180cf08b111ce0bc815b04e60fcc36e858f0ca613f427b833708e211bc2398ded0a7a011406786e508b11b76341815b08d31cc46b4417982b6119c234849f092a12846f6868302aa072c06781bf02f11a0e36e8683152d1b0e36185ba8d7b069429f45dd8bba1af23a6c74d02d2058c58d474d965a057c58e471196b605b458e448782de121a36ec6dd167a057c59146dd82ce05b458d46bd96b6059c59646839502058453f45dd82de058c59e45a582d605bc53f4487952e05a4591445f8b1e13146b1445581be03844118825004d0bbe31e8ee885cf163c24a8540857b163c24a8cd082f309cc1f985430a82127422c413d834a2c7a043c087173d04ee0bd807080fb01f436e86d2819f036c06e8cd881771cc41b84087957e021c56c40b582be01aa043c08715350236030836c810f10141fd8371016a2d7c043802b00e6037c06d80bb011a056c0b9817b026a2c945dd86d1090e364c3828105017a17740f68b7915de0104056408d836a01243988cab00ba2e3c58682bd011902d6043840507f60dc40bc840507f606d4655836c810f00ac0248073080a0fcc1b18b41020e021c58680b502c636640af8b5f164a118424d8aef1b36023c34182bb02ea2de205ac0bb026a380405a40bb880a0fcc1b18309065a0c8c5dd85a516f102d6039804916821c445e58087161a041c015840507e60d8c13c81350da21b3c72b8d930e0a37bc09e87830bd22e3c26480b50b1a390c22f84bb17761af40328589011e033c5778b5f046202ec5928181035a26841a88b78817710141f98363017a20245bc80bb00820b9a05ac1ab005610141f98363042e086409d821f16be01940678bbb0e762de40ba8b25016a121c2b884e317aa185474640cf899216240c2863d035a13dc5bc847f0e99021e5a0802b0092021c17781350da21b3c6c98def0bd22e3c22a87750b1a085c067445588aa12c425d8bbb17a20514199874d16f10bbe18b832d06562e3c5dd82ef1759033e3678def01be03742f48b8f00be033a388c1af096e1c42043cb4100560124039840507f6056c0b18d9902be2d7c592849b1b36021c72586d306e212fc2c484f9061201a26cdc15b035e2f2c2c487a90c9e2f5209ec1071c061dd409f813d0106117c0598680816b057c19684b1016936665a0816717753646240816709c1362620d866c9b030ca41978b70995701846554d6d8b0a35a620283fb06e112d618b84b49acf007400f84bf1a7505f628384cb04f212540be879b1c0a17c411a4d63892a13e26acc399038535465be8af116c6019c6618bd695e32c9c5b1846115e105f6085817d1a75352606d80dd020534ee24a82790802141c3cd847d0c9218f42aa4ae980ce3a9c57447078e0e01fa62fc03f18bd34e631b8aaa9a6f10141fd836a9a670e540684d2380aa3bca681c229019d338606f80db014d336622882b70205335e0b1806c88e7037c07084728e2f123c38b4cd5823637c2669c355065237c2667ca89008629fa664c2c506e9330e10281308a5f01e407345258a4a14bc23e47518d4e1d42286c6650a1a101a65cc0c30192009a342c42b08221a1262fc20918bd329e296852308f9170e2e185cb08f92956214842b14a932761918321187132566978c29065a34da63fc30306dd31d6148845898cb10943a84c5f894a04da624c5f5086a13d231ac69f0bea18d261dc5f50011110620684411bb11dbe2b084d88cd316b428d86690f6e1c6c3b74c0b899e054a5fac3030ba12fc61428d948f6b051439282328dab1b543da4bd389b618b258fc4a102651f862178ec289cb026427247bd88e23a2a3d9c4170cd90e8e1d183de8f5f10e426c47ab894204c23cfc5f709e91dbe089819a8ea705141b74751852236523a0c4171bb11c7e182836e8ddb1aa4373c5c708b11b563a883928d830d2c03a46878b6619aa2d5c3f706c50d9e24f8ef486af0d9c1ab459d8996054a2cdc6d70ea5165626d85808aa304741064547860211f2272c5a7041d11063dc86c5088111de1e283e4879f104c2d5866a874b16ac3d84391859a0efc69943678d821ee21b2c4a502610b9624d813083df07bc172805b00b22fc2172c1ef1816015c5fa41ef809601340278c9c8387013418d84bd00da37e417941ad89321d020c1c80903e21c7a05dc497093234e205cc0bb0501027e3678775096201341b2829d0b19022631183cc80cf0e443b7406598760224681806700ca057c05c803f19c101960d68183187631d4024809f1a7600c40358e570f061b3c3ba80891a0601942c682170386358c24284e30c2a07bc159826683df06b40c18c3b18ea012404f8d3b006201ac368870500ce07b410187e0838702246818c3b18ea01240c1809f1a7600c403586cf0eea01942c68217035a1b443828d9300ce11840e1818519c209a424981ed020901960d68183187631d4024809f1a7600c403586d10e0a364c03380891a0611542588d6308c2338408281ed00ca070c0c282688387))) (q (ReplayFast.packedGroup 6 0x10f434a45bb8c0211f22d2c5f70011157628c87b28aa30e8419f452f85f60dba292c277035114062f885fb08f913962ac855d08f91316219837081b30c5406c448789623642238c04d19ad015602a8eba800b0c54002446986421d2a230c30f0f450c961a18324847310a411c40f1895603c2070c48301c108860b2822088bf0a1c2a84455809a333205ec035017910661e58746880310bc139421f8516087a0dbc439036d0ff620e820082af00f40ab43cd884a1d421dbc4130d0d06b626181ac80cf0c9c753403b8076019a02cc0590db5044625181108743010c401439b884a31d21c7c0610e490e36021867486eb10341bc844686d71064297435988361bec36580e509ca1ec219ac5f10bf61492192c76106bd0bbe21c86950ea61d72172c6b51b390b5e2148411088909f634f83d084f3032c3b24273883a114a11cc3bd0741089621e84f4843f171c22641f98abe0f420dbc5690be614420c2c04106cd05f629d85e682f3159423e41538ac21a3a09fc5f31c3104c61ac835b080d044602082ea81e3120416b408189320202070c4ad0c2e138a06cc05b0009033e0bf820e817707e409f40b3843202fa047c18505dd01ee249803d00f5023602d86f6810f00f42498dea80f737c46c58dea80a33a143b8401f87f609e420085550ce213d2006cd9f0cd9002e043800b011a0fec00684c300f61524202836a801b003400f805108e6163c24a815b09ee193c0704051811a01ec2a4801f0b1e12540ad827d027a069401f80890262023c02880b309ee098c0dc81dc8167163c24a80b2811f12540d280890b1e023c059c46f1bda1502047c495034a04c4044858f09ee171c6f68542811b007c2c7849502b6130417784f708e618c409e803f00a101ee00f858f092a056c202827307f60fcc03d8507097e1e6c6b1808d08e6192432784590a7a0db41998da6811b12fc283858f092a09cc13c8109027a069401f8017026214fc69d85c3041d01ee00f800d092a033c0ad8b4502f22ec45ed815f02c604f40d2808916c62bc4014813116fa330c0f6832717ae35442cb86190d85007e0ad840507f60dc42628731036a007c02e817d02a500362c7849502b6003426284f7011e003403d8a7b00ba3a946b4407b82b60034262840507f601ec3d28153036a0dd203dc15b016212542c7800d098a13dc13c8d39046900360678a930b1e12540ad8279150201ec53d800d14f2023454284730462057410c813d199e0e34471408d94f62a4c540815b07f609e420080dd05de0ee411c8aa7043e0e6c4bb82b30532288a006c07b14f62a040678a930b1e12540ad827d07f609e420080b308e60bbc1dc8239154e12ec10f839b145e003422a8d67153e1a54519854f037227e2006c15b0b1e12541778aa7019e2a4c01480411512003405d8a311c26385a03dca8102b601ec0468473016700fc09e408d819e2a4c2c7849502b6037c1fd840101ba0bbc2308aa714fe12ec046821701662a24670800d007a003c0688395076e130c27b80bb8c2a19242f58aa28167037c06d8e06811b0fec20080dd1b42034c02f83b680f7033c549858f092a056c139827914f201ec044847314fe0bbc553808d0426385c551838f03ea2864047c64f155502360ad840507f61924391879b06d50226021813c80f729e40678a930b1e12540ad8a89001a01ec0448473027a003c3c88a851502037c13c80dd04662a9c06c821b09760e543104089892a056c32484f708e217343388aaa80f700340678a9314f20e3401d82bb1502041c2c7849502b62a8c2478e7f0e661ce43cc805105de2a9c25d8e170b2e16ec2da86b903ea199c28086bd14fd01460ad827304f211cc10781a505c900360678a9302b60c2418682bd1519002e04380cf02b6037c06e81b7011a0444250813d034a00fc661800f0052010c09881ed001600346678a97152629e45518485064a20cc31187390dde1e6403d85bb14f6165c6818aa6801b01440068089167a2bac5e08b75009a123c1938ef107f9022606f80dd02ce36045708b4915ee2cc475386230e721d6c69983cc80a32ea40b38b38801b00345758bc116ea123c047400d82ce36045708b4901122cc2005c087011a12840ad81a5026207b40db8cc3019e04f4021803f0052003c08883fb0802089400583b900a202cc0068ad515a62b2456d8acd1b0202260448ea681672c2457f8adf160a2c54588861d090a0ff41c685971df90036024800d17522dc45d98d811de22ba2006c00d07362f145c28af5090a023e1fe80899b2e01ea006c0dd001a03c43ff400d81122bd40068ac68113012406e808915d62bcc5738aaf1b0212b430e8ea7071617ac15d80730e7a2614059867e8113003455d8ac31566360430e8ea70b2e1b0a006c04900e600345ba8b811b0202246e6806880a30fec20083b90052333c5498a7914e229ec53a8aa7057601ec1c6808f00e601441cd86eb10721a02046c15b080a0fec341808d0175089606f83fb0802037402e8071044a1b841db80d8836f06dc19a84870e210cd654285a5152d06de0ad813d0bba056c0078468819f056c202827307e609e40678335094204f40d2803f008604c41af820f036e117c2ee41b78b1e0b9c32381b68bbb177454b8a8102ca2a1222fc405066a056c09e800f07f602ea19ac0cf02b610141fd847308be) (q (ReplayFast.packedGroup 6 0xf2448d45eb83fa17aa0b5c6611c11058638d879f0e4605840b6816a8f3f1c6c0b7816502d51c8e5fd816719511c6e38d872302ba05a40b5472399e2057c60f471b997632bc0b18c008dfb1bf438d816102da303a38dcbff02ce32b237eccdb186a057c67e468191060f2c4474525850e0104292466992560ef4490449784ee09c4109444186ee11021f7c4970512036c34c86a50d3e157c21c861906e20dbc1f783490696072c0ea81d9032609ac33486fd0dee31fc3404711888a1da436582688d031a5433886808d73360c35c82808dfb0a2407646e59ae60aaa334c109021e19a209cc13919d919be43983c910d519a623d846d0e4517ce1e48886896f093c121897a88d333bc68e8c511a2e346c68784b708d1091e4b08981048e25d22dec40f081a102c53345ad878a0ef452544978abe10e406d82890cc2077c140849706e20d240ea81cb0325125e1a5855f08720dc220dc8f3079223ea20cc41912560f0c4834365841e16641b243c18d8a0f921b2caab0e21006600c85f284d3226c47e874111e1066e21c8dd70335067614d82991311066e58684f4825f01e428e819c8153234c07e81d30836075c5938d9d087213642b280f9078224c427a85bd04d2222c09785ff01520a14592819b0b5a280a054c88b04d216f42ce80a9164a19a2054c365092e02a437e87fe825f16f42ce866101a61b944998285025d106e0eb8b271b3a10e426c856501f20f042ce84f50cc2312415780d30dca16f420d812f85662bec64d8bf315e6057c0978c968837258c14f89a2878303f40e9893103ae2c9c21c879f11160f041428932833727d44ae8a1f14de066c28d841b0e361edc33785b314d90f060eb8b27087224c43cf888b1bb6200c4998365092e02a437e83dd13b2136c6408c93022627c41e089ec93b3287c1598c7c8cd327645018669140124ce49989350cd2229205cc0dd017203d2593c1c9126e0a9445e4b25853a2392579c0110026064c7124a1f943e044c4fa45bd8b7a222a401caf311151b9637288e489ff125427f45cf894a173a0f2c47d002e04da05cc1eb0501008601081e5017108b6132880283d708b40f54b23886a13623ffcc851912058463e45378a6e171422647a981ba19846c187fe892f0a143d48497092a11320f5c0950b4207aa4f9c28d0d0d1bf637e88508f57275408989f286cb0d943d5844c963b024c6de4af78e4e1b2c57b4a6b899a37da36dca6b0a321b6a535ca6b13e505f6147817c96370a3c2df84588a9b0a3c140426184c208ca26bc54d09ae15fa2aac5f70d290e761f5839c870f0e1c2aa4b1585ee0cf2588caf11b0a0eda51bc295053628da586c13f0b5f10842d74b09868606d41b845af8a6a17141c445a98b5216bc2324b05898611f257fc4210a6208024d0c69903f1247634b89a08dfb027448e419d833a1bf41b546eb8bee1a8437545b98d3e26822d6c5ad09b634a42dc8d2095ef0edc48e4af5818e1ed2579c8d3049a24ca578c415013a0392577c6fb01c916f6472823f11a516e624b85ce88af16f422b85b895d710ec3608d7b004d033e067821295d3377c5694ae78516005c2e18ae1841e00fc10642298bba08a43ae4adf82ca305a535c51f14d52b6e21e8ad9868615b41b8474f831e1d3a56ac18f0d812b4e1058aab02652b36250853e95931994760456b8ace15ac23e4ac7892a13dc237853e9587031c06080268ce3198c3384abf887a1a5455dc75d076a0dba559c5c70d2e0e6a3ffc4210bce149c3ff474b88460a243a54aaf8212043c106454786e20dbc1a485469557082c252820e954f0d241b84aa380be035254fc4a50b992a6e21b80f4846b17dc11a4a97869e055a549c43b1d851ebe34e8a7f0f5d066637e819882d730245fc816b18211ece35287b294ff159453f4a8d8b2e1b0a3ffc65f044a0f4421e84c70ffd2a2610380ec950b132c2b74a818872136427a8565068d29fe2b485c294f70be41b745ef870a17bc2e086dc8d7b1af423e4a7980e2177253ac56d037129c60ef82308b0f161c1b747b18f62305a3d4c4f70f5213043474a318a921eba0bcc439036e05e426c4a2399ea305c0b48cb29433077c2fb823293d719040c3459d8b3a302c34749a18bee08924c2c38b1a2525e62fe80cb0469249e2ce83b291c7108c10043b387660dba3d8cc0702c230e22ddcd750f6202642dd46ef887a1bba41cc55f0d2920ce1d08210904b1a5c6ce482389e20cf2401c5c90246084219cc2f906711c7e2b5871f004d19ce3398d7b0b851ffe6bd80ae8f67157c3d747a388723b0a3cdc2f706dd1e4621d85631d851d8608786b88eb715841e845ab87d616aa3a9c665031a0a02094c2870252172410647518bee1baa0cdc51b03351d3634f8e3a8b4b1694172474788361d1c072474b814603b23a3cd850f611bf638d86fc8e4b0b6c1b047238b9a08320aac05d02a91c462e6820e8def028405180268de70a5c14c89708ddf1bcc02e80f48dd710e427a46e5924e02dc43746dd83c61552361c6c300751b6e28d89ea82a317d40a846bd869212e235cc1e1004d1a1e21180ec8b77169c10943478c0a16ea1a2c345068e064a340c4cd0c1d19d614c829512f119c60f182808c4311ac233860e8a4b1494109461d8502360c0c6847c8c330b1c66445fb80ba1bca2f9c02101a917ae0fb82808bbb) (ReplayFast.packedGroup 6 0x126c24a8257088218dc31d811b09da125424c84050a36074c1ae889d114a0f1c45042d9998e05a4689411b880a1264275849b09da11fc31e86310c6e11dc080851b0a32046c0e986da8237046c1bd81d313cd046e0018d2f1aaa128c01e838b02360b62251c0031aaa07c468c447784ae125424d863d0c6e110661e8ce302d2349220cc38f081317f43d242e987160ba2202c257070f126c31e863b0c6e0b3e68f8cdd02d230da12bc4ef09321254275849b0c7a18c431d8637070e106420086370c7618c431e84ed093613ac24a849909de0e1c20c847f0c2a0b3c12b86150552102428d867303a6265212bc34d1a6a357c2348d350b66347c66e82a9007a095c08242cf8c6e18ec318863d09da126c275849909de0e1c1548615137a27542208d35139e0b3c66e8d5f1a3e16cc202446999ba357c68f803d1012115e6c582d888830f1c4e74419911a221428c82a90c2a10266b58d2519c634f40f8803d080b095c40443e19ab60e2c69e43b3878e34d21c8ce0b08ad0e1e2778631092a18dc182889086bb10741ae8452860b0a1422643038b8e0f82134c24b04d10b7e29886990711066e34b819a856f0914134c72d08ed091e34e8dda846f10a41e2844482230edc2d986d481a31af41b74017887e005c1f780d103b20ad42c885930396162c12386af04ba19441238237076608ec14480db01ee0e741b789d901da360c10180a301420c0c49989870dfa11143968110848f0a242128a8907c108de20482010b79082612e8a1883d30a3c29b41e383d20e1a04fc167013d0036207800c808b017c3da401783aa078c06883ef0b1616442c981d90396082421f825d0d5e389c1b7839d1ce232ac1f08205040e005c1c88668802f0e741f085cb008a040c100843b154e005a022c6fd06de0b141ce8103040210ec171890306e21d94022834b158508262c581d9039603440f1826b0ca21a9c2c9859107de0e741008209046e2c54499423792ba23bc1e388f2841310fc081843b06e20d2c1a481930e3627641d9823b046e1bf41238b1504122624222424792ba110211bc43f020603742f542098ed21dcc36586cd055609a20f1c2b701a307542c580d0822326d4153896081a3072c0ec85930b22076c1f78571087e0dbc1ce820119560344353828b07c239c42e581110946078c07b80ed041205843408469098a224c153824683c70e74100836f087e39c414583e10b9604442518cab13b2040c21d837106920d2c0c9897b0722106430c89a312ba078a068c36f19560e74100843f0d5e0b7c14480f701da16f405180a1060a0bdc53d82fb01a218844c3843f0d5e0eec31c8445046e1da4365895d04d10c161ce828901da028405180db087e1abc1b78cab080a0c14262cdbf028a29c2182c5bd06de32ac4ec8d830606151c2628967060a15422a3c95d130e1c42202c36f0c860f6c557830285bf10fc357836f19560b14176839d0402040c21d837106920d2c2a382f70cd60cfc1d08161120610143b28dbf15860b7c280440586de0bdc202893392ba2562202c36f05ee0bb42024903900a202e14d880a8cd710fc35783bb0c7236fc202c7650162257438d8a55088a1d9c3b487550df6101433582a1073e0e0c527466b93c629141b589508a8f10fc08186af06de151c335865b028a1d92335c43f07b60ea43b24441936a26cc4c889a7135210ac22045478e3610fc08186af06de32ac2d385c90c5e17042a3813302c219cc6df866b126626d2335c42b088a1da4365866b053626ca2a3c43b06de32ac1628013002a151c4cc8aa30ec919ce44383c711050f2e1e58eb08c4326ec19f455182c20824099865b08d6184a262c967060e240c0b044058c4228821c8c43305160dbc1ce84c5060210141a48d830ce5078e30689ab136a26744d489ad134e257c1c84111858a0be42a8833f03c604441054987885610b4214898693bb0fe41b647359b0a1d02181c2c5098a0c0c39a49d987f2100c1b849bb82ea26ea4e9c05f060d2736268847c83c7043c0f149bb85d60444235865b041a077c30946bd898a0c1a0f1c27703c61af24d1c9a3186a059460749a382de058c67e496792ce26e41de89ba92cf0f1c1e189cc8bb7176c4b3499983be2bd45384967984e259c61a43e185160f8200bc33f14f6005c1754989885610a44e94673851619cc1f0472d8e5a0aaa4c0c42507c125ee06e8e0892eb35bc1b045258a4a0d822edc5db1a620c446a14967861e30aa2edc31d065234aa251c3b105c6176c251821092c7103c2058a4c82430484020821092bf177c2f28a5292bb0a6c499495991e60ef447a495792460ef44964933852a0a5c4fd49218822103420589568a4b010c2924017802a005c401c28b0b860f823ffc0a715a51ede1448761041e083408486f68f3f0a9c14f88ec830f042408581868e470a8c4cc471b881e104420689588c3b0a1c30e43ef8abe10e476183ee8c4327741b5894c8c33346c60e8cef02ce11a21f7c3ef0abe0bbc38d4427853e289a1f7c55f087e0fbc34c84270d4a1a7c2c981cb03aa1c8c21c837106920d2c0c9836f05f639c417b84050c320cfc081875d0f3e188406a801305d51e7e3ae866101821e7c175846d15d51e7e00a82df068d1c8e2ee8102896f1bec1b54247848e12dc4b3824512bd1c6e21f83ef0d4a040a334c669078a))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc31e807b193e012c629802b00d218ec31b863d1a3e01ec64f80711a2a0e64025814680e318dc31e8071007a18c41998ef51a5201040218211191632fc0fa88ca80f701c431e863700f63454199814480f718dc31e813b19ea01c431e86370ebe01ec3a485e880f71afc6358d1900f6314a03fc02f016901ee015813500e6056c0af8cbf074202240ca8d2506a601fa038c6370c7a344c31d8d1f0c6234a461280670e7a1aec018807b00e2327c025806880e318dc31e8d130c76347c3188d29184a019c39e86bb0e6637bc018807b022a13cc0388cf5009a01a208ac1451a2a046c0bd8114825312f4706411b80e204562f48cf4810f34bc1868d40807b126431d8637007a34d431b863b007a30dc31b863b0c7a13b4037803d1a3e0454277849b0c6200c4188861519ba357c0c18217047d00f608a806f025213bc24c8495093613b423f863d0c6218dc30a80870236055c6208c07184a00f41c581f1072220220abc6370c6218f423f84ed09361264277812900de045424a80871852046e18d8327198e34fc6898615005e07c408281830e061c2410b87750f3216dc22e8d2d028a1e9467b8a611941021e0438c3d064e34f2043c615010e0c6c1938d131a5a34fc6638145005e32840c1821704321e9467b40878a3614646038c4118520e2c043803d08ad045603784ef0932126c276863d098218ec31b811505b20b3c193830d080a301c2fe815d144630bc0308778822b01bc24c807b8c7a18ec31b8d1f0812344a037c129023613bc24a849b09da18dc037807b1486269c632821f03d216bc4a78a0713c228fc08980790a3a312a03dc06f025213bc24c849509da18c431d863700f627040f485af1372264c0ab89b680f718dc31d86310c7a13b424d8495093204a4037807b049232fc30a86370c7618c431e847f09da126c24a8499025201bc03d82430492347c08a84990c7a18c431b86151a520ba468942438492347c6948d131a4a32fc1d9803d02263b6c39b87390f121e642da84630a420de4251407b80f628440f485af141a276c50581578a3a0f8203dc21f121101be094811b09de126424a849b09da11fc31e8637059a23bc1c7806f133609bc1218a0480df0e3c31b863d09da126c24a849909de046c09488ef00de267c11e8d131a4a32fc28c851b00f501be1c781290c6e18f4276849b092a1264277811b11de09246898d25197e14640ab87331bde01bc1df8cf480df1e946058c6b1a2a06d40378d26877f057c612438f825218dc31d86310c7a13b424d8495093213bc08d82cd11de17dc1c783bf1386092468f83b314bd0efe276811b053623ba1c7c29b14250b3647781ed08fe09bc16688df0bee0e1e14d890a859b090c441426f9a26349465f85190a3600f466a4257877a0b5a094c4eb09da241431b863b09d612640948d3504ae247c1df892884af13ac277811b04ae22342fe88f90486239a094c2570c7a126c318863709da12642778129059a09bc1868327071630b4602840502ba17f43d28c1484df0e1c166423f9a8a05143d28ca5043233fa094c4ef09d604a418f830d111a13ac08d825711f2090c47386370c6218f4276849b047e17f40ef820d04de3502094c6370c7618c431e84ed093613ac24a849909de046c1c784c5047e095c47c847f0882239c0ef8129059e265c6ad851f08d11106121888c84af095c31b86310c7a126431d84ed09d6347c52e83b3930a34a212bc6310c7a126c31b84eb093213bc31d8d1f111a247c1df89290bfa110412b423f89d6235427684eb047e2412166c4ef09d6223211fc6370c7618c431e84ed093613ac24a849909de046c1c784c5047e26c44e785b3059a269411e8476859b17f42a389d0847f0b3431b863b0c6218f4276849b09d6125424c84ef02360e3c26283b3149216cc29b823f144a17f45288547877e357a29bcd1f078e100452b43b38c6e18ec318863d09d6125424c811b09da126c277838f098a0ecc12484091a3d11de31b86310c7a34a21d9c3b31492092468942cd8c6e18ec318863d09da126c2758495093213bc08d838f098a0b3452489cf0492347c689863d0c6e10261938c24859b16cc20482cc876716cc69a8d11077e092411f8a510bfa2892166c5b31362271c1668d351a220efc11e89d10bfa26921c7cc65043e07a422685af0712107c1c78a57148e28244f28a41136229241668113078e33121c7c38f137a255450789e914b609240898079188d0e3e1c7894b139e265c4e389d5078e01e41668c54871f0e3c1248a1d142e11dc1d9438f852a0e3a23bca17059a28521c7cd1f071e28b41e38a34871f17f41378477071e286c1e18a1c871f044c3d583c713dd09be1378145071e08c2262c4eb1275110622083270f4a32d40af8cea84af30641c58c22823718dc31884eb092a126408d825688ef32d41868cb6860b0574606425784ae074c18288ab060a03f442b8361025e245a12bc3051275046e12b8499093618f4318863b0c6e11dc08d44099abe339c6948d3f077e0574166830d14d234242048d4a88ef0b3c16c838b1882339c0b48d288237046c275891e85b30b646144441864e0c6c6868169198110162028c0702ba3092202ca2318520e3c1868c2e87c30f846b5435d86ba300c610815d18250d761ae816902c632c21aeccbd02be33ca08dc6370c7a) (q (ReplayFast.packedGroup 6 0x2bf473487750efa1764258823f09c202ec0f7c57316c901b6015848119a5015e1aa8df0800301b402b800102b6060459f86270e2a395c0c08b3f00b301340ad8c9915790006036827b0462000402c81c703de2be45a1821d0ae6239a0f7c0590c3e12b402b815b009a189c38a87751cae1df413781c702b6326456040598c3e015c0ad857103a20164273832d06522cdc5b781ef0719016630f877d0f021e0c3ba87211cae189c57c804b043a094c05981ed071a2cca000c06d00ae09ec118815b0002074402c8215968e07962c58b5080b3016430f84ad009a189c386877506120ca418e877d09be11fc0f281ef83da0bd20f2c6650cc60424121838d03ca13245bf400180b2071c0f7848100022d0a0f7c61f095a137c3be877503de0cb43138215168d07be0f7804d01d107be57c821d11cd016630f84ad0ae2071c0008b4315f22d1c240857900960854271877d0f0637bc72b8059016607ba10ac329063a07be05d8b34838f199432f81ee8003013430887151cae000402686110e2a395c0598309065a0c7412180bb1ade2dfa05dc4c902f62dba02bc18102b62a645418a7d0c3e02ec02b81f11542132454781c70dbd015e0ad8e690eea1df402b861f09621c3426f8309090a06ea0f8c6650cbe15c42b98a9d03df069456640bb82b605ec54582d506422a42036c18104f608c40ad86630cc202ec0368a99150629f455484b1045613343ba817b0c26182c3be8a8b074e18546f18a9480db0b1433284030cc609fc1fc83f10cc204240368b3f15f22d3402584cd14d605ec30984a516660e9c5a580b3167607bc368406d809a01b42668bc7162e08ac38a8e5701662e1c0008157861235ba059c3291cd501b602682c50cca198c330810902f611f423f84a502ae01b40598613074e07c2059cb1717be189405941f18962013433183f90cc20ffc1dc860b0c2a02cc2718b0116262c1c0f7877e80db055c3318661178e2ddc5e18613006201b41d386d1175607be6c9806682af198c3308157178e2ddc3098327074e2eaa0abc6630cc20cbc1948b8716e604de1d386128177060413d823102b604dc0bd80bb028e055c18e832916d9055e0e38a8e817707bc33186610176055c54c8a8315522a2c10c860b090a185405f4157817608540f840bb8cc619845858b1716062c040ab86130c160e5430a82f31d0602ea10ac219042a1b641158b8c842b198c33087130e2a085472b8e6d00da0e540188613170d07c63318661167e2cd45a68b330c16121401886150df104de0f7818104f608c40ad8661095204dc59f8a8315f22cd45a6831d03e21b3c72b8def0f060bcc3ac8771072a2cec5a586330c1907c618e8000826f06040ad8137098e2f1c5548b17172e0c7473d822a826f12a40f7818104f608c40ad866109a604dc10c8a7d16162c0c18e81f10c1a154c12a41f196060c7423384a90cc6197c1ca85f905e61adc3c187710b9a2c4a09bc4a90302056c2c687130e2a085472b86b7026e0e540f88b8d16062a3c73683090652090e6b78b6c83e30bcc18481c7063a35bc0a341c786122a6418781bb9ade2a2a09bc15b095216343ba877d0e261c8423381810cca197c330860d0c2a07c412181ab0376071c29f8137059a2a645508a9d04df12042b984de826f12a40ad813715323a2454e413788ce12a4380813704a507c6254815b171a07c43b88b990c5e2e520f8ca8f065e07c45c542438cc2183430a815b095216343ba877d0e2a395c389872108ce060412a82430ae2074413782cd15320c5454842cd82b60c74129814703da0e32137c15b09ce2a64129806d026f07b4014813684ab29f4585831d0ee22c643178b128487090c184873e84871984306861504de090c5508bbf063a095414d8a2a8487198430682cd1466090c51542cd8cc218342a78a29048628ba137c6610c1a27dc4fc82438732090c31c8bab063a2a52121cbc9063a2ab211fcb2f15fa2d5436f8b6883e72dac30f8be283e318e45cc4183899a0ed4309417b8cca198c08482c3094e11f20bbc48907160d3c1684157895e12c459a4147971a2ddc1888a98824312142418b82822b0de428c800c817712141878e34816b12c4271408183e61b0a03dc4b1017501be27e806f098213e2021c28b083e1bb201ec6370c7602d402180710c7a18c431d8637007a01ec0bd8cfe80f70454195813b00f602040bb8c1681030cac603808103e2048402088cf17dd04560bd8cfa807b18ec31b813b0c6e18ec318807b007a010c08a818119b9045631b863b0c6201ec01e8043022a0cac0c08002822b18dc31d863100f600f40218181180d01ee6af8d550656310201ec0710c6e18ec1848145022a0864021815b007a185403d8ef4822b328c652832b17ed01ee014818280870c2431d86370086106409d40438c6e18ec038807b022a0104318863d0086003c260811b04220c2409d82ed060e17f443e887f094608fc1958c4103e2301a09dc13b028e351418b8d4c828f0c6c1958d40827730dc6198313185d046e511816302ba301a08ac63b0c6e02d2043c0871a8234b418f8d4480f718dc31d807b016b02d46148c37063e30ca05ac0b506560c9c69740b59a6a0c8c6a64087810e34d41858d4c810f0bb4189808680f70c2401e8ef480e301c431e86370c76347c612832b1a3101c631e8637184a) (ReplayFast.packedGroup 6 0x2ef4028861b17922f0c35682510b9d014632f8661147228f428d89df17920734356404f8cfa04a2023c00503022a6201fc6650cc60b145824005805a0004028800515062a2c01f805314ed00fe01f8a8f0962056c3318661008e1df43ba86110b1a2aa410b8182808f00fc547805f090a12c40ad8221152a0ea40238aa90c3e03a426f830903e21d0c55040478cc6198426681450c120c2430a84e2807f1214258815b00b60c3c0748aa9007e08843a28771152a07c45528aad07561e1c550403f861e016c2a9400580a2056c002803f009e118418e84af008e019c2734047863a013c2a9403f800a0144016800102b6042401f8b33009a011c31387750efa01b41968b6e80db12c438680679d1215c40e38b7a808f2db43318661170e01ec1da84cd028a11fc3098309042e02fa01fc00502b61214194803f1b261dfc27380b50ae2071c5a18579166d00fe0ad8001005a001406c80670652121401f8e570f06138c05a845d169604840408ae2807f056c016800501b20ca401f80bb169600ec571403f890a00c41948df1069a056c000802d000a036403386650cbe042401f80910242013402380bf042e02ac091811d0a8a07445c8806d156d0746332840304fe0fe41f882c5154629ac1d48bb68243024401f8665080609fc1fc83f102122cd45a682c514d6048c05540678652121413d85d9095a08cc271877f0efa364c3ba8627166a2d2c02f806700762cec57183a91b750366194848502b60364256845b09c503662528329090a1994201866304fe0fe41f8810902420b1423e8a6b0952138c3c18e5701b1048619484850062198c32f8b35172e02d43c18e57008e07cc5c5400580a200b4000815b0cc6197c30a86290c3e189454f800481b32d3405dc04d016501ee332840304fe0fe41f88b8716da0b1453540058cc619840908bb517be2f845a583ab03fe01343048bd9099a2e540028ba480a301ec02882ed09aa0cf46b7405180f602ec18e804f094e00b40ad86630cbe03640288b4b0b9a190c5a8405182f612a402840d9817601ec0bd84a7005a198c32f80d9098e07440f9c6330b9907460ad831d02f612a40e88ba3011a2b420e8c31d0ef61df43b88bd9096a2b1206cc07b01760c740bd84a9005a056c06c81d117be1e143b841d1894e198c32f85cd0c862f8a06cc31d02b60bc205dc07b094e00b4331865f150602ec06c85cd0c862ab206cc17b02b62a942418d6f00b60c240748a91155203642638aa0817705ec0ad8a95063218a47628aa9098e2a840f8878a80f705ec25484a7058600b40ad8665080609fc1fc83f10cc209ec084807b15062a3c0838a6b099208cc5548aa10c3e086c0f88aad0176071c51d8827153a1204281826f0efe3bfc2f18301145d02ee0bd84a902b607442c8838d153a07b413783690f0101ee03d80bb1722071c2c88b98817701ec01680bb094e0b0c332840304fe0fe41f8810914d6087411581a5038e0e342c881ed03e62d4417a8be284572d0c0328baf009a0cbc386407b82b600b405d822b043a05ec26483f9094e042416183f10cca100c13f8a6b090212a403d861f0432137c59d8783065e113a03dc481169a2f745db804d065e01ec0d78adc845712040ad802d017605ec2548b3504322e5c2638b9304561df43ba8455159d08ae0ab84868433187c7338626817705ec2b881c701762cd45c8804d090215cc5c984c704322e5a05dc17b094e0b0c332840304fe0fe41f8810914d6132405d8bdd0ae6019205dc17b099202ec5e68b470902013410cc15701d102ee2b985771741011e1978470805b2a1c597802d16a605ec05d8b55098613245ae8b65043205ec2648b6509862d74023877d0eea1154565421d866235ba023c17b09862d740ab8046817702ec0c08b5c81772a1c597804d063a02ec2a9804683df00ac0354047890e2d840e3859116d500b6597802d16aa06045ae8485150e0c4425e804d02b6011c05dc571038e2d842bc8b56805b19943318109058a00b45ae849b160900b6597810900022a1c026802d16d212ec162815b065202ec2648b6503de1d1410cc5710ae6071c5b041ef865200c40268e58817712ec543803102b61994331810908fa12840918b6104321dfc6c9879316ad00b6162815b0cca100c331827f07f20fc43308145076a133453583090c26182423f84ef042e185405f8b5c8003056c13d8231030200045438b2f16ba2bf402684b101762da410e802d16a608ac24286630cc21d1427185710c2a071c3ca81ef16c108ae3c18e57016500b6543818116ba08740268665080609fc1fc83f102120b0c2538a6b16aa154c0bd84c716ca0fe408482c307e21994201827f094e29ac5aa8a8703022d7410e84b102b6198c32f822b16ce00b408e81a50b9e2d8430a8e888457120c06c8b56805b0e341fc810905860fc4332840304fe129c5358b5504ea197c13d8c5f15ca00b46ac8b590c660d9210ec329063a2d4c5aa84cd02f502ee0008a87165e013457e818116ba056c73487150eea395c3be80bb043a0c241948d6f16a508760708b6718be35c457240bb830200045ae8b2f02b62bf473487750efa12c454381a501762d8419687768433198c32f84850652138c07086150b9e2d9a05dc18100022d74597815b15fa39a43878d93150e06945b08ab100da2d4c0ab8481165e))) (q (ReplayFast.packedGroup 6 0x1a740be411f993a3252027c04f023d048614586e6823f1f1c15387f6823b108429f4107858a0b1c21c836c81e31a5c3a840e9896e1da2070c4390ade0dba06cc531079903462d88d78817f0a3c299844c81772bc42cd839281671a74054408d852203b2044c13304210196141806480f7171c145820e80db077c11a40679a5e0d5462c406583be0964107406183be0964118405b8ed21b2c1db4059883e10c434d845280af0f043dc4055886a101a028c73506d5013e16282c708760db2025c5a701321d1a018c32d090a00c46f88dff007d011e233846f0a8100fe024832d00d500ee0398054806f146c016c40f0cd9001607181028003000403381748003000405f800500c203c2002c037017e00fc044802d007600145bb8b3f0062122c1a7804d1be21cdc39e868b0d7601ac0b18b5d0cbe19841be837f087e15c403d8bc8800b00dc044802d007615e40238b330962059c02684870efa1dd42c680b3042e02fc01f806d0076000433089b713960cfc1dd805b000a2e1c4e485e507aa2712023c02d006e15e405f808900da00ec1a780591b261dfc243804f02de2cbc0258b4b00a21e3c05d86171676011c5a64051895a12ac5a68b47008e0232027c03b011200dc016857900b2364c3bf8487069e01b400089c70e8a12ac10a4037805a00dc0748b7b06a22b0201bc06d023a02fc01f806d020e022401880bf007e00b4068833f00da000433084851bd21ccc39e8d930eea1aec3bf8057139603a42428057017e022401d8037168612c402680b50b1a085c2ef805b00c900de2428057017e022401d810900a212945e780e100ca013c01b4057817e0224016806d007600040b7816700ae2d845a1804b008e01843988bcf00ca2f3425686170aee1372068c0bf007e0224036803b0002100c4db8057177a059c5a184d100c21cc406840898112036401f8a8e81130364547806d0112015c54e411d80ae2dea083c057177903c639889d8817705dc3118d930efe1e3a046cb4b16760e2c0f28a6481130224162802d00760004332866302122a645508a8b099211f42528aa5011a29cc2bc84810e76364c3bf84dd09622a0c0308730811b185c311862515522a540238a86811300b401d8a99151629cc39d87370d1615d405d40818c9e13da025c6630cbe022201bc04b161d00b6036802d00ae2e82016cb6f01b22e2401f8b9d090a00ec0408ba5023e03c408e8b5701b22e2401f8b9d01022e9408f8b6f090a00ec33286610992041c04685710ade06d455c8b37005a00da046c0d9171200fc5ce811d16ae041c0408ba5023e2dbc242803b011a139a08ec0d9171200fc5ce8081174a00ec000811d166e1e940308217044e2e9c0908731174504862b986890de9047606c8b89007e2e740408ba5023e04745b740f197460234078411d807e2e74242803b023a02363bf8d930119047608e80b4810303645c4803f173a0b145b786650806198c13f83f907e2197c08484a500a229ac23e84a909922e8c2b98081174e2cdc2428b5702ca0864548411f8c2e18943118ba716ae011c5cd411d82ce2a42083c16f152103a6036805681b30bb405fc40313b902ee1a9837e80af199432f84a100ad02ce1a98ab4811b00dc55c4057834a151201bc03700ad02262528081840a175203dc2b50d6100ee184807b076200ec040831706222dba040ca9106162a2a01dc30900f60ec401d8a8f16da0c8c5c4407b861235bc036c40307e20d7a01dc03b00d9019e000840307e202241b1403b807600fc033815716ed00ee0338309065a01ea002c6150cc619845b9800500762e1a002c6150c3e185c5a98005170501ee6b78b6e80db019c18481ba80cf019c19083291521019e01f8067153100fe084849b007d019e1918b9c80b7198c33084cd026d00060b980008097012c059405980621e4a028c6650cc60b144e6404f8756198c33084cf045e184a000c17f0001011e33186610c7e00ea002c6630cbe001201dc4cd074e1822016cd870169001610285ce800306040028047000200b459f804f00762f1c0ad86270e2a395c02c403b87f200ec08483f10cca100c13f805116ee0b0c5358b8d00b60c6c033405b80a22ddc0bd84c7177e0fe401d810907e21994201827f058629ac5c6815b00b5014601d82cb006201ec0368633175611c43688d9301022ef424580508103199432f81a50a8a317c1a682d315d901b6165807b0076199420183f10cbe01b45de81a506be151203dc309028a051a036cbc3091e0142033cbab0c722f22028c031157a0d546f8873d0d7611c201dc04d02b6198c3308467094a0494253812317862ddc0188051171a051c25e803b0b1a085c30983950756070c5d5405196ee2f0c30a804d02b6198c3308145076a0c2430982170076163422e808100a100ee3878d93007601467148aec809f06040238005005a00040ad86650cc61984084806702f62ddc15d804f058a11f423f84a1094a047c5de8bc300a20ed43044051967e041c32f827b04662f1c25d821b0c4e186c2cb82ad147a277c28b8464809f0604002806702f62cfc0ad8b8d028e014433186610c12182c1ca8217009d019e02380050302056c02884cd098e2e345df8abd096a2e7202dc08d15ad01460028181167e011c016815b04f608cc5e3821b0c4e1c4c39081d902b6198c32f8661038e) (q (ReplayFast.packedGroup 6 0xbc4136400b811e0424085812508ea02940ad846d09ee046c3298401068613e4038815d037e074c23c802508f60b1c06f832b0592144c00580ad0206108c6d38407035a0382056c47908ea10ec112856f1d85023e052847908da023c29e815d037e074c0ad80a508ea11b40858109015a13dc038811b0c920e6c12a411b823633d41df8cbe84ab010c23c8475002a009408180a7044a0c4c2b78307073a0482056c10b02120492047c15d0706042408681a9050e005401280ac80e311d40ad846d0212042c09284f7011e046c038415d82b6029423c847508da042c084812509ee13e430a83090616199c1ae82e70842057412a8cb302c632fc03886490ca633a467384590712165c25d82af0e2e07746638c4d18ce06ac0d680731a46332a12ac15d061611d4052815b08da0424085812509ee11e41ae82e708420484333861509f2057c0b48cf500e219243298d0b1a120e242cb871719ee0b1c0d68255072e33e20aec30b08ea02940ad846d0212042c09284f708f20d741738421024213e460b8c0702ba3094038865318860e246d382c7035a09541cb8c2e86bb0c2c23680a502b611d4084810b024a13dc00a802518ca087c056c0ad060e0c4e085810917de321c0af8c82861711b4052815b0212042c09284790a7e0c4c185832b86c208040d6871c8627042c0848d0519c6057c61e422982160eca0d7c29705321fea083c80f105e1fe40288828814b02940ed87c305321f62052c3b903b607540ec810b0212037405280f701f6041c2c5859313b205840d782290526360a114c69f002e097451b882a835f1abc114826a820f0ee41c9843b03b2072c236810b002a0424092858906de3b0c1d88bfd035e041c195838909f60d7408d8d1306260c8c1bf41af821604246338cb3073206bc40d432b8212042c092858907620e4c0ea81cb020e0cac1c783a710190cae0af832b1a0a0dfc67b438982160424190ccff19ba057c61b40a5877211b40858015004a11ec08480f707260c840928589073a0e246ca828b014a174c18386490236322a190c65f03b60764085810d0212164c353832102c10ee60ec87c88767341467d8c4f032e0d4c40843b1821604246838ce502be30fa1d3cbe5032e30f21ccc003189a0d4c6714393821604242c8858f024b04943d88cb302ce337a06fc10b01bd0606085810d14e9037e0c080de8723036c1468d82871f042c08487b1182e2f9c2c481af187d0c4e0858109062605821c6c3f107e6360a1c5c55f0f450e0e0868109051a06a2110c12704410dfe1a78a970aea1d8a01ec659007a19721bec2911301004e009800f01a90da610b876486cb10d42fa869709e908c61de8230863b0a3c18e42618bee0982169c69905a50d562c184fe80db097403640df80022caa010c0df00410d260d28974868f005457341f188ea07c209bc435050a02be34e80af026d0cfe3508c48866b0a6439142758d3609d2197c65f0a990c9e01a87071bd5020623a846d01010c7608681090639094617b8250864309b4135828b12f50c7e14d8297103d010e02182f0863b14ec0d44319841a1ac2025c31900960a0c407431b8f7e1fcc3e88b110fcd0c66143804a841b03ec14c87c284171b946bb404b821e0424106804b041509ce21882728627164c61242738d4609ca188cd8d046d0986085810f04c10c3e14b87cc85bf108416f4235879208d2183c3070fcd0236212808c861b20ac41687fd059620a2006c51b06f60032185c30b102e205428c881086170c2c41d851d106d0c2e28f851b10690c1e3e8809d0f7d08ce085801d004a043c11980d485eb08f415542f3852a0a5c40c42f181fe1f9c17887d10fe62c443df42f188ea11b400a801d004a0bc41e983d701563bd418387e70fbe1f4407f87bf013a0bcc17a8c910646323217ac311062e323a179cbeb17d20c2c5f642f18d52107c0a442e981b6197c1488d8285b31acc6ca42d58c0e0022169c52309b20fac1fb8d9504e212e2168c1ef0d1d09ee301827a859f158434a42cd80be1c72165c42d02290b1e21982f70ba102be05784f4858b10a411a42c38c0617fc04f42ad8a76080213fc5f50b7e09bc13dc4350a2109d6218841f09ea02bc26c40bb882a027405d426f8ad2159404f40bd864602f212ac8071026044c410425388b20fac1f984f51b0604fa128c3f51c7d01f6039807d0269090e1478b1b03d23654294809e815f131c6ca8507015d08fe28384c9013d08d620584448437347c6b0821b19fd08c61c18429073d08be21c83490aca0dc2027c04f0f6d08ae027861c844f013c4014221809e1d8210ec04f0d71086602786f68337013c0cd4217809e2b0a10ac04f0ad5083e0278a7e840b013c2724179809e05e20ffc04f0f5d07ce0278a8083e3013c38f41ef809e0d1a09fc04f027d0796027833483a3013c28041cd809e32e20e3c04f194d070e02785c28377013c70e40af809e02ba04fc04f08f9009e027802680ff027c03f4117806a065c3838116830709746df41118706104c08840bd817a37fc0f7407f809a01fa0c0cb5102be2ab20bfc27704e2082a0bdc881111e092c43e4177910e1e34445417592b223da0b9c0131c8d059612482aa82af093c15541478862144209bc69d09b104a612c89be824b1ec40af816d1a01041e619815f19f5013e083804e8247) (ReplayFast.packedGroup 6 0x68c14041e78cc6079a0d7c299035d02be05785a8839b02bc33f40ad8b82172405641c38cc6037a0a4c3d7029106be14a8976812b10e404a40e98d2e07a404a40ab88420ab204ac4f50bda02aa02ec09500b903561e78d8d0469017602e80d4819703a41ba40af841e032c057822a81971fa410b820f040a0a543f587d504f206ba057c0cb035e02bc624869f0bea177434b81cd041e070c10b40af841e02bc21487ea815f02bc107841105820afc11387ac839b0734418856d052e20720e1c7ef03860a5c3f28adb0f9d085e0e687da83df181c0db41af835e1f120e6c1af01f21f12065c0cb0fe906be10780af082207bc07780af01c606bc08180cb041e08a411540cb842e088c11e86d7015e083c20882c1057e10ac3d682a705421f143ea825f0fd2089c57880cb0bfa073210bc0af041e104416082bf0d0a1da43f8823705421fac3ea82a70f8a085c3b2423d815e083c20882c1057e10ac1f442338cbe087c14585c70a5a148c12942158aae0b4a0ffc607059d06de21c821481db0a34076410f886e019c07a40af83fe1f02049c439084a197c06d8697073631940db85bf0b8a02bc08784070592024c046422b8fd20f243f842298fea1fa419f83bd0fd507fe0ff829901fa1f6a113c7eb077a1fa2111c29b0fb508662ad827a842f032c3e2421589ea1a542af86b4841f06bc3f641c386f2070a106c099011907be21681ee840b10a420581ee83ff03dc3e241f3881e0c446be41ef85820afc3d6400b8872002a0f2c64b0ca211620e8c69b1b3907364df87d283870aec15f81c2835f06bc07d87c48387105c0e140bb8b6202ea0e3c1df12f1070e28c83570ab906be14c81010fb5066e28c8d88832f10e441c41639a4230e40b18d00823304640bd41959c5a36f20c3c5330d3231920c0c245048223220bcc8d7047a23ea005c2850842002a0b0c1f5151902be24e8509004d002e00580ae826f002c09b415d80160da20adc00b05a104fe005823e823f002c137411d80160b0a08bc00b0485043e005827e821b002c13a410b8016089a084c00b0431041e005819a81c3002c10b40df8016085205ec00b041d02b600582048157002c0bc40a5801607fa04fc00b03e5023e00581ee810b002c09f407f80160792038c00b03a1019e00581cc809f002c0e340438016070a017c00b0dd1009e005809e804b002c01340239c36116200ec5f50bb900561f781f8801711e423680a50016007401181d7039e071400a802500e21502012c10906c2013c047836102120e64114802506a60d3c62b402598ee30f46308d3d00a602f200ac46d002a0bac0338023038a007400580a508da0054084834d0086009447183fd1dea0ccc0178c0717ca2f9c61e83a700e61234193402f821202ac0eb810b005e31a4633807f18e500be0858109009202146278c4d18c23174017848d096215e41114085809201cc09a86cf1c061a3404240ab98b2000c6378d5300e6045a012c023039e11b423c80a50a7e0d6c0e281d7003a00540128ef4808711e423a80e10ba10096012847b058e0b2432f83430156010c203843b05d2040a055c47908ea03741fd80db0f4e3b0c198856f00b2040a033c46d002a0c2477a8023039e007400580a508f211b4033836100e304746d3406788f211b40848541009e019c69e8c6d198e315c246819706a601cc193406782120c8c6038be5074e0d44408404f98b2000c6378d2f1aa601cc249819700ce0c9a025cc95023e353c1948c32808710841a1842f0802010c1b683310745008e00587c8803b0ae4011801d08420d0c00580a50402012c40281c5009d012e02581c5003a008c210820106860294027c65f0cee360c1fd80dd05d211e423a83710ade1a6c081404b803a008c18e800b014a07740c0880a803b002c025801d0096002c052804f038a060418c8804809f012c05281dd0096008c2368479014a14fc236801507fa08041b086b508463bd418d84f304ca061a025c023014a11e423681d3056214fc1c6820080470ae4052804b004601c40c080f7009e20bc07f830c80e303fc358404f804603dc0d74023809602940118107041a1ac435a818103ba098417940238016008a025c04b03020ba4052800b009e023c187882d00e21fe2047c30f1051012e052800b0096023c1be87c9015603fc35940ab8216042432289ea811f0294005804f011e0c7c41687f900e220a2047c00b038a240a038c12f101d013e025810d02120a3c0d4404b88f211b42a0802383a600760df81cf10020a5c402400b814a002c0ad804b003a0ad403880ff05d21ac200ec15b08ea11b40858015003a0094084802302c213dc320804f05e20ae403886b1010302ac04640718cc206041c881dc8097056c052800b0572012c0ee81810102023c3b280fb0d621acc32f80711b0608ec33c867704021f6415587270df61f8c3df836b0f95023e081820d0fb1012e00580a50572023c0df80a500160ae4040847908ea10bc0258ec307fa15bc0d38e1e8103056c085810908e60204341408f88ea11b4086847b021e040c06e832f0d621984115831a80e3056c23a846d021604240b084f90c9a18dc1288232809706540ad847508da042c086810f021201c42398161065e13dc10682f1105e012c3fc407182b611e4236810b021a043c08480810d060cbc29e81a9050e)))) (q (q (ReplayFast.packedGroup 6 0x1a640a9852d1b2908f600c875c843f18141a3419f8d3a0e6c2e58c6501b60a0c0b5850b008e16140ad41738506034c0b981df04b2075c574417f833e05fa0f4c2870cc21a5c2e3821f03d214a412942238d3202fc10a822507a2131c021414b83be096c0a542178d961bec2dd41278cc20a1c4bd818b024e03843ae414b88be010c302814b1b7d07fe1768230818b031415a88f1053221a413c829511c103366ed80cd0d6904ae1da83a90ca90316095827901f203141bc826704f608f2062c12b018a03dc07c8267037e07fc2b68abe83ff10340ff8205042e111c2158859025e24f210bc7690df60dac12f4205853622b20ffc8ff108e226c47c842b019507061b5889a8257070409582b510ca031416a829510c5070609582b502a3219409bc29b10ed04ae1698137056a0544216840d018a111c3b686c9058204ac1b281c5053223ec47c889b04462202095c42d053204aa0a8c0c506ee0de41228904826f0b4c06281ff0d32033409b842d081a070410b837704aa08143a087b90d8a111414c80c502a204dc20d421782560bac10b829511d50bae14a88988383070406242e991520dac42a42d3856a0b3e15382c9853223fa161c8a706d6214a160c1bf01890ad60e480c4840b081444e42678396031212ac2051211011e2128c65008e09d2122c56d0f3508a63648594844714742ca42058ac61e6a09bc4350445031609b88b7018a03e409b82a310d104de1028379026e22fc09b80c505d2031409b80f9058104de102837906ee031415a8137067e0a941148a62826f0ad41028379026e031449d80f906f221c41bc842d1272035448f4205840a091416980c4840b031407e80c504aa0cfc12282b5026e03e42068267040a111a133c7690d960a941674255818a03f409b82b5018a074c0eb824501f209543b4876d0df61b2c364826705920b0c2c084db131a1d044b642458546103421684470ed21b2c15a8137018a03f412242e98f662312169c0f910bd0b4643a874110b90b3e4a4898f0336262a0aac4cb02a90b264b4894503362592162c5190a3a22aa161c5190a3a25ba159c2b302350b06153885e856b076c0624137818a04dc07c8227854e089a133c96b06d6251a09bc137118a04dc06280f9054621da09bc0c5087e0cfc34e813707c61ecc0b382671a99059e1e582b5120d04de0628167026d0afe45c83c9118101f6015807c827f1ef409f42bb87521d72042c697010903a621c80e8850b0ef4162411985520462119c6970465094e34b825284df0a6c48c40c584de031413fc297116d094643382a71215031612880c504de0ddc14b88b484cf0de41bb890484a30944133422987aa08a2128c3d504fe0a14114c79b0452131c12842ad852e0a6c14c897284f70a544734267818a0de41bb826f055a0abc13d88b5120e219c216826712120354480426784ce0a9448542b58792240213dc0c504de0de415682af056a09ec14d894310ee250421680d512490ad6062826f06f20ab4157826f0536099c13782b1853221da156c26f055a057c14d8279052a23b2156c0c506f20ab2157c297117d0ab645f829704dd0a3634c8215051609d402183ed089a14b4027811d0db909be47880c504de0ddc477426f84de031413d823c850b17d4128427f87aa0bdc411427b8abe1e6a13ac28b00861162137c139116508f6478837911f1031611e8299018a217c14b823c84cf157c34c8b2284ab19bc1f2423d916603140cbc2a310c90316062819704a907e614d893c838f0a6c4a14197852e031606288b282bf157c55d8196825723c447e82171135031609c812b018a18d400e854911e223f437f88f8825704e413c80c50dde1d7421f81b70756057c09588f082bf07e42af823d05dd04ae47e80f7108e014444d806704f21ad40e3812b02bd098614d88c484bf0a6c42c40c584be031412ac27904a9097e14b80c59166031409cc2a511fd031645989a111e223e4062889b025e03dc42340c586ca10dc3ae82790bf6237412f80c504ce073c09c888084bf019c13c8365024e057e0e7888104d6057a12ac2951161092e44a884100a2230a122c8411186066c45f4243912a0dac42042418516172c226423f8afe136c440423d85ee161c19e42358bde1724013417d8212023209fce2f027d008e0be8023011908a617b87a705ee10cc3cd816707ea08a20c2c507097e160c2b7407580ea08840d440558cc20152061c5f3111d019e3b280c3021e0d2c033416985fe018a0b3c2f70e39057e00181671836057c676416782d20c120b1c163030a30940b38cf48457108c47183671b4d08a6286856e844f0a9442f4205885621da0e3c3d1044a17fc08f407b8b8e071c03d41ff886a1dba0e3cae11bbd05e61f3823480af0e941e48056819b10d40ff40c5838e05e41024025819a0314012420591d2092c46341c782f223720c0c25d038d05e60c08178837714e42958026830b08140b140c986be06141b140678192019c0dd807483f713a42768026810306340d44011802202020a8c56102a1054e04781528047109406d82850cbe0ae45f8839b093a14a40d0867b004607ec2e94097825e228a042c1e9010901be04b8aa2807b196401e806f0cb9088e352876e801319841a180090872167c2034217881e111c6c68740841f136c126862c840b05bc56f41a3833e) (q (ReplayFast.packedGroup 6 0xdec47a82c711dd030600f810d036d02ae0558116817f19c40dd40bd8586244a056c23911e5026612e85f702a901fe00b82a501f223fa033c3bd1249005e00b8297115d00be34c83d1044a131c10a82df0a6200ba00bc297002e02f403380e301ba031403f88bb116e0b5c3b4876b0df61b1c14d824308920a544628287013222c40ef80bf024e1d4c46180eb0426052c111823b0b4e21ec5e988be80cf03dc033884080ff0f1445d406784c210f403f826100ce00541304017852e005c46080ad017b03dc42040ad818a22dc45d84290536231400a88bf0196045444a81e91185005e07b829710820a5c05e8017087a01fe2e8876505da02c406088b9117608c46c782d6802f005c4ae843b043217443b28ec30992274c2b7850f06c21b0416e80e0802f23044ae8a930ab202b421d85d103be09743b2804509e201fc00b865680ff01fc3928070818322e41de88ba817b030405e8067886e03dc154843f003e1744761810d0eca08bc18082bb036e08d42f7811f024208b40ee84370ba20c040dd8066824301841b08539092a0774132865a8183057c05ec27912b901be210828b087a198406e8ec300de02f40b583ad0181045e35a8225021b10f42e88765058e051206bc2a510b1008601080f70516171c1b28697123a11341e887a90a0e15043b280131bbe08b40ee402184660082033c52500cd00762f7801d00ce047c29c82e106c102e66c7823081530ef442640a788420482032c06511ee234c0028935014e073c0548af70555029e0538249021a054a053c0a7022e03dc49888a505561c9c36583b70416256a053c0a7038a1bca053c19d014e06fc37940a98492222a053c1170086056c0ee400f8846003a048c1b514f1022e0c98293050101960ed80a880c30244703401b84b2077c0328ae11bbe029c03081290036022a042c42506fa042c1038605029e0502027c697051e197c21e8225010a063405c4005800a02ac02140218d32013c14583d101ae156c010402f8b560d8401784f4800b001457f804280231a6400840b3886608f2002c00501f202ca0a4c0dd08761d941a1821700dd0016002886e81530ae40544005800a0a9c49b400f81921a1a002c86f000a0a7c4724005800a0a2c0ef80b304b203f412381d702e6072453881290116006c00787fe8167052447b4005832a02cc00241958166052402184210cbe254c06d82910d0e10e41a1819506bd08f61a187dd080e0e1406f421988763b0c09f85d0819f09e421d876506860dc406385d10e862b546d382dd02b9015621d834300aa0dc2060c65f084203741a281df05161d9413c80c10e32369c70380cf03b90806145830305b105261008148842f101c1d785d080df10ec03742018086056c0a9406f81ba0d0c3b2840700de0fd208ec4330fba01562e8813f0401007e21a842106863b0c1178363064a047c08e8385003e01520adc43915b1023e2938535011d03261a182c70191035e34c82190519013e10a869902b6035c302804e82ab36fc4df81550d29062e0c586c0833f0d042a585150a09061e41e80b7108905ee58888b88087061c02181cb02f5065e14b819682f705ec07d819e83cf23f40e8c2971185067e0cc82a3053222ca0ccc865052e217a0bdc17b030f076c021407980f206641b5417b8086045e0e5815311ed010e0218117122205ec4288931025e074c452417b81fa045e021811711ee06fc0a9c2971179052614d8936822f010c47b8931114a2444097885101ee0a64437410d838a222a021c101008503fe09788ac8087054c02180ff11f204340e882ae821b03fc0fc88f881ff045c08680ff04fd051e42f829f116103fe08680ff052e2252031c2fb00c503fe08680ff025e04de14b8840821b043408bc8f101fe211c097889a821b074407d8299026d010e0df8043055e23e2021c043021a061c15388fe808706fc0a981170d52010c13f4117837e054c08b869b052e098208bc1cf037e054c147841f08b2365402185a70a26221448a88b7049e055c26d872b0e521b24363857b0c5615242a785d9028e2462043c38711dd012e1368e0904d5010e0218153021a107c1478d9508b21274025814905c5012e07d841f022e0a3c6ca8459039e012c1eb8338809709440258647057a021a021c153021a0a3c20f8d95034a14a422c849d039e06fc07d842f08a6010c1718331066e0dbc542812511260a9c42d404382f6010c0cf8a7b05f2061419d419f89fa012c128417b84da067c0bd81190bae093447d419f9a26314c1a88d18821b054c147810c82a7067c488893502a6079c452805101fa21420f3c1d302a5067e080815382a623f449a829903cd054e0cf821702a60a5c45e85a5052a23920a9c217047a0a640a9423d842e0a6411e80fb10ba014407f883c847b06fc14b80fb10bd085e47b80ff108e061c4788051113606fc15188b284130a7c46e419f833e24dc47f80fb0561079e07d8874833f0a6c47b82a7030f03ec432415381f621a2008cc650a5a061c21282150522036c330815b02a60042010c2250042183a0adc699042a09d4233815a8047067c34e8022809f1804047804f0481056e2ad815a817f077c0938287042d01b671d820902aa01b2010c3d10aae1d6c11280dd0cc216642d080bf050208f40c9401182b6156c010804f03ce00440c94153842a) (ReplayFast.packedGroup 6 0x2c240ae8045030600a416e83090be201c40fd847f025a058c00381050062000a003c7030e16380c6d980071be231b2018cc6719be301c0188cc6806b00ac01e826504c6024405380ef03da003c0d580df0072194c044803f0082357c6388cdd18b630dc248803500e6012404186e300761c141908104807706ac3d281b50276351401d8d5c808310fc0ba8067011d00fe1328089037e10dc54d80a507b200fc0dc85d106aa06b41b0403f84ee09c40c88213008203541b0403981be07b4007843f005600f41328091014e03bc0d580f3011201ac0bb80391aae31c466e8c5b186e353401a803e8073185431f803880d704943d280c8807310fc1ed830901de06ac3b2807f00be2a8c3708dbb0662078c067847f0236001c3498e4b0da61e0c05a8049026a01ac6228039189902d661c80b5182d046e6368c6718f231ec0b08c62807f00fc2598006811306fc1d08089027a0d82079c02b012210dc54d812b0ba103260d58125036a03245f28c4d02da3172064c0f318722f9c6178c33019230fa079c0f31a8e31cc6b28d4f062e00ea079c16d18ce000c6658ce501930c5401d4089837e03740fb81fd074204b4564853f06c101fe21d85d080cf10fc0ba829b00cd00f60f6800f038a03dc0f6800f037e00ac04880df0eca01fc01e80131bbe032201ec0f30ba20b1c1d4803c80ff197432b83ab00fe004c04440df83da003c01585c90b82033e06f8a928193222410840899bbe0222063c0f90d62171c1008b1f042102460f6800f15b60242061c33d067619443218832812307b400780f9087e024435840b78026377c0998212810f176c04340ab877a0f0c480402b83da003c0e5802a80d30ba448a405382c6222408d404b907e22141b588788057014c02580ab08520e5407781ed001e10fc1ee866918e203dc0d58921088a1da437d81bf000e02f462d8d4d186e392c1bd802b00921b4c0344053809607b40078d9d03da003c0e28765009602ac1ca80ef01ba07b400781ab087e0f743348bb918e203cc02980c703121d3c62d8d4d186e0384039804901061b8c6c98a93018217441f684210e86047416e836080a7012c055839501e619a421f83dd01de07b400781ab0c1a03e41358b0900a5024632f80c8809707b400781c5087e02dc055839503da003c061875d05721ad4145804b01ee0242025c0dd00963b540d985dc812310fc15c81bf0d6a1d7404880b7019e09dc53a40cf85160374564828103662ba42ee821f0025030e21f82b90d6502de330865f0d5502ae07c81ed001e072c05b80cf018602aa08ecbb902620d5469a873b1aad035624a853e818710fc35a81ed001e03bc0d58437018a2a6c13c874f021e03540e2826b0ba20ed43d2805302ce030c17e82dd02c61e5c1b0405398e2316c6b08cff043601cc02984bb1c9a050a06ac1ed001e03140df843f075207141f182dd06c22b1c19d40cf816e07b4007843f05c902de07b81ed001e02dc067890f109e24a409781bf1145033e32f81ed001e032621080c1819e052205bc65f018a10840628279029102963a7810e812b0a7c470407f88d6119c309400f802a005c04a800f01921bac350826303ae1674151885b02c601fc08d400f802e005400780c880470a1416b884c801f02543d9800e8037111411b87a106ea2452007c015001e025405b801b0182005a00dc2830016008c0eb80a5003502de00b8015016e032615180c8816f02543d98095001e005405b800f002e0054060c2a3085221cc43a80d510d502de1ca80d3087e1a7407e83dd0cd2329400580c103a602da060c3950cd203f4069869d087e0f746528187001621c4434812f0181045e330843906e50436144868681d708244324037887e23e444d88fd081e00dc3dc86c502ea111205bc0b7030e238444c812f11cd025600a8197002d003e00a8017012a003c151801680af248c1e382c71211003e0078017002a015c19f80c880af003c00b801500ae1ecc064c2a510ed03060e9885c80af030443880c501fa20f4439887510d6015c1bd82c710cd030603780c481730a5c43240ad853223d2055c08f11e90256151886c811f0a6c497406f8842007c08e400f802a005c007879c80db10cc5fa400f854621b4144800f0189005e00b88ae804303244f94017802e008400a806f04c61a840eb887b00da1674159816300ff126c04a4021802a01bc00b87b3002a0084037c2271189008600a801710be10b445f80fd1082008445b80cb03a62252010c2bf1082104400a885f085a005c14184450ed201bc45881df04b20d64461869d0246091c2f38173004101be00a829f10bd00860478128802f0054459829910bd005600b801501f222ca00ac0f9002a005c464401d8ed20a1200ac07f002e03e407b88470822007447d80150eca23e4058806f1136008447a82370ece1da43b687550d961b2405588f106f2066c47e80ad0bb217842ee88dd0a9215940a5823e81571d94058843d06860db40ff88f280df03e400a88f9003a23ec07b8847087e04bc47880c111e601bc47a88fd08520352010c43f018a0754055401d81f203dc423843d002a1d9447c80b1004207a447e801d11ea10a408a88f106860db447982ed0172095a00ec01d0189008607c801511f203dc423843d1136008409788fd11e200dc76187b911e61524362857d050a))) (q (q (ReplayFast.packedGroup 6 0x46020804d00120044014842d00261a8402381150ea20142023c75100370a7c4754013805210b40208011003603f4009401b822a07cc49c401380820024023801b0ed21bec00881d3002500260268011009603f40208029009e014404a842d01d20dd43b486fb053e0022028c29f11cd013e02580f10099012e001801101fa0314025892b11a2213c01b891a8097000c00880fd0096233448a884b006e2432025c0410022013407e892100361db436487690df61a740eb805106f2013c034804b146235fa028c00311aa214c49c8037123d013600881c900220104014842d01fa074c039804d054a246407f893c809f074c008404183b60046028802901de014c478842d002223e4075811511fa0de402780f10b5a23ec00188c911e600dc020820d108d00460288011039622ca008c00300a22324029804f005203bc2af801111fa07cc47d874d01d500460288029009e03bc008806d853a237202dc917007a2432008c43f0022040a028c2990051013e01482c9054e00a601480fd009e0314436842910d2000c430883d00a221c41ba87690df62bc4435405183b600a2027c0f90053000c062802910d221b443288610852013c42f805b10e20dd4028877280b700a402781cb10bd01463668165038a216a027c0b9005303dc014403391e600f447e4029887e040c001806d006600a442188d5119a04bc0df8896805300a4478805311f2211c21480cb037e226a014c0c5037e00a403a884e805306fc027805b00a2244c44f8079122e00a410587b90492112c03b40799242367434b81c500f10146027842900a204541ba80cb0ed21dcc45586fb0d9a0bd444c891d1152055c03bc1c5009501460278921114e02f402886fb12761c9c3b482f500362474473405b837e013c137842900b60dd40fc405b8ed21bec1b58204809f10a4425885306f20454134829b10ae215414a8859123a2112019c06d00b600cc02788f1113623e40978846809f00cc0628137009e01d649480970091013e09b803308520a5c026c8b7117e032c44a40339242000c0e7807511e21f5c02988b311f2211c440837908520a9408a837511fe23f43b387690eda1dac027819f0df61a4436486c70b5a23ec13680e701ca135c10784db049a306c0198077013602bc0fa8171009a073203ac1cf124203140388075052e22ea03ac003085201e4027807480f3000c00d81190e5901d614b88b7117e0454461407381ae2102036c1d503b2072c02d807300e2268414b806c80e723c444d88471102044c03c4071852e017a036c24b116d01ae47e81f311f5019e45d88c303e6230202fc261116500ae01588f280bb0a5c47f405b801e00544304053818a23d2024c0c5121d000600081a280770a6401d40478b7a010a007c1ed001d011613b80748083102c214844301a1001e205809d085a001c222402b813a00aa01fc429085a25f201ec05b050900ee15382a313fd00de57886fb0ed20f240bc80ba80630bd414b89f880570ef40884003800607b40df800e8027245c455836b10ad0026470884506d62262001c00303da072c0074003800600c40048871053223e2004c003007a0024018802b0852031401b8012806b0a6447e401390d2045443a4009807a00242168031006a00da004c03b000600c408680a10846036c00981ed001e219414d88771876002201ec1ed001e000c00981c900762acc1678150807314bc1154025858e2122009c003004a031400985bd005610a400d87690d9600e40188037853200da01dc003087e00c4081403985a221a2015c0c510da243c49482cb1259006e21480c50035004e01581df03da003c01880250516197c0628003087e040c06d84251c122b2433483dd031e011c3598039085207140d8808d02fa028c042801305ce1bf442d8879053223c444088f911f60dd41bc851d04521db201cc0c5015a21b2015c031004a000c015803910d22194431887110e60de415b403985320822015c0c5035e23d2012c02b03da003c3a7834d000610fc01c81c90206038c144874b0d0e04240a681c5004a0f8c0b384fd1a9a30dc01d832d1aad009621f8309004a0f74334803b98b631c461b807d00a6080c1904025804a05a201cc02b03da003c001843f0062040c3a5803507ba19a40698c5b18e232940e2826b0076347c0298b2119fd00d60f6800f0e9e10fc001803102060a24343806d021100c60f681c9001d00ae0f6800f02b610fc0f6800f03921aca009c13d0266119c085400795de1da2001c1ed001e072c0f6800f037e07b40078003005607240e280f7007210a4003854300621da43b686fb0d961b2402580bd00520b141bc8c310b0205bc01a400781ee1d940098825000d004e14581df04ba01ea003c5c70516197c56a80f7038a072421d8765018a037421f80131bbe001c1408671043a078402e82cd00be07c40dc84590606056401386f1018e030c24f81e50156021a003c76501ee004c6ef85c7038a06cc0038497073a12841814039818a243c4948097109d00d649084470ed21dcc37d86cd055623c40e08846806324840628445050a255c486884d00a22282014c89f122e35dc4254007832209c413b854106060fac05b80f4800707b4007879103da003c0488d9d03da003c015803504ba06040ef8091069a03bc0d5874f0eca10ec54985670ba2) (ReplayFast.packedGroup 6 0x2e1648101002900160808003800e000c00981db002e000c00981cb052e006a001c00500060a8c00f40058006009c005801d0006001400c857100421694012400b8532009c006815b054e002a004c0fb0007002414b801b0006002414d8014801303e400b400382b6001a000c0070002107407d81d5039e06fc0e9872f0fc236a41fe8325034206940d3813f023e06b4655842f00061a0c004400f86620f7a004c33510b5000e26480090262168c1404001801e007c008800703a63524001828700fe0be400081a1017d00060e98d490022001c03f82fb0316000c01480010eba2a4c07b8343050e073c1b0804503520b7416d806102fe038408f82130b8209aa014c011000e01fc17d82f9037e2a4c1a181d31a92000c14381d5043215bc02287528023001c001828703aa06fc0e980290692040c21d8a930ba213240088219010215ba008c00703a6000c0148103152610ec2e884c903160014117875d028a274c0db810f0bde08d40dd8524801f000c0e980ef0206062c143800503aa073c0df802b0022001c471874b0d0e108c19281a50a56042404f8039001e0614542812480231ad435884390131003e008829b001d00ae00181d301de040c0c58287039e06fc493800711c61d2c2118da706ce0b1c34380d300c60422014c74b045500061108000804f072400d400380060192002c00300090096001819c8043000c33a401f800621ba00ec00312e1006e00188bc8033000c4bf4017800623da00ac003126d004e00189308023000c4d7400f8006275a006c00313f9002e0018a588013198c3328026800f010c001c003001603e400480070025002e0048007054e2182004c00b11b6001e00381cb001d001e00b800716220024007800b124a247c215801112360b1c480800d053622840de88f28023002c00b80071622249400882a7003d001e00a80070012015c4ab4017800e002400e884d002e006200ac00f0392005200cc0a9109d005600484210cbe0074007843f0029005e1e38024800f003c0e480190822005c21584450ed21bec57887730d9a001c00d82f511e5006e14d88dc8033006400d8007002e0a8400e829b1299005e00b8029001600844a1402980320024210865f001e002c06088768033001c005879e800f003c00382a70392002c015801904f20a6c47a401b803a03e441e4007802e006c0058925125e001c13c88768037002c00d4017803a005a00dc01b12490076007801d0052002421180db01ee0c9443687dd038602ca00ec011003a03f4014802b85362192014c2a7003b03f400588ff01ee0ac2007c00f01f20074005805e803b0a9400e402395fe01ba00ec00b001e03e402e401b803a2bc2007c00f10be0a9400d800f854e0a8c00740219622249200fc02110c1006e0058876802f002c42c400f918a002e015801b002e0a5c00d800b001e232200dc02b003e008c014801b026d007e0048029003e041c0e840298036002c4238029003e004447a8365005e23f2014c01b00650086588886a803700241c580f70052006c33380090846008406d801f03da056c21c88e3006a369c28989f31c5600b401b85550f7617d436680308053006c01e8021053221aa00dc01b0012007c0148041125a10d42fa80368037002400f8011005210e4049803710ea17dc00d40298012108c06d81ed006a03b2010c0090716007c01485f5086a00240208021006f108c4718da71c561a52010c0290012108c010402981ee002c00f843f02ea024c4b1803f001207b422287690d96108c06d84390716238c01a8da70a2627cc71585550cda109c4c1401f803e002c47d8009052e056c460401d8df6007200fc047005200240088049006e007c48d404981ee007c4274047801610fc08180290083002421080db05221a1c00481ed006b369c58e8116805f2c44479402980160024014815b11f60a5c4604029806a00a4005843f03e600bc14c829501ee21b40cc80cd10c500be01a81f30012002c47a815b001610fc0f7802e806b00a407b8875001600d2014c02b001600a409b8846805300a4011cb110016008c479403380161e72017c06d1165002e005802b82b60022005c02b00160022015c0f9005e1a84015402f80561d440a382a3053a218a015c0fd000600ac00b82a310c100ae014802b054605ec420402b90e620f401b886a8053215c49f803712450056060810280230044001802900220054001800902b60a6c46d402981f22322008c0f70052004407c802b108d00a600c800902b6004401e8023852e22e200cc01101f200f44798011007a0a6c492401181ee0044004801902b603e40f340198012041c1ca86690012108421e80dd0852045c3b285d1070202c4176839f0eae1dac011401181f200440e388fc80230024210865f0022030402a401183b6000c004801100320e2c46d401980060044009c29b11910046004838b002600cc00881cb0559004e0098011001210fc06c81028027004c1c580088027072c004807111f607cc57f88fc802300243c880f701ba000c00483950022198401780130d3e09f42dc82250aae1d740ea801903d6022a009c009002200bc1ca8067052e01aa008c05f052e04e2004c0c5005210b40048011009224b40208115125100460088003119a002402d40118082000c0048029085a004446c811511a9)) (q (ReplayFast.packedGroup 2 0x1c00584310022004c000838b1b3a00342e88da90046003a009c013002b00240028865000e0a6c14b800b02b6217a009c0070002000c00a8017001a004a00bc007000a000c0e5827300750056001805900270a9c00540118016000c00380010716041c006c41d07fa0c94117853e8017002c43b80fb0029) (ReplayFast.packedGroup 0 0x3002611440028007001221941538000800f0a6400a40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24925 : (runProg 6 (evenMask 217) (s24925,get4 s24925 0) p24925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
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
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h31 h64 h72 h76 h80 h88 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24925 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4258,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1346,Z5578,Z1346,Z1346⟩,⟨(R u109 Z2324 109),(R Z6800 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3038⟩,⟨⟨Z314,(R (R Z4941 u12 12) u76 76),Z314,Z314⟩,⟨(R (R u93 Z1499 93) u95 95),(R Z5978 u68 68),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u49 Z2523 49),Z7209,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3207⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u103 Z1808 103),Z6256,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,(R Z7622 u64 64),Z2681,Z2681⟩,Z3458⟩,⟨⟨(R u88 Z1028 88),Z5265,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2083,Z6558,Z2083,Z2083⟩,(R (R Z2866 u24 24) u64 64),Z3797⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,Z5654,Z1388,Z1388⟩,⟨(R u109 Z2363 109),(R Z6834 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3062⟩,⟨⟨Z491,(R (R (R Z4959 u12 12) u76 76) u106 106),Z491,Z491⟩,⟨(R u31 (R u29 Z1566 29) 31),(R Z6016 u68 68),(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u113 Z2555 113),(R Z7361 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3297⟩,⟨⟨Z923,(R (R (R Z5039 u12 12) u76 76) u106 106),Z923,Z923⟩,⟨Z1830,(R Z6372 u104 104),Z1830,Z1830⟩,⟨Z2759,(R Z7722 u64 64),Z2759,Z2759⟩,Z3585⟩,⟨⟨(R u88 Z1125 88),Z5354,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2212,(R Z6612 u104 104),Z2212,Z2212⟩,(R u113 Z2934 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4907 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1417,Z5713,Z1417,Z1417⟩,⟨(R Z2456 u64 64),(R (R Z6882 u64 64) u68 68),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3089⟩,⟨⟨Z550,(R (R Z4976 u12 12) u76 76),Z550,Z550⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6084 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z7522,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3323⟩,⟨⟨Z960,(R (R Z5055 u12 12) u76 76),Z960,Z960⟩,⟨(R u45 Z1879 45),Z6430,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2783,(R (R Z7775 u64 64) u104 104),Z2783,Z2783⟩,Z3644⟩,⟨⟨(R u88 Z1231 88),Z5380,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2245,Z6662,Z2245,Z2245⟩,Z2976,(R (R Z4051 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4924 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1448,Z5776,Z1448,Z1448⟩,⟨(R u49 Z2498 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4993 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1757,Z6182,Z1757,Z1757⟩,⟨Z2651,Z7559,Z2651,Z2651⟩,Z3382⟩,⟨⟨Z993,Z5197,Z993,Z993⟩,⟨(R (R Z1973 u70 70) u104 104),Z6516,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2822,(R Z7832 u64 64),Z2822,Z2822⟩,Z3735⟩,⟨⟨(R u93 Z1286 93),Z5454,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2293 u76 76),(R Z6708 u64 64),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3009,(R (R Z4083 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4302,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1353,Z5604,Z1353,Z1353⟩,⟨Z2329,(R Z6807 u68 68),Z2329,Z2329⟩,Z3046⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4946 u12 12) u76 76),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1532 93),(R Z5990 u68 68),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),Z7242,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u31 Z3229 31)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5019 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z7631 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3493⟩,⟨⟨(R u93 Z1070 93),Z5306,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2133 u106 106),(R Z6572 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u88 Z2873 88),Z3813⟩⟩,⟨⟨⟨Z35,Z4518,Z35,Z35⟩,⟨Z1396,Z5668,Z1396,Z1396⟩,⟨(R u45 Z2383 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3072⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4963 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1606,(R Z6024 u68 68),Z1606,Z1606⟩,⟨Z2575,Z7490,Z2575,Z2575⟩,Z3302⟩,⟨⟨Z927,(R (R Z5043 u12 12) u76 76),Z927,Z927⟩,⟨Z1834,(R Z6398 u64 64),Z1834,Z1834⟩,⟨Z2769,(R Z7731 u64 64),Z2769,Z2769⟩,Z3616⟩,⟨⟨(R Z1146 u70 70),Z5364,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2224,Z6630,Z2224,Z2224⟩,Z2950,Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4911 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1424,(R Z5734 u106 106),Z1424,Z1424⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6951 u70 70) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3093⟩,⟨⟨Z556,(R (R Z4980 u12 12) u76 76),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6102 u71 71),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7531 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3335⟩,⟨⟨Z970,Z5072,Z970,Z970⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6438,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,Z7789,Z2787,Z2787⟩,Z3651⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5387,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2254,(R Z6672 u64 64),Z2254,Z2254⟩,Z2987,(R (R Z4058 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4928 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1463 u76 76),Z5803,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2507 113),(R (R Z7106 u64 64) u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R (R Z3180 u30 30) u61 61) u64 64)⟩,⟨⟨(R u80 Z709 80),(R (R Z4999 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1762 u106 106),Z6206,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,(R Z7566 u64 64),Z2662,Z2662⟩,Z3388⟩,⟨⟨Z1003,Z5206,Z1003,Z1003⟩,⟨(R u103 Z2020 103),Z6528,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2830 103),Z7846,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3759⟩,⟨⟨(R u93 Z1299 93),Z5469,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6754 u68 68),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3021,(R (R (R Z4095 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4334,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1357,Z5615,Z1357,Z1357⟩,⟨(R u45 Z2333 45),(R Z6812 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3050⟩,⟨⟨(R u65 Z434 65),(R (R Z4950 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1536 93),(R (R Z6000 u68 68) u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),(R Z7257 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3260 u95 95)⟩,⟨⟨Z883,(R (R Z5024 u12 12) u76 76),Z883,Z883⟩,⟨Z1822,Z6282,Z1822,Z1822⟩,⟨Z2731,Z7694,Z2731,Z2731⟩,Z3501⟩,⟨⟨(R u93 Z1083 93),Z5316,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,Z6584,Z2156,Z2156⟩,(R u88 Z2881 88),Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1407 u95 95),Z5695,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2411 109),(R (R Z6858 u68 68) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3080⟩,⟨⟨Z512,(R (R Z4967 u12 12) u76 76),Z512,Z512⟩,⟨(R u88 Z1647 88),(R Z6060 u70 70),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2579 49),Z7496,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3314⟩,⟨⟨Z931,(R (R Z5047 u12 12) u76 76),Z931,Z931⟩,⟨Z1846,Z6410,Z1846,Z1846⟩,⟨Z2774,Z7748,Z2774,Z2774⟩,Z3620⟩,⟨⟨(R u88 Z1175 88),Z5369,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2232,Z6638,Z2232,Z2232⟩,Z2962,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4916 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1434 u12 12),Z5739,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u80 Z2480 80),(R Z6985 u70 70),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3097⟩,⟨⟨(R Z560 u76 76),(R (R Z4985 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1733,(R (R Z6140 u71 71) u104 104),Z1733,Z1733⟩,⟨(R u113 Z2617 113),(R Z7541 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3352⟩,⟨⟨Z983,Z5142,Z983,Z983⟩,⟨Z1937,(R Z6448 u64 64),Z1937,Z1937⟩,⟨(R Z2808 u39 39),(R Z7810 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3710⟩,⟨⟨(R u88 Z1240 88),Z5404,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2268 u12 12),Z6682,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R Z2995 u106 106),(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4933 u12 12) u76 76),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5954 u68 68) u70 70),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R Z7157 u64 64) u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3195⟩,⟨⟨(R u31 Z741 31),(R (R Z5003 u12 12) u76 76),(R u31 Z741 31),(R u31 Z741 31)⟩,⟨(R Z1788 u39 39),Z6218,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2671,Z7582,Z2671,Z2671⟩,Z3422⟩,⟨⟨(R Z1011 u24 24),Z5230,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z6542,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,Z2840,Z3763⟩,⟨⟨Z1322,Z5494,Z1322,Z1322⟩,⟨(R u109 Z2316 109),(R Z6766 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3029,(R (R Z4111 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1368,(R Z5635 u106 106),Z1368,Z1368⟩,⟨(R u45 Z2338 45),(R Z6829 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3055⟩,⟨⟨Z459,(R (R Z4954 u12 12) u76 76),Z459,Z459⟩,⟨(R u31 (R u29 Z1556 29) 31),(R Z6008 u68 68),(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u113 Z2551 113),(R Z7312 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3292⟩,⟨⟨Z907,(R (R Z5028 u12 12) u76 76),Z907,Z907⟩,⟨Z1826,(R Z6292 u64 64),Z1826,Z1826⟩,⟨Z2748,(R (R Z7711 u64 64) u104 104),Z2748,Z2748⟩,Z3512⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z5329,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨Z2198,(R Z6600 u64 64),Z2198,Z2198⟩,(R u113 Z2921 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4649 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1412 u95 95),Z5702,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6873 u64 64) u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3084⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4972 u12 12) u76 76) u106 106),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z6072 u70 70) u104 104),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2589 49),(R Z7514 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3318⟩,⟨⟨Z941,(R (R Z5051 u12 12) u76 76),Z941,Z941⟩,⟨(R (R Z1866 u68 68) u104 104),Z6422,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2779,Z7760,Z2779,Z2779⟩,Z3637⟩,⟨⟨(R (R Z1200 u71 71) u95 95),(R Z5375 u106 106),(R (R Z1200 u71 71) u95 95),(R (R Z1200 u71 71) u95 95)⟩,⟨Z2238,(R Z6652 u64 64),Z2238,Z2238⟩,Z2969,Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4920 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1440,Z5746,Z1440,Z1440⟩,⟨(R u49 Z2493 49),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3101⟩,⟨⟨Z564,(R (R Z4989 u12 12) u76 76),Z564,Z564⟩,⟨Z1737,(R Z6150 u71 71),Z1737,Z1737⟩,⟨Z2636,(R (R Z7545 u64 64) u104 104),Z2636,Z2636⟩,Z3359⟩,⟨⟨Z988,Z5163,Z988,Z988⟩,⟨Z1956,Z6508,Z1956,Z1956⟩,⟨(R u103 Z2816 103),Z7825,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3726⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5426,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R Z2289 u106 106),Z6692,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z2999,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4937 u12 12) u76 76),Z267,Z267⟩,⟨(R u93 Z1494 93),(R Z5962 u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R (R Z7171 u64 64) u71 71),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3200⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5008 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u103 Z1797 103),Z6244,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2677,(R Z7604 u64 64),Z2677,Z2677⟩,Z3430⟩,⟨⟨(R u88 Z1020 88),Z5253,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2044,Z6550,Z2044,Z2044⟩,Z2852,Z3773⟩,⟨⟨Z1336,Z5526,Z1336,Z1336⟩,⟨(R u109 Z2320 109),(R Z6793 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3033,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4266,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1347,Z5579,Z1347,Z1347⟩,⟨(R u109 Z2325 109),(R Z6801 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3042⟩,⟨⟨(R Z321 u8 8),(R (R Z4942 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1527 93),(R Z5980 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R Z7214 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3208⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5015 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u103 Z1809 103),Z6260,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),Z7625,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3488⟩,⟨⟨Z1030,Z5266,Z1030,Z1030⟩,⟨(R u45 Z2084 45),Z6560,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2867,Z3799⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1389,Z5657,Z1389,Z1389⟩,⟨(R u109 Z2364 109),(R Z6836 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3066⟩,⟨⟨Z502,(R (R Z4960 u12 12) u76 76),Z502,Z502⟩,⟨(R u31 (R u29 Z1567 29) 31),(R Z6018 u68 68),(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u113 Z2556 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3298⟩,⟨⟨Z924,(R (R (R Z5040 u12 12) u76 76) u106 106),Z924,Z924⟩,⟨Z1831,Z6378,Z1831,Z1831⟩,⟨Z2762,Z7725,Z2762,Z2762⟩,Z3586⟩,⟨⟨(R u88 Z1132 88),Z5358,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2217,(R Z6616 u104 104),Z2217,Z2217⟩,(R u113 Z2939 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4908 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1418,Z5715,Z1418,Z1418⟩,⟨(R Z2457 u16 16),(R (R Z6883 u64 64) u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3090⟩,⟨⟨Z551,(R (R Z4977 u12 12) u76 76),Z551,Z551⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6090 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7523 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3326⟩,⟨⟨Z962,(R (R Z5056 u12 12) u76 76),Z962,Z962⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6432,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2784,Z7776,Z2784,Z2784⟩,Z3645⟩,⟨⟨(R u88 Z1232 88),Z5381,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2247,Z6664,Z2247,Z2247⟩,Z2979,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z4925 u12 12) u76 76),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1452,Z5785,Z1452,Z1452⟩,⟨(R u49 Z2499 49),(R (R Z7052 u64 64) u71 71),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z671,(R (R (R Z4995 u12 12) u76 76) u106 106),Z671,Z671⟩,⟨(R Z1759 u106 106),Z6184,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2652,(R Z7560 u64 64),Z2652,Z2652⟩,Z3384⟩,⟨⟨Z997,Z5203,Z997,Z997⟩,⟨(R (R Z1974 u70 70) u104 104),Z6518,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u103 Z2823 103),Z7835,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3741⟩,⟨⟨(R u93 Z1287 93),Z5458,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6712 u64 64),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3011,(R (R Z4086 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1354,Z5608,Z1354,Z1354⟩,⟨(R u45 Z2330 45),(R Z6809 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3047⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4947 u12 12) u76 76),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1533 93),(R Z5992 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R Z7247 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3242⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5020 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z6272,Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z7632 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3495⟩,⟨⟨(R u93 Z1076 93),Z5309,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2150,Z6576,Z2150,Z2150⟩,(R u88 Z2875 88),Z3820⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1401,Z5671,Z1401,Z1401⟩,⟨(R u45 Z2385 45),(R Z6849 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4964 u12 12) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R Z6026 u64 64) u68 68),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7493 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3311⟩,⟨⟨Z928,(R (R Z5044 u12 12) u76 76),Z928,Z928⟩,⟨Z1836,(R Z6400 u64 64),Z1836,Z1836⟩,⟨Z2770,Z7734,Z2770,Z2770⟩,Z3617⟩,⟨⟨Z1148,(R Z5366 u106 106),Z1148,Z1148⟩,⟨Z2225,Z6632,Z2225,Z2225⟩,Z2958,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4912 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1426,(R Z5735 u106 106),Z1426,Z1426⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6954 u70 70),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3094⟩,⟨⟨Z557,(R (R Z4981 u12 12) u76 76),Z557,Z557⟩,⟨Z1712,(R Z6128 u71 71),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R Z7538 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3337⟩,⟨⟨Z971,Z5084,Z971,Z971⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6440,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2791,(R Z7795 u64 64),Z2791,Z2791⟩,Z3677⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5389,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2259,Z6674,Z2259,Z2259⟩,Z2990,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4930 u12 12) u76 76) u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1464 u76 76),Z5807,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2508 113),(R (R Z7127 u64 64) u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R (R Z3181 u30 30) u61 61) u64 64)⟩,⟨⟨(R u80 Z710 80),(R (R Z5000 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1763 u106 106),Z6210,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,Z7578,Z2665,Z2665⟩,Z3412⟩,⟨⟨Z1004,Z5218,Z1004,Z1004⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6532 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7847 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3760⟩,⟨⟨Z1304,Z5476,Z1304,Z1304⟩,⟨(R u109 Z2313 109),(R Z6755 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3023,(R (R Z4099 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4346,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,Z5616,Z1358,Z1358⟩,⟨(R u45 Z2335 45),(R Z6813 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3051⟩,⟨⟨(R u65 Z441 65),(R (R Z4951 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1552,(R Z6002 u68 68),Z1552,Z1552⟩,⟨(R u49 Z2532 49),Z7272,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3261 u95 95)⟩,⟨⟨Z894,(R (R Z5025 u12 12) u76 76),Z894,Z894⟩,⟨Z1823,Z6284,Z1823,Z1823⟩,⟨Z2734,(R Z7696 u64 64),Z2734,Z2734⟩,Z3503⟩,⟨⟨Z1091,Z5317,Z1091,Z1091⟩,⟨Z2159,Z6588,Z2159,Z2159⟩,(R u88 Z2884 88),Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4568,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1408 u95 95),Z5697,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3081⟩,⟨⟨Z524,(R (R Z4968 u12 12) u76 76),Z524,Z524⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6062 u70 70),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2586 49),(R Z7500 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3315⟩,⟨⟨Z932,(R (R Z5048 u12 12) u76 76),Z932,Z932⟩,⟨Z1847,Z6412,Z1847,Z1847⟩,⟨Z2775,Z7752,Z2775,Z2775⟩,Z3632⟩,⟨⟨(R u88 Z1178 88),Z5371,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2233,Z6642,Z2233,Z2233⟩,Z2965,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4917 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1437 u12 12),Z5740,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2482 u104 104),(R (R Z6991 u64 64) u70 70),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3098⟩,⟨⟨(R Z561 u76 76),(R (R Z4986 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1734,(R Z6142 u71 71),Z1734,Z1734⟩,⟨Z2626,(R Z7542 u104 104),Z2626,Z2626⟩,Z3353⟩,⟨⟨Z984,Z5143,Z984,Z984⟩,⟨Z1940,Z6496,Z1940,Z1940⟩,⟨(R Z2810 u39 39),(R (R Z7811 u64 64) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3715⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5407,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2274,Z6684,Z2274,Z2274⟩,(R Z2996 u106 106),(R (R Z4071 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4934 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),(R (R Z5956 u68 68) u70 70),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R (R Z7162 u64 64) u71 71),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3196⟩,⟨⟨(R u80 Z757 80),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1789,Z6222,Z1789,Z1789⟩,⟨Z2674,Z7583,Z2674,Z2674⟩,Z3425⟩,⟨⟨(R u88 Z1016 88),Z5234,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z6544,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,Z2841,Z3764⟩,⟨⟨Z1323,Z5499,Z1323,Z1323⟩,⟨(R u109 Z2317 109),(R Z6768 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3030,(R (R Z4114 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1369,Z5639,Z1369,Z1369⟩,⟨(R u45 Z2339 45),(R (R Z6831 u68 68) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3056⟩,⟨⟨Z465,(R (R Z4955 u12 12) u76 76),Z465,Z465⟩,⟨(R u31 (R u29 Z1557 29) 31),(R Z6010 u68 68),(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u113 Z2552 113),Z7321,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3293⟩,⟨⟨Z908,(R (R (R Z5036 u12 12) u76 76) u106 106),Z908,Z908⟩,⟨Z1827,Z6350,Z1827,Z1827⟩,⟨Z2749,Z7712,Z2749,Z2749⟩,Z3531⟩,⟨⟨(R (R (R Z1117 u21 21) u24 24) u30 30),Z5342,(R (R (R Z1117 u21 21) u24 24) u30 30),(R (R (R Z1117 u21 21) u24 24) u30 30)⟩,⟨Z2199,(R Z6604 u104 104),Z2199,Z2199⟩,(R u113 Z2927 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4714,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6876 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3086⟩,⟨⟨(R Z534 u12 12),(R (R Z4973 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6078 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z7516,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3319⟩,⟨⟨Z954,(R (R Z5052 u12 12) u76 76),Z954,Z954⟩,⟨(R (R Z1867 u68 68) u104 104),Z6424,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2780,Z7761,Z2780,Z2780⟩,Z3639⟩,⟨⟨(R u88 Z1228 88),Z5376,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2242,Z6654,Z2242,Z2242⟩,Z2970,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4921 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1441,Z5757,Z1441,Z1441⟩,⟨(R u49 Z2494 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3102⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4990 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1750,(R Z6158 u71 71),Z1750,Z1750⟩,⟨Z2646,Z7546,Z2646,Z2646⟩,Z3373⟩,⟨⟨Z989,(R Z5173 u106 106),Z989,Z989⟩,⟨Z1967,Z6510,Z1967,Z1967⟩,⟨Z2818,(R Z7826 u64 64),Z2818,Z2818⟩,Z3729⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5433,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6694,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3000,(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4938 u12 12) u76 76),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1495 93),(R Z5966 u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R (R Z7172 u64 64) u71 71),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3202⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5009 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u103 Z1798 103),Z6250,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2678,(R (R Z7611 u64 64) u104 104),Z2678,Z2678⟩,Z3452⟩,⟨⟨(R u88 Z1022 88),Z5255,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2047,Z6552,Z2047,Z2047⟩,(R (R Z2862 u24 24) u64 64),Z3774⟩,⟨⟨Z1343,Z5531,Z1343,Z1343⟩,⟨(R u109 Z2321 109),(R Z6795 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3034,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4270,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1348,Z5588,Z1348,Z1348⟩,⟨(R u109 Z2326 109),(R Z6803 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3043⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4943 u12 12) u76 76),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1530 93),(R Z5986 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),Z7216,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3209⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5017 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1810 103),Z6266,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2705 u21 21) u61 61),(R Z7626 u64 64),(R (R Z2705 u21 21) u61 61),(R (R Z2705 u21 21) u61 61)⟩,Z3489⟩,⟨⟨(R u88 Z1033 88),(R Z5292 u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u109 Z2121 109),Z6562,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u88 Z2870 88),Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4492,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1394,Z5659,Z1394,Z1394⟩,⟨(R u109 Z2365 109),(R (R Z6838 u64 64) u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3067⟩,⟨⟨(R Z506 u76 76),(R (R Z4961 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u31 (R u29 Z1568 29) 31),(R Z6020 u68 68),(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u113 Z2557 113),(R Z7382 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3299⟩,⟨⟨Z925,(R (R (R Z5041 u12 12) u76 76) u106 106),Z925,Z925⟩,⟨Z1832,Z6382,Z1832,Z1832⟩,⟨Z2763,(R Z7726 u64 64),Z2763,Z2763⟩,Z3613⟩,⟨⟨(R u88 Z1134 88),Z5359,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2220,(R Z6620 u104 104),Z2220,Z2220⟩,Z2942,Z3856⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z4909 u12 12) u76 76),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1420,Z5719,Z1420,Z1420⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6916 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3091⟩,⟨⟨Z554,(R (R Z4978 u12 12) u76 76),Z554,Z554⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6092 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z7524,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3327⟩,⟨⟨Z967,Z5057,Z967,Z967⟩,⟨(R u109 Z1905 109),Z6434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R Z7781 u64 64),Z2785,Z2785⟩,Z3647⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5384,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2248,Z6666,Z2248,Z2248⟩,Z2983,(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨Z151,(R (R Z4926 u12 12) u76 76),Z151,Z151⟩,⟨Z1454,(R Z5798 u106 106),Z1454,Z1454⟩,⟨(R u49 Z2505 49),(R (R Z7087 u71 71) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u30 30),(R (R Z4997 u12 12) u76 76),(R (R (R Z694 u13 13) u16 16) u30 30),(R (R (R Z694 u13 13) u16 16) u30 30)⟩,⟨(R Z1760 u106 106),Z6192,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2653,(R Z7563 u64 64),Z2653,Z2653⟩,Z3385⟩,⟨⟨Z998,Z5204,Z998,Z998⟩,⟨(R (R Z1976 u70 70) u104 104),Z6520,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u103 Z2827 103),(R Z7839 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3756⟩,⟨⟨(R u93 Z1292 93),Z5460,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3018,(R (R Z4087 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1355,(R Z5610 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2331 45),(R (R Z6810 u68 68) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3048⟩,⟨⟨Z406,(R (R Z4948 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1534 93),(R Z5994 u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),Z7248,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5022 u12 12) u76 76) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1820,Z6274,Z1820,Z1820⟩,⟨(R u113 Z2719 113),Z7688,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3498⟩,⟨⟨(R u93 Z1077 93),Z5310,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,Z6580,Z2151,Z2151⟩,Z2877,Z3821⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4538,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1402,(R Z5689 u106 106),Z1402,Z1402⟩,⟨(R u45 Z2386 45),(R Z6853 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z510 u106 106),(R (R Z4965 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u88 Z1643 88),(R (R Z6028 u64 64) u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2577 49),Z7494,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3312⟩,⟨⟨Z929,(R (R Z5045 u12 12) u76 76),Z929,Z929⟩,⟨Z1837,Z6406,Z1837,Z1837⟩,⟨Z2771,(R Z7740 u64 64),Z2771,Z2771⟩,Z3618⟩,⟨⟨(R u31 Z1165 31),Z5367,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2229,Z6634,Z2229,Z2229⟩,Z2959,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1428,(R Z5736 u106 106),Z1428,Z1428⟩,⟨Z2473,(R (R Z6958 u64 64) u70 70),Z2473,Z2473⟩,Z3095⟩,⟨⟨Z558,(R (R Z4982 u12 12) u76 76),Z558,Z558⟩,⟨Z1723,(R Z6130 u71 71),Z1723,Z1723⟩,⟨(R u113 Z2615 113),(R Z7539 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3339⟩,⟨⟨Z979,Z5127,Z979,Z979⟩,⟨Z1924,Z6444,Z1924,Z1924⟩,⟨Z2794,(R (R Z7802 u64 64) u104 104),Z2794,Z2794⟩,Z3691⟩,⟨⟨(R u88 Z1238 88),(R Z5397 u106 106),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z2266 u12 12),Z6676,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z2993 u106 106),(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4931 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1465 u76 76),(R Z5844 u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2510 113),(R (R Z7136 u64 64) u71 71),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨(R Z722 u70 70),(R (R Z5001 u12 12) u76 76),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨Z2668,(R Z7580 u104 104),Z2668,Z2668⟩,Z3413⟩,⟨⟨Z1005,Z5219,Z1005,Z1005⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),Z6536,(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7848 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3761⟩,⟨⟨Z1307,(R Z5489 u106 106),Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R (R Z6756 u68 68) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3026,(R (R Z4103 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4354,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1359,Z5621,Z1359,Z1359⟩,⟨(R u45 Z2336 45),(R Z6815 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3052⟩,⟨⟨(R u65 Z446 65),(R (R Z4952 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u31 (R u29 Z1554 29) 31),(R Z6004 u68 68),(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u113 Z2549 113),Z7285,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3263 u95 95)⟩,⟨⟨Z897,(R (R Z5026 u12 12) u76 76),Z897,Z897⟩,⟨Z1824,Z6286,Z1824,Z1824⟩,⟨Z2737,(R Z7704 u64 64),Z2737,Z2737⟩,Z3505⟩,⟨⟨Z1095,Z5322,Z1095,Z1095⟩,⟨Z2189,Z6592,Z2189,Z2189⟩,Z2893,Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4606,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1409 u95 95),Z5698,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2420 109),(R Z6863 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3082⟩,⟨⟨Z525,(R (R Z4969 u12 12) u76 76),Z525,Z525⟩,⟨(R u88 Z1650 88),(R Z6064 u70 70),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2587 49),Z7512,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3316⟩,⟨⟨Z933,(R (R Z5049 u12 12) u76 76),Z933,Z933⟩,⟨Z1852,Z6416,Z1852,Z1852⟩,⟨Z2777,(R Z7753 u64 64),Z2777,Z2777⟩,Z3633⟩,⟨⟨(R u88 Z1181 88),Z5372,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2235,Z6644,Z2235,Z2235⟩,Z2967,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4918 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1438 u12 12),Z5742,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2490 49),(R Z6994 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3099⟩,⟨⟨(R Z562 u76 76),(R (R Z4987 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1735,(R Z6146 u71 71),Z1735,Z1735⟩,⟨Z2628,(R Z7543 u104 104),Z2628,Z2628⟩,Z3355⟩,⟨⟨Z985,Z5153,Z985,Z985⟩,⟨Z1943,Z6500,Z1943,Z1943⟩,⟨(R Z2813 u39 39),(R (R Z7816 u64 64) u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3716⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5408,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2276,(R Z6686 u64 64),Z2276,Z2276⟩,(R Z2997 u106 106),(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z4935 u12 12) u76 76),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1488 93),(R (R Z5958 u68 68) u71 71),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),(R Z7165 u71 71),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3197⟩,⟨⟨(R (R Z776 u71 71) u95 95),(R (R Z5006 u12 12) u76 76),(R (R Z776 u71 71) u95 95),(R (R Z776 u71 71) u95 95)⟩,⟨(R Z1791 u39 39),Z6226,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2675,(R Z7587 u64 64),Z2675,Z2675⟩,Z3427⟩,⟨⟨Z1017,Z5247,Z1017,Z1017⟩,⟨(R u103 (R Z2029 u71 71) 103),Z6546,(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,Z2843,Z3765⟩,⟨⟨Z1327,Z5500,Z1327,Z1327⟩,⟨(R u109 Z2318 109),(R Z6770 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3031,(R (R Z4119 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1370,Z5643,Z1370,Z1370⟩,⟨(R u109 Z2357 109),(R Z6832 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3060⟩,⟨⟨Z478,(R (R Z4956 u12 12) u76 76),Z478,Z478⟩,⟨(R u31 (R u29 Z1564 29) 31),(R Z6012 u68 68),(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u113 Z2553 113),Z7323,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3294⟩,⟨⟨Z920,(R (R (R Z5037 u12 12) u76 76) u106 106),Z920,Z920⟩,⟨Z1828,Z6358,Z1828,Z1828⟩,⟨Z2750,Z7714,Z2750,Z2750⟩,Z3581⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z5352,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨Z2209,(R Z6608 u104 104),Z2209,Z2209⟩,(R u113 Z2928 113),Z3850⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4904 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1414,Z5705,Z1414,Z1414⟩,⟨(R u109 Z2424 109),(R (R Z6877 u64 64) u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3087⟩,⟨⟨(R Z536 u12 12),(R (R Z4974 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6080 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z7517,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3320⟩,⟨⟨Z957,(R (R Z5053 u12 12) u76 76),Z957,Z957⟩,⟨(R (R Z1869 u68 68) u104 104),Z6426,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2781,(R Z7762 u64 64),Z2781,Z2781⟩,Z3641⟩,⟨⟨(R u88 Z1229 88),Z5378,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2243,Z6656,Z2243,Z2243⟩,Z2972,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4922 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1443,(R Z5770 u106 106),Z1443,Z1443⟩,⟨(R u49 Z2496 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3104⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4991 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1751,(R Z6164 u71 71),Z1751,Z1751⟩,⟨Z2649,(R Z7551 u64 64),Z2649,Z2649⟩,Z3375⟩,⟨⟨Z991,Z5184,Z991,Z991⟩,⟨(R Z1971 u104 104),Z6512,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2819 103),(R Z7829 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3730⟩,⟨⟨(R u88 Z1249 88),Z5443,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6696,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3003,(R (R Z4081 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4939 u12 12) u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1496 93),(R Z5968 u68 68),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),Z7204,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3205⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5010 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1799,Z6252,Z1799,Z1799⟩,⟨Z2679,Z7612,Z2679,Z2679⟩,Z3455⟩,⟨⟨Z1024,Z5262,Z1024,Z1024⟩,⟨(R (R Z2052 u8 8) u39 39),Z6554,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R (R Z2864 u24 24) u64 64),Z3793⟩,⟨⟨Z1344,Z5537,Z1344,Z1344⟩,⟨(R u109 Z2322 109),(R (R Z6798 u68 68) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4290,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1349,Z5598,Z1349,Z1349⟩,⟨(R u109 Z2328 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3044⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z4945 u12 12) u76 76) u106 106),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1531 93),(R Z5988 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R Z7226 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5018 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z6268,Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R Z7629 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3491⟩,⟨⟨(R Z1039 u68 68),Z5302,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u109 Z2128 109),Z6564,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2871,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4499,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1395,Z5661,Z1395,Z1395⟩,⟨(R Z2381 u106 106),(R Z6841 u68 68),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3068⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4962 u12 12) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u31 (R u29 Z1569 29) 31),(R Z6022 u68 68),(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u113 Z2558 113),Z7390,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3301⟩,⟨⟨Z926,(R (R Z5042 u12 12) u76 76),Z926,Z926⟩,⟨Z1833,Z6386,Z1833,Z1833⟩,⟨Z2768,(R Z7729 u64 64),Z2768,Z2768⟩,Z3615⟩,⟨⟨(R u88 Z1136 88),Z5363,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2223,(R Z6624 u104 104),Z2223,Z2223⟩,Z2946,Z3857⟩⟩,⟨⟨⟨Z88,(R (R Z4910 u12 12) u76 76),Z88,Z88⟩,⟨Z1422,Z5721,Z1422,Z1422⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6948 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3092⟩,⟨⟨Z555,(R (R Z4979 u12 12) u76 76),Z555,Z555⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6094 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7530 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3333⟩,⟨⟨Z968,Z5069,Z968,Z968⟩,⟨(R u109 Z1906 109),Z6436,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,(R Z7786 u64 64),Z2786,Z2786⟩,Z3649⟩,⟨⟨(R u88 Z1234 88),Z5386,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2253,Z6668,Z2253,Z2253⟩,Z2985,(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4927 u12 12) u76 76),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1462 u76 76),(R Z5800 u106 106),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2506 113),(R (R Z7094 u64 64) u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3158⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u30 30),(R (R Z4998 u12 12) u76 76),(R (R (R Z695 u13 13) u16 16) u30 30),(R (R (R Z695 u13 13) u16 16) u30 30)⟩,⟨Z1761,Z6194,Z1761,Z1761⟩,⟨Z2654,(R Z7565 u64 64),Z2654,Z2654⟩,Z3386⟩,⟨⟨Z999,Z5205,Z999,Z999⟩,⟨(R u103 Z2015 103),Z6524,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),Z7844,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3758⟩,⟨⟨(R u93 Z1293 93),Z5464,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3020,(R (R (R Z4094 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1356,Z5613,Z1356,Z1356⟩,⟨(R u45 Z2332 45),(R Z6811 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3049⟩,⟨⟨(R u1 Z408 1),(R (R Z4949 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),(R Z5996 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R Z7249 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3259 u95 95)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5023 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,Z6276,Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z7690,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3500⟩,⟨⟨(R u93 Z1082 93),Z5312,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2152,Z6582,Z2152,Z2152⟩,(R u88 Z2879 88),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1406,Z5694,Z1406,Z1406⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6855 u64 64) u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3079⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4966 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6034 u70 70),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2578 49),Z7495,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3313⟩,⟨⟨Z930,(R (R Z5046 u12 12) u76 76),Z930,Z930⟩,⟨Z1838,Z6408,Z1838,Z1838⟩,⟨Z2772,(R (R Z7747 u64 64) u104 104),Z2772,Z2772⟩,Z3619⟩,⟨⟨Z1167,Z5368,Z1167,Z1167⟩,⟨Z2230,Z6636,Z2230,Z2230⟩,Z2961,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4915 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1431,(R Z5737 u106 106),Z1431,Z1431⟩,⟨(R u80 Z2477 80),(R (R Z6970 u64 64) u70 70),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3096⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4984 u12 12) u76 76) u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1727,(R Z6136 u71 71),Z1727,Z1727⟩,⟨(R u113 Z2616 113),(R Z7540 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3351⟩,⟨⟨Z982,Z5138,Z982,Z982⟩,⟨Z1936,(R Z6446 u64 64),Z1936,Z1936⟩,⟨Z2796,(R (R Z7807 u64 64) u104 104),Z2796,Z2796⟩,Z3708⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5399 u106 106),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z2267 u12 12),Z6680,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z2994,(R (R Z4067 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4932 u12 12) u76 76),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1485 93),Z5866,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3183 u30 30) u61 61)⟩,⟨⟨Z724,(R (R Z5002 u12 12) u76 76),Z724,Z724⟩,⟨(R Z1787 u39 39),Z6214,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2669,Z7581,Z2669,Z2669⟩,Z3417⟩,⟨⟨Z1009,Z5220,Z1009,Z1009⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R Z6540 u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,Z2835,Z3762⟩,⟨⟨Z1321,(R Z5490 u106 106),Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R (R Z6763 u64 64) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3028,(R (R Z4107 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,(R Z5634 u106 106),Z1360,Z1360⟩,⟨(R u45 Z2337 45),(R (R Z6817 u64 64) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3054⟩,⟨⟨(R u65 Z447 65),(R (R Z4953 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u31 (R u29 Z1555 29) 31),(R Z6006 u68 68),(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u113 Z2550 113),Z7309,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3291⟩,⟨⟨Z906,(R (R Z5027 u12 12) u76 76),Z906,Z906⟩,⟨Z1825,Z6288,Z1825,Z1825⟩,⟨Z2743,(R Z7705 u104 104),Z2743,Z2743⟩,Z3506⟩,⟨⟨Z1114,Z5323,Z1114,Z1114⟩,⟨Z2197,Z6596,Z2197,Z2197⟩,(R u49 Z2895 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1411 u95 95),Z5701,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2421 109),(R (R Z6868 u64 64) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3083⟩,⟨⟨Z531,(R (R Z4970 u12 12) u76 76),Z531,Z531⟩,⟨(R u80 Z1651 80),(R Z6068 u70 70),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2588 49),Z7513,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3317⟩,⟨⟨Z934,(R (R Z5050 u12 12) u76 76),Z934,Z934⟩,⟨Z1858,(R Z6420 u104 104),Z1858,Z1858⟩,⟨Z2778,(R Z7758 u64 64),Z2778,Z2778⟩,Z3635⟩,⟨⟨Z1187,Z5373,Z1187,Z1187⟩,⟨Z2236,Z6648,Z2236,Z2236⟩,Z2968,Z3877⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4919 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1439 u12 12),Z5743,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u49 Z2492 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3100⟩,⟨⟨(R Z563 u76 76),(R (R Z4988 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1736,(R Z6148 u71 71),Z1736,Z1736⟩,⟨Z2633,(R Z7544 u104 104),Z2633,Z2633⟩,Z3357⟩,⟨⟨Z986,(R Z5158 u106 106),Z986,Z986⟩,⟨Z1945,(R Z6504 u104 104),Z1945,Z1945⟩,⟨Z2815,(R Z7822 u64 64),Z2815,Z2815⟩,Z3719⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5411,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2285,Z6690,Z2285,Z2285⟩,(R Z2998 u106 106),(R (R Z4077 u12 12) u76 76)⟩⟩,⟨⟨⟨Z256,(R (R Z4936 u12 12) u76 76),Z256,Z256⟩,⟨(R u93 Z1493 93),(R (R Z5960 u68 68) u71 71),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R (R Z7166 u64 64) u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3199⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5007 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u103 Z1796 103),Z6242,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2676,(R Z7596 u64 64),Z2676,Z2676⟩,Z3428⟩,⟨⟨Z1019,Z5252,Z1019,Z1019⟩,⟨Z2041,Z6548,Z2041,Z2041⟩,Z2846,Z3767⟩,⟨⟨Z1335,Z5522,Z1335,Z1335⟩,⟨(R u109 Z2319 109),(R (R Z6778 u64 64) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3032,(R (R Z4120 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4418,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1380,Z5644,Z1380,Z1380⟩,⟨(R u109 Z2358 109),(R Z6833 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3061⟩,⟨⟨(R Z483 u12 12),(R (R Z4957 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u31 (R u29 Z1565 29) 31),(R Z6014 u68 68),(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u113 Z2554 113),(R Z7352 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3295⟩,⟨⟨Z922,(R (R (R Z5038 u12 12) u76 76) u106 106),Z922,Z922⟩,⟨Z1829,(R Z6370 u104 104),Z1829,Z1829⟩,⟨Z2754,(R Z7717 u64 64),Z2754,Z2754⟩,Z3582⟩,⟨⟨(R u88 Z1122 88),Z5353,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2211,(R Z6610 u104 104),Z2211,Z2211⟩,(R u113 Z2933 113),Z3852⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4905 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1415,Z5708,Z1415,Z1415⟩,⟨Z2435,(R (R Z6880 u64 64) u68 68),Z2435,Z2435⟩,Z3088⟩,⟨⟨(R Z537 u12 12),(R (R Z4975 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6082 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7521 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3321⟩,⟨⟨Z959,(R (R Z5054 u12 12) u76 76),Z959,Z959⟩,⟨(R (R Z1870 u68 68) u104 104),Z6428,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2782,(R Z7767 u64 64),Z2782,Z2782⟩,Z3642⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5379,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2244,Z6660,Z2244,Z2244⟩,Z2973,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4923 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1446,(R Z5773 u106 106),Z1446,Z1446⟩,⟨(R u49 Z2497 49),(R Z7029 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4992 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,Z6170,Z1754,Z1754⟩,⟨Z2650,(R Z7556 u64 64),Z2650,Z2650⟩,Z3380⟩,⟨⟨Z992,Z5196,Z992,Z992⟩,⟨(R (R Z1972 u70 70) u104 104),Z6514,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u103 Z2821 103),(R Z7831 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3732⟩,⟨⟨(R u93 Z1281 93),Z5451,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6704,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3006,(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4940 u12 12) u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1498 93),(R Z5974 u68 68),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2522,(R Z7207 u104 104),Z2522,Z2522⟩,Z3206⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5011 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1800,Z6254,Z1800,Z1800⟩,⟨Z2680,(R Z7617 u64 64),Z2680,Z2680⟩,Z3456⟩,⟨⟨(R u88 Z1026 88),Z5263,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6556,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R (R Z2865 u24 24) u64 64),Z3794⟩,⟨⟨Z1345,Z5541,Z1345,Z1345⟩,⟨(R u109 Z2323 109),(R Z6799 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3037,Z4229⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24925 ok24925)
