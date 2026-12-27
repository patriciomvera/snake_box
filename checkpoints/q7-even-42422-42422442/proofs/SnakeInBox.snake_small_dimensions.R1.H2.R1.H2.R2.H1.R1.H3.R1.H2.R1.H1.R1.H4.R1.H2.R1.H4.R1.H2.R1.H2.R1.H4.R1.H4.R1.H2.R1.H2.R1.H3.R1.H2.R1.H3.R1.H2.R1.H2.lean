import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s22609 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144009973803499566) (lf 548869) (lf 548869)) (node (lf 65424767508503) (lf 6641602572536254922782) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 135250333057032) (lf 1663131) (lf 1663131)) (lf 141304358887647)) (node (node (lf 112711552868493) (lf 117660831105102) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091037) (lf 6715398563727063498796) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 990895282651873420) (lf 819749699845537836) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259986953) (lf 9150449850652492824628) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 1153012773601722382) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3244399)) (node (node (lf 3154485291) (lf 16644178040) (lf 3154485291) (lf 3154485291)) (node (lf 123159329702032) (lf 9298276011418640646208) (lf 123159329702032) (lf 123159329702032)) (lf 66528440148023) (lf 878307490923020316))) (node (node (node (lf 1597587) (lf 1144013269854748707) (lf 1597587) (lf 1597587)) (node (lf 66524816023607) (lf 7527082316872943042590) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 1130533258238197772) (lf 14832804045) (lf 14832804045)) (lf 141303956119745)) (node (node (lf 43433863667727) (lf 1117010363385823299) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292335) (lf 9298023798844391161900) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1130531063107223622) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 1843357) (lf 1135002773273673774) (lf 1843357) (lf 1843357)) (node (lf 7181279307) (lf 9372080995515052818484) (lf 7181279307) (lf 7181279307)) (node (lf 69826438094895) (lf 1062939679261130788) (lf 69826438094895) (lf 69826438094895)) (lf 3375485)) (node (node (lf 846771849111306380) (lf 6641602571436743295004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308438262509879316) (lf 138552156323916) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204310323383) (lf 810737553727979550))) (node (node (node (lf 4764803079) (lf 1144014369366499382) (lf 4764803079) (lf 4764803079)) (node (lf 1548443) (lf 864777995108745246) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 891802896575283236) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 14026940557) (lf 17046986878) (lf 14026940557) (lf 14026940557)) (node (lf 1630403) (lf 139649520484396) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 140754334695542) (lf 7449927751) (lf 7449927751)) (lf 3457357)) (node (node (lf 99517413499013) (lf 954863186225037366) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871693) (lf 117659958689846) (lf 130305886871693) (lf 130305886871693)) (node (lf 16309182643) (lf 140750776483896) (lf 16309182643) (lf 16309182643)) (lf 94567664025635)) (node (node (lf 1071961176664260750) (lf 9371756723147742019612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150857) (lf 138553498501216) (lf 14430150857) (lf 14430150857)) (lf 1693419988130267192) (lf 1144003926154002462))) (node (node (node (lf 1155085) (lf 1144019866924638272) (lf 1155085) (lf 1155085)) (node (lf 8389140541) (lf 1116979577060179998) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 1130533259983028262) (lf 17248821469) (lf 17248821469)) (lf 3277077)) (node (node (lf 47830836371463) (lf 1116978479159509020) (lf 47830836371463) (lf 47830836371463)) (node (lf 1630279) (lf 116559910174766) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 129749620293640) (lf 136355080093924) (lf 136355080093924)) (lf 3408225)) (node (node (lf 3825524773) (lf 954875280852942924) (lf 3825524773) (lf 3825524773)) (node (lf 61028197556239) (lf 9298077853035035983936) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028053) (lf 8560226107782356140102) (lf 139104933028053) (lf 139104933028053)) (lf 123158389719136)) (node (node (lf 1482805) (lf 109961632350236) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 10402332680) (lf 778333) (lf 778333)) (lf 2056435) (lf 13087637548)))) (node (node (node (node (lf 1106053) (lf 900827139937992756) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407855654) (lf 774706002561171486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 17181925384) (lf 6510321741) (lf 6510321741)) (lf 9445881521099734106302)) (node (node (lf 112711552966797) (lf 138546787237923) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362592287) (lf 98967589650476) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1130531062973005892) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 10551960982613777399830) (lf 11543904300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874249) (lf 109963242962996) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 140751447654420) (lf 139104127590605) (lf 139104127590605)) (lf 3482023)) (node (node (lf 15772000427) (lf 1144050654458658936) (lf 15772000427) (lf 15772000427)) (node (lf 102158438002440724053245970) (lf 954873077803106376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 113039213253971786519593014) (lf 963877533110681628))) (node (node (node (lf 1409359877) (lf 900827140072210486) (lf 1409359877) (lf 1409359877)) (node (lf 8120639541) (lf 9150395795362336374814) (lf 8120639541) (lf 8120639541)) (node (lf 14832738461) (lf 747682759824424974) (lf 14832738461) (lf 14832738461)) (lf 1157564759124213952)) (node (node (lf 96216999387271) (lf 1144031966183538774) (lf 96216999387271) (lf 96216999387271)) (node (lf 17114325167) (lf 8265060173910305767468) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 140750776918086) (lf 15638241477) (lf 15638241477)) (lf 3260741)) (node (node (lf 1843393) (lf 900818891184865332) (lf 1843393) (lf 1843393)) (node (lf 99740291179273090748661770) (lf 105565330604086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654017663206) (lf 1153049058962374692) (lf 139654017663206) (lf 139654017663206)) (lf 3539325)) (node (node (lf 8707709974640019669132) (lf 774704903049543708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 15033172046) (lf 1761367) (lf 1761367)) (lf 9372063017957968363702) (lf 900827138461597726))) (node (node (node (lf 11208351879) (lf 954868679756505152) (lf 11208351879) (lf 11208351879)) (node (lf 1564827) (lf 9298023791147809767454) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1130533259848810532) (lf 17114587295) (lf 17114587295)) (lf 3178761)) (node (node (lf 3422740499) (lf 711654512695427100) (lf 3422740499) (lf 3422740499)) (node (lf 46734412161093) (lf 98967723868206) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 936838887815544840) (lf 16577798375) (lf 16577798375)) (lf 3244369)) (node (node (lf 1026919682161262724) (lf 1144014370574942262) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629957) (lf 138550679928886) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727597867093) (lf 140753058463800) (lf 68727597867093) (lf 68727597867093)) (lf 98966986424372)) (node (node (lf 532527) (lf 9150404801462079504412) (lf 532527) (lf 532527)) (node (lf 1843415) (lf 139654889193596) (lf 1843415) (lf 1843415)) (lf 141303956300009) (lf 810742494416699427))) (node (node (node (lf 42333143932933) (lf 954873085252239432) (lf 42333143932933) (lf 42333143932933)) (node (lf 4094009373) (lf 9298113863140357341214) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 107762541953080) (lf 17248821457) (lf 17248821457)) (lf 3277079)) (node (node (lf 237595) (lf 783713206245113886) (lf 237595) (lf 237595)) (node (lf 127008023044231) (lf 136351119769646) (lf 127008023044231) (lf 127008023044231)) (node (lf 136355080077512) (lf 1044942872669356040) (lf 136355080077512) (lf 136355080077512)) (lf 3514795)) (node (node (lf 860199) (lf 1144026465202847820) (lf 860199) (lf 860199)) (node (lf 100949364644900102929465358) (lf 1144019866924728384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461525) (lf 1153051260938453072) (lf 139104664461525) (lf 139104664461525)) (lf 1597584)) (node (node (lf 93091568025198314593337380) (lf 954848888547295260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827037) (lf 108862053597192) (lf 1827037) (lf 1827037)) (lf 14020088513050138345532) (lf 1144008871808172067)))) (node (node (node (node (lf 1597573) (lf 954870335466537012) (lf 1597573) (lf 1597573)) (node (lf 104465887019174) (lf 9150359766565317345310) (lf 104465887019174) (lf 104465887019174)) (node (lf 8389369941) (lf 1130493675819008012) (lf 8389369941) (lf 8389369941)) (lf 141304359002361)) (node (node (lf 7527046286980976582794) (lf 14228676692) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8523341879) (lf 100067101294636) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1098986071620747332) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 999903581552459918) (lf 810743600102408238) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128107132035271) (lf 9371900851529957670964) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598604) (lf 140751447654422) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3252619)) (node (node (lf 3020251173) (lf 6641539521041959993372) (lf 3020251173) (lf 3020251173)) (node (lf 14430134419) (lf 9371954905720602493000) (lf 14430134419) (lf 14430134419)) (lf 136905775538359) (lf 1116999920441557020))) (node (node (node (lf 4630618117) (lf 963870381587324982) (lf 4630618117) (lf 4630618117)) (node (lf 1007677) (lf 7527091324072197799966) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 1130511268139532302) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 6420178585566483398790) (lf 1117015865977405536) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 17248559295) (lf 1144008871808450604) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 1130533262801600592) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 352291) (lf 12080775220) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 109963377180726) (lf 1679437) (lf 1679437)) (node (lf 139654017630382) (lf 140748628885542) (lf 139654017630382) (lf 139654017630382)) (lf 3441023)) (node (node (lf 3154436111) (lf 9150359765465805717532) (lf 3154436111) (lf 3154436111)) (node (lf 12618104422856248672326) (lf 136353669906516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9372058511608756486326) (lf 954870333990141982))) (node (node (node (lf 1188989884648439812) (lf 1008913531800387648) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2056371) (lf 9298059819944828796958) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 91269867438118) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195149)) (node (node (lf 46731190509587) (lf 819740903752515612) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926681115943859833552900) (lf 864786791201767470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 91263223513096) (lf 16040911047) (lf 16040911047)) (lf 3539285)) (node (node (lf 100617059360903) (lf 954868683783176256) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707800064226900869260) (lf 109964048269376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 112434676557187077582389300) (lf 8560181070686570725444) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 107214598701110)) (node (node (lf 3691421747) (lf 7822284264148849655836) (lf 3691421747) (lf 3691421747)) (node (lf 15101239497) (lf 85221680726024) (lf 15101239497) (lf 15101239497)) (lf 17249018101) (lf 918828887084204067))) (node (node (node (lf 9887797121270128132100) (lf 112163272900684) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953559213) (lf 9298122870339612098590) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 114359611818040) (lf 843877) (lf 843877)) (lf 3440925)) (node (node (lf 1269907) (lf 900806796556959774) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 7379517383576880857140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 140750776483848) (lf 16040960235) (lf 16040960235)) (lf 3228003)) (node (node (lf 466981) (lf 139647641436238) (lf 466981) (lf 466981)) (node (lf 53331750412361) (lf 9371900858127027437632) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298276040563618513108) (lf 1153055660595642472) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 139648916652158)) (node (node (lf 1098981675319574692) (lf 9371900838335818137628) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 127553751547912) (lf 1810587) (lf 1810587)) (lf 9445872513900345131196) (lf 900827139535339566)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 135252682399910) (lf 7822203200455068467230) (lf 135252682399910) (lf 135252682399910)) (node (lf 8389369885) (lf 891797947766325260) (lf 8389369885) (lf 8389369885)) (lf 141304358969537)) (node (node (lf 25840603750411) (lf 1144030862041055299) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953575607) (lf 7822284272944942678060) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 140750642700356) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1843359) (lf 95667175931950) (lf 1843359) (lf 1843359)) (node (lf 15638012101) (lf 136351522422836) (lf 15638012101) (lf 15638012101)) (node (lf 9298226494919463764140) (lf 8707610890496253411364) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424633)) (node (node (lf 4094009357) (lf 86871887822876) (lf 4094009357) (lf 4094009357)) (node (lf 64327135158293) (lf 13690847308) (lf 64327135158293) (lf 64327135158293)) (lf 136905775440055) (lf 878296495940796446))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (node (lf 94905178124558540946620442) (lf 9150404802561591132190) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 127553751547924) (lf 8523604055) (lf 8523604055)) (lf 3260675)) (node (node (lf 783713206245908614) (lf 16912769148) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 581699) (lf 9371909854331165917228) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1071984265065775208) (lf 1892455) (lf 1892455)) (lf 3457353)) (node (node (lf 1400995) (lf 864791193677463606) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1116992771199713334) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896979) (lf 936856480001851448) (lf 7986896979) (lf 7986896979)) (lf 107214061027363)) (node (node (lf 131403384938639) (lf 7084333436405832597532) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038151) (lf 9372081013107238862932) (lf 14967038151) (lf 14967038151)) (lf 66528440295481) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802128) (lf 1130512369261789222) (lf 193520556802128) (lf 193520556802128)) (lf 3244303)) (node (node (lf 10182836931262867980292) (lf 85771571281948) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7822338331541218279556) (lf 900815588220796974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 140748628738056) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 1035923583015338118) (lf 1144019868133081152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028331806791) (lf 918839882334961728) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905641320629) (lf 1153035866970128452) (lf 136905641320629) (lf 136905641320629)) (lf 116559172468820)) (node (node (lf 16308936883) (lf 9298023790048298139676) (lf 16308936883) (lf 16308936883)) (node (lf 1843401) (lf 16844505096) (lf 1843401) (lf 1843401)) (lf 1024123) (lf 107213927071788))) (node (node (node (lf 112711552835723) (lf 1008918479804039244) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058205) (lf 138549069316126) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 129752774836280) (lf 843843) (lf 843843)) (lf 3408159)) (node (node (lf 51129237020685) (lf 10604380190) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259987013) (lf 7379562419573154644020) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 1108013059601661960) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244397)) (node (node (lf 466953) (lf 1144030863249358932) (lf 466953) (lf 466953)) (node (lf 123709085556881) (lf 9371954901322555981888) (lf 123709085556881) (lf 123709085556881)) (lf 2023543) (lf 783712100156727324)) (node (node (lf 134153036538020) (lf 138548935098396) (lf 134153036538020) (lf 134153036538020)) (node (lf 1728715) (lf 130852286480392) (lf 1728715) (lf 1728715)) (lf 2089087) (lf 13087653934))))) (node (node (node (node (node (lf 286739) (lf 878301994975412276) (lf 286739) (lf 286739)) (node (lf 65424633258007) (lf 6715389548831227346974) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956932425629850) (lf 138005219033096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358887615)) (node (node (lf 95118293049477) (lf 1335374) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 936856485035114564) (lf 1990885) (lf 1990885)) (lf 3244331)) (node (node (lf 1302559) (lf 864785696119324716) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 9298023803242437673012) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 1153035863346249742) (lf 139104127639757) (lf 139104127639757)) (lf 3285391)) (node (node (lf 90068884478223274941366282) (lf 16912613500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229187940496) (lf 9372062987713613070400) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69826975260759) (lf 918841536836894748))) (node (node (node (lf 7158066364012550996100) (lf 1144013269854871604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8120639543) (lf 810734799580200990) (lf 8120639543) (lf 8120639543)) (node (lf 16980353237) (lf 1071941932861472780) (lf 16980353237) (lf 16980353237)) (lf 1157564759124410592)) (node (node (lf 9961448981879698046982) (lf 1117010368419266646) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12819292319) (lf 9371810775139363586092) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1130533262130511942) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 12953297041) (lf 1144009972528431150) (lf 12953297041) (lf 12953297041)) (node (lf 5167996939) (lf 7379562420672666271798) (lf 5167996939) (lf 5167996939)) (node (lf 13503516619794991923246) (lf 1107975676205924388) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3391869)) (node (node (lf 1062952877763674276) (lf 6715389547731715719196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916741) (lf 139651667968076) (lf 14295916741) (lf 14295916741)) (lf 140204310192311) (lf 878300893987373086))) (node (node (node (lf 1543626759) (lf 1144021519950659638) (lf 1543626759) (lf 1543626759)) (node (lf 2056381) (lf 7822284265248361283614) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1130512369127571492) (lf 17114603743) (lf 17114603743)) (lf 3514795)) (node (node (lf 114358941237388) (lf 17047249022) (lf 114358941237388) (lf 114358941237388)) (node (lf 1663171) (lf 9298276000423524368428) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 127550328307720) (lf 7986798663) (lf 7986798663)) (lf 3359055)) (node (node (lf 125906229502117) (lf 12214992950) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056519836713138) (lf 1044949469739221048) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 94568939913260)) (node (node (lf 1071961176664227982) (lf 7084369465202851627036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868629) (lf 139653010145376) (lf 16711868629) (lf 16711868629)) (lf 141303956300021) (lf 1144021518340046878))) (node (node (node (lf 24740957888523) (lf 918844280247222307) (lf 24740957888523) (lf 24740957888523)) (node (lf 4094074925) (lf 1134993975838097438) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 1071947981182058534) (lf 1843421) (lf 1843421)) (lf 3293461)) (node (node (lf 47832447049751) (lf 1134992877669023772) (lf 47832447049751) (lf 47832447049751)) (node (lf 47834058006599) (lf 9150539919346505515054) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542600) (lf 17180327944) (lf 128108541542600) (lf 128108541542600)) (lf 3440993)) (node (node (lf 2617548809) (lf 13691387980) (lf 2617548809) (lf 2617548809)) (node (lf 52232104501263) (lf 9371864829330008408128) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104933028021) (lf 1153035867104346182) (lf 139104933028021) (lf 139104933028021)) (lf 1179683)) (node (node (lf 31339638579221) (lf 7822338307344378200092) (lf 31339638579221) (lf 31339638579221)) (node (lf 761939) (lf 16844783624) (lf 761939) (lf 761939)) (lf 2056427) (lf 1116987273641295907)))) (node (node (node (node (lf 1138821) (lf 918841538447507508) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123407855638) (lf 7822194193255813709854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 698136016963354636) (lf 8389402717) (lf 8389402717)) (lf 9445881521099733975230)) (node (node (lf 6346382602072256233604) (lf 963886874261880899) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8523358271) (lf 9297969755648862617644) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 1130533261996294212) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 10551960982613777399822) (lf 1116987275252531244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101532530700077023300) (lf 9150485879449511854132) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 139104127590573) (lf 140753863868436) (lf 139104127590573) (lf 139104127590573)) (lf 3195253)) (node (node (lf 11745452171) (lf 1144052853481914492) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 963880277192065096) (lf 16309199059) (lf 16309199059)) (lf 113038991888536552793096246) (lf 10940022812))) (node (node (node (lf 2483101701) (lf 107214598160438) (lf 2483101701) (lf 2483101701)) (node (lf 8120705081) (lf 9297969747952281223198) (lf 8120705081) (lf 8120705081)) (node (lf 16980353181) (lf 1130494775464869902) (lf 16980353181) (lf 16980353181)) (lf 1157564758855778496)) (node (node (lf 96217938927759) (lf 15033720928) (lf 96217938927759) (lf 96217938927759)) (node (lf 17114325151) (lf 112161729380396) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 140754334302278) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 1008911880251736208) (lf 918833289694380084) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15772262603) (lf 9150449851752004452406) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 936839987327336486) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3359103)) (node (node (lf 1062952877763625100) (lf 7822194192156302082076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 47834326425623) (lf 16643981390) (lf 47834326425623) (lf 47834326425623)) (lf 9372063017957968232630) (lf 918841536971112478))) (node (node (node (lf 13355835527) (lf 954870336271843392) (lf 13355835527) (lf 13355835527)) (node (lf 2056383) (lf 9371810767442782191646) (lf 2056383) (lf 2056383)) (node (lf 1144037465621446814) (lf 1071946881670430756) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3211529)) (node (node (lf 14161436819) (lf 774704907478728732) (lf 14161436819) (lf 14161436819)) (node (lf 97926090784102505085681668) (lf 7822239238048180518958) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 1044925280483049480) (lf 15638257863) (lf 15638257863)) (lf 3342675)) (node (node (lf 8412526040113556504708) (lf 900825488254632000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 9298276005921082507318) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867061) (lf 140753863868472) (lf 68727597867061) (lf 68727597867061)) (lf 107214464483380)) (node (node (lf 532525) (lf 9297978754052024352796) (lf 532525) (lf 532525)) (node (lf 16711868617) (lf 10402881544) (lf 16711868617) (lf 16711868617)) (lf 17249018103) (lf 878300894926897196))) (node (node (node (lf 42334217805837) (lf 13422362659) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107757) (lf 9371900839435329765406) (lf 8389107757) (lf 8389107757)) (node (lf 1843409) (lf 138001863180344) (lf 1843409) (lf 1843409)) (lf 3326231)) (node (node (lf 253979) (lf 810734804009386014) (lf 253979) (lf 253979)) (node (lf 1035945575462789314) (lf 138550143057966) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925227) (lf 140750642249736) (lf 1925227) (lf 1925227)) (lf 3539297)) (node (node (lf 3825524745) (lf 1179726) (lf 3825524745) (lf 3825524745)) (node (lf 1712209) (lf 116561118134336) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 1153052360450097232) (lf 139104664461493) (lf 139104664461493)) (lf 136350381768824)) (node (node (lf 93091568025198314593337364) (lf 10469621788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 138001997414408) (lf 1810643) (lf 1810643)) (lf 114852565098911132447113276) (lf 1144008874291871788)))) (node (node (node (node (lf 1138823) (lf 963869282075697204) (lf 1138823) (lf 1138823)) (node (lf 1107989974220161190) (lf 9297933719155262193694) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820701) (lf 747682759690207244) (lf 6241820701) (lf 6241820701)) (lf 141304359002337)) (node (node (lf 7527046286980775231620) (lf 1117009263874179139) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243487) (lf 9371765739143089799212) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1130537660042870852) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 1302685) (lf 819750799357165614) (lf 1302685) (lf 1302685)) (node (lf 15638012103) (lf 117659824472116) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413930598572) (lf 140753058463766) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309943)) (node (node (lf 3020251149) (lf 6715326497336932417564) (lf 3020251149) (lf 3020251149)) (node (lf 8929188018558074372242) (lf 136352864600136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204444672231) (lf 1135014318951071772))) (node (node (node (lf 4630683653) (lf 963877534855512118) (lf 4630683653) (lf 4630683653)) (node (lf 516147) (lf 819741998834958366) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 1044920335231418382) (lf 6510338127) (lf 6510338127)) (lf 3195139)) (node (node (lf 711647915559436422) (lf 1144037463741677664) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 140750441922748) (lf 116559775957036) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 140751448268880) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 417827) (lf 1116991673299042356) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 9150485880549023481910) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 1153035864956862502) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3506559)) (node (node (lf 7449468967) (lf 9297933718055750565916) (lf 7449468967) (lf 7449468967)) (node (lf 12617996332616565440534) (lf 138552693194836) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2039929) (lf 963877533244899358))) (node (node (node (lf 1006739467) (lf 12885426211) (lf 1006739467) (lf 1006739467)) (node (lf 1400987) (lf 9371846796239801221150) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 882796796832153638) (lf 193520556818524) (lf 193520556818524)) (lf 3244301)) (node (node (lf 29139004465157) (lf 864776900026302492) (lf 29139004465157) (lf 29139004465157)) (node (lf 117111747322053) (lf 105564793733166) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 936839987327189000) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 127005875364007) (lf 12886081600) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132620) (lf 9150485886046581620800) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 112434528969722038816768052) (lf 1153030369411907652) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 112163273441356)) (node (node (lf 92487031301390908245950482) (lf 7896071240443822080028) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711852233) (lf 137998238859272) (lf 16711852233) (lf 16711852233)) (lf 16712114409) (lf 918828892922937388))) (node (node (node (lf 95117487743115) (lf 954875284275494988) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953559197) (lf 9371909846634584522782) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 138002668585016) (lf 876645) (lf 876645)) (lf 3490077)) (node (node (lf 1269899) (lf 918821195066474526) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 7822239241346715402292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 1044949469739221000) (lf 15906726091) (lf 15906726091)) (lf 3260771)) (node (node (lf 303113) (lf 14228258900) (lf 303113) (lf 303113)) (node (lf 53331750395977) (lf 117660629778496) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298276040563618382004) (lf 1153056760107286632) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 139647641436227)) (node (node (lf 134153036538034) (lf 117658213859356) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827027) (lf 138004279394312) (lf 1827027) (lf 1827027)) (lf 9445872513900345000124) (lf 1008901980485435427)))) (node (node (node (node (lf 1204363) (lf 1116999922052169780) (lf 1204363) (lf 1204363)) (node (lf 35737953558581) (lf 95668115193886) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 936833944040112140) (lf 15101305037) (lf 15101305037)) (lf 141304358772929)) (node (node (lf 43432789794827) (lf 1144030866671910996) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953575599) (lf 7896071249239915102252) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 140754334285892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 12953313425) (lf 963865987433283630) (lf 12953313425) (lf 12953313425)) (node (lf 15638077641) (lf 138550545711156) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413527748780) (lf 1153012775078117412) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3449251)) (node (node (lf 7315234829) (lf 9150296715071022415900) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 116561923440716) (lf 64327135043605) (lf 64327135043605)) (lf 140204310421719) (lf 783713199668355102))) (node (node (node (lf 107763146522757) (lf 13087719478) (lf 107763146522757) (lf 107763146522757)) (node (lf 1564861) (lf 9297978755151535980574) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 108862053597206) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 783713206178758790) (lf 16912449603) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 614467) (lf 123156845821996) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130534363923857512) (lf 7047274567) (lf 7047274567)) (lf 3162443)) (node (node (lf 1466531) (lf 900819990696493110) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 116560447045686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577896691) (lf 1044942872669356088) (lf 16577896691) (lf 16577896691)) (lf 107214463729699)) (node (node (lf 855780147877691534) (lf 7822203199355556839452) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650887) (lf 123159664394326) (lf 16577650887) (lf 16577650887)) (lf 66528306077753) (lf 13087522846))) (node (node (node (lf 13624254603) (lf 1116998268757762112) (lf 13624254603) (lf 13624254603)) (node (lf 4362575925) (lf 954849988058923038) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1044926383417786406) (lf 1843423) (lf 1843423)) (lf 3326223)) (node (node (lf 10182981059645083369476) (lf 954848892573876252) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412634141899923931268) (lf 109962840309806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 108856349229064) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 1035927981061849222) (lf 109960827093064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523106831) (lf 7822338327135587500096) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664576213) (lf 1153049061109858372) (lf 139104664576213) (lf 139104664576213)) (lf 116561319952468)) (node (node (lf 12282388627) (lf 9371810766343270563868) (lf 12282388627) (lf 12282388627)) (node (lf 2040033) (lf 90170355646472) (lf 2040033) (lf 2040033)) (lf 1040507) (lf 954857684640038947))) (node (node (node (lf 95117487743109) (lf 13691805772) (lf 95117487743109) (lf 95117487743109)) (node (lf 16980091061) (lf 139648580960286) (lf 16980091061) (lf 16980091061)) (node (lf 942147) (lf 130852286480440) (lf 942147) (lf 942147)) (lf 3440927)) (node (node (lf 10478164998020038606868) (lf 1116979578671136798) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 40136939708425) (lf 7527136372163099492404) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 140753058463752) (lf 1941613) (lf 1941613)) (lf 3309933)) (node (node (lf 860217) (lf 14362476630) (lf 860217) (lf 860217)) (node (lf 123159329734856) (lf 136352327729216) (lf 123159329734856) (lf 123159329734856)) (lf 69827109511283) (lf 878297595318222876)) (node (node (lf 1499191) (lf 139648446742556) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 138004682096648) (lf 2056403) (lf 2056403)) (lf 14093884496544902398014) (lf 1116999921649516590))))) (node (node (node (node (node (lf 548883) (lf 864790088998453300) (lf 548883) (lf 548883)) (node (lf 65424633159703) (lf 7084324430306089467934) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 17181138952) (lf 1810525) (lf 1810525)) (lf 140204310388959)) (node (node (lf 112710479093893) (lf 1597518) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1130517868833275972) (lf 1876163) (lf 1876163)) (lf 3326257)) (node (node (lf 34636696838159) (lf 94567664304172) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535120437257) (lf 9371810779537410097204) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 1153052356020912142) (lf 139104127639725) (lf 139104127639725)) (lf 3309935)) (node (node (lf 11745468587) (lf 17046831230) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 9372081002112122585152) (lf 5839167571) (lf 5839167571)) (lf 69826975162455) (lf 107212853329948))) (node (node (node (lf 1089541) (lf 864791188308672547) (lf 1089541) (lf 1089541)) (node (lf 4362543157) (lf 7822230222052832739358) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 1130534357749841932) (lf 14832803997) (lf 14832803997)) (lf 1157564759124410560)) (node (node (lf 9961593105863866925062) (lf 1135024766928781398) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733)) (lf 3195205)) (node (node (lf 1581201) (lf 819754097892048948) (lf 1581201) (lf 1581201)) (node (lf 7181295691) (lf 864791189248278582) (lf 7181295691) (lf 7181295691)) (node (lf 140203773485231) (lf 140748494667812) (lf 140203773485231) (lf 140203773485231)) (lf 3416479)) (node (node (lf 1062944631225090188) (lf 7084324429206577840156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443416773) (lf 14227767374) (lf 16443416773) (lf 16443416773)) (lf 135805189939383) (lf 819744752982736926))) (node (node (node (lf 4764852231) (lf 918841539252813888) (lf 4764852231) (lf 4764852231)) (node (lf 1564851) (lf 105563719991326) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 1044925283906158628) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 1543675923) (lf 1144050653250650179) (lf 1543675923) (lf 1543675923)) (node (lf 1728707) (lf 9372062976718496792620) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 3758276616) (lf 6912794663) (lf 6912794663)) (lf 3178833)) (node (node (lf 1026919682631049378) (lf 1116992772810670134) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130306960662733) (lf 9150593966940080570422) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007157) (lf 1107999865461932088) (lf 2007157) (lf 2007157)) (lf 95668451541038)) (node (node (lf 385069) (lf 7822239228152575868956) (lf 385069) (lf 385069)) (node (lf 1761493) (lf 138555109113976) (lf 1761493) (lf 1761493)) (lf 136905775554793) (lf 783720904101576748))) (node (node (node (lf 42333143932939) (lf 918844288233209928) (lf 42333143932939) (lf 42333143932939)) (node (lf 4094074909) (lf 116558836432926) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 1130534359494672422) (lf 15101305041) (lf 15101305041)) (lf 3162391)) (node (node (lf 10256777044238822162438) (lf 1144000076923781148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98531217785703672605851654) (lf 117659421818926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 891820483057057800) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473761)) (node (node (lf 466983) (lf 1117004867438575692) (lf 466983) (lf 466983)) (node (lf 61028197523471) (lf 12885540928) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641205941) (lf 1153049061244076102) (lf 136905641205941) (lf 136905641205941)) (lf 1335440)) (node (node (lf 31339638464533) (lf 112160655638556) (lf 31339638464533) (lf 31339638464533)) (node (lf 778323) (lf 107762541953032) (lf 778323) (lf 778323)) (lf 2072701) (lf 1116999921515298860)))) (node (node (node (node (lf 1204357) (lf 107214463942708) (lf 1204357) (lf 1204357)) (node (lf 135801968418983) (lf 7895981169550786134046) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 1130481581190922252) (lf 6510321693) (lf 6510321693)) (lf 9445881521099197104318)) (node (node (lf 7526974222789667537028) (lf 963886881576763476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228309039) (lf 7084369473998944649260) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1071964473856475204) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 86441664369572064459407374) (lf 1135001673762045996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13490512069) (lf 112162266251316) (lf 13490512069) (lf 13490512069)) (node (lf 130307497500845) (lf 127550328602646) (lf 130307497500845) (lf 130307497500845)) (lf 3309941)) (node (node (lf 15772016811) (lf 6346391615862070296604) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 13422411848) (lf 14295916691) (lf 14295916691)) (lf 113039213249465437307715638) (lf 10469531676))) (node (node (node (lf 4630585349) (lf 954863182198366262) (lf 4630585349) (lf 4630585349)) (node (lf 499763) (lf 9371756724247253647390) (lf 499763) (lf 499763)) (node (lf 9298167940976408625308) (lf 85221681070094) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1157563659344150720)) (node (node (lf 96217938911371) (lf 15033172035) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581121) (lf 9371864818334892130348) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1044949473161969744) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 303139) (lf 98965710815284) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 1044926379994841126) (lf 131407344877742) (lf 131407344877742)) (lf 3383707)) (node (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 16912449614) (lf 65426781003799) (lf 65426781003799)) (lf 9150697582724241866934) (lf 89620801503262))) (node (node (node (lf 13356032135) (lf 963875879145439267) (lf 13356032135) (lf 13356032135)) (node (lf 1466539) (lf 8265042151815214858270) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 140748494503963) (lf 1843297) (lf 1843297)) (lf 3227913)) (node (node (lf 115460667555987) (lf 783712106733486108) (lf 115460667555987) (lf 115460667555987)) (node (lf 97926681079912863791333380) (lf 100067235512366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1062939679260966920) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 1368103) (lf 918839886764146752) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 9372062982216054931510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528305913909) (lf 140753998102584) (lf 66528305913909) (lf 66528305913909)) (lf 100065222246435)) (node (node (lf 167130062766124) (lf 9371765730346996776988) (lf 167130062766124) (lf 167130062766124)) (node (lf 1761481) (lf 108862054031430) (lf 1761481) (lf 1761481)) (lf 16712130793) (lf 878301994438541356))) (node (node (node (lf 9887652997285959254020) (lf 13423370312) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8389107741) (lf 117658348077086) (lf 8389107741) (lf 8389107741)) (node (lf 2105569) (lf 108862053597240) (lf 2105569) (lf 2105569)) (lf 3375389)) (node (node (lf 1286299) (lf 819742003264143390) (lf 1286299) (lf 1286299)) (node (lf 963880284776317062) (lf 9298276001523035996206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976939) (lf 936857579513495560) (lf 7449976939) (lf 7449976939)) (lf 3162467)) (node (node (lf 7046897703) (lf 136349106503758) (lf 7046897703) (lf 7046897703)) (node (lf 44535523156041) (lf 9150539929242110165056) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664330421) (lf 1153055658985029712) (lf 139104664330421) (lf 139104664330421)) (lf 136352529252472)) (node (node (lf 134702322573477) (lf 116558702215196) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 114359611817992) (lf 1810635) (lf 1810635)) (lf 141304224719085) (lf 878300895061114926)))) (node (node (node (node (lf 1204359) (lf 963877534721294388) (lf 1204359) (lf 1204359)) (node (lf 135252682399922) (lf 9371720695450234617886) (lf 135252682399922) (lf 135252682399922)) (node (lf 8389369933) (lf 85221546852364) (lf 8389369933) (lf 8389369933)) (lf 141304359002305)) (node (node (lf 7527046286980976582788) (lf 1117009268907638868) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8523341871) (lf 7527136367765052981292) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 140750642249755) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 1302673) (lf 864786795630952494) (lf 1302673) (lf 1302673)) (node (lf 14027399365) (lf 9150548929844295155764) (lf 14027399365) (lf 14027399365)) (node (lf 1067481769849749676) (lf 747687701855387684) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342711)) (node (node (lf 3020201997) (lf 7084261378811794538524) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 138551887888456) (lf 1744981) (lf 1744981)) (lf 140204444672215) (lf 1144021518205829148))) (node (node (node (lf 11074117765) (lf 1008913531129298998) (lf 11074117765) (lf 11074117765)) (node (lf 516123) (lf 7822239229252087496734) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 1071941932995690510) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 783705509597364358) (lf 16643981379) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1597507) (lf 9371900847131911159852) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 140754334384208) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 1351843) (lf 1135006071808557108) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 9371846809433940754486) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990771) (lf 1153049059096592422) (lf 1990771) (lf 1990771)) (lf 3539327)) (node (node (lf 7449468943) (lf 9371720694350722990108) (lf 7449468943) (lf 7449468943)) (node (lf 12618104422856248672278) (lf 139652204838996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 66528440393833) (lf 1008913529518686238))) (node (node (node (lf 5033271307) (lf 12886237248) (lf 5033271307) (lf 5033271307)) (node (lf 2056363) (lf 918821190637289502) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 1130511269750145062) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293453)) (node (node (lf 46731190509573) (lf 900805697045331996) (lf 46731190509573) (lf 46731190509573)) (node (lf 117111747289221) (lf 9298023799943902789678) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1044926379994693640) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 127005338427527) (lf 1116998270368809024) (lf 127005338427527) (lf 127005338427527)) (node (lf 8707854107422429315212) (lf 9298059838636526469184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 112434676543674628493180980) (lf 8560226106682844512324) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 9664315427)) (node (node (lf 12282405043) (lf 105563585773596) (lf 12282405043) (lf 12282405043)) (node (lf 1745097) (lf 10402037768) (lf 1745097) (lf 1745097)) (lf 17249018089) (lf 918841537910636588))) (node (node (node (lf 112709673787531) (lf 963882483530252364) (lf 112709673787531) (lf 112709673787531)) (node (lf 16980123837) (lf 123155906297886) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 127553751547960) (lf 827459) (lf 827459)) (lf 3522845)) (node (node (lf 1286173) (lf 86871082909726) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 100067638165556) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 140751447654408) (lf 15906726059) (lf 15906726059)) (lf 3342691)) (node (node (lf 860197) (lf 1117009265485086804) (lf 860197) (lf 860197)) (node (lf 1513254010252525640) (lf 9150548936441364922432) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9150688575524852891828) (lf 1153056760912593012) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 878288799225069596)) (node (node (lf 134152566751396) (lf 123155772080156) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056415) (lf 129752774836232) (lf 2056415) (lf 2056415)) (lf 9445872513899808129212) (lf 11677319203)))) (node (node (node (node (lf 1335435) (lf 1135006070465789987) (lf 1335435) (lf 1335435)) (node (lf 66524279136309) (lf 9371729702649489375262) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 1044920335097200652) (lf 16980386013) (lf 16980386013)) (lf 141304224751841)) (node (node (lf 25840603750407) (lf 1008923977362178134) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1130517868967493702) (lf 7047258181) (lf 7047258181)) (lf 3506497)) (node (node (lf 1286289) (lf 11678122030) (lf 1286289) (lf 1286289)) (node (lf 1044949476249747652) (lf 139650057355316) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 936838887815708708) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 95119232770189) (lf 9297870667660967264284) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509879364) (lf 123158993305676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140204310421687) (lf 783715955963707422))) (node (node (node (lf 1105927) (lf 1116999922186387510) (lf 1105927) (lf 1105927)) (node (lf 1548467) (lf 9371765731446508404766) (lf 1548467) (lf 1548467)) (node (lf 8523604047) (lf 747687708499165220) (lf 8523604047) (lf 8523604047)) (lf 3326211)) (node (node (lf 9731956877) (lf 16913031292) (lf 9731956877) (lf 9731956877)) (node (lf 680003) (lf 136350985551916) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 140753058881640) (lf 7047274535) (lf 7047274535)) (lf 3244363)) (node (node (lf 1351717) (lf 918834389206007862) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 9150539923744552026166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662547) (lf 936857579513495608) (lf 16443662547) (lf 16443662547)) (lf 89620667826204)) (node (node (lf 1071961176664260774) (lf 95667980976156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 9372062999808240975958) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1693419988264583272) (lf 1116999920575774750))) (node (node (node (lf 13624270987) (lf 1135012667535654947) (lf 13624270987) (lf 13624270987)) (node (lf 4362575917) (lf 963857187447881758) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 1130531060959739942) (lf 15101321425) (lf 15101321425)) (lf 3178773)) (node (node (lf 30238650327059) (lf 1008892088102420508) (lf 30238650327059) (lf 30238650327059)) (node (lf 8412670170696942895236) (lf 954858784151945262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032777) (lf 114354578456584) (lf 8121032777) (lf 8121032777)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 13422952520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806735) (lf 112163071557696) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664576181) (lf 1153055658179723332) (lf 139104664576181) (lf 139104664576181)) (lf 117660831580246)) (node (node (lf 16308953267) (lf 7527172387765978988572) (lf 16308953267) (lf 16308953267)) (node (lf 2040009) (lf 91269867290632) (lf 2040009) (lf 2040009)) (lf 2072827) (lf 954870334929666092))) (node (node (node (lf 95118293082253) (lf 1117004870861127756) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992669) (lf 9298275992726942973982) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 17180876856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 10478164998020038606860) (lf 1134993977180651550) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874311) (lf 7896071253637961613364) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429613) (lf 140753863868424) (lf 68726792429613) (lf 68726792429613)) (lf 3342701)) (node (node (lf 860169) (lf 15033565280) (lf 860169) (lf 860169)) (node (lf 1008921229187940496) (lf 138551351017536) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69827109511255) (lf 878300893853155356)) (node (node (lf 31339772796951) (lf 9372062967922403770396) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728667) (lf 134150821412872) (lf 1728667) (lf 1728667)) (lf 14093884496544365527102) (lf 1135002771930857507))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307492533633076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 17180876808) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 112711552835717) (lf 136352529055822) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1044942876092203076) (lf 1876131) (lf 1876131)) (lf 3195187)) (node (node (lf 10551960965571011592206) (lf 954857688666898476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 7527172400960118521908) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 140750642249748) (lf 130307900154029) (lf 130307900154029)) (lf 3342703)) (node (node (lf 11611234443) (lf 1135043455203901560) (lf 11611234443) (lf 11611234443)) (node (lf 5704933395) (lf 112163608428616) (lf 5704933395) (lf 5704933395)) (lf 69826975031351) (lf 954870333855924252))) (node (node (node (lf 872488965) (lf 864791188510081078) (lf 872488965) (lf 872488965)) (node (lf 66524816023605) (lf 98966650126366) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353229) (lf 1107970729880502284) (lf 16980353229) (lf 16980353229)) (lf 9482770506747171569856)) (node (node (lf 96216999387275) (lf 1144031961552699459) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819226783) (lf 918828887218683948) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 140750777180230) (lf 16443580645) (lf 16443580645)) (lf 3227973)) (node (node (lf 1843345) (lf 864790094165835828) (lf 1843345) (lf 1843345)) (node (lf 5302214667) (lf 7822284278442500816950) (lf 5302214667) (lf 5302214667)) (node (lf 140203773452463) (lf 1153030367264423972) (lf 140203773452463) (lf 140203773452463)) (lf 3506557)) (node (node (lf 1062952877763674252) (lf 7527046286976412385308) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269653364932) (lf 14362001486) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372063017957968363734) (lf 878301993499017246))) (node (node (node (lf 4764917767) (lf 105558351282211) (lf 4764917767) (lf 4764917767)) (node (lf 1564843) (lf 9150449838557864919070) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (lf 3383707)) (node (node (lf 3422724115) (lf 1144050657881211000) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 9372080991117006307372) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 90163711868936) (lf 16040927463) (lf 16040927463)) (lf 3211601)) (node (node (lf 1026915284114751620) (lf 1135007171320184886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 136351656640566) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329415253) (lf 140751447654456) (lf 68727329415253) (lf 68727329415253)) (lf 107214061830190)) (node (node (lf 4362461229) (lf 100066027552796) (lf 4362461229) (lf 4362461229)) (node (lf 16711950551) (lf 139654620758136) (lf 16711950551) (lf 16711950551)) (lf 16712130805) (lf 878297596391964716))) (node (node (node (lf 24740957888517) (lf 109964249645128) (lf 24740957888517) (lf 24740957888517)) (node (lf 8389107765) (lf 9150539910550412492830) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 140748628738075) (lf 17248821469) (lf 17248821469)) (lf 3211543)) (node (node (lf 1269787) (lf 774706006990356510) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093896) (lf 936856480001851400) (lf 136355080093896) (lf 136355080093896)) (lf 3490145)) (node (node (lf 319497) (lf 1135019265948090444) (lf 319497) (lf 319497)) (node (lf 100948774286038799349235726) (lf 1135012667535769664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641074869) (lf 1153049061915164752) (lf 136905641074869) (lf 136905641074869)) (lf 1179715)) (node (node (lf 64325255864341) (lf 9298077833243826683932) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608356753915930) (lf 138001863180296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675216444) (lf 1135001672419213347)))) (node (node (node (node (lf 1335429) (lf 954862082686738484) (lf 1335429) (lf 1335429)) (node (lf 135802505322663) (lf 94568603549726) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 738675560435449868) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054)) (node (node (lf 7527046280383705464964) (lf 1008922877850550356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228309023) (lf 819749695416352812) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 12819095695) (lf 1144008873016803372) (lf 12819095695) (lf 12819095695)) (node (lf 14027399367) (lf 12080234548) (lf 14027399367) (lf 14027399367)) (node (lf 139104127393965) (lf 140750642249750) (lf 139104127393965) (lf 139104127393965)) (lf 3211639)) (node (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 9298167929425630068808) (lf 16309215443) (lf 16309215443)) (lf 140204444672243) (lf 13087506460))) (node (node (node (lf 1409392645) (lf 954870335600754742) (lf 1409392645) (lf 1409392645)) (node (lf 499739) (lf 7084369466302363254814) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 882790748645785614) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (node (lf 1441187619047702584) (lf 11543363628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 1130531063778312272) (lf 15906676933) (lf 15906676933)) (lf 3162439)) (node (node (lf 319523) (lf 954862086713409588) (lf 319523) (lf 319523)) (node (lf 1053954476615417994) (lf 9371810780636921724982) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663150) (lf 1062940778772758566) (lf 139654017663150) (lf 139654017663150)) (lf 3408255)) (node (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 123159530176596) (lf 65426780905495) (lf 65426780905495)) (lf 9372063017957162926262) (lf 107212987547678))) (node (node (node (lf 108862792384647) (lf 963875879145463872) (lf 108862792384647) (lf 108862792384647)) (node (lf 1466523) (lf 109961766567966) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 140748495216676) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178765)) (node (node (lf 29139004465171) (lf 810733704497758236) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926681115941660810297348) (lf 7379562416274619760686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 140748494503944) (lf 16577847527) (lf 16577847527)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 105562780581952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 9372080996614564446262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329169461) (lf 7674737355146901635140) (lf 68727329169461) (lf 68727329169461)) (lf 100066498052150)) (node (node (lf 1466419) (lf 864776895597117468) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 85221546491912) (lf 2040023) (lf 2040023)) (lf 141303956283625) (lf 878307491996762156))) (node (node (node (lf 9887797112474035109892) (lf 1117002671837872200) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953559221) (lf 9150548917749667250206) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 138001997414456) (lf 17248821457) (lf 17248821457)) (lf 3391773)) (node (node (lf 1302683) (lf 864777999537930270) (lf 1302683) (lf 1302683)) (node (lf 1035937878814244998) (lf 7084369478396991160372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742795) (lf 1044943972181000200) (lf 7315742795) (lf 7315742795)) (lf 3195235)) (node (node (lf 7046750217) (lf 138548129792078) (lf 7046750217) (lf 7046750217)) (node (lf 53331750412365) (lf 9298113881832055013440) (lf 53331750412365) (lf 53331750412365)) (node (lf 134705544077493) (lf 1153056758496673872) (lf 134705544077493) (lf 134705544077493)) (lf 138549405024380)) (node (node (lf 103366241173668) (lf 9298113862040845713436) (lf 103366241173668) (lf 103366241173668)) (node (lf 2056413) (lf 138002668584968) (lf 2056413) (lf 2056413)) (lf 9445872513900345131228) (lf 819750793317302307)))) (node (node (node (node (lf 1335431) (lf 1008913530995081268) (lf 1335431) (lf 1335431)) (node (lf 135252212596902) (lf 7084333437505344225310) (lf 135252212596902) (lf 135252212596902)) (node (lf 6241755165) (lf 882790748511567884) (lf 6241755165) (lf 6241755165)) (lf 141304358969569)) (node (node (lf 1171471) (lf 1135023667417153620) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 864785691690139692) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 140750642962500) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 1581215) (lf 900815592649981998) (lf 1581215) (lf 1581215)) (node (lf 128107132035269) (lf 123157382692916) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930401964) (lf 8560036937906308562980) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3408249)) (node (node (lf 7315234853) (lf 7822131141761518780444) (lf 7315234853) (lf 7315234853)) (node (lf 46734814781461) (lf 139651399532616) (lf 46734814781461) (lf 46734814781461)) (lf 140204444672183) (lf 774708756708950046))) (node (node (node (lf 13221601413) (lf 12214255651) (lf 13221601413) (lf 13221601413)) (node (lf 1007679) (lf 100066161770526) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 1130534357884059662) (lf 6510338079) (lf 6510338079)) (lf 3227907)) (node (node (lf 783713206245908618) (lf 16644595832) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 565315) (lf 9150548925446248644652) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 1368227) (lf 1144013271063314484) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 9150503894947532996662) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913395) (lf 1153052357631524902) (lf 7986913395) (lf 7986913395)) (lf 107213926793251)) (node (node (lf 61026049777679) (lf 6715398554930970476572) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134471) (lf 9372062998708729348180) (lf 14430134471) (lf 14430134471)) (lf 66528440393785) (lf 10940039198))) (node (node (node (lf 5033287691) (lf 12885450816) (lf 5033287691) (lf 5033287691)) (node (lf 2056347) (lf 112160789856286) (lf 2056347) (lf 2056347)) (node (lf 193520556818512) (lf 891803996086911014) (lf 193520556818512) (lf 193520556818512)) (lf 3211535)) (node (node (lf 46732801187861) (lf 918820095554846748) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172896167502018) (lf 9371810776238875213870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 1062940778772611080) (lf 16577781927) (lf 16577781927)) (lf 3539287)) (node (node (lf 1035927981531652258) (lf 1135012668878323776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854109071898083468) (lf 9371846814931498893376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028083) (lf 9002947964452679057476) (lf 139104933028083) (lf 139104933028083)) (lf 13087408206)) (node (node (lf 12148170899) (lf 9150449837458353291292) (lf 12148170899) (lf 12148170899)) (node (lf 2040021) (lf 10402054152) (lf 2040021) (lf 2040021)) (lf 1153058410315284712) (lf 94568939372588))) (node (node (node (lf 95118293049483) (lf 1008918477656555596) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685058221) (lf 136350046027806) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 138004279394360) (lf 827427) (lf 827427)) (lf 3359007)) (node (node (lf 33537050976269) (lf 954849992085504030) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120453701) (lf 9150404814656219037748) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 1099005860212703240) (lf 16040943819) (lf 16040943819)) (lf 3178861)) (node (node (lf 3825508361) (lf 1135023663994601556) (lf 3825508361) (lf 3825508361)) (node (lf 114912724066449) (lf 123158187999296) (lf 114912724066449) (lf 114912724066449)) (lf 9298276040562678857908) (lf 878296495806578716)) (node (node (lf 1098981675319574692) (lf 136349911810076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826971) (lf 138004547862536) (lf 1826971) (lf 1826971)) (lf 9335178535360133824700) (lf 11678277678)))) (node (node (node (node (lf 1597579) (lf 1135014320561684532) (lf 1597579) (lf 1597579)) (node (lf 4362543159) (lf 6715425577628246376478) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 1062934733606715404) (lf 15101304989) (lf 15101304989)) (lf 141304224751809)) (node (node (lf 43432789794823) (lf 14362894422) (lf 43432789794823) (lf 43432789794823)) (node (lf 17114341567) (lf 9150449846254446313516) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 1044943975603830854) (lf 7852630117) (lf 7852630117)) (lf 3522881)) (node (node (lf 1581213) (lf 1116988374764159022) (lf 1581213) (lf 1581213)) (node (lf 5302231115) (lf 9372062981116543303732) (lf 5302231115) (lf 5302231115)) (node (lf 69826438324271) (lf 1044925280483213348) (lf 69826438324271) (lf 69826438324271)) (lf 3219847)) (node (node (lf 130303739076749) (lf 9371657643955939688476) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200348022960848916) (lf 136353133035596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204310323415) (lf 878297595452440606))) (node (node (node (lf 1543577607) (lf 1135014320695902262) (lf 1543577607) (lf 1543577607)) (node (lf 1548459) (lf 7527136360068471586846) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 90170355810340) (lf 6375989279) (lf 6375989279)) (lf 3416479)) (node (node (lf 14026940559) (lf 17046683683) (lf 14026940559) (lf 14026940559)) (node (lf 1614019) (lf 138550008840236) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 1130534364192292972) (lf 7986864231) (lf 7986864231)) (lf 3391821)) (node (node (lf 3557138469) (lf 100065222443062) (lf 3557138469) (lf 3557138469)) (node (lf 130305886871749) (lf 9298113876334496874550) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 1044943972181000248) (lf 16577880243) (lf 16577880243)) (lf 107212988088350)) (node (node (lf 1071952929991475342) (lf 98966515908636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101255893) (lf 136354475212896) (lf 15101255893) (lf 15101255893)) (lf 1693419988264583224) (lf 1135014319085289502))) (node (node (node (lf 7453250302387237781643) (lf 1144019866924613667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362575901) (lf 10603839518) (lf 4362575901) (lf 4362575901)) (node (lf 17248821471) (lf 1062940781927301158) (lf 17248821471) (lf 17248821471)) (lf 3195157)) (node (node (lf 47830836371475) (lf 10470162460) (lf 47830836371475) (lf 47830836371475)) (node (lf 8412670172895966150788) (lf 11677581358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020816129425608) (lf 127550328602632) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375457)) (node (node (lf 319525) (lf 1135017066924834888) (lf 319525) (lf 319525)) (node (lf 43435743043599) (lf 9150503900445091135552) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 1153056757691367492) (lf 139104933028069) (lf 139104933028069)) (lf 123156242235488)) (node (node (lf 8929043885775664726162) (lf 8265042150715703230492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1117015867253227720) (lf 137999849668616) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2089211) (lf 11544059948))) (node (node (node (lf 112710479126669) (lf 116561319460942) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 14832345229) (lf 1144001176435408926) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453641) (lf 105565196386356) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 6125057699778824273932) (lf 68726792233005) (lf 68726792233005)) (lf 3162479)) (node (node (lf 7046897673) (lf 1135030261064368224) (lf 7046897673) (lf 7046897673)) (node (lf 123159329734800) (lf 139650862661696) (lf 123159329734800) (lf 123159329734800)) (lf 69827109511223) (lf 878301993364799516)) (node (node (lf 31339772698647) (lf 9372080982320913285148) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 138005084798984) (lf 2056395) (lf 2056395)) (lf 141304358953199) (lf 1135014320159031342))))))
set_option maxRecDepth 524288 in
private def p22609 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a31cc7030c710ca6388832883071c440c146bb8e221b220e9c71f03a5194638f86508d071c74341462f8e3a18ba23ec6f508f91a4e379847c8d131bc423e43e78db20f9a343c6db07cd0e26365838886531af419446838d760ca211cc6930471074e34381d28c731a240e941838d06060a003c639000d18de31b80068c5f18bc003463d8c7a001a68ec0451a3907e616081f89c4b04d47124e198bc238626ffc0ef1bfd37ae1618dea8beb17742fa4df9887e37e26f7c5df1bdd374e15f8dd29bc313346f040cd81e203322a1c5e10a85181e2ef86068c17177c305460d8bbe18320acc13702b1055e09b8156865f0b0c197410181da04020a5c1350295052609a8148828b04d40a24147826a051a16cc2bf05b10b7e15f82de89f3178c27c45f38bba17ca2f8c5dd0be117be2ee85ee85e30b0417841df8276077a1c9c2c50725044607781108bef17742fb453184da14c216dc2bf05b50b5e15f82d69bf70a946fd40958bbe02526e7c2bf1b9d36562138d948c530934123821288e711cc29141ab8c56158431441a5834a08fc0d54e3d89a2372a718c4af1c6136261508d888d031a5c3404715899e1c526f3c4cf09e2126a358c6330d610b9e10082e68d9b1c943664103820604aa167c2b7059d1c562ff85a68e0313c42ff85288ddf10d46f34003897e000a2a9c4a30736154a348c7110e0119ae0cd84a1067238d22c5c72d0d2208e2001c4ed0b161c3c38a871f0d2e1bbc335847d0006039271dc53b0b4d38e62528e2c9a3b13041b282e49993347466444a9826e12a216ec2bf05b938de05286590d65199638e86649c630afc01b8e309c6b13b42804e33818a0392718c34b05b538be26684e08e2714a4107c58f09350836106820f04b1163626182b904320ebc35b858d0dba1c4a61bc4a509c1056e09b815a8d5730dc355464b8c96014268ec1791a3938b627885149c5706cc2914e2989e214b2713c4c70a591abe33786788d4b063412c43138d5e1a92177c4cb05820c4c1774dc58dc211426dbc5a90a4a126a35ac04d1b890b9e15b804705f20ebc10c82e701c914be15f852e85cf19a435a421989860ebc1734217842e091410c44e5894e174c2724a8b8ae2076428d46598e221962175c2c105d519a6381866883f3012c17741f583f208f40fa44a9809a36da18bc3170952137a2bbc577160609ac543457784c2096c12e8a8a8ae7165c331451b8aee120c2b945178a36120428b4e25896e052a711c2a1042116be2ef85dd0c4d16ae2d5848b0b5d388614d8dc29c3f1cd434ac2390d421a52347c71b0d1d387626785ff0b51386e02c808c9c330e2c2a1470b8e3e1c2a70bc0590165061e09c81870045385600b849a85cb0ae41724e1383aa0962708c13709a6126a707ce0f126a15244974e0f8a9615344bb46af8e3e192a324c6af0e3a19226eec0151bb938360c281ba8d9f1c6c3674723898e138231fc7230c7e382e37084528e33097c15746418c821c62166c2b70599382638e86ae9c0f0fc4200834e8a7b178429e4e058a5a061412c453d8a7a100a701c56d0be5380618f8409067937fe2238110812b1124155860c8123024400580949bfb1084169834e9bf7177c22285a30c1537e607582930142042a6fbc5690ab6126a6fac26b09fe17a26f9c6e70dd21a726f8c407089d37be14f860c9bdb0ed436a867a8beb109c2fa46358bba17cc2fa853b095a126a319c0070c6a18ca6f5c4f7065d37a62ef858f0c160fcc2a14de788aa17f46f2c72b0dbd378e154860e9bc312ac2714663854a182231dc63b0cc5377e226812a9bbb006c0594ddb83ba09626ecc1d50425375e232837f085204aa307c5df0c1d375615f81350072008a6e9c4af06920b5a32fc71f0cbd1bfe38e86fe9ba309bc0954c378c761c3261acc37186a100a6e7c4b700720b6a6e6c6dd0d55017e079805e85db0b041764dcb85820bba6e3c4d9037937161608dc68cef371433b4dc98a3a0702323c6470ced05762ef815d09a6135c3074dc789b20bba6e2c72d0dbd370e0c281c085e70b041794dc19b5e11526dfc6a70ca71c4432946c38e5a1b0a354c0db0d52198638186608df31c4437c4dbd8a7615c26ddc5dd0be936e638f86a49b6f13640ad4db58dbe1b4e39686d29b6719bc37046478c8e36c636f84549b5f361437046d58c821b526d4cda91496047c4cf4da9822e36a26d6c42706a936ae1388d969b53044c4ed46098bbe18226d3c0ef01e602ca567c28b052a2b3a6d2c54b04ce179a274c1850379139e273847f09d1368e24584910a51368623f84810a51367e32187269b3b018427d8d969b371cac3904d9384ca364a6ccc139027609626cbc185034d36562ee827f0a1e17da298c5d90a61364e2ec84190a96179a6c8c6ed055d363e34d866f8e4a19ba345c7250d15363616182c50805362e0438141035136260ea8d87830a09dc12c495b81d2106407d46ed9b0a1a6a34fc95b014223c2298c4190bcd14be25982dc817314bc2448530816f02dc00980b88c8b191434f46318c621bb423e4d858e4a1c8a6c1c6991b031cb433b467d8e661ba433e472b8e5a1caa6bfc061034d35f613b81a29af71cac39686988ce710cc21b8a608c87190c3394d7981d2103412f80fa88b303ac21b82890211115e5cf836f17550f8622c83e108ad35de27c82530805) (ReplayFast.packedGroup 6 0x704012800f002209040d3819b0c62307c02a83390fae0c4463f4055899a31a40cd80ef140e03b44d380e7094219ac37d86fd0caa373434282d1059a015417a8dcb1799307e6438339155518c63188c87094219ac19c82fb0df63734166463189820ae40cd84ed099a30fc63484ab094219ac19c849b0dee1f4429a8630983700e461f41cd8f8a07341638a8395062a9e0b88be0839b2f3c0cd8bcb0482094c0d387c5049205640e08bf9004a100407380ed07e203bc1aa8be5094219ac19c86fb0dfa269c50386551b9a1a1416880558826025c0d68071039a2a9c02a828904be10fc08586790cde1a1c1cb80fa95072f9401c8bda82b32a0c60d815882bf10dc75e415997b6057c0be8159099a311260dca8302be05cc0ba8159099a2fc2556c0bf01612a0e5418bf902ce05f46318cb9099a0562541c3f1080203cc0788dd506aa090412981a715062f3c0b38c1302b213340be8c1c950703cc077819b18360ce45418aad01761f4a556ca8307ee09240ac84d70c1e2ab42908aa698372f940b38c5302b213340be8c868fb30eec10a47d38fa606d40d88c628fa710041fb83f107fa30a40d98c348f8f03cc07780ba8f8b307c1208253034e03c407987c5032e066c6078147026a121401147c58482094c0d387c7183e317c1f8840106aa1f146d387d3017e1f5a3eac289055d1f4e07880f30fa61f5401147d78fae0cdc1998c168faf306c19c8c828f8b094c078824901e603bc0dd87c50fb2008c3eb87971d921f4a3ecc0ef0fb21f543cc8ec9814230bc19c8c0a98bf090412981a701e203cc15f87df0045057e62f815f02e62f7262fcc3d02ce2f6a623c0bf1b4d307e07880f3183e317c0118135188e06541208253034e1f7a62fc24104a6069c3e38c5f1d92057c6234ec9890a051a3e3c0f101e604dc01184850f8e3b240a38c469d9305cc5fa47c78f8e065c3f047c7890a1f1c0cd87e08f8f051c60747c581e203cc3e387c500451b26211827b0d913b1e03580fc9d8b0afc161834c9d8715742b5849a9d8310d47368de508a53afe245847f0ae939b61488e6c9b6736cc22a42dd89660b74042c08502013af60858ebb8cee114a525c435086e292a6b0c38106a135566aa8cf305f6358275cc305060633ea75bcd5919d60c246ad4ea3850217ca599cdeb080516562158ea2848f0aa40e1c595088a182a0dfc1c3048e06fa365c4091b821b2a585c5a304292bc65998b0b04422bc2599c22704362cca314c62903793ad6154860c9d6736147394eb189ae055a757c40b0d413ab614b84410bf93aae25881469c3f176c2bf81d11c3e17ea6e4c0971b913aa62cb860a9d4f074410e81e89d4b051425a84b10bed39b621a8e6c9d470a046dd4ea1882a1b2a30ec61d1d3f158c2f94e9d82a2388a745c4391d153a6e14585fa9d33099c2a785e69d1f107413f84430c260a946dd860b0c1a1414747407380f601ca74bc18505520702039c073004539be2208e6e9d2b0c7c19d410d851e10ec0718581021a082c749c68f0cf53a4626981569d1f133c31a4e8d8e5617f21c6c38d01991b4633a86d09d1715f42fd4e89834212c40a44e8784da106427d85e89d0b15140f94e838092008a740c081034d39fe14b85fb1cfb19f40854e7b80c213ec0d34e798a4217f273bc72f1b0a1a8273ac4110a92179a739c5490a61366e6cd85e69ce3161c2fd4e6f852239b62bf85fa9cd70cbc2014e698af20852733ca0f00d62662732caaf173201ac4f545cf894e131c2e784e09cc7110c3054e61809638f272fc3cd05e50b3e1cd82ce8dd301243744e5d806a051a1dcc4b70771396e25b803905bd37ae02d8dea89f30c3c6e54491892212042ba43b980720b721dbc3b9076e100a188c4cb06210cae19584f89cb3075410a4e5788d60e02188c31103f1395626c81589ca70b94324c64900a1394625a81489c9f075415082149c9b11fc6e54e4b84ee365a724c08106a1391e25581469c8b13342558e4382b605640a48d89028d0fb625b814886af12dc0a3435186a20fb41ab46f38bfe1bca374c1b90dd1390615182149c7f155c24d4e378dbe114a701c4530d0e1b82700c0451a3a06d471b4df583aa07ba6dfc1dd1c3136de0c6849a9b4b12840298031033601c46df82cc9aef131c61b4d17894e13242e284e0988713441794c4181ea04aa396c41b06990b3e25182ce8cb3196405247258992171471d471f9286038c4bd471d925a25b4113894e8de31bc468f81691a29196632c86368d631ac4172471b80a618ca38ac4c709c51c4622481108e130cb402f47039882310c20146f58cd2001a2e9c5d3074d078e0c981e304711bce6d187148de305ec0b28d168dd3134c0ac46e78cc2001a178c4d905e11b7620684528db7133c6db458d808e16320aec13702b91b662f18d7684330ae410c46cb8bb237d2364c5dd1c051b061b78e0081f703a407d410b81d6042a2f5c5d90bd503f607480fc85970adc16542d1856e0b42086c0eb021904260758108820f03ac083414f825e053a2fdc5db0bf51a862ec8da48bcf17642f345e98bb217a22fec5db0bf919fe350867e8ceb1a8433a46978dd21b9a31ec6970c791a1634b86848cb71a5c32d46b78dba1ada32ac6dd0ca91afe38486c08d731c2435c468d8e361a32343c7250d0d08e639282388d7b1c9435f43e78e5a)) (q (ReplayFast.packedGroup 6 0x2fb4061831680db0dac015837517ae0ae45e78053179600f4073846b17c22f54062802f01f218bc00386330c6e193c3348657014a028c1b1835f06ca04145fc8ae700da03dc206840900dd03de22881830dbd01b6017819901ee01b20c1c4d307ce0eac07281fd0b16064c0c184eb0a5903e607380ed01de04c409987790fe61e6c07b80f9086e1144082858b0dbd0dd61708097009e00aa18bc35b12310bbe2788249049e12946bb8e110b220852165c1951d562f6a0f2c69f122d0736249848506ee145205dc4f11c4d014630885f2805707340158bed02f231c2015c0bb005601443e881cd05de0b2c01281e5070e11c419a8c1906ea0c5a238cc7f06b20d6c6468c2f09e2131c29681b902ce314a1c3c051017600ac0f281cd06621f4417782cb004a100412980f104820fdc1f883fd01e637540d08e3909c60d640b98c4a862f11c460c402b81e203cc0158dd50fa5079605d82ef03ca306417f81cd00a20cc401287d10596129412083f1062e12e426084c50986308c6098c2709e2195409b87010a22030c3ab8634862f010472941e585de014419a81e5017631fc17f80250fa2073417782cb094a25ac5c680c3070e0f7427041e580a20cc412980f1048203b40798dd50342399205dc05106621f440e682ef0596009412980f1048203cc5e78be9066a2f946ea81a117b638e40ca8bf906b22aba028c0250fa2073417782cb01e203cc0288bcf03ca2f6c6ea8be5017630142ea8d7681772fa417b803101e603bc5fc835909821f5c18b8bd10d8e1b1405d8db90dfe06b423982cc83cb01441208253027a06845e7819503c90146177840101e20fdc1f883fd01e6014417f830518fe3754271c1730e050146028866a88e30d64611437586b61954605405182e62a9c1778051062705e46364051804e0104324805102f2010407980f11baa009c634816718a20c4c325431786b20dd2189cdb90ca20b340238471185a0b94374835918f501460e680250fa20bbc165840101e20fc4079818f032a014432686bb02f230fc6ea834f1c7231ec1ba835918d9014617780510082269a028c02700a10b2e20080f101da0fc40798c1d17e232b464f802705fe0ae40208317062606546228dd5069e0c7464389dd10c6018c61c864b1b7218cc06882ca862730745f88cad193e0c5c02082ff004e100407880ed07e203cc0b98c45026a37541a7831d190e277455288650046050461c8b0701ae014418982ca862f03c4079833509c6321a177c7d105de2f32187c5570a8507965ea8241049e2f840f781e51511073636c87d1062e2fc40e6825304920c3c54181c102ce395462d46d98fa20c5c0e682530492327c3e387d1062e2fc40e68cb9183a03cc07786d9190e0bec3eb8aad18651b6607880f309c7375436c4317862e138a555c5d509bd138e18d8aab09cd0c5e1208253062e068401284a5039a311c60a831b1bc2138c26581671826318c62b87d7185130561208253062e068401282f501e603c46ea84a509c6132c0bc8c6d05f631a23e9c027005a305a18bc1cd04a6092418b87c7988e070218bc31b062e049472b43178f8e0734012831706361f4c56981cb15091f4e07880f30fa604dc6f08c35038e1f8460a4c358fa604dc07880f310b2305601d8022981f24744a981c712112f760b98aa782f230fa18bc4a50686145424483168b8b2f740b28be086332a9c5ed41cd8632307c01284f1094a144c26385c505ea137c12083f1039900ae0158027181d171618d802509e2129471685130b8a04dc263824107e2137c60a85f30c2214a260ac5130aae21b424d45c5898e09041fb824907e214a460a84df0c2217cc2e2860a983f1f445e6c5cd17e10c663e88bcd063217360bc8c74863300942638c1f0b9a0c6260fc4c7004a13c41fb82491836182c2ea83189837131c2944c1584a6092407980ef06ee14b405981ba979b1f44012824104a606845f884c709620c6c2714aab8baa3012554cbe905f22f92541c253049203cc07780bb1b8e07e23e8c17d0fa1269e01f8c3a8faf014c1b28e008fa305ec5f047c5899e1c0237ec17517b51bee600870118091a162788e108d07192410c463182820682277c4af062a0d0c16d41cd89ca07321c3c253049203cc07784c7099a06f405d4319894a18c218bc31904820fc41a1831709ca145c0e6c5d50be500960128bf5004a01560bc8c78808f014c03840258482094c0d381cd179e066c20083f1004a0d4c5f68337155500960e6824104a6069c3e2805517962f3c0cd80250802039c07683f101de0dac34282c7056e128419c83550fa2269c503846b188e2aa45e88437081a114402981590dbe01c417a864f0ca638f43538be905a2011c317838707ce13bc1af86828d0b1f140e68a82808f011c5eb41cd839a19ae0bc8c148cab03cc07780bb0372059c60941cd80aa1f140e686550cd61a140be8c330f8e06e40b38c5a8d0b05f43428c8700721b660b98c448d0b0bec0ac466b8cd605f464f466b89a213e232ac1cd0caa0cdc0be8cac8cab10041f883530482094c0d3819b155507360b981cc8c630c6c26f41cd839a0c460bc816718a107360bc805501e203cc3748c3f1baa378417a8c2d18d2056619c8da480ab07340bc8c1518f60fc420087c507ee0ff436c8253049205640de81cd02e605f40bc8c1b06aa) (q (ReplayFast.packedGroup 6 0x158c0284c478ac618443264085885209e4042453d83e630e429e857090ef21dc43c8022988b30e472e81ee987f361473a4bcb8e562f2a61dc2a51d5130e60f784b503e51b1e0ea86c6986f1cac2a94c358b2e0852619c6ed0a6130be26b85a88ceb075434f45eb8cea17aa616c4491b1930a66c782ae984f16041c28477887611da611c24d03da068a5ebc5dd0802025422484cf17ad307613b819f0201306616f8e5b006e068260bc48d092614a260ac6150565304e0bc817d02ce34b2605c26d12b5301613b86aa980333ec0ba8cce97fb0be46764b0b84da2c2a5fcc1d504212cce1368419166517ae39485ea97c72f8c0bd8bf297eb138439184c90c110e4e1c98402979b10ec14b84eb01c62f325f8c2951d152fb66988cd902ee346a556c26d15592f6e1548bda884b165c2004415884a040219bc415066e17a25f0c1d5154e36242f08be082bb1124155815c97d309842f34be58b46183a5f0c1d51b120a842f186ba97bb0d5c0fa4bdb8a4e14943bc4bd79b1a18d25eac2a90a4e06f426b86fe97a317b40fa443d887a39e25e7c6ef0e692f3633e8108979739a42a9479b82761e6a552c28b15492d167568dc902092cce2f48d9f06912c2e6c2866f08320d242f48b0780c213ec7254aad9b0a19bc13b84190a6a0d242f4824d1cf52aa62f1818904b12a9e13b81430aca07c2552c7210e522a0e26286ee8d57022435549dd8a8a195a4d3c0f103ae361a455c41904da22ac07d47d3815e1f4a48cc14103e907fe6998d1103fe351a455cd9f0a61218e115821f168903fe07f808916651fce2b881f282bb057402483168fa702b4011423f849a08fc0f9454383b2150a10cc219059d1f4645588af09351f1e0ec85591bd11e6e0eb80228ef309dc6c38d9903b2126a2cec5a10b391d560de871103811c4e6cc8db704b11c46024815a8e07076412c41f7890611fc2d641a9835207da380c03705bd064e200819301291bfe22482ab0c1d1bf6293849a8b3b167424d46fb83120caa379c2851b211bbe32282ae8dcf149419546d984fa02246cb46c785460962362c0e30876042235dc49b0b32054c10941a9849a06a22ccc5910b32126a358c1d51c811aae21481008d47176c37742dd89660b7234fc2a516150c461888aa88cd7110473f465784f207ca1c4c2bd071118e6099863883a704cc0e9432985760ca231bc2690c6d154e220855289d70a44275436384f60d8a1a4c26d069119562088e98859f00cc167465389560522328c365098206d4276852286af00e41ab464d88563a8a178c04d05e1192e01c8e248c930a7c6f78de70c1518de20b8ec68b9b105c1578d8f1d8d17166e78e31034116be0ea81f28b1b06d47564553852e17ea29acd851d0a14c2277c27b0ada07ca275c4391ce1138e22182a50c150b7616b842905b913162208d810e56042410085fa898710d422943b5886e038c1da845907c63aea25dc4310db911de6f6810880db014c017806c88e7114c238cde50bf5100622482ab0c150e1e6f9845486eb0a8c10843638ac617c202cc1bd03820164741435f84c239d21a4c41901f90cfe28785f4841f164c10743198b5e32d218bc2ab0e210c5619f834908050c4e256868482af03c4079815686230c041838c7e85df15842f942e780323852165c0bd1c2d055e09a8035004500c602a8027804e055c013803117e2066437e415782fa1732013c4a5059604d40cc802b0032055c264802709e21c4c6bb402785960664018802702f231ea013c2cb033200c40158311009a0c4c177804905ce0d9401342ef85ea3782173c1791859009e26082cb033200c43358027005600f47294157859606640188157099a0c420abc4a505960664015800902920064018813504a6092412783fd042a30dc188804902ae0704278849b0ab2150a0ccc03503310b2e5ee831884331aac2a941998962067c0a34193899e14b20c1c0c101150566129824101da03cc0468091006a068a02ac05517e904b61ea8e5a820b110408540f9883209b42f440f79b060aba073c04d1ca9028e20c85e880df03b4077812a806300ac0188bd100921712018c02b00622fa402685c480db1b9c06d403186320dd401881b517f206b4748802b17ae0ae45e78053012e00f40368bf109762f54062802f00de2fb4061835b05fa1d54358406f86ea00c40da8bf9035a3a440368bf103f6134c0158bd705c22f3c00c80a317ca2aa40ac8bf509e212c42958e110bf214d42ce858d180101b601580090032094c1208e4705de069a018c06f179e028c5f2803100d9028e015800904a6090427781a706ae0c62036c02b179e0dd45eb806d04a6025c12481c100de00f40518155002e002400c80f706ee039a07bcbe508d60dec17a831b02b22fc45fa84f101ee1a8c0ba8bdb096214440a48bd51d860b3c5fe40f79c12086437d40e797ca00ac5e782e106ea2f5c01e80f70572014c004840107e20cc41aa80f9020a011c327862f08ee04b416680e717b504160c782ca81f31a8c353862f0ca604b40388bdb031e3aaa07bc0c517a9039e6f08aa917e1028e235824101da0924077812b05662f845ea80c507020c6c18a83cd07ba2fc45f286f305ce3002037c02b06ea01b40a88bd705722f3c0298097007a03bc5f680c306b623d43aa893f014a037432b8633005e2f52036c09700da) (ReplayFast.packedGroup 6 0xbc40b58c5c8b6317842ef84d50b610bc625487d905e1086629b82188e03178c2f082c10e012c8e2f085df09ae169a299c5e304aa092c2ef84d11cc206ec2994af98afa3302578caf116462be410e8b529c2b178c2f082c11c293cae6cf83b88b630eec2d84f2986020c1c6404f279956210e64d82fb181120ce42188330afa20f2792cca119120bec5f94f21930613fc4b1421983ce0862697c9090396254a690c4c31be636da68cc28b08163c82670c40709852f6e2ef8bda8c1f0a84307461d84f6107430e4ccf8d2e1b725f6c2211b6d05865f6816b02c2333a66bc95d06e6258a666cd19199a33840b08cd69a3334840bb816b1a31348669081631a5d11c621a84709e4710642278daf0a613c8613084c308e61b843758d850c8a2fa42db82ae9c63158c78245618c22158420085031c613c7e769869c9d53187c75446098552182278ec3e11be638fa78dc40d11bd0cae281832a9e3314242b485f69d170a5c7454f1784b638f278ac43108a53bfe13280fa9c3f0a542394c6384be3bfa2f8c27f0be11b9e0c686e6887b0a5421e425384a600c427d8241034d0166631805885230a4470f43b58b020ed2614c25f18513a3621a8e8d08a53c4e13585e69e2309a407e4f0f9d42269277fc2691dfd3c365518ec1151930a661480fc9e171e1c3c985490f2129ce21a8437086229ca784c30d07bd367e1d281f29aff10d421b88fe9a7f367c7504d3b8cde0d240308277034e093429a491b8a6a0d241268d7e8e330a2438c48e9923623a233bc67708a91c0626c849a86970d2c38042d982fa05e469d82fb1a7d00e601c82d89e0f09a407d4f0584f617da238c47108a93a3674686de811f10d474d400d803600340474ef7826a3bda781c42b0bed3c0614586a28eab09340ea87549dff09b4550441584f21052363c0ef0d8d173613485cc9dfb067c0fa4be397c605e40be8c769df7018477cc25f01f93bde09c81a2819b0e4406649618812101c4b042d79b9e0b5c25981f483e3129c25581f09ddb097c12e89b093c71034204840713c500e601c8eec984709dc6114cd58812101c4394cd184f63b0c2fb4473886a11ca29ec1d70a79304e6098cd502d205ec6684cd5982633540b28cde8727109c1a641d783ae09440ec83928c8f3bcc3ea4107886e191c08340cd83ae033277ac4371d76041a48dc9130d8a246a4f3c40b081a10244f34967881610244b349179296072448b4edb8d9a0e724f7c40b081a101c4f74b5f96be2a7c31b89d6895f12bc16b4701895e1c02517cedb145d3bce12f825d04c226ca778c0e31ddd19de33b81089ddf10dc75d81088c1f16743074eed84ee00dc0d44eeb91ce23ba774c4b103e93b9e0248bf89dcb1b1449c4ee3891611fc2b84a8b951607d2770c8e9039223ba6c8c35f04c23642473c8e7038e23a276fc43705123b7622a867702153b6e115821f14713b6607b810a945f291c1118a2e9daf280c1108a109d7b10dc1448ebc9dab07cc29d87f398721fca769c69707c10ec621883b0968b1cac6c0818505422d12357cdb90d5e1b122b0c4230ac139ee2118df70be5028e136866f1b0a0d2405180611cf53b462a285f29d9f054410b45d7894a12b42eb4e09853e0aca005c00b1c1102ce005800901653b360ef82588be3142c2af85f09d9714fc0ef4ec983a2082e147820a8acf159c0f94dc985423722763c27505323942754c27505dd1aae13e86aa840f09842f441af835e081a751c18104c608e219fc27f067d3a6613f85570be539f613f825886a710841aa8e7d06a53a4e25885109d07007400b80b09cff01741974bd78556177c0778d9917ae36ea05ac01b002a02d273ec2d307012f5e2828bd69cf713ec0d24e79810e068273bc29f0c320aca738cd9d0d3539a62a0839103bd399613f850f197236526e3c29b04e2371a5e7c28b179d397624784950a51396e00d800d0119395e6c0872b1689395612d8e3e9ca736e46cf86548ddf256c37742ef88460bba728c61f056539060ed82149c7f0a2c71ec227055d38e634c872b1d1538c6713820e9c5b0bd41c04e27884e14242af85ee97cb0a945f24e25884e17d42f985030a1238fa0f5c0d70a9a07aa70ac4cb093515862b085ee884b18442124e09801202d2700c2a31bfd256e136895a9bdb033c069863c9bcf05440dd4de59b4205226e6c1db04b137266c0872b179609345a24dc7830a36743978679168936e6132841301ae03ea6dbc285055d367613684190cde36146ce4b45852e2d12362c28f0d8936761a48d9d0bd1369620c8e771cdd35de33780fa87db00e41f6495b8cde36144ad81e70a61082e071843b04163a4c0844d2d85360aca2f5c41904da17ac1a44cb9834e068c01a8e508de31bc465c8d1b82ea05cc66f4cb982e21bc2656c5631919327e01a81ee986f30dc34c46fd8a4a1bf2646c27b03e5321e2208297021131fe13d856d084617da63dc2970989041614b810498f310841aa8c7587f20e9a0b6c16d19b12fd65fa8c718956129c0fa4c6d8a3a025c0df4c69895a144a2d6c4d70b592f3e5e785fc98c704e409b81bc98bf11143074c5b84f2311420a4c579d5a0a5c2208e7c98a707040de80491c2d31460f78c39028d1aee0ea85650ab21aea352c5e30d49080e14884410aa6080c08447038bc21c0a625c1c10376134c0ad405184f6)))) (q (q (ReplayFast.packedGroup 6 0xb341ac806b069219bc37083e080d701841728021059a0d6443685e5090a0b0c24b82bf00d60cdc1a288711bfa15c4167887e868b0084166835905ca01840358337057e21b41368419086611543708d8501f239d422e433788320afc43e888706a210cc27d84551b5e03e2035c8b700420b341ac83e100d610643708d850d42361407c84fb0fc234ec40c42e580420b341ac886d0832179417283450796018419b83770c5a21ec03587e1110a09c42198d9708aa1fe436f8d811bf2046c3dd43cb80420b341ac886d08320d2433786e106a711542188433079a220219bc021059a0d641728345083201843b683370ea61d5c21984550dc20d4c36587e086a7361420c86a11a761d2a19bc2c306a61d5c19b875a873715247914345804210642f28493090a13ec07c85110c461c9c1a285df0d2e115421784370866363407787ae866f15242198f22866b3b4c39342e5857e21b4675817d0636356a166c2e508de119416642e5857e35646428c83066d0b3e2a48d56804321b417283d904da00841ee839b06d60b3c4588c3f06690e6e1998021066a0f541ec888e866b00841e685e5090a125c1ca8571066a0f6445843358e2e1b8415f85491aba324c648846d07e9008620c802106661b841e68334804310641cd86e10e2e0f4419a83cb00410e6e1b582bf0cde36141a480f900c213ec1a8841b04da39d41ee887c85cb21b4172836b07fe0e6c167841907a21b846c280f9057e19bc1a4806108bb13ec1a8841b87aa21ca1e8c453066a10cc1e0887e87370dac1e8839b10e50b3e447887908420b3a1ffc2e510da0b84370871707ba00861ec83950832179424284970ae2008445884530866221a010c3d906d609b415f8e750e4e190c1a4806100420b3c70383ef079a0fd62a48e5306d61064160801900220afc19a8817113a0c7426d85bd0af215f42c081f5116620d472282a51bb10cd619a84528043008400c8011003e21dc25d83cd10e90fb614582ae8737106c16743598926123424284970fa10cde22f84671b190cd6219843111010cce136866f1b0a0cdc1a442f1910a0dbc43d42e5866a0ccc59942e18cde3614605839b0a610b462ef84431b190b3e16182bf1d8a0d3c27d806116650b3615f8c97193611746c6424b87360b42102c4f109ea07020fcc47f091214520dbc39b059e079c3544199807e1a0a0b4c56d0b5d053e6e7808106ad04be1b98371173104b626e8a76817305c46a1404588860e02020c2511d0900f602283dd007a011402083ed07fe095c12183f507de177405c82d30a7902e601e812d008b090c01e83b9074a06dc1f64041807a0f341e283b8807b00f4020804d09b2397c35a4041825e00f43ec817d029d00f6020803d194205f4097403d825e0104640802d008a00f425580b91946128419982cd0d4e1be40b4818f1c6a329439185d5195505a6020812f0956178c2f081351c8e004424d84cd18b205ac637412f808204bc5f140b9808a0dac0cc81f8808b010405c804517e604be3ec8bea808b02e40228041025e32840208204825f1f6405c8045029e136402684f88173136c5f14045808232743ec8caf02f631ca020c041025e31cc0bc8bee8083178c2ef8045183601140208169066604bc0cc81f9017232da0b4c12f03320b8401e82e4817305a42f182550496177c29480b909a606ea0b4c6e902d205f45ef4045808a04bc02081990bc6178409a81f9197e0ccc1788cbb095621ec24d84cd18ca059c5fd42f180820114097819903f232fc19982e1007a136c172c31d170d0116097819900820b840228359007a0c745c6404586b2178c2f08135095611f425583590bc61774266851105ca095412581bd00890b961998b98808b31840d98ade808304bc0cc85e30bba11a464484ab05e204bc6428045191e0d640228c8f098200f424e87050d6e0b940208be6808b01143748c5502ca31aa24ec469191212ac09a849d0972131c2668c8f18aa13b4715449d8bc6178423ec885093501162348c89025e321401e8c3106b6011423e86b2808b01142f185df05ca347425c8529191d11f62f185df0d22194460d8c8e88d305ec63542f18a22322a0fcc5e30bba3a4a097c12f17c506de12881f2825f0c6c097803d12b904be05f80c109561c541258255038200f40978c25181a06d41b28ad8825f04bc2558715007a37840db816718c906de3eb8167185504be097831b09cd04be2ea8c08807b0bd409781b71b9e00f417881f910850bc617882ff05f63212178cbef05ee2f9a01ec2f5036e373c01e812f17d632041828c9d040b32ac0fcc46903f106de097803d05ea06dc1dc819908d63c9c0fcc5dd0bbe07e20ccc3ff07de0d3c0cc834c83f3175431141b7825e0bd4273812f07de0fec0db83ed0ba506de12182510acd04be097803d05ea090c1288f251e560fb2097c03d05ea04bc1f683b9025e090c1288d9e825f3ca45f582f917cd00f6097803d0fb205f464487d9026a12dc380814f82ce3172097c135007a2f9c25b870117be1f640b48bf2807b0bc41838135007a1c040b48bde807b0bc418382f5096a12c423f849d056e092c12881f91c9a00f40268bd917be2fdc5ff8bd3097a14cc5fd84ed036e04bc60182110b6104be0978537040a11f4340814e85e31f641788bf28fb304d42558e1485e30bd463b824b04a2) (q (ReplayFast.packedGroup 6 0x3522184c5b50b763532124cd4b1aea16e46b841758b2a0c1423e8d68804b052c1ff80bf182e180c2ff8601004a118445785bd08ba18b42118427115e11741f086e10dd619bc3228175039a1ddc3f287dd04be35e45f680d70f9a396425b41cd87c21b84337878f0c6e21ea0bac7810f9e18dc42240258bbe0064008801f1b1a03b40ba8093004905d6076801900220b0c15f801f06aa0d34184808a829702fc60b85df09f60da40a58601006236320a5cc17017e124c242851306d2052c22e8249088622ba0a5cc17017e0da424984850a2614542ef82c10296128414084450c0a04041a38d631a2235bc1d7889e829702fc24984850a2613ec60b814b115e00c4167414b982e02fc1b4846b0926121428984fb07fe177c24682c100220afc226812b006236342228605039a137c1ef86c9029605d46878d5319d6341c6ad8301005206646af41758582106c6b281751a4d106e43682fb05f30be467d41cd85820afc17a81cd1ade34246ac8d631a2233d4019819887ff04943b443698926121429e8514858b0a7c2d840558bbe110c2318493090a144c16182bf1b1a0d54182805481ff008445e40bf817e047c05f80ff182e0c9c08e86ab06fd03fe60b80bf064e16f407f84450c0a35bc1608d63113e0ebc68840ff8926123460b80bf0a5a152413e80ed0bbe121416283ff0a2203fc6cb42d180c2030a167c41d05a102fe3b48c17059e22bc3c7851d092612342968885017e10cc154840d0042114445e86df0dc2106c361866f10f60c7c1b480970186018407e825f0b62216205fc18505521e3c2ef848d090a00640088677004202fc06088bd037609fc72181a08cef0064184465b906615fc2c088a88ca33ae475b45d584f63a7a19cc3391179174e134819b01f9095621a84370f85090e01e82550486068a2dec8af08ba18041ff862c8b6309d460a454985860afc2148089069d14f6213851288d310a4234433385860afc1b583328a6736cc6dc447d823a0dfa22ec769023a11743b4811507ba0f5c1e7847c8a531e4c6dc881e88fb11f444f889110da1eec3c7887b08620dcc22886df0dc2360433786c51b7214cc41d42498c22177c6c682490482182c2e385f288bb1da408e811507ba1174436849d86e2221222ec3d709fe0f3c25a84510dc219bc24e888d0f1236e440a802108ba229224ec3d709fe12d422886df1b021b4c370866f093a1b14294878f08a21b8433783d7112236e4299c45b103114a61eb877f105e36e4401802108ba20fa24ec4b507ba0f5c16087af0f621ea43ba82e3070a12746dc83b307621e8c22d87a70402350227fc40d080e1e1a24ec611093913e61808ce689eb184419f44db8d7e1b9226ccd8903921ffa260cdf3055d12f61b7845488d703bc23544b9910e1ef46fc87fa817305d405c44b790161f2c31b877c896b10cc21b87ae894303b42148d8c893b00843df447d881a10243c1446b8bbe30b21d0cdb90da20e82234c07f069d119e37687d4883f0a2c20f44658502040222fc26f0b5d1176213805088b707541528c34885f0afc162856d08460e9a20fc25b1c7238fa105c1d1043a1604105441b85860afc28780811b590ffe2ee80ed085636321facd8f01f50f660ea829904210f4644b80210f0d0f2e145847286b322542ef889b091a125c44685a715f10d4e1378e08868b1b846c28654867300843c74337823a1e3a199c34d05e10c9e076841f05a10c1618288bc86130304015430590f613fc3f042ff85363832052c7070cb60292172c445080501ae21b828f0ced0086010806b05ca0b0416182c5059e11b422d846305ee329c655840285cb0afc236845b08c6326c64b8d8c85c30c1c5fe406b80d6008417082f5091a121416082bf05fe339c67a8ced05f20b9217fc2f5091a121416082ff05ee0c0c6788aab19dd0bfe17a848d090a0b0415f8ceb19ca0bf45558ce885c301ac01082f5091a121416082bf06660b8437083e1060a0bfc1848d5315563542170c26d08320afc3378d85064e0d2407c806109f60d443a98115024a1eac422843705c21a7434b8452866701ac13682bf0ec2045409287b510a20b8434d866f1b0a0d2407c84fb064e01841a88878864f008417a848d090a0b0415f8333066e35646a7830105cb2aac6aa42e182f21f52035c06b06b1079e69f863680d701ac716802080d7008417a837b05ca1b846c280f909f601ac060866f05c214c460586eb0c8a09b416182bf06aa10843ee81e71a7620420f3c1e7022a04943d887d510950b8629885450bca124c24282bf031e144c31b82e085cb0dac1f042e1867221ea038c131026608e2035c88506d600841ac83e10dc219bc6058d850a620e6406886df1ca60bd420c80e90bb210cc1f3831f064e01ac1c0836b07c21b846c280f909f619bc1a48c0b005e106408a81250336018415a80710c9e0b9472587a30e760b8440342e5856a1e6439b87cf05c318bc04f8ebc80d71fe41b5802106b20f8436f8d8105ea37e41c081150f750086035835900420b3e235846d08b6118c6598cb51b1901ae010886d08320d4c17282cf00d60afc370866f1b0a0b841a4853101f201842a284fb067331e444842e580d60b9437083378cde36141a4833901f10b96010886d08320d4a167c02107c201ac43686e105c2106a035c06b059b0f74436406b8042) (ReplayFast.packedGroup 6 0x4402c420f8022083a19bc0110d090c4e0088312866700442cc431180221922184c0111d8501ce0088072860b004474742fd80221b6a0c3c011030d0be60088e1085e300446fb42c3802218d20ccc0110935008e0088022805b00b417d81988493102c21a8248856b191412ac21b1b6d065601e819504aa31220cac197032a308212ac19b1821090600882a1030a07546c489a701e6094c64f80231dce379a116c29f18bd05d666d8cdf05fa33720abc01109621a120a5c01102ae00aa07fc12f170d023e1b9836f1719007e10b85ff0b9618aa008c47d0f761da41b482890022007c19b825f004308ac157401f803e22bc21b869d0d2e114c20683368023007c457801108ba22da00cc22d055d00460088241003e22bc08e8019080e1d6a00cc01101fe052c2bc811d118600842bf8019003e22bc1b48ebd0eae11f40ba8e4f0ea10086008808f023a1db2008c0ff029609042bc8019011e0da4461828b003e22bc23e825509fe114c36f86eb1b02191400884b90f22393c1bc84c51079004607f857900320da400f88af1186052c12084ff1d7a0a2c23e825508a61bac32286e50d721b8433786df0e563a3407580110bb615fc0108e4f0efe20a4199882b1af20de41b8836106ca16e41f3839706150086010801906d2007c45788c3048213fc75e828b1dde11f412a84530dc219bc36f872b00863a341d482b50612097c6bc80fd018a00bc02981b501ca1ce437a4241878a008207fc02106d2230c145801f115e11cc3b483c501fd052e01083c50482052c04788c3003e22bc1b4883d112a206c20382bf84b6086c690414b84820044461857f1052052c40142418032008400888c3078a090415f82c3059a219c0a5880c859b10f433e8df885870afc00887f102961fb215fc08f06d2230c145801f115e225444387fb080e10a2120c021078a006404788c3003e22bc23e82550482225420381cd08a5090601083c5003200441b488c30516007c457824110d2219c404840704b63a3475e835d1e39090601083c500320da4461801f115e052c4088ce10dbe2d140e587ca8297007c45783691186096c1138f1d01260dc43c2811d0ead00660108011011e0da4461828b003e22bc23e87bd0f520f143d8840719c211cc36f857900321cac3d78371087a1e7c72787a3008b096c78e40218022023c461801f115e11f41b480210f7a1ecc20f8d190f461efc21783de804300441b488c30516007c457847d04aa008474d866b0e621ccc36a8697029611cc25d83e10ed20f8c1d8835b008a1e120a5c8c3003e22bc1b4828b08e6052c3ae40218042227a0a5c01f115e10342494021811e007c4578369118615f43b680211d7a103408e87908043023c461857d0296007c457801110de00841b880a107c21fec0e6cdc90dbd008604788c3110e15f444040118022008400f88af080e0ffc047862b08fa0f541e684ff06b2112c2504021803e22bc1ea8cd48033023c461847d0f7a15fc3d34011803e22bc23e825500220dac22a86df0e560f3444f8369003e22bc461808f08fa095423088b68023023c1b488c30516007c457847d07aa0f3426184730dbe1cac00c80111d7a1ef42be87b280230ffc00f808f0c5622bc1b488c308fa095444f82f108c20044443401991860da400f88af09861b8433786df0e56023c18883ff0c5611f412a801900420904225889f0942118a010c08f0a920cfc0e6401987fe007c047862b06d2006416182bf01ea097c01080fd00c200ac182834f067e0fbc1e884d90a51023e04782cc81ff007c457811d09fd023e3b483cf06d2230c145801f115e11f412a848505f20f8436f8d810e56042c07f848d011e20ec5a281b50ff1023e1b488c30516007c457872b011e161c2628093092704743c442f9803e0be2246c36903961f82242c7bb08fb04543b4446b8c8a11a612f8bec88c711843c8431186d20a2c18844618afa3a6a228c1d5179510e634c87d4858318ac3644093881a130c6f98378808b0dac0228092802300441608d6306ca35aa214c5211d19106e75e81b51d190de612f83ec86d30ffc42c4355853239621a6c29b09d101f603e81a0868f18546f7433988163c4a199c89b1cda20ba193cdc10d410c6e72b8db08623052c23943098f0a1e5421e877a860b0b0c15f834f06d20d4217cc49d115d0b3e17d8d6284830fbc2ee8493090a144c7628240849318fc2f4424189261774242851907de0ccc1828cb0839b121424b8571091a169c3ca87890f223c2c2be8d7483070c4465e41758e8e028439f414b8cb620cc4638587114503fe75685fd08721eca05fcd1502ce331a049c09310e20dcc433409386de0dc4432407f99d60be46784055812e315a008c2c3057e305c008836b003e22bc04980bf084e0e4c235834f0a1e1da4030807f096a01543c740bf81fe024c008836b0ed201143c74093803e22bc178801080ab103422986e10cde03f413487e0808b0b0c15f8468804b02f4015401f824e1da2008c025029602fc60b801105860afc00f8045064e05d402a808b01260de43964175883a0b3c1208dba808b052c05f88af008a1f8419c801105860afc00f81cd084e0d540c1834c808b22bc60b845d004a052c05f85df090a0b0c24b82bf0b2a05d42148355069a128403f8605008a0c6c1ea8571116e09241848d730b6e))) (q (ReplayFast.packedGroup 6 0x6ec21f809702163604051869911720abc13f816502e230f412c405580aa230203ec27d00f9015609b8055021e0a8410f8838821f09cc3ea4055826e04e40de81bb0a3a0152058c58d0209009e20b8c28803b0a6c0134017802e007408780b0850709b410f82ae8147028c33c42738d3236043958174843b086c0e9c2610de6179a0e7c40b038b098411384670d410706205819f036736bc78a419f88162fa20cbcc33055d06560718c26817f097c05f4175820a31b475640bf886e10341578c290d321a740308d810d2e042c22a809706d6030a055c40b08a5022e09b8139054e02aa015cc3706f1003e015800f047604ec09a81ee805702fc007829d00560a6c3ce81c50f2d00ae007829b053e00ac3f581c5100100ae0078125088203ac14c829f091e126409a808b0b521d243a7876b00561d0a045c12502ea003c14c811f0e921d3c092800f05061dbc3a18ea901161d620bac00f05361d1205fc00f053e02fc0928770817f003c14d80bf02af04943a240bf817e055c007829b053a04dc0ba8ead032204947414191836a06cc6804175817e05d42ec800f05320644092874e83231cbc075800f0506074475181ce817f055c05f840b0bb2003c14d8299053e0a741418137026a1e5c3d087c10f4a1e74135843503a206040c887210bd206542fe872f1d46065c62641958a421eb20c8c72b0b1617f40d98c6682af0ac400740bf82ae04943af408b83a203ac13185db0302162c3368db9024a1cf2015c57f04c6087414881911a45003e01587df024a047c24385dd092a003c00e808b0a260652015c139027602fc13a802a817f067c0e080bf039f04943a140bf84e6003c00e819b017e049404540bf826e04d40cb80bf02ca33fa0e0c139027600ae12c8125005502ae05581ba833f04d409b8495090e144c6664175824a1d22015c00f002e0074076808b0055009e09c813b04e23bdc013825882af049c3b2414f8c5636ea091c21b1d91046e1a78662811b25741b8896a80bb3c84484404d809a094c046829b134e0614137824f193e016415981f30b9e307a026c08d0536269c0c28d8700ba01346be8c23028600d402c8369023602040448d95022e23e446f89851b8e260a08dc125030a02346c4805d053601346be8035023e046a026c29b04de0acc02e819f03ea061438184ad009a1134086812309e6045c1654123833e07d425685ed06d21744311410d83820cdc0dd404d80ba0a6c13782b3009a04340cf8bd0821b0a6c137804d00ba02346c48d87030a35f461185f7006a365421581250235013614d826f030a0acc0868d7d028601342718621024a25f2026c185021a35f40a1805d011a0a6c4d3803500b20da41378d9905660134091862312fa0204060807309b60c741e98c1882470a6c137846d0565046e70d8013189501360c2810d1afa0174026814f025225f2026c05d0252048c026811b12f9048e05e897c809b0a6c0c2808d1b1201740868d7d0286269c01a805906d204a40dd8c4b009a25f409180c102ae2e3c5c88a4d1b8e277a0abc2d902ea05ec6aa8cef05ee33a2086c05d053606141378703011a269c0cf81f5095a0434043850700b20d9419b84c70de1043602e819f03ea12b42a284fb00c20a6c0468185134e1444278820500b202f4041812912fe17ac46e405d811a36240c2829b02ae312c29e8e4b04de06842588703066e0acc6cc8d87028210bc29189a7072e029c04b81cf00ba1864116810d11f1017613781850342050414d808d1b0e055c2178d891896029c1598d990e06392c25881d30a5211b44d383970a7a1c442448549012e01740f6846f0ac20b7c16d897c85bf13fc16f432b8a1e188a16dc3e10dbe16643118d9505b6167419589848b3b293c0968d548b33187c1e783d713de16622b0c46d0ac2143c31183cf07ae112c0eb840512fa166647c871f1de9158616f8cd712f9152635581010856144229ec26f030a06840ab808d1c96304c294c14109620a6c722834d09e2131c1b241d383a612a41a6452385361f141a684d70ea904364a1898112f6088c086451991ea0dbc479415784de06140d0829b011a392c258870309e613c40ab8365098e304a16fc31d07aa0b7a237c46f06fe0e0427fc50f07ba188a279ce2100920d32271ce2f0e460d3226dc04b009a06ea128c25109b605ec0bc8cca89b7094468f817d198d09460b88d1a811b09bc128803d03dd004e0098009011903de07b8108882317642088686865709141268e56831b063419544d9823a250a232c42b08c91316161860a897310c423e44b78b3e166c0cc44b58a1e1b62259c435080e18fc32a449d830a1272250c1851b8612760dd8d9702ae0682052c0a50a450fd612f83f506f10cee26d833a8937184c13d85f2892f110c20e860b058618321d0c41301ae0e82249c5f307d20fc43058d99041d12360fa835718f1121613f8e990be236ec28281988587133c6dd84f105850bb62cb84e283fb012c17641d389e213440cc40c9819207f40e9866701c911f6203845280db302c0368348806f00dc1a582df096617da02dc4f300b60cba008c0110ac1118e008860e88bb0044668442f80221e6a214c0111cf50ffe0088e2487df004435d43d180221bf21cbc0110fa50da60088bda86cb00443bc435b80221c4a1acc01117c10d3e008859c80b3) (q (ReplayFast.packedGroup 6 0x103421b84530dd6191411a800105720aec30888b5044621245f68e3d105a19d44074223895a10dc257840d044608bc42b4223895a10dc257840d08a61b8436682bd056e0e742a2839f0456088c4028343104d0aee25684af081a114c37586450dc21b3415d82b7057a218444c839f073a208c2a2827b0b5e210423483cf11890ae615d86150a5508d62568437095e103415c84c1094232a418683b9189e31f40bb8c06800b158c1a14001846a11d400083d71141000623a8395095e12b420684c1046210dc22986e10cde03ec36f86d3046a0aec23d800500020af423c82b907660ec42c4870f0cbe036c1eb88c509e2216c112822e88eb12bc256840d098208c421b84530dc219bc07d86cd0dbe1b4c11a85e5057611ec15e84790572121c1d983b10af21624387865f0e1611d46dc8899112620b430884a11952085c18686b488eb12bc256840d08f60adc0028001057a11d406d85510739121e15d84af095a103415c88a70a462284308805106c61284654830d1ba508d62568437095e103415b82bd092a130422982310dc21bac3668645090e126411a8523109e222c5f6839d098e20c211ac4af095a10342608231086e114c37082370dd6191436686df0da60af415c83b3076215e411a8849105a38f41528e59101d08d625784ad081a0adc15e823509fe0e744138805098f15141a14499895a0aec4308499114d121e25684370b661254257840d0982121c22986df0da60aec15e82b90c2a229c1d983b10af2131a243c4ad095e103424382b909423c2465444c78576226442084ff06aa208a24ac4ad086e12bc206853d092a213c263822e892b14f41ca85e5095a10dc257840d057a0ae41d98f1509821b7c37086e30dd608dc11886d30cde190432283b101f6150c41382af1c7a16e424a45438a7a12b4257840d098208dc1188f150dd619140b485431c7a215a2a1c231046e0084402453d895e12b415d840d098213c4295c1250ee513c621182b70c2a13c41d28c98857712bc256840d01d20af415d85db086a380a294c423033217ba179c2f300960c5a187c1dd061d148e4458813073f12b42578db901ae19c4367839e8a2715142d744ff895e0af41d044f3884617cc2f7823d0a12140c199811b1c320e5a278c2750c2a17ca271c25f01c610ec07b44a7871e150a0d4c27f0b3e118c182850b028606a21a5c28105ba0d2c23242c38bfe0b0a252c4a7094a0bb226dc54b03a50e7e15b82bd080e0e7a1a5c34b05d9131e1108227106205a440944c58c5a1002260c2bd057603ac21b8e02896f0aac6ff44af8f1a04743b344ad890e22b224cc899046b10c415b82bd080e11f424c822f0dc216dc76d422f857a0aec22982350dbe08c411783e68367102c0d986a089430adc15e82bb193232547014235857a0aec0878235046e380a01bc281085600dc2324499857a0ae41d88db50971125e756835d0209125623d8005000211d406d863b0e1a155411585c0891f15b46ca43a18a9a0e82243c1270ecd121613087d487670af415c80e307661b5c33f86c488ef160414780e308ed0156152805488df10cc087430786b204420cec41504f2316c0ce81ee8603352467d816b1a690bee1808d5b05f63592180c3070602354a078c0f1132111b66c0872b01610d0e0ea8c8c853f0d0c2574137853e09d4213813688cf0aa427442df8992172426f400f801e0b7a039c00f00e504de00781368273003c09c411b801e046a231c00f096d0b0e00782c288c3003c2424055801e0152120c00f04810046007801088bb003c2314429801e11721ffc00f08510f4600783fe8323003c0c84397801e0f421acc00f072d0d3e00783588667003c1a7420f801e083a188c00f06650c260078310860b003c18442fd801e0c12178c00f05f9066600782f08047003c0cc40178046003e00788550396005a217c40b08660dc4193400f801e063c00b41639d6e19446b3830719e905860b08d311a4a058c67143ef8816370432a43d39b363a2a1b2c4270bed0d1e7488eb10c0d0d0606280430c5d0c0e02180530cb10be626981b91c510bde2c881dd04290bb61408f0285c3031410080e481e3267432a899680e703c40398252817302e466441bb854217842ef8dc30bc606140dd8da105f10b7e1508185037605442ee827f05be01cc0788dcc85bf09fc2ee82a1030a094c6ed84a085b7089c087419581ae0fd207fc28f0329023e04780fe85b310d4230424b8066092a165c30305c10ac61388d2c853b0a646ec416984f605a2148c4271e3109ce26c89c683af185c176405b8682016a0e1c5070df506c613c8c4483230a841f74039895e00e20b8c24f03ad055e1228754827709fc5eb4139888a378c0c684b6826f18542628346826b0a7c30c81c2821f130422940558c26125a00ec27f0a1e3a0200bc7df092a123c09b8139027604d400e805504e23bdc0d084fb006205c408780a30a560ac40ab8191017a005a0c8c1911a0a06c469b410f823e043a0b8c1390276177c14f8258821f22e409c813504e206840308ef709f62ccc3c54055803a015442a40a38bba39f202ac1c90fed007602a88550fbe04dc1a6801d0bbe397202ac0550fbd022e154825880fb02f40d040558eca04e409a807d00aa097c3c5405581161edc09a813900fa04dc09d828900aa177c15488830f16) (ReplayFast.packedGroup 6 0xd9a081c3970271007e1e680031e36007c4a5892711a6253c1b8843308aa1b843378db9078a2542022c3b90c9d007e0468003089a040c0018f1b079e007c4988045006e1154370866f1b720f1447b40459262000c1e7801f02ee0f140018f1b089a0f8437086eb0cde19146dc8ef9011225d403080451caa25e20bbcf1b03fe10cc22a86e1078a05da0ffc96d12de0cd46c9404584fe380422381ff1bf5007e78d844d119e232447088d904b6089c2238433021e0114142828711ca234446684b7003e37ea1a8c3a51ac10d2e6c18f1685f3102c20689d885db103420389d0809f021c02742e996e22c146dc89da85cf2c845dc8db913fd0afe58f8bb71b7227f200fcbe50372007a152c3bb05cd07fe5f2869f003e093417c81a683cb3654297839283a700d470d41878dc21bac32284ac80f301e44bc41778cde361407384cd11c625dc6dc893482eb234c6dc89268113254446d897508d2250203cc8e5126e394c4c5404f830e01e400b4003878a000a00dc96b06de258a001c003003619d41528dfb088a2f941e7827d01da113431681ff009e14b40c2847b098232e4176404f89a6007a01bc437086623d2014c9151bf2253a00dc3cd003630140148037079e000c602842b08ca150c027844d180a0dfc273807785962572027c0770b12177c07683b70d6a0ba4197848109be304a014c3cd089a0f3c3168003003630141bf844501da023401481751d6a0da40a18cf502ee332200dc3cd01da0f3c001811303a607fc222842b0bbe11341c0834b0112006c4b0808d04fa0d4420183b7071e077c04580b7094a013c15f82cb129623c40f28ebc8117177c0c2808a86a313c419740898112143c1a844f180ee1192272c2891e2d074e27481d3086e114c27486e10dd6361432280e7051213344c38f17126913362aa8e0f17d1129613e84f0805311340018c0519ae0f3c316802883a723bc0e988fc890733740b38d2a88ff028475e443d88fe120c24081df1c090d1e21b8edc85cf1bfc7308316857f129426682e683ff141424882ec81b30da402c403f89ee39fa014c1e11bf6111407a83a9079a0e0c6888cf51a12031401f802901b2197433280e5068e07fa0f7c43714a905d61bf862d1a8d020e219830c800726141e283cf0d5625844a98003089a130c37586450226020c0ba84e50a6e13e44b084c30dd6191436f872b087a24b472a896c82eb0f2c26181fb0afe0afc499825b05c1020e08989530d5625841e584c30dbe000c215844d04fa146c04181d503de30740ba4083800623b449f8083059a244a28dc57f130113964a28e5512490cee18f833a85c30a2c36f8a830dd5000e1e78002857324f44a08925127e0ae432a41d391ee23b40e988ea81cf25444ab8655124d00e6219897080070f141e6844d0c4e1aac4b380f50752044c6bf855108a61b7c37086eb1b021cac6c286450a9a16042a98c870af2010c00185610072383c28d8d0b19fa352c062802905c2199c32f822901b100e601c80e680071cac75689550006261a073c11304fa16bc72782171dc6039c272807f03c9162613e80cd09e116064ac898b13120d7c4bc45619d8224e468c89468aab24cc32a89748aa335fc22986df0dc236046c2854d1d7a04144ac454d91ee23bc47d835f11f9143614b83cb11dd141e28685070045061e0c3801689f3244472a891e89d3102c203897682db05b418043918ac63652183c38f077900e613e82dd00710b2e6aa82cb09f2353a17dc2a7060d01fe17d807e830f061c38441558d6a3984274401b80360e44735408388ca01dc0668083002e11342a6815502eb18ac2ca41558e563604282830502aa05d212ac25b04a90afe51482bf1471153e2048407173513c6080807709e114de13e80ed030a0a8423d862b0c9a1654285857480071cac2a98d8108b2067c10384850a6e127c63d800288df0a14237454d8c5619322a4cec11659074e10d854f03a5150e1e68cd68a7f10cc1b78df0801b10ac006453d8a060c42295c15306b5148e13f82ee841f17c410744ff841e1822278c083002d07e621585631c623bf4232400d88c20aa414080ed0bba311c30884f10c9a16542ab855f03f20e5c1ad857303be003423244f1850218443268e2707a2155c27844618c2217c42308e9909e30e5c2c9860889ab0394263c669000d13062858505004512be61b8468856b1bac12d82b4895b09844ad87d4841b083429f85ac8943099407e40138026385a24ccda31d990cf6164833c890f10dc24344958cde246a243c43314b905b60bf816c88f717846ed434184ee069a000c00106810c0e000830280db00040364479800237b2003c001000d11d6000863c8773000431740038002000a1d9c0010d110ec60008692873f000431941118a3a2f3a05acaa9022202d40ef439d9b3a1b8211cc1d50a6906be33c867b04721a3c0d7430d9cea36bc23e42f386de148478042bd8dc203e63378d8501f10aee36f80aa857336bc25e4203852e176c0758d810e56080c2c542b7883219b439080f98ba603e211ac23b179508c6000854b0086364c4558727018a034c32180e506921c6c333422f8e5e154c2bc8354844713541794001800204543b340018f7212bc256840d0982176445d8001078a12bc256840d045e088c11884c0845f12bc256840d046e1302111c4af095a))))) (q (q (q (ReplayFast.packedGroup 6 0x5be0b780da826704c4099858a84cf152c13383d28283050400b40078c72001a19ec40f063e0db419e443984ee08267388484829b2d1421c401988820a242bf82210cd63a6c04b87310e6a06fc3478645029a006410442eb97e212920fec1fd05d5129664381050aa6031404e857f09a9128e2bf84ae83fb07f426886b5037d01b6062806c832f152c1138196893319142424495850a0772249c40b040d0ec62ed82951c3e1a542c185850761074e0e989ce8907072c507446b838e283a163c42309f617b41638e94806b00d402c42c7858e0e9a216c36f13d50a0e13b85df0c22158c1b185f10a0a0a0a0acc36f02b10c460c583f68547075415180ef04ee2aa418843fd8a8a067a1d8c63907610fee481863711a50c4655383111cb1095e1a78257036d07be21981ee8487090c5f643f98c3e1752118cd930e423604643823102090fde1508e1287d70dbc52f43e5814e02a400b40d984763672005c27f055206144d3800b07e200c412984fb00f635f42fb8059028615741cb400b855206140058e4b1afa01ec0a180d886cf0d9c4f3438784d60c321b3cea913c50d7e29083710d450cde1b98b96863310cc18c42f388120bca195c28f09c50c6620484bc841f1844107419d849a067210cc5b704310c3e144836685ff000c4bd42e58b220c3a125c4a304950a0e3088492832f097c0cb40f7851203da120c285050506de13b8240806700cc0db42b9850e0a2c1448a1c84b30a1c1448a1a848735ec73642058142057a0eec40d04be043a0e9c637152d06a613d83050be505fe5ae836f16c905ce2198a5e82df1984003415d886610dc5204159852605720a8c387055d021e23586ea809f3c3c4ec403786be36bc29f40159de605fc2bb401398c603f2001c00304e20c6414d82b300060c640c2844d009a004c01b83cf002a012c7328622809711145f285a307d500de18c800300260c04026811705360614138844d006e111c23d83cf0c4613046d581a318a600d46f2404982de23da01bc0030632004c08f8f1b009a045c14d8271088a18541e28be50d3e00dc00d81dd08aa054424e86e100c219bc0b9834904b1004e18c8003089a012c00983cf009a045c14d818504e2188c19580150bba36ac6ee8c530092368c1fb808680930a6c0c282711b56090c24c8c528027012c0018319009a045c14d818504e2113408f837f00360f3c311804f012e074c0598ddd0026094c0d080490145013e14d82711c420bfc6d08da3066e12740ac84828097000c09a8319022e0a6c0c2844d040a005402783fd04a6369c629804b07f1013e00181171bba111418c804d0536061413881a901163b2c027420580060c640268615023e045c01b813500363c6c22a86e11b0a0fec1e2801b1e36000c18c829b030a09c4226842d05720a3c1a380971c4208146f582e507ca00c2172c1a905c9120e14d818504e236ac1218e5b1d99111e01883e504a510f6370838f9b0a0e3a1fdc8fb11d63abc47e43bd91f63b0447642b989d20ae44a341e5923e37e44b6416783ca34c40b38ce283cb05e40f243198006047c78d8117006e114c36f8d8106310e3e7438494863325ac48e8df911f10966250893482e7233c47183ef11b505be4758db9119105560be81731a5105460598013009a0c620a4c29908f5021e0c28e1d03be013c1fe8258809f0ef41e68154802b388402680150c4636846d18d95078a15d200ac2ff1c420a6c138801502a21a7c0ee81db009e127200ace2105fe134c00a8507071e12a41fc40159c420bfc269816f009a0a6c0c282711b56068c0438c4b0952052400a83f907fa10f21fcc4450bfe0ef2024c1df0916368c1a680490ca60f340c285c51b960b2c1e283e113c61b7c527815f1cae0a3c59a430182a60c020e9c18504e2074a1f5c1b9042d0f9627d8158876f3b541aa42e58bbe0b921a0c44517c90c062d2821683a736ac0e981a282cb120c0bc816482df1784283824282db0c040b68ce302de34c218cc18504e23a246d542d7886a10dc53d42cf9b021b7c36e4205853606141388dab0386081428842a5881a27e20b2c16519a507960b28cd88387069c25881a083530fec73482588313102c2048ba082ff099c13289d882d7103429940038006254a0b1c16319ea356426f84cb059d057605083468177246417d406f999e1cca00fc2771b15002e22285050a160da42318de28007000c226812b0016007c0c28277019a111c17d81411cf201ba005c00b000601bc78d80bb0af20f2c4c240bb889a000c00f812b1e360f3c1e6862b0d620cfc04683811a22351c6b78981040215844a4400b889a000c095801f0cea057425b806f078a0f3c00583cd054a02341c0817f0b36167c28380bb1a6633d40b58d4682ff111c20083bd0c5a0fe428781e4817718b42ff81c303fd01be1e2806e811325a41b7897080df0f3c22680030256007c066844700de3c6c1bf80bb05f6006c0a083191b120f341f082d70dc21bac01d866f0d7a191403080891df2235446c88d705921b0205dc3cf089a000c00f83cd19ae0b5c05d8cf51a8e05fc2738d6681770f34095862d0c5612dc33a82a502ba002c70d80bb0b36167c0d484c103120d0205dc4470dfe0ef41f583b701760b2c48b43b79e0a173c609436785160a1451e433587ca11f20ffc427085105de219831f06de) (q (ReplayFast.packedGroup 6 0x71c75e80a10526106c558449d85f20a4c21b815f08a63bbc05086e1139e2d9c423866f18c601b2233c40d080e265a179c38f05e6119a249c42d13c912461678df885e70f3c179448d8816101c5d94489814225aa235cdf916c9119e0e48b7285e70e3c0e482f287f310341f9c40713d90bce179838f07e604744ea840d05260cce0af80a116c90bce1b48a6d06d20fcc08e844d05e618b45228a77133229e468c8a7b1bf628dc234869d0d2e05cc05542f386d20e3c1f9811d078a119c143846114ee29944cc840704be0ccc52b8a5f050e10cc179810f14f6088433a8a36866711346ca833303fe297c51783f888cf0da45224463949e0dc452f446188d6291220bc47d16d50e3e0378ac88523097c2068289086e11f40688ebd021e3bbc370809f01360884337829101f90d767608c87020a010c20943538512103421b847d1d7a077477786e100860884337841280df1184037419f8c320d4a037c41706d20fc4231848900de0d740cf83d715c1067e0cf811d08ba26f20cfc2ff08ce12e40ea845d0dc236140cf85450cae23321aec48906d2105c2318a1d086a3b8408e840f131d01be50b8a4b15ae245408e89b900de3ab413b840b071e19e4370810508aa0d74568432b843e0caa244c3f1082e0da450d8ad308b62b34144840b079e3bc4572446785fe0a242058eef01c6244a207c277081d118e1f883d708c60fc420b8ad30512102c57083cf15ca119c25c81d50dc219bc6c2819f0926151432b8a850ba626f2231c369143503462068289086e1b7c3708d810cde0342022c045008d034622c810b01a235e220bc3f107ae0da41f884631436105c57540d19df203540688302882f2b4c20b83cf15c9105e20b8289000a119e77780e31599118e08e83691bbe303c1f881f912410fc61f88461824a24721f8c3f115d1117613b8437081f102c21e845287e30da41f88a1b086e102c20787f515a626f4144826105760c346c0845902161146036866f0dc202aa036c04300da03ea207c11d12390fce17f8c0e87e30da42078a1b15d6049416283f1023e26f421b840d08a61b7c6c0892307e623a21f8c2c515d2047c1e28125082e10dc22986e10cde1b7c6c083a90006248c14b8ec108e60414643857900860d544db8acb0fde104c54040dd886e36043958c7b08b2042c7568c2907ea03741ae83f082df00bc0b74417881a101c4dd441384d23c44031829181f600bc148440f86d2286c21b891d023a2b4c57489bd07ff0a2411581dc87f310cc0ee43f3853211421f8c02f0605077e21383f8832715040ef40b581de02d40c94369822a0da21e8c22318861bfa1b4c11706d2254a1e1c6e109710af615e8452876310cc1d3c371089d0e2e6c2866f04da0d242f4806109f61232063c2950bb60604134840d01d212ec7468e1f04921b7c37086eb0a3e161c27e858b0cde01c41d880c701f50da608a814286a33c7c2344341838e26ca199c4270a1e053a14ec1c7135d0a0e1ea8350807310d401c41f18afa11ca0a1c1c9123901ce2ee800f1b1202a4039401985062dda005c00b03e209fc00c80810a1e365c08a814280170064005829d03e20cfc30a8b76853b04945bc4019824a00620ffc3410cea0f1475f84910a5902c639786790161076e0ed838c832b104c0ca41f1894a04945bb414d83aa07c42708e2f09920a7208dc14d09e6140c284855b072e046a0a7c27b1c62053a0c6c1d5191a09ec154856b0319053637384f30a5215a4293811a827311242818509029a117420083970bda36fa081c1390a06142408184630aba129a09cc4271e0a1b9c0ff856b0a4e04e2148c0d109a906362ae8333072e37640c681530609093e14884270bba149429382c3072e0ffc0cc838b1c3218041b283a7049e0c52199c4270586063419942f78552184471382f707a208f41b48397031a008a1b4c6110aae37a217bc4890a4e13fa0a6c5030a120cca088c245019309340ec810c804f176c075872b0b16154c2bd80c880332e745bb811d022a009c1418a7513ea097c0e58abb003205345a18bcd0221053600c8257029a089458b4019977e0064115814d168504461e78bba803311045df8019044204420a1ca7515ce0b345d440bd8c2202f202cc27f030a068c6cb82a90bbe269c0a180590a4e14941b483f108510b961e6837a83d709940f542478c220b92013cb77048e045408e89f5082e0fcc5e18a75175210fc17b8ae7004e2d0c5e0840f07862c5c13b821f04110f0e10d8e5306562ebc1e18bba881f2efc43181c5041209dc58b4027822a29d45e082890bbe06dc58b8197177e089401342f797522f0420b8df91b021a6433c8d85040e12b427d8d3b162d009e2cb82a90512097c15780270d3201846c082f7042a042c11e8097093a3a5a1f9cabb03ce2f02123cb7700170fcc5e18115094a29d45d4800b0c22148c1078baf162e36e43368d811bf22b9c012824716861abc5dd400b822a29d45df8283004a218c5a1828904be1774157840f0d362eec337800b162e36e41e28bae85070724573420f84fe0a0c2b1824503e502f6154846107d23ad43058525041d00960c282a904fe003c05e80a9004a365c0e1847b09820e5c0a98466894b072c55d43f3823a27d2172cc3b0b2e15cc1f983e90a4e149417280230abe175c2f7440f84420caa1b6c3850741) (ReplayFast.packedGroup 6 0xa5c76081f102c100b621b840d08a61b8433786df0e5636044c28763005a0d720b0c437081a114c370866f04d203ac0af8eef0086104c0b0885e82b7072c06a814702ce27440b380d5080e05cc21b84530dc219bc0ad812513a9059e0e580d502ce05e20b9c2a902e505e60bc812516d505e60a3895082cf0aa406a816702e718442b1805106c61f1c1f4860d1dd20e5a0b3c0d502ce049421b84170dc219bc36f8d8101aa059c092817302f22d7c5ba818d0d8a2caa0bcc6e10cde18dc0928b5d16e6063407f8b2882e71b84337863702ce04940818b5c82cf10dc0b3866f0dc211f20b3c2a90c6e056c308856300a20bdc1b187c703ea0fa44a684b10611056e0a3832d12aa040c0c6897b01fe24e20a3c615094d03560ad814702b626bc0b3815b13de06b40f0817301a30a2413685d9086e03ac2298ebd1dde1b843378d8500e203ec07e806d0bce17a406880d500a6127c1cc800108221bdc192831f0a0105ce0ad8909024a2a720b3cabf02b7062c0ad89990316056c0b389ef02e60af20b3c15b031629e2003c43708a61b8436f80eb1dde057c038858b0086001a0b0c5db00e1056e0ad8983024a072c5be415b93de056c46f8125039627520adc4370579055e24f805682ab10dc22986e101d61764136830d00e21142064ca0b131a284c508826d01920c320a7c9031196241c48587410521053625d84b91355052e205840d136504066c2838b0a8a04020a3c18b141d04365218a05070e291a080c5311e262632059c4310d8a038c33d80f70daa0ed47764085851e038c23b83e31ddd01fe14d85dd03aa3a742d78df5029a30e42ae8c13029614aa019c3970552177c0a5852b037d0026004818b089a00cc08f8465085606c4122824d03b201fc315814f0c9a15ac0868c5301660c4c0b0407f98a6149c2928397060a3ba421440338012062c226812b053600cc63f856d09de07d411f81d909623aac059810c806711340c5812b006631c471787230012062c14d827b037e06f412680b318a100ce019844d011a0e041d9403386220024226818b02560b141e6897b099a1b7c3958473005b23e474589848013062c01980090536113427f862305650026019829b089a062c27f82b30bbe00cc08f829b089a062c27f831100120f141ea897b09ce307c60984a9005a09341068381011a05e42718d3d075e3512016c3c512f610c427c83d5089a07cc62286a50a8a31a4141838319ae0b2c2694009831600cc226829b09fe0c44042807f045a0f3400481d902ae38741c0808d02ca02e40bc84a906ae138c69e8cdd1a7200b46a24009888a30e462881f30012372c183408598e21384717848b09961fca03fc18b062200cc08f897b13de10c422986df1b0211341ef825106d601fc362894711a225141cd894080ff0a9450740338622062c226812b006601fc62d83c507aa13e4273851080ff1134095862d09fe02141e684e705ba059c0be81550952135403f821903da056a042c44d0c5a05ec0b38c711c5d00ce226818b025618b418882a917ea021420a8c5b033a0f141ea84f903b2142462980330ade0e5a042c44d0c5a2fd40be8085079a0e040468178810b11341ef82f5089a18b40b384a9025613fc0be815506ae0c746eb837f020202140d8814703da07dc10c4311831611340ea8e9d054213fc2838e4e81e703cc188415b98a23b8c004815a8a2316ac22686270a1205540be81ed043114260fe807e828f31440a38a8a89ab3b540ec8c2e85bb0b745ee417b889a189c4bd85ab182605f4254817b09a9141e71181530b5e37d461c853b007a052c1ad44ff84f2374227cc3a517b912be4aa84af12ad062e08a818a895b156425643079b7a0c1c2b8417d99c605f46a44033889a02341c08d471ab234446848d6d018a00ca02ec05d1ad1134e26988d489db2cfc2758bb888e72624275894487f713ac16c8944876705e466e817d1a850cb61fd894c82f305ec0bc8cf28653072c485418b822e34ba054c5df0552269c13b80810152094c04540a984ee0614040805f05e6069c0e180a9002d015e07584530dbe360437082971d1a11cc0828c8700e213b425f8583075a0ecc701836100ae0ca2064c4331411029e4f88bcd138901d64e184d11519017e0c580a7065a01d402f40a981520322243c431090d13de76089f689e72b045488ec1157913c653d8a371d8229da116c5270b3e08b2271ccc502fa343210cc17b02f233a467b8cc3043233e2152c2a514f1137e6bb86e0895b159425643638c220d8a256c4ad072e02520c8c6a5032113566b98d65075e344a0aac155180112b62b285590b8612b2269cf2312bd05860b68e4702c11346134840d01f5133625c84bb13d9132e12681d9072e06f225ec1531c750946609825109520d5c18e44ad872e1bfa253c26f1a590bce0c282770c610a9613584bc826b0bcc09a812512f504d61c784cb05e604d409281e5881205644b5413585e6049409a413793f60b344f5413592c60bcc265838f023e04d41e284a7091104d61c78445026e04d41e288df054a25cc1368437059e0c340f242a5852612b4152815e89130a4c244815e89970bcc1b484c9824a23e225eca77061a2992228c26d086e057c2288eee895f240c1c38950887b09dc21e44ad814225ba1a0c40b081a0d02253c40d080e27c416689e8894b))) (q (ReplayFast.packedGroup 6 0x2434465874108a103261498eef01c6251c0a3874d08a101d603a81e10166058408e810d02d200240378135075210340b381c7134602144d8407583c202cc0b0811d021a05a4004806f05260e5409a84310752057c2298eef01321b7c37080e31b0219bc06481c7138601d4788806701b503260598161023a05a406489a282c302cc08681e1001204d40378161038e05b4042895482db05a449c416181660784004813502c20214485416182d224020adc2931dde038c49c81c71201043609281e10166047c0b4800900de04d478d829307521c7c77740b383c2002409a843106d202cc0b6816102e6056c086811d11cd05ce4cb899b131a0e1c4ce416d81660784004836900de05840b68173023a26540e3898c82e705b40b0800906d23baa0b6c1e1001204d41b48161016601bc08f8997133612e436f872b17e20b144cf416181660784004806f02b6058408e816d080e0bb40e389aa82db078400480b302c204740ad806f0526057c050816d038e273a0b6c1e1001202cc0b0811d00de0a4c0af80a1135105860ad81e1001201bc0b0840702da05c60e3895082db0584203890682c30784004806f02b60a4c0af80a1120a071c4a7415b824a02cc0a7c11f11bd051e1498eef01c62342086c10d149102ce0f0800906d2051c0378461024a02ca0a5c583000d051e0f08147081a0024059806f052604940e38332828f0784004806f052610340af80a1155d03260f08009026a01bc149840d1dde038c0af80a1151d02ce07a81e1001204d421883690166051c064826911f623dc18688fc819300241b480c8828f02cc0f08009026a10c4037814703aa052c0e384af04de0eda0a5c0f5029a1b84483890b1d6624320a3c293081a12ec77786e101c636144a389411ce62512059c0f500120da4226812b01660784004813507520f641aa82c509ae38ec1a140b383c2002409a836900de02cc47c410180120da450740b3881a0a4c059815f014224fa059c40d1de1009e14981468013009c1eb80b30316002408e8999004e00241e2814b029e103408e80b3031629e40f38a5702021b840bd414b829e052c206802700120474059818b14260f145068f150dc219bc0808ef91cce281a0a7c18b0166052c0138169078a072c5068ed7140610c424a414b8166062c0b040b3804e0f5c05940e58cde01b2059c027016600240ad811d02d2072c4d7814b086e07841ca845302963bcc36f86e10dd63604337864508b20394323822b15850396144843700da0aea059c15b029e002408e81cb086e0394229840d1362268c4d682210165039636f86eb1b02191407289ae82b7009c004811d024a10dc0ad816905f2114c0138009024a04740ad8169153a0be43708d8516fa3c4c2a28ea113aa0e2c5ae415b829e002408e8125086e059c206815a82cf275c4e1808513a5036e08581090086031406d865d07722094071884c80db36042ec80eb021604cc036415b88a61b7c6c08b290d8a2dca0a7c3c5004d002601383d7001104c61e2897a811b0f54046402d80360f82013c027023a00b202dca3b14fe13ac538402d831623e4013811d004e00b40ad814f026211340c5805b12f6123407a82891dde038c139415b84f203b40ea82a1032216ba0a7c3cf0059016e2158c4708ca32b4718805b079e112c0b841479dde038c4804131804e0474081c11f12a5033621b8453039a033206ac5491701033612e843708a60b84139402d804e04740044027831600b40138a0e80ff2ad43f48291158900ce14b81f0804f00b44d78437005a035420684530dbe3604013856302e60014656823f048a395c54986c5079e2ae2013c437081a114c01680d504f601fc75e8097004e03340ea8e9d0b5e37d461c855d0065033637586450dbe360404b802d019a039654884690d8a2ada066c02d01aa06b408182ad0752053c370866f081a3be4030844d05ca030a013c25f086e103422986eb0c8a1f54370866f1af23be40178ebd00a61b7c6c08459018a010c14481e1019a009c1d4815b09e5009e0728667073e04c43f480270fc5033612f86eb0c8a11a41708ac480ff03540168437081a114c36f80cd02ce01fc0a38f0c80ff09ec0ea82a1179601fc5514167953e051e0928008819b00b406a8147153900b60c5802d1332062c016846701aa03340c5800502e60f3c53984530dbe1cac5368a7b09d628da0b0c4c9148903360b082ad031600b423380d504f611340b3862b09e216bc066816d02a638ec727416d83aa0a84109872502d9033613d85dd0b5e15740ea8c391bea03cc74e82a1031603347278dd51a2e0c042bc83cd06b60eec1e5818314a5059e0b0818b005a119c06a8167146e19d40c6817902f73c5453641798dc219bc31b8a5682cf062c53b8285044207742e684870206295a0b0c18b005a119c06a816102ce05e421a84530dc219bc31b818b0542075413d844d001204943158a3f0bea109c28181a902a608420bcc18b14f5059e06a802d0316119c27881618316051c522415b83aa0a842d78e4f097a084206ec437081a0b8422a828901ba04c4101402d839600b44ea812511bd00b60168b6b024a25ca016c15b01aa00b42b1840d086e114c36f86e10cde18dc656823f048a05840928e5716fd05864a981df12c500b60ad818b005a26040928b7a805b1034016812516fe) (q (ReplayFast.packedGroup 6 0x20841a982be802f0a2478b8dc9057d005600880c107c21b7c37086eb0cde191400a805d00ee004c2068db9002e1294570401788c2286200ac011079e3604395866f0076001c00b8015009e015c4ea82e91b72372452140578396089432383ed1429013e4f78d850022001c053808d0122372458e403b8076013c01fc25504e636e459d403b800e00fc589401780be0ddc1508057002e085411e803a814f001c57f4091800e28ac07c8a00811b27bc00380f1134203344e0407793aa01be6dc8b6a80bb0f8436f8d81000e0e3c2308df9161d015e21385cb0b8e389c29e85ee809f015c6dc89d4807f001c51386c515e9005e76782a11c82005a01dc4271d4a00ec14f85f50ba20d92008c117002100e60e98b588023004401f8039022a0f541eb844d06fa006c28b862d00b900fe02780390846029c1e283d707aa0c5c0088115015e0f4401f806f012a0b0c2678525037208f4294851506ea07da037c039022a029c008831707aa0f5c2248113078a02bc1e8803f003602b4211844d06fa177c077800700de192c1d18403065e120416f80b880df00e41e283d7014e0c5c05783d10022045400d8091089a0f541be806f03b60d6401d808d095601da046c007028901be0fb80fb12b900fe00d8423089a0df422485df01de1bfc01f84e708060e8c03b4011822e00e408983c5022a00e40468010809f04546074011814e01bc1118011022a25ec00381151e3610c401c844d07aa0f5c2278381018e18b4370804f1a8e358c38e895b05c6257a037c011014e100401c844d07ae18b2008c1150072023401c80a7022a25ec00380df181e10c478d84550dd619141118011084211242ef844d07aa0e040378101027216843738393033231d2080c1f701f604044a5406f81de0b541d18315074a0bec0378364820324a412a893a81f7058c16f82ca81bf045460780a70dfe045418b844d007206e41ea838102c9029e01c8115014e04c206dc41f12c9032613185db0516078c1f640c79e3610c446788e1064e238a053c117022a029c0038985126202ce4a9841f1301029e1eb80388133001c4df40758c6e2c32037c23d071900e6089803880db25ac290891c807301d408a809900da00e4037804b022e0f3c4aa403980720da2025cdb90cde1b84053403980da026408a8039096e0f3c02540a7866a0e82025c25f009e36e4338866f0d1a1a6c12a804b055e08cc0f583288097089c0258944813b001c5444099822a25ec25c86e10cde001c46f8db9126100e601c8075822a25ca01cc1150072045c4a9406f822e001c493403980da101c08a8039009e035c11283f48073001c037866f0dc200e423e406f9b7224da036c11511bd019e2758d7b04a9015e5b88009164d014610d82271391013e003893080270a744de400989d62dca003c1e10012013c00383690025013e09280070012009e1b488f880271184037400783c200240378005000e004c205811f01f5004e013801303c2001c13c8005001201bc149813508623bbc22980e30dc236140e3811d12ae24e42898338804f013c00381e1001201bc03a813508b60474013404f83c2001c004806f026a10c422986df023a11b44874013823e001e0028075000e0f5c4f740078026001c02881e1001201bc1498075026a057c77780a101c6116c0e38b248027029c003c051000a0784004806f026a02cc06381fb0862114c3708d85038e001c4ec89db009e1764135824909fa015a003c43108a6071c3708d850cde1b7c1498eef01be057c04e80990302318c009806d00ce03245c285d90a62151c00340c985263bbc06f815f0132176c0a58e1e818f0784004813500de001402880b305263bbc07181c7165e270c0638b2c8167001400480b30532075413781e1026a10c422986df0dc22f2c09288e50472262a059c051000a0784004806f052604d477780e3024a251c46880c71291014603a805108b60144059800503c2002403781350862114c25286e10dbe075455089a5154608d411c40b383aa00140f08075001204d41378567029a0a6413781d50dbe1b845e58ac7047226d2028c1e1001201bc0288134814f067c03a405185263bbc0718a90800b01d40f08009026a01bc028811f023a00141eb815b080e05c4483405180ea02cc202840d080e0144053816907f1029e03a81e1001204d41eb80a681670324059807503c2002409a806f0526057c77780a101c6071c0028b2481930784004813500de0a4c77780e300ea001454840b3824a242403a81df06ce0784004806f026a3b1c21884530dc219bc1498eef01c624f431b814680eb02cc0f0800906d201d403781c7148a0494004836900ea23e2059c10100eb032403a81e1001201bc059840b01b603ee08e890d038e255a06dc0b3019201d40f0800900de0d0417c40b3819201d40f0800900de0a4c09a843108a63bbc37080e31b0a02cc13c811d01b6071c4ab89390a263c4a06dc901120624341fe85ae8167078400481350862114c370866f00de0a4c77780df0dbe057c04e80990142032403a80b3072a036c07d406d98c601b47838f1110ba05ba07dc29303c226a4631806d01f603f43f3816e81b7071c24e40c9823e03240928f1a819304940f08009026a10c422986e11b0a01bc149815f014209bc059811f00ea0e5406485af0a8a036c789896e81b7) (ReplayFast.packedGroup 6 0x3aba028c3731be20b2419d403f824a04744ea807b022a266401f89f9039e27dc02883d713d901464f5807f00c627cc1e689e0807f04544cc807b011a113413f803f08120fe44f280811b2a143c19f8d97035601d44de403f811a00fc02889bd00ea041c4f2407585120cfc30889eb13ee0d2c6fc403f93f600fc12d8185003a279403a86df05c22d141394051851210dc12d8185017a009400e80510926054203dc07b02022794086810113ca01ec14480fd13f2102c21b813113ee10b422a86eb04561262098c08d0202279403d828901fa27e420589bf086e095c139842d08aa1bac10f8498820301ec14480fd13f2102c4df808d020204460e4838e820302041308277030a02a46cb8253034227ec27d803d040e0fdc552827281fb26fc04680fd13ca0404086c38f020f02b44f5410188120234018807313f609cc5e689f3079e13da07ec2770102143c1c8848f1b2e037c1fc820513d501ee08a89988063177c154807b134e01641f284fb0a1604440188d8680c710cc03140fb854218a207cc3371745005e144801680f701ec17940df83c20fc2008c18f002103760f081348197032c0c940d7850e106a04ec28d035d023606f80111211004e6d28230802302341ea80df12ba004406e80df086e001c009809d081a24c44c0863f1b25004e06f80f913060234211801304ea037c0038ea51262139c06f80d7130103e604680131d52037c4c140dd8026037c0a740d7827e13741148d1e813b0f5c04640118022037c47c408d81ba2acc07c808d01ba02744d7826501ad023606e808c81f3047c00940dd81ba037c4b940dd81be004c08f8011000e23e4498826311be035e20380d701b903c64998e8b126d03866d484b31339037e092801281bb10dc26f845281b7395c71b4077886a01da069c43105b502e606d892a814b102478a40998bb60a2407584b9070a1b7c1f3841b1d7a3a341e58eef063e0c841918043097e0292048ca5906de298a046c011141d004e0098d2e80ff0d1425c40778516043a031c37107dd004e08e8012809f2c0457e808515dd01165c28b711ca62c1201ccb05052e057a00bc29705262b5a009c07f081a03a400b8013012e0044003815d00ee013c0bf834708aa041c11b86df0dc21b0c3378039008a026454a831f02ee0f1434383ab1535013e031807f002e001c57f8b6516fa394c5b5804f002e01fc0038aff00c62df47298b6b0022057420684550dc236146c9809080c702e403b80170022057403f8007153a2bfc5b2806306e22d4404680cd87aa2daa046c04b1b722dec33682f71b0237e4569406384d2103422a86e10cde03f46dc8063011a2daa027c371009d02e603b80170022057403f840d0026025c0038aff16ca2dfc14b80b9068e36e41b88b6b009f0f545a84017802e004c02780970077103475e40178076005a064c9cb0caa271201dc4370026025c144810b1b021a6400389bf04b600ea009c011089a004c09540c7830e0c6205cc66d0cde02e46e240c596ce2b5402e8b5481830a541af40b99b021cac24b40af9dbe06d478040ad88120562053ca210632288a02bc40d08a61b7c6c0846b15a5004e03f840d00ee10dc02b84530dc219bc0098a9d013318dc5ae401380fe103403b843708a61b8433780570026001c57f8a9d0942018c046409187ae2dea046cb65081a10dc22986e10cde3bfc1ea8b5106e2214c19886e30c821b9435c83d7078a2dec5b982e3011a11e4356822909ba1704125830a811b027c0708ef480ff015c4ea40778022015c5224075863227aa037c187074d017e206840913c9015e0278057081a072c4d7405780ae001c0e58a8880bb0a4c0508371068d00fe09b89bc802b0c6452b4013802a004c4f18011000e291421b84530dc219bc01f8045808a2a646dc8a86808b18dc2688b5b01ae2bea01fc9d5002b005400989e3086e015c4f184530dc219bc003809900ea2a2200ac01313c6004401f801700be114c1f083eb03dd004e00982ed0022291421b84530dc219bc00a806f014d00564ea80138026005403b8289086e0cc402e840d03ba3af42298eef044e086c37080430cde256c6bc8ef91b72034c067805300fe1f6c022407f838e2cec5d98bb1048e2b8203bc0150022119c00b805f08a62994219804b090e0f3c530405f8dc219bc6dc8a64802f00444cc4015802a0a2421b8331000e02642068ebd08a63bbc37080430cde35e477c80c5005e014c0e587c900890056008803e8027004c0088015002e0bb452584530dc219bc03b401786d6013c21b805d081a114c370866f002d01761f98057851210dc12d8225021d013e0088482802b001c009836b15fe004404c840d007e10dc22986e10cde005201fc007144d005e16884a08027004c1f086e10cde005c03b8013002e0f8437586450dc2004412d804f007708943ea4017800e2bfc1f086e10cde001c4df840d002b0b4477c4013889a0ddc00a83df07520f84370866f007601dc1f086eb0c8a1b8433786df000e00fc02b8289002e3c5c15f801308da36e4571405780220f8437086eb0c8a013e233804f0cde03a46dc84a11dfe282c0648a6a809f072c4c6403b800e2bfc1f086df0dc200440038a27137e01746c084590cde097c21b82890216010c0758007035a00ec2ed80dd00e2372420684f308262bca01dc07f1622)))) (q (q (ReplayFast.packedGroup 6 0x4540c2801d018a009452f8a37056a0052062c03f009604540098a7b14ca107c1e08a6c815b2f141ea8e531761018e092806316f602b40318bab01be00fc062840d08fd02b60318b1900c603945bd8063175600fc06280630026103404680a100de37e40568edf178a19e45cf836b0cde143c6dc8e4905a62ec2072c06315d1036e13286e10dde1baa062c0c500c7049403140c1852610340af80a1161d018e060838f01b600fc149840d02be028403140db824a036a041ca231456020c51240db818204540888a4481830494057c0af002600fc025807b019902be0098115007e012c1ea8a6481570a1c0694043822a29e200bca2b1a3228b2009c0171726005c0218013024a02bc0558b51035a00fc206801101a22e52055c0af16a200fc03dc289044e02fa009c013002e010c0578437011a061401f840d004a00c400e808f08aa1bac322812515e21c645a84043802e2e4c0928017008604445a84043802e2b6c5a88043052600fc0258265086e005c206822701a63b640508b8b078a2e22037c25f052610dc6fc80a10cf2256c76c406981ca1a6a021c0af002f049401f8043022a01ec339801716f601a404681150ce600fc2068b19178a10f42294069881a2f140378baa802f01ec02180ab014600fc0468017022a004c3398185081a1134018801d00d20dec22983470dc2025c33780c300c23be42508b00815700fc021808d002e0454009807b0ce606b40088025015610345bd80d1178902ae5bd8bc5030e02aa051c28f05122caa021c1250026023400b811500f629841b88673007e103422a86e1008628a401881008087004c00b807b011a0454339803f081a29841b884550dd61914523844d02d609545338a39004a010c1e2862d09ce04b417181fd1ac901ee09280db002e0304051803f011a103421b84530dc201ec5be8b0b15fd041e12f822b0fa9036e06080a3007e103421b84530dd619143708d851b2613945be40a38026005c060803f081a10dc22986eb0c8a0234012803101462bfc2348af48147023413f8185003a04bc0188025007e103421b84530dd6191437086bd0d1619bc15482650096128403082531b2e0684051813d0196139406bcb5d16ca2ca45b58ea708460b1c76840c1824a023408a803f01ae030406d40f994920d4451d40db944e297c53c8433081d035e0098115007e103406080d701b610bc2a58a41043a28ca06dc265081a29245318a3b044e11ba06bc44d0c5a035608a8dfb019f29e40d98a6c8183004c0468017022a00940604017824a00fc0678017081a2ba402e8baa819f005c062c11514ed010e08a8a6f078a299a00bc01701be00fc206804300ba018e0e48b64808704540e48a44802f00fc08a804300c6031457f803f081a005a062c40d086e114c375864504be1f54144822702aa2c6a031ca4514f209640318a26808700fc02180cf018a103421b84530dd6191412f87d508d2089c57a40cf80860454060c03f019e1bac32280c11489033e01f840d0762297a060c469146d010e02180c1018b00fc2068ad300ba2d92060c03f081a10dc22986eb0c8a097c3ea8227071e01745874043822a29145138227007e097c009840d011a010c6ca81ff090e09640874043825e0f84375864504b23c5a00bc43708a61b846c28d930189004e0928017172e005c5c9844d0c56005c021808d022a00fc5a88a4f04be090c68c828b16622e5403980128087049400b8b97002e2e4c00b8acf089a18ac01f840d011a03040f880dd002710340f8886b16a22c240098043172a0cfc5c340c1802e02be08a8a4e802f049400b8bc7002e045401f8b7f14f601ee21b83fe802f049400b4075886a103418d4065886a103406d4017802e01d401f808d022a10d42068b7b14ee097c03d806508a901ee36f82e1168a2d1a03ac017086a023408a803f081a3b0422986df0dc21bac6c2864500f601d404d8297168a05545a4409b948a346453c407b807e103421a808d022a114c37586450dbe1cac76081ad00f62d14745883716522d0414883c5167501ee52284f11caa00860398a26802f04940108bc70042005c01f808d022a2dfc20682b900f603540aa8bc880f70ae4113806303ba10dc53c4021802e00fc010811516f6103453b807b071e03045d5407b820e01961b88baa804310d401f840d08a61b7c0108115071e11b40324021881a10d422986eb0c8a1b846c28e551b262df200bc017178e0234226862b067e005c07c83e10dd6191408a8b7f007e097c15c8020802f0234226862b067e00fc00b811500d2103453b8b7b015e2ba2034c373173d005e21a803f081a045422986df0dc21cac3378065002e3bbc0af8e8b01ba01a406b8afe80d31cac2a98ead1b0210d42ed840d01d2099402584a11dfe04cc029802f019e0bac04d830280cb10d422986eb0c8a1b7c3958a4500f60b6409a8a268087128c20681f104be10d42ed80e9044e395461483f501ee3b6434c806500d2033c0218e330266131a06aca2d01aa10c406e4107886a10340578455030e2bb206bc38f081a035a080ca7d161628a204fca7f161628b204dc361013e026c1f38475075a14e41c44075822a00fc6c98075170a139453f4075811a045401f840d1caa01d45a28a4881fb2d8c19e8b7081ab29fc2078a2c80f70ae478b40759caa0352031cf170dda) (q (ReplayFast.packedGroup 6 0x3c6c09d827f01de0784045804504e624fc49e80cb094201841638d96808b06145ea827f055603bc23d84c1197217da021c009007e237c0258972807f044c01ec009006e00e401d88f909ca1a7434b802c8077004c4a940398d56023201bc0131bbd00c6144840901a500be001808c805305d44a84025805223ba010c08d00260004010401380120234009804d1262004c012861505620232012c08d04e239dc046802185fe260c0d989808027045c0048013003b24744b181e511f1004e0098615067e023200ac4490169004e08b811f011a004c00a82711cee0024001897b071e06cc57440178816055200ac08d0012237c004800312f610c4004896b092223e2009c00913050046050892c801f1b1407180eb04b6086c0e8809c80130494000c025011a004c0c28001007e00540048081003a003c1bb80c3012e00440548b7d16d6394c57f401196fe10dc1678104801f02340098185001200740128001002a10dc01f8017001e02a4008400f886e103422a86e116fa003c5858044801f061421b840d08aa01d406c86e08013003c1ee8015086e00fc206800102fe11543708025011a004c0078009017a00846ce82770021008620684550dc21af45b78b6116ce2d540b582c90d8201445838b028013005421b803f081a00040bf84550dc21af43378025011a004c07a800916d22d5c5b880fd16c60ba458380508013005421b803f081a00040bf84550dbe1cac0468013001e2d1459483cf0011005e00b8b648027000400a803f086e015a008c01315fd000600a8437007e003c206808d00620084198808109ea00ec054800106d63aec1448437006e042a000c1ad086e00fc20680111dbe115436f86e10dd600e46c0866f0c8a116477c8d790e3200bc02980470c9e0004112881c8077004401f801500620084198808d001e13d401d802507ba00f402e80430752013c06e8ba51ca62c3a01ec38f15d600f47298adc80bb010c0278289174e12ec06d843d0181013e206805d00de37e45848aad0cf1010e5d6840d00ba2e5201ec37115b500ee144825f086e10340748edf08aa1b7c3708d810cde116477c8d79005e014c023864f000201c42ec87fd1bf2222201cc289081a036c0684031802a0084018836b011a020401f803b006f025c061403186620a2401f825f086e103407480111dbe115436f86e11b0219bc22c8ef91af2014c01780470c9e000403885db117d0086010800f07ba023a010c00f07ba00fc206843708aa1b843378ef900c23b7c04b844d06f6030a00bc37116a1005608a8a45011a005c08a8185001e00fc00a801d008600940188a5b1ca6288c13b82571b3a00845194031804a02340c2801d0086003c1ee8433007e023408a840d08c611543708d9d04ee289c01f81151ca62992012c3d7001d005601f808d002e0454007802507ae297c00a86e11b3a09dc5328e53144d009601283dd001d009601f808d022a003c206808f07ae00945318a5914a229a4219801500a205ac37084fb145619bc77d8e4a804b045452f808d04fe00fc206808f022a003c05e82d708aa1b843378ef900c2365c27d8a65149e014452b40218d36090200bc115148a072450d401396fa0fbc5b5400f824a003c010808d00c6004c01f8025002e02a401c4017801e008400b8437007e0234031840d08ae1154370803104ee36745e240318042005c01880a3001e00fc5bd8037163100c6031808d007a00fc00b800f0042004c58c83d5006100960078021007e005c046806300261034012808106ee030c04b8039007a028c0af4039815a2c62012c021002e02340318185007e009422b82a100ea2f1a01bc0bf04362ce459b80c7169500c60188b811ca62db2018c289044a02fa007c125011a018c0c2801d0042005c21b803f0026103400780370062115c22a86df0dc21bac6c0866f0c8a0f5401c8af70d8a0f3458a40399b722cf412a8b6c806f003c0468063030a0074012c021002e10dc01f840d08ae11545a38b7b002e1b7c6c0803f0d8a0084009825f079a0b845de400f811a018c0c2801d0042005c01f840d004a0a840078457012e01d476f8b82804304940108037002e10dc01f801316fa09b418680cc8043005c0468063002600840188025007201cc1e6804e80e700fc00b840d086e018c0468021030a007401c817f08aa1b8435e868b0cde0094018827f04ca012c250806104a606846cb808b027a032c06b4039811a018c01080250062005c01f828900f602fc1108af4804302340318185003a008400b8437007e103401b817f08aa1b7c3958b291cda2dfa01bc017007e0a2411580be804302bc00b803f011a018c2068073001e025c75e8038802f049408a8a77022a291404d808d00c6045401f825f018a008400b808304ee02a401e803708d21a6c6ce809101f100de51a8a3b146600dc5184017804200fc04d808d00c6045400b8277013e00f613b8185036e00f403e81ba804300fc04d808d00c604540c2801d0042009401880a7010e287a010c03f01360234031811500420c3c16b8a3704420772010c115004103161ea8012813f027c2348a3d1a3228ea04fc6990d361cac6ce809f1cda28ea04dc115148a045401f840d089a089c02580c5013618b406a80cf14d2136c51a40cf818a045400983c1019d026e0628115013629ea062c08d00c6) (ReplayFast.packedGroup 6 0x261a010c9570366255200bc015002200b4000898b03660f5c4c44011802a004400b802900260a6c046802d030a008425d80650dbe1cac275811711d900867548021005900a600a8011002e00b421a80051e36114c36f872b09d624e41eb83fa802f004c0088015011a00b413f81850052103425d86e10cde1284030801707ae02cc0164029802a00b4008801d1d52008608b802080471b7c6e489988043001478d88e10066232200ec02d0022005400e841f07ae00144fb401d800a275200bcdab0562094c0e185050292008c0a9834d0f8a085a00ac0050026000400a89ef003a005c21a84530dbe1b84375872b0cde19140108265005a12846dc84eb00c213b4046824912b613ec1bc8dab164d0086002801513de005c21a84530dc2361436f872b003a0324275802c803b001400a89ef002e10d422986e10cde00746dc8265005200dc0104029802602340c2800513de10d422986e1054209c40328d9d022e29a2010c005002a27bc00b843508a61b846c280e6803b005c00a800513de00e400289ef086a114c36f8013003a27446e48117132d00760028013000212cc4ec8dc9022e038200bc01500020074016801717690076002800113e227fc03f802c802b00540468013030a399200dc0051bbd0056002802f13c600544bd843108a61b84337801b0072004c00a800513c600bc4bd843108a61b84337801b011a061436f872b09d6361400080210536007413880c91cae3674013c11700b500860028028803b19bc00d80050039006e0028001004e0b9a00ac00513c6005421a84530dbe1cac00d828b07963a342bc851d005a13ac4a1801301f6054c150808d1c8209fc0c2844708f613040d380350345006e00289e3002a10d422986e10cde006c014827500260a6c7288013011a061400289e3086a114c36f829b1cae045c1de401b802a006c00289e3002a10d422986e10cde1b7c00ec013022e3724024401b800a278c21a84530dc219bc0144015800a0074016400d80420016004800501da004c046802d0226047c006801b006200ec145801511d623f4602834f081623b42c3851908e100561eb802d00622f3400980ed011a044c08f800d0076006c21884e9002a30141a7893d0132250200ac4e9002a36142ed8431126a24bc13085e90bce02640ab403b924e23bc1a78bcd127100c600d8013011a047c006802d022603b40008937131623fc602834f08162524071808900d5006e046811f001a07e4498400d8062003400d83d709d200e612d8037844a01da018c00d005a0f5c01f401b801a00b4000898b00fe0f5c4bc400d82060f5c08988f9011a004c25a8961005a004403384310036115436f8dc9128500160048005001a047c0168113006200e44b389810afa14340f8403180260234089818504fa00b40768001126e262c4ac803700820702002c0090062047c14085dd01da004c000844d011a00b40c28113096a00dc00286df00760b04052892a807725842614005802600046c0872b000a362407888ea806f004c0008937131223fc1fb8085129100c6004800d823e00b405981e1000226244ac802d022600e412d800d006223fa002c3fb000900b6046800905fd004e1b48012804f000400485e500f1008600089fa803f0024008401d800225e44728017807636e2009c0090025005621b8e0a802723e448e8011059a25aa008c0011309003605c8968800b3b9447740018026177c22680050552003400389a704ee061400080030022005c00a80170bbe001400680070552269c008801300020bfc2188943003a007c602895311be0cac47c401f8036062422a40178bbe001400680070552269c008801300020bfc10780210226005c00f86eb0c8a250c4a9802591be11a44c04021801a001c2ef80050552269c008801300020bfc4a1801d005a301424784cc803f017c78a401d8dbe360436288f8802b03bc2248703002a12b405d4017830a143c00f8058802b18b4262809503ee0bc2008c27701e607546fa8e9d028100360048016800b00241b488f9011a005c0088005180a260c22e88de800b005c0088003000a00341c78015050e259c777845b0e3d005e006893080230014006838f06d2113430884f5016e006c1bf8d03041e0042002c027001a00541b48013011a001400b8931180a377a00bc08d05fe005c0c48f14802f0e3c04682ff12620a1c36f8d810d8a260c4c08943002e07040ea89dd11bd00160468021001a007420680050d5626fa002c0051e350086006808d05fe00742068409161a153c5cf88df02d2021426c401d801a12241c7401580120da4009844d18820054009803913a900166028004802b0da4009817f004a0f82006c00d03c200840468013000200544c1808d05fe01fc1eb8972802b0aac308842504fe02f4200858f0029003600480370012044c01083d7005e25ec00e802112f6003401e8982801b00344c1801d80fe25ca006c021001a007201fc95700fe254201ec4f50119009636f8d81004900860048020807719bc1e140219302002401f8043007a008401d8045011a36542a282ff0a1e09fc113825b1e3602ac0698f1504661b84371866f0d1619040f485bf027a15e40d286ff00c2093c77c88cc808b02340108043005e25ec01d825b007e00f478d8f150156034c37082850cde1af448e84230036))) (q (ReplayFast.packedGroup 5 0x65c4b983d71301002e20c826d0032002c3378d85069217a4030819b09f62424725814280170064144800b01ea001c33c869b0e3200e40848025130a00ec38f81d704562602012c28901ea1a6c01c872f055a00dc05885fb004a24742bc8e4f128500ee0038dfb12860f1c0124039887e25aa005c0070016261430b861b1302254c01c869b020d00e6003800b130a185c4c084190c36254c0e2801904da19bc6c283490bd2066c556890880171794003800b0c4200de1eb89731ca600644a98d2f04ee00dc24282090d3211b448e4037852e1104556872f0cf202c42fd8c87123a080412b8942801717e44c1841904da001c3128981006e25cc1df897b07a6099c5e685450016117c4a1403784da394c73a80190e423614395822f1cde250a01ac11d003900ce000801080370454017400b8252006a000c001001500c60008bba805f000453a402d80022aea014c001175d009e0008b42804700045df4019803224c2010c2a91cc5007e0008b77002b0004093800b1782000400a812713ea2c5c7298bae802b0f5c00a401d800227d200dc001162d00560008015024e2efa00ac001002a006c0938bc08037006400d8127022a00041138d930e52191438c8a748037000409389f4803300040938b16802f0a2420c825f0e3203dc0348698802b0004093800a8027000400c401180022f02006c00115cd00260908007800225f2002c0011785000e5bb8001802a001400f802d000213ac39a8645043e0de2000c001000e004c0c28009000600341538011128500160048004802b00040038013001201344a9401184ee0a8c36386b116462fe2006c0010012001c009804d0035000600480011261001600288de8003002400a8011001a004c000808d005a000c0c2801d09761b7c395802100460a6c00b8e57004d008e016801d09761b7c395802109d61b8401181b312b6024c1eb8b2a804700b400e84bb0dbe1cac01084eb1691008600e802d09761b7c3958d81011a000c0008021002e2d3c36280268043007401684bb0dd6191401081b307ae00045a68255170500860008b8504aa2d3a00ec02d0862004c0468185000a0084011829b003a102c22986df0e56395c27581171325008e010802d08620014011840b08a61b7c39584eb04e5008e4ec8067139500860168431000a00044e689ff0816114c36f86eb1b02191436282551b51005e00982ff04e20e7425d400d802e004c1508011011a00b40c28271022e003425d86e11b3a008403288fc804300044c5400d8026045c0168431000a003400e840b0046114a00ec00511c5005e00a8011002e007401684bb07ae0084145841f01b6) (q (ReplayFast.packedGroup 4 0x2c0018001043e009a002c00b006a000c0f080f500290006005800f001200d4005800101ea007a000c007006a002c00181d5001e00bc1448017002200040028441020a154c2fe85791c9e06d40064011800e00cc397872b0021005e00380170065000622d8000802f19e46c080118a6a0adc13b802c8003001c019811d003a04540178675006210ec005800303c2008c00083950456005a007c115000d002e0928006801300240954001824e002c1448001005200441158d908017049c00d4007801623e408c80068017001c094800b000e254c00789850012237c0108981044e107c0ca897b077e25ca010c3db000d003e007897b0792001a007c00712a60a24005800911be003c4c08197044e082c1b68983128625cc30982fd1212303c08d85cd12c5003e00488df000e110c00581d70c2e250c09186af0af225cc305802104762474177800f0bb2260a005c0370016261401289810012237c251894304be0064220822b00562f3c2bc8e4f00d9002e00381290242254c46f800b000e006401c8025130209ec2b6805512e6250c07f83c912f5002e00589828073001c01c812912a500e60038019007600e44c1403b883a126a01cc039000d009600c80070c3a260c01289530073048400588de806f254c012c129000d002e00582891ca6) (ReplayFast.packedGroup 1 0xe049c00381150002002c08e802f003a001400c8033000600240e584390059002600580128003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22609 : (runProg 6 (evenMask 217) (s22609,get4 s22609 0) p22609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h56 h64 h76 h80 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22609 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4418,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1370,Z5209,Z1370,Z1370⟩,⟨(R u109 Z2326 109),(R Z6022 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3245⟩,⟨⟨Z289,(R Z4628 u103 103),Z289,Z289⟩,⟨(R u93 Z1536 93),Z5419,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨(R Z722 u74 74),(R Z4801 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1828,Z5605,Z1828,Z1828⟩,⟨(R Z2757 u56 56),(R Z7106 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3821⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4898 u8 8) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5750,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3009,Z4148⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1420,Z5238,Z1420,Z1420⟩,⟨(R u109 Z2360 109),Z6084,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3309⟩,⟨⟨Z320,Z4683,Z320,Z320⟩,⟨(R u93 Z1590 93),Z5462,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6580,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4824 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u45 Z1879 45),Z5652,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2807,(R Z7517 u92 92),Z2807,Z2807⟩,Z3873⟩,⟨⟨(R Z1142 u88 88),Z5089,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2159 u44 44),(R (R Z5812 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3043,Z4202⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4511,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1487 93),(R Z5260 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6366,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3333⟩,⟨⟨(R u80 Z394 80),(R (R Z4718 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5505 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6712 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3675⟩,⟨⟨Z926,(R Z4842 u8 8),Z926,Z926⟩,⟨Z1960,(R (R Z5694 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u113 Z2939 113),(R (R Z7704 u64 64) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z3989 u8 8)⟩,⟨⟨(R Z1198 u88 88),Z5126,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2270 108),(R (R Z5864 u56 56) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R (R Z3078 u44 44) u64 64),Z4250⟩⟩,⟨⟨⟨Z247,Z4551,Z247,Z247⟩,⟨(R u29 Z1504 29),(R Z5289 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2473 108),Z6432,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3417⟩,⟨⟨Z530,(R Z4765 u8 8),Z530,Z530⟩,⟨Z1765,(R (R Z5568 u56 56) u120 120),Z1765,Z1765⟩,⟨(R (R Z2676 u84 84) u120 120),(R (R Z6834 u68 68) u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3759⟩,⟨⟨(R u20 Z991 20),(R Z4869 u8 8),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1993,Z5723,Z1993,Z1993⟩,⟨Z2984,Z7770,Z2984,Z2984⟩,(R Z4032 u8 8)⟩,⟨⟨Z1307,(R (R Z5153 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u45 Z2297 45),(R (R Z5986 u68 68) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1382,(R Z5214 u103 103),Z1382,Z1382⟩,⟨(R u45 Z2331 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3259⟩,⟨⟨Z293,(R Z4641 u103 103),Z293,Z293⟩,⟨(R u29 Z1556 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6548,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4809 u8 8) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,(R (R Z5613 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2777,(R (R Z7271 u64 64) u74 74),Z2777,Z2777⟩,Z3830⟩,⟨⟨(R u93 Z1077 93),(R Z4902 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2107,(R Z5761 u103 103),Z2107,Z2107⟩,Z3021,Z4168⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4476,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1428 20),Z5244,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2364 109),Z6118,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z332,Z4692,Z332,Z332⟩,⟨(R u93 Z1594 93),Z5476,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),(R Z6599 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4828 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1894,(R (R Z5659 u56 56) u120 120),Z1894,Z1894⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7556 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3879⟩,⟨⟨Z1146,(R Z5094 u103 103),Z1146,Z1146⟩,⟨Z2189,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2189,Z2189⟩,Z3047,Z4216⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4527,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1491 93),Z5266,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6384,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩,⟨⟨(R u1 Z420 1),(R Z4751 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1723,(R (R Z5517 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z6798 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3691⟩,⟨⟨(R Z933 u84 84),(R Z4848 u8 8),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1967,(R (R Z5703 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2958,(R (R Z7722 u64 64) u92 92),Z2958,Z2958⟩,(R Z3998 u8 8)⟩,⟨⟨(R u24 (R u20 Z1206 20) 24),Z5135,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5871 u56 56) u120 120),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3083,Z4317⟩⟩,⟨⟨⟨Z265,Z4564,Z265,Z265⟩,⟨(R u29 Z1508 29),Z5296,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2478 108),(R Z6494 u92 92),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3427⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4770 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1811,(R (R Z5581 u56 56) u120 120),Z1811,Z1811⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6842 u68 68),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3763⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z4875 u8 8),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z2001,(R Z5731 u103 103),Z2001,Z2001⟩,⟨Z2989,(R Z7811 u64 64),Z2989,Z2989⟩,(R (R (R Z4036 u8 8) u56 56) u120 120)⟩,⟨⟨Z1329,(R Z5165 u103 103),Z1329,Z1329⟩,⟨(R u109 Z2313 109),(R Z5994 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3182 u64 64),Z4365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4444,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5219,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2335 45),Z6048,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3291⟩,⟨⟨Z297,(R (R Z4660 u56 56) u120 120),Z297,Z297⟩,⟨(R u29 Z1566 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6558,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩,⟨⟨(R Z776 u75 75),(R Z4813 u8 8),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1850,Z5637,Z1850,Z1850⟩,⟨(R Z2781 u120 120),(R (R Z7376 u64 64) u75 75),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3854⟩,⟨⟨(R u24 Z1096 24),Z5060,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z2122 109),Z5782,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3029,Z4180⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1472 29),Z5249,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),Z6132,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨Z347,Z4700,Z347,Z347⟩,⟨(R u80 Z1642 80),(R Z5487 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2555 113),Z6612,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1924,(R (R Z5668 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7587 u64 64) u92 92),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3883⟩,⟨⟨(R u24 Z1154 24),Z5099,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2210 u44 44),(R (R Z5847 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3051,Z4228⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4536,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1495 93),Z5275,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6406 u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3373⟩,⟨⟨Z466,(R Z4756 u8 8),Z466,Z466⟩,⟨Z1737,(R Z5534 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R (R Z6807 u68 68) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩,⟨⟨Z979,(R Z4852 u8 8),Z979,Z979⟩,⟨Z1973,(R (R Z5713 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2968,Z7735,Z2968,Z2968⟩,(R Z4004 u8 8)⟩,⟨⟨(R u29 Z1255 29),Z5141,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2279 108),(R Z5958 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u108 Z3090 108),Z4333⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4592 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1528 93),Z5301,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z6502 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4774 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1815,Z5588,Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3769⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4882 u8 8) u103 103),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z2035,Z5737,Z2035,Z2035⟩,⟨Z2993,(R Z7841 u64 64),Z2993,Z2993⟩,(R Z4046 u8 8)⟩,⟨⟨(R Z1355 u92 92),Z5177,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),(R Z6006 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3206,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4456 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5228,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2339 45),Z6066,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3297⟩,⟨⟨Z314,Z4671,Z314,Z314⟩,⟨(R u93 Z1580 93),Z5457,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z6567 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4818 u8 8) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u108 Z1858 108),(R (R Z5647 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2785,Z7496,Z2785,Z2785⟩,Z3860⟩,⟨⟨(R u24 Z1109 24),(R (R Z5069 u56 56) u120 120),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2146,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2146,Z2146⟩,Z3034,Z4196⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4498 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1483 29),Z5255,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R Z6210 u74 74),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3323⟩,⟨⟨(R Z351 u103 103),(R (R Z4714 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5498,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6658,Z2575,Z2575⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4838 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,(R Z5684 u103 103),Z1943,Z1943⟩,⟨(R u49 Z2907 49),(R Z7689 u92 92),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3918⟩,⟨⟨Z1193,Z5104,Z1193,Z1193⟩,⟨(R u108 Z2220 108),Z5852,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3061,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4540 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6416,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3385⟩,⟨⟨(R Z480 u12 12),(R (R Z4760 u8 8) u103 103),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1760,(R Z5543 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2617 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3733⟩,⟨⟨(R Z985 u84 84),(R Z4858 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1983,(R Z5717 u103 103),Z1983,Z1983⟩,⟨Z2976,(R Z7747 u64 64),Z2976,Z2976⟩,(R Z4022 u8 8)⟩,⟨⟨(R u93 Z1287 93),Z5146,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5968 u68 68) u75 75),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4340 u103 103)⟩⟩,⟨⟨⟨Z283,Z4604,Z283,Z283⟩,⟨(R u93 Z1532 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),(R Z6514 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3462⟩,⟨⟨Z689,(R (R (R Z4780 u8 8) u56 56) u120 120),Z689,Z689⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨Z2731,(R Z6872 u68 68),Z2731,Z2731⟩,Z3813⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z4888 u8 8),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z2071,Z5746,Z2071,Z2071⟩,Z2999,Z4133⟩,⟨⟨(R (R Z1359 u74 74) u92 92),(R (R Z5188 u56 56) u120 120),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2322 109),(R Z6014 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3211,(R (R Z4408 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1376,Z5210,Z1376,Z1376⟩,⟨(R u109 Z2328 109),(R Z6024 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3246⟩,⟨⟨Z290,(R (R (R Z4634 u56 56) u103 103) u120 120),Z290,Z290⟩,⟨Z1553,Z5422,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6538,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3521⟩,⟨⟨Z724,(R Z4802 u8 8),Z724,Z724⟩,⟨Z1830,Z5606,Z1830,Z1830⟩,⟨Z2768,(R Z7151 u64 64),Z2768,Z2768⟩,Z3823⟩,⟨⟨Z1065,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1065,Z1065⟩,⟨(R Z2082 u120 120),Z5751,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3011,Z4156⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1422 20),(R Z5239 u103 103),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2361 109),Z6086,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z321 u8 8),Z4684,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1591 93),Z5463,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6584,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩,⟨⟨(R u80 Z817 80),(R Z4825 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u45 Z1880 45),Z5653,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2810 u56 56),(R Z7520 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3874⟩,⟨⟨(R Z1143 u88 88),Z5090,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 Z2164 108),(R (R Z5813 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3044,Z4204⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4512,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1488 93),Z5261,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z6368,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3337⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4720 u56 56) u120 120),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5506,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6758 u68 68) u74 74),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3680⟩,⟨⟨Z927,(R (R (R Z4845 u8 8) u56 56) u120 120),Z927,Z927⟩,⟨Z1962,(R (R Z5698 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2942,(R Z7706 u92 92),Z2942,Z2942⟩,(R Z3990 u8 8)⟩,⟨⟨(R Z1199 u88 88),Z5127,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2271 108),(R (R Z5865 u56 56) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3079,Z4252⟩⟩,⟨⟨⟨Z255,Z4553,Z255,Z255⟩,⟨(R u29 Z1505 29),(R Z5290 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6434,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3418⟩,⟨⟨Z531,(R Z4766 u8 8),Z531,Z531⟩,⟨Z1770,Z5569,Z1770,Z1770⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z6838 u64 64) u68 68) u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3760⟩,⟨⟨(R u20 Z992 20),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1995,Z5724,Z1995,Z1995⟩,⟨Z2985,(R Z7775 u64 64),Z2985,Z2985⟩,(R (R (R Z4033 u8 8) u56 56) u120 120)⟩,⟨⟨Z1310,Z5158,Z1310,Z1310⟩,⟨(R u45 Z2298 45),(R (R Z5988 u68 68) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3151 93) 109),Z4357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4436,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨(R u45 Z2332 45),Z6030,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3260⟩,⟨⟨Z294,Z4651,Z294,Z294⟩,⟨(R u29 Z1557 29),Z5441,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R Z748 u16 16),(R Z4810 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1839 u44 44),Z5614,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2778,(R (R Z7291 u64 64) u74 74),Z2778,Z2778⟩,Z3843⟩,⟨⟨(R u93 Z1082 93),(R Z4903 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),(R Z5762 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3023,(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4484 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1431 20),Z5245,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2365 109),Z6120,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3315 u120 120)⟩,⟨⟨Z334,(R (R Z4694 u56 56) u120 120),Z334,Z334⟩,⟨(R u93 Z1595 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),(R Z6600 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨(R u80 Z827 80),(R Z4829 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u109 Z1905 109),Z5660,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2835 u120 120),(R Z7580 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3880⟩,⟨⟨(R Z1147 u88 88),Z5095,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2204,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2204,Z2204⟩,Z3048,Z4220⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1492 93),Z5267,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2433 u103 103),Z6386,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3352⟩,⟨⟨(R u65 Z452 65),(R Z4753 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1734,Z5525,Z1734,Z1734⟩,⟨(R u113 Z2604 113),(R Z6800 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3706⟩,⟨⟨Z934,(R Z4849 u8 8),Z934,Z934⟩,⟨Z1969,Z5705,Z1969,Z1969⟩,⟨Z2959,(R (R Z7731 u64 64) u92 92),Z2959,Z2959⟩,(R Z4000 u8 8)⟩,⟨⟨(R u24 (R u20 Z1212 20) 24),Z5136,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u108 Z2276 108),(R Z5875 u68 68),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u108 Z3084 108),Z4320⟩⟩,⟨⟨⟨Z267,(R (R Z4573 u56 56) u120 120),Z267,Z267⟩,⟨(R u29 Z1509 29),Z5297,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6496 u92 92),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3430⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4771 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1812 u103 103),(R (R Z5582 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2681,(R (R Z6847 u64 64) u68 68),Z2681,Z2681⟩,Z3764⟩,⟨⟨(R u20 Z997 20),(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2030,(R (R Z5734 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2990,(R Z7814 u64 64),Z2990,Z2990⟩,(R Z4038 u8 8)⟩,⟨⟨Z1330,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R Z5996 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3183,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4447,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1408 u92 92),Z5220,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2336 45),Z6050,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3293⟩,⟨⟨Z298,Z4663,Z298,Z298⟩,⟨(R u29 Z1567 29),Z5453,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6560,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4814 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u108 Z1852 108),(R (R Z5639 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2782 u120 120),(R (R Z7387 u64 64) u75 75),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3856⟩,⟨⟨(R u24 Z1098 24),Z5061,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2133,(R (R Z5783 u56 56) u120 120),Z2133,Z2133⟩,Z3030,Z4184⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4492,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1473 29),(R Z5250 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),Z6146,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3319⟩,⟨⟨(R Z348 u103 103),Z4708,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5490 u56 56) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2556 113),(R Z6626 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4835 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1936,Z5669,Z1936,Z1936⟩,⟨(R Z2839 u103 103),(R Z7611 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3885⟩,⟨⟨(R u24 Z1155 24),Z5100,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2211 u44 44),(R (R Z5848 u56 56) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3052,Z4232⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4537 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1496 93),Z5276,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6410,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3375⟩,⟨⟨Z476,(R Z4757 u8 8),Z476,Z476⟩,⟨Z1749,(R (R Z5538 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2614 113),(R Z6810 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩,⟨⟨Z980,(R (R (R Z4855 u8 8) u56 56) u120 120),Z980,Z980⟩,⟨Z1974,Z5714,Z1974,Z1974⟩,⟨Z2970,(R Z7740 u64 64),Z2970,Z2970⟩,(R Z4016 u8 8)⟩,⟨⟨Z1278,Z5142,Z1278,Z1278⟩,⟨(R u108 Z2282 108),(R Z5960 u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,(R u108 Z3092 108),Z4334⟩⟩,⟨⟨⟨Z276,Z4596,Z276,Z276⟩,⟨(R u93 Z1529 93),Z5302,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2491 49),(R Z6504 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4775 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1817 u103 103),Z5591,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),(R Z6857 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3771⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z2041,(R (R Z5739 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2995,(R Z7842 u64 64),Z2995,Z2995⟩,(R Z4047 u8 8)⟩,⟨⟨(R (R Z1356 u74 74) u92 92),(R (R Z5179 u56 56) u120 120),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2318 109),(R Z6008 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3207,Z4401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1414,(R (R Z5231 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2357 109),Z6070,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3300⟩,⟨⟨Z315,Z4672,Z315,Z315⟩,⟨(R u93 Z1581 93),Z5458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z6568 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨(R u80 Z811 80),(R Z4820 u8 8),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u108 Z1861 108),(R (R Z5648 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2786 u120 120),(R Z7500 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3861⟩,⟨⟨(R u24 Z1111 24),Z5070,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2156,(R (R Z5798 u56 56) u120 120),Z2156,Z2156⟩,Z3037,Z4197⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4500 u56 56) u120 120),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1484 93),Z5256,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R Z6258 u75 75),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3326⟩,⟨⟨(R Z352 u103 103),(R (R Z4715 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5499 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6660,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4839 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1945,(R (R Z5689 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2921 113),(R Z7691 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3922⟩,⟨⟨(R Z1195 u88 88),Z5108,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u108 Z2223 108),(R (R Z5853 u56 56) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3067,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4543,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1501 29),(R Z5285 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6426,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3390⟩,⟨⟨(R Z483 u12 12),(R Z4761 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1761,(R (R Z5547 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2628,(R (R Z6830 u68 68) u92 92),Z2628,Z2628⟩,Z3735⟩,⟨⟨(R Z986 u84 84),(R (R Z4860 u8 8) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1984,Z5718,Z1984,Z1984⟩,⟨Z2978,(R Z7758 u64 64),Z2978,Z2978⟩,(R Z4024 u8 8)⟩,⟨⟨(R u93 Z1292 93),Z5147,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5974 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u45 (R u29 Z3121 29) 45),Z4341⟩⟩,⟨⟨⟨Z285,(R (R Z4608 u56 56) u120 120),Z285,Z285⟩,⟨(R u93 Z1533 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2502 49),(R Z6518 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3463⟩,⟨⟨(R Z694 u16 16),(R Z4781 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨Z2734,(R (R Z6873 u64 64) u68 68),Z2734,Z2734⟩,Z3816⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5747 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3000,Z4136⟩,⟨⟨Z1360,(R (R Z5189 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R Z6016 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3234 u64 64),Z4412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4427,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2329,(R (R Z6026 u64 64) u68 68),Z2329,Z2329⟩,Z3254⟩,⟨⟨Z291,(R (R (R Z4636 u56 56) u103 103) u120 120),Z291,Z291⟩,⟨(R u29 Z1554 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6540,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3551⟩,⟨⟨Z741,(R (R Z4805 u8 8) u103 103),Z741,Z741⟩,⟨Z1831,Z5607,Z1831,Z1831⟩,⟨Z2769,(R Z7169 u64 64),Z2769,Z2769⟩,Z3824⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),Z5752,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3016,(R Z4160 u103 103)⟩⟩,⟨⟨⟨Z35,Z4469,Z35,Z35⟩,⟨(R u20 Z1424 20),Z5240,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2362 109),Z6088,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z323 u8 8),Z4688,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4826 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u45 Z1885 45),(R Z5655 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2828,(R (R Z7521 u64 64) u92 92),Z2828,Z2828⟩,Z3875⟩,⟨⟨(R Z1144 u88 88),Z5091,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 Z2176 108),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3045,Z4206⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4520,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1489 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z6378,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3339⟩,⟨⟨(R u1 Z408 1),Z4727,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5507,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R (R (R Z6768 u68 68) u75 75) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3689⟩,⟨⟨(R Z931 u84 84),(R Z4846 u8 8),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1964,Z5699,Z1964,Z1964⟩,⟨Z2946,(R Z7710 u92 92),Z2946,Z2946⟩,(R Z3994 u8 8)⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),Z5131,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5869 u56 56) u120 120),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3080,Z4314⟩⟩,⟨⟨⟨Z256,Z4556,Z256,Z256⟩,⟨(R u29 Z1506 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2476 80),Z6436,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3422⟩,⟨⟨(R Z536 u12 12),(R Z4767 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1788,(R (R Z5573 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2678 u84 84),(R Z6839 u68 68),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3761⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4873 u8 8),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1996,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1996,Z1996⟩,⟨Z2987,(R Z7786 u64 64),Z2987,Z2987⟩,(R (R (R Z4034 u8 8) u56 56) u120 120)⟩,⟨⟨Z1321,(R (R Z5161 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u45 Z2302 45),(R Z5990 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3158,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4440 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1401,Z5216,Z1401,Z1401⟩,⟨(R u45 Z2333 45),Z6032,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3261⟩,⟨⟨Z295,Z4652,Z295,Z295⟩,⟨(R u29 Z1564 29),Z5443,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6554,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨Z750,(R Z4811 u8 8),Z750,Z750⟩,⟨(R u108 Z1846 108),(R (R Z5621 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2779,(R (R Z7347 u75 75) u92 92),Z2779,Z2779⟩,Z3848⟩,⟨⟨(R u93 Z1083 93),Z5058,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3025,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4487,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1469 29),Z5246,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2381,(R Z6126 u92 92),Z2381,Z2381⟩,(R Z3316 u120 120)⟩,⟨⟨Z340,(R (R Z4695 u56 56) u120 120),Z340,Z340⟩,⟨Z1606,Z5480,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6606,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4830 u8 8) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),Z5661,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7582 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3881⟩,⟨⟨Z1148,Z5096,Z1148,Z1148⟩,⟨Z2205,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2205,Z2205⟩,Z3049,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4529,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1493 93),Z5272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6397 u64 64),Z2435,Z2435⟩,Z3353⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4754 u8 8),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1735,(R (R Z5528 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z6801 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨Z936,(R Z4850 u8 8),Z936,Z936⟩,⟨Z1971,Z5706,Z1971,Z1971⟩,⟨Z2962,(R (R Z7732 u64 64) u92 92),Z2962,Z2962⟩,(R Z4001 u8 8)⟩,⟨⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5137,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5919,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R u108 Z3086 108),Z4324⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4576 u56 56) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1510 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6498 u92 92),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4772 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1813 u103 103),Z5584,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6848 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3765⟩,⟨⟨(R u20 Z998 20),(R (R Z4880 u8 8) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2031,Z5735,Z2031,Z2031⟩,⟨Z2991,(R Z7816 u64 64),Z2991,Z2991⟩,(R Z4040 u8 8)⟩,⟨⟨Z1342,(R (R Z5174 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u109 Z2315 109),(R Z5998 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3195,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4448,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5221,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2337 45),(R Z6058 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩,⟨⟨Z299,Z4664,Z299,Z299⟩,⟨(R u29 Z1568 29),Z5455,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R Z6565 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4815 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u108 Z1855 108),Z5640,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2783 u120 120),(R Z7490 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3857⟩,⟨⟨(R u24 Z1107 24),Z5062,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2136,(R (R Z5784 u56 56) u120 120),Z2136,Z2136⟩,Z3031,Z4188⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1475 29),Z5251,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),Z6154,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩,⟨⟨(R Z349 u103 103),(R (R Z4711 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1659,Z5493,Z1659,Z1659⟩,⟨(R u113 Z2557 113),(R Z6628 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4836 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,Z5671,Z1937,Z1937⟩,⟨Z2893,(R Z7622 u64 64),Z2893,Z2893⟩,Z3886⟩,⟨⟨(R u24 Z1158 24),Z5101,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2212 u44 44),(R (R Z5849 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3054,Z4236⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4538 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1497 93),(R Z5277 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6412,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3378⟩,⟨⟨Z477,(R Z4758 u8 8),Z477,Z477⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R Z6812 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩,⟨⟨Z981,(R Z4856 u8 8),Z981,Z981⟩,⟨Z1975,Z5715,Z1975,Z1975⟩,⟨Z2971,Z7742,Z2971,Z2971⟩,(R (R Z4017 u8 8) u103 103)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5962 u68 68) u74 74),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u108 Z3095 108),Z4336⟩⟩,⟨⟨⟨Z277,Z4600,Z277,Z277⟩,⟨(R u93 Z1530 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2493 49),(R Z6510 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3458⟩,⟨⟨Z671,(R (R Z4776 u8 8) u103 103),Z671,Z671⟩,⟨Z1818,(R (R Z5594 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z4886 u8 8),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5740,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2996,(R Z7852 u64 64),Z2996,Z2996⟩,Z4124⟩,⟨⟨(R (R Z1357 u74 74) u92 92),(R (R Z5183 u56 56) u120 120),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2320 109),(R Z6010 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3208,(R (R Z4405 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4461,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1417,Z5234,Z1417,Z1417⟩,⟨(R u109 Z2358 109),Z6078,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3302⟩,⟨⟨Z317,Z4676,Z317,Z317⟩,⟨(R u93 Z1582 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6572,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3618⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R Z1867 u68 68),(R (R Z5649 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2787,(R Z7514 u92 92),Z2787,Z2787⟩,Z3866⟩,⟨⟨Z1127,Z5071,Z1127,Z1127⟩,⟨(R Z2157 u44 44),(R (R Z5807 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3038,Z4198⟩⟩,⟨⟨⟨Z88,Z4504,Z88,Z88⟩,⟨(R u93 Z1485 93),Z5257,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2396 45),Z6350,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3327⟩,⟨⟨(R u80 Z381 80),(R (R Z4716 u56 56) u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5503 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6670 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3665⟩,⟨⟨Z883,(R Z4840 u8 8),Z883,Z883⟩,⟨Z1946,Z5690,Z1946,Z1946⟩,⟨(R u113 Z2927 113),(R Z7697 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z3978 u8 8)⟩,⟨⟨(R Z1196 u88 88),(R (R Z5111 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2241 u75 75),Z5861,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R (R Z3073 u44 44) u64 64),Z4244⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4545,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1502 29),(R Z5286 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2470 80),Z6428,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3412⟩,⟨⟨Z524,(R Z4763 u8 8),Z524,Z524⟩,⟨Z1762,(R Z5559 u103 103),Z1762,Z1762⟩,⟨(R u20 Z2648 20),(R (R Z6831 u68 68) u92 92),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3756⟩,⟨⟨Z988,(R (R (R Z4864 u8 8) u56 56) u120 120),Z988,Z988⟩,⟨Z1987,(R (R Z5721 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2979,(R Z7767 u64 64),Z2979,Z2979⟩,(R Z4028 u8 8)⟩,⟨⟨(R u93 Z1293 93),Z5148,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5978 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R u109 (R u93 Z3141 93) 109),Z4344⟩⟩,⟨⟨⟨Z287,Z4612,Z287,Z287⟩,⟨(R u93 Z1534 93),Z5310,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R Z6531 u64 64) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨(R Z695 u16 16),(R Z4782 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨Z2752,(R (R Z6882 u64 64) u68 68),Z2752,Z2752⟩,Z3817⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R (R Z4894 u8 8) u56 56) u120 120),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z2078 u103 103),(R (R Z5748 u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3005,Z4140⟩,⟨⟨Z1363,Z5191,Z1363,Z1363⟩,⟨(R u109 Z2324 109),(R Z6018 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3235 u64 64),Z4413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4428,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨(R u45 Z2330 45),(R (R Z6027 u64 64) u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨Z292,(R Z4640 u103 103),Z292,Z292⟩,⟨(R u29 Z1555 29),Z5432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6546,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3555⟩,⟨⟨(R Z746 u16 16),(R Z4806 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨Z2770,(R (R Z7256 u64 64) u74 74),Z2770,Z2770⟩,Z3825⟩,⟨⟨(R u93 Z1076 93),(R Z4901 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2090 45),(R (R Z5757 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3018,Z4164⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4471,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1426,(R (R Z5243 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u109 Z2363 109),Z6094,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3313⟩,⟨⟨Z329,Z4691,Z329,Z329⟩,⟨(R u93 Z1593 93),(R Z5473 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),(R Z6598 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4827 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u45 Z1886 45),Z5656,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2831,(R Z7538 u64 64),Z2831,Z2831⟩,Z3878⟩,⟨⟨(R Z1145 u88 88),Z5093,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2187 u74 74),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3046,Z4208⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4521 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1490 93),Z5265,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3341⟩,⟨⟨(R u1 Z414 1),Z4728,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R (R Z6795 u68 68) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3690⟩,⟨⟨(R Z932 u84 84),(R Z4847 u8 8),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1966,(R (R Z5702 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2952,(R (R Z7711 u64 64) u92 92),Z2952,Z2952⟩,(R Z3996 u8 8)⟩,⟨⟨(R u24 Z1203 24),(R (R Z5134 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2274 108),(R (R Z5870 u56 56) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3081 108),Z4316⟩⟩,⟨⟨⟨Z264,(R Z4560 u103 103),Z264,Z264⟩,⟨(R u29 Z1507 29),Z5295,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2477 80),(R Z6445 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3424⟩,⟨⟨Z618,(R Z4769 u8 8),Z618,Z618⟩,⟨Z1789,(R (R Z5577 u56 56) u120 120),Z1789,Z1789⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6840 u68 68),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3762⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z4874 u8 8),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1999,(R Z5730 u103 103),Z1999,Z1999⟩,⟨Z2988,(R Z7807 u64 64),Z2988,Z2988⟩,(R (R (R Z4035 u8 8) u56 56) u120 120)⟩,⟨⟨Z1323,Z5163,Z1323,Z1323⟩,⟨(R u45 Z2312 45),(R Z5992 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3181 u64 64),Z4361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1404,(R (R Z5218 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u45 Z2334 45),Z6046,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩,⟨⟨Z296,Z4656,Z296,Z296⟩,⟨(R u29 Z1565 29),(R Z5446 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨(R u80 Z758 80),(R Z4812 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u108 Z1849 108),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2780,(R (R Z7361 u64 64) u75 75),Z2780,Z2780⟩,Z3852⟩,⟨⟨Z1095,Z5059,Z1095,Z1095⟩,⟨(R u109 Z2121 109),Z5781,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3026,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1471 29),Z5247,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,Z6130,Z2382,Z2382⟩,Z3317⟩,⟨⟨Z343,(R (R Z4696 u56 56) u120 120),Z343,Z343⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5484 u56 56) u103 103) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6608,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4831 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1920 u103 103),Z5662,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7583 u92 92),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3882⟩,⟨⟨(R u24 Z1149 24),(R (R Z5098 u56 56) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2209,(R (R Z5843 u56 56) u120 120),Z2209,Z2209⟩,Z3050,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4531,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1494 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6399 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3372⟩,⟨⟨Z465,(R Z4755 u8 8),Z465,Z465⟩,⟨Z1736,Z5532,Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3710⟩,⟨⟨Z962,(R (R Z4851 u8 8) u103 103),Z962,Z962⟩,⟨Z1972,Z5707,Z1972,Z1972⟩,⟨Z2965,Z7733,Z2965,Z2965⟩,(R Z4002 u8 8)⟩,⟨⟨Z1254,(R Z5140 u103 103),Z1254,Z1254⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5954 u68 68),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3089,Z4328⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4580,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1527 93),Z5300,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2481 80),(R Z6500 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4773 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1814 u103 103),Z5587,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2687 49),(R Z6850 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3767⟩,⟨⟨(R u20 Z999 20),(R (R Z4881 u8 8) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2032,Z5736,Z2032,Z2032⟩,⟨Z2992,(R Z7817 u64 64),Z2992,Z2992⟩,(R Z4042 u8 8)⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z5176,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2316 109),(R Z6000 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3205,Z4373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5224,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2338 45),Z6062,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3296⟩,⟨⟨Z300,Z4668,Z300,Z300⟩,⟨(R u29 Z1569 29),(R Z5456 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R Z6566 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4816 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1856,(R (R Z5643 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2784 u120 120),Z7495,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3859⟩,⟨⟨(R u24 Z1108 24),Z5066,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2145,(R (R Z5785 u56 56) u120 120),Z2145,Z2145⟩,Z3032,Z4194⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4497 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1476 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6156,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3321⟩,⟨⟨(R Z350 u103 103),(R (R Z4712 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4837 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,Z5677,Z1940,Z1940⟩,⟨(R u49 Z2895 49),(R Z7629 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3914⟩,⟨⟨Z1167,Z5103,Z1167,Z1167⟩,⟨(R u108 Z2217 108),Z5851,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3056,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4539 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1498 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6414,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3384⟩,⟨⟨Z478,(R Z4759 u8 8),Z478,Z478⟩,⟨Z1759,Z5541,Z1759,Z1759⟩,⟨(R u113 Z2616 113),(R Z6813 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3724⟩,⟨⟨(R Z984 u84 84),(R Z4857 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1976,Z5716,Z1976,Z1976⟩,⟨Z2973,Z7745,Z2973,Z2973⟩,(R (R Z4020 u8 8) u103 103)⟩,⟨⟨(R u93 Z1286 93),Z5145,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5966 u68 68) u75 75),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R Z3100 u92 92),(R Z4338 u103 103)⟩⟩,⟨⟨⟨Z281,Z4602,Z281,Z281⟩,⟨(R u93 Z1531 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R Z6512 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3460⟩,⟨⟨Z688,(R Z4777 u8 8),Z688,Z688⟩,⟨Z1819,Z5595,Z1819,Z1819⟩,⟨(R u113 Z2719 113),(R Z6871 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3810⟩,⟨⟨(R u20 Z1003 20),(R Z4887 u8 8),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2069,(R (R Z5743 u56 56) u120 120),Z2069,Z2069⟩,Z2998,Z4132⟩,⟨⟨(R Z1358 u74 74),(R (R Z5187 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2321 109),(R Z6012 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3209,(R (R Z4406 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1418 20),Z5235,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2359 109),Z6082,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3303⟩,⟨⟨Z318,(R (R Z4680 u56 56) u120 120),Z318,Z318⟩,⟨(R u93 Z1583 93),Z5461,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z6578,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4823 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u45 Z1873 45),Z5651,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2802,(R Z7516 u92 92),Z2802,Z2802⟩,Z3868⟩,⟨⟨Z1140,Z5072,Z1140,Z1140⟩,⟨(R Z2158 u44 44),(R (R Z5811 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3042,Z4200⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4508,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1486 93),Z5259,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),(R Z6358 u92 92),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3331⟩,⟨⟨(R u80 Z388 80),(R (R Z4717 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5504 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3672⟩,⟨⟨(R u20 Z894 20),(R (R Z4841 u8 8) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1956,Z5691,Z1956,Z1956⟩,⟨(R u113 Z2934 113),(R Z7699 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z3984 u8 8)⟩,⟨⟨(R Z1197 u88 88),(R (R Z5123 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u108 Z2269 108),(R (R Z5863 u56 56) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3075 u44 44) u64 64),Z4248⟩⟩,⟨⟨⟨Z244,Z4549,Z244,Z244⟩,⟨(R u29 Z1503 29),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2471 80),Z6430,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3413⟩,⟨⟨Z525,(R (R (R Z4764 u8 8) u56 56) u120 120),Z525,Z525⟩,⟨Z1763,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1763,Z1763⟩,⟨(R Z2675 u120 120),(R (R Z6833 u68 68) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3758⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4866 u8 8),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1990,Z5722,Z1990,Z1990⟩,⟨Z2983,(R Z7768 u64 64),Z2983,Z2983⟩,(R Z4030 u8 8)⟩,⟨⟨Z1304,Z5152,Z1304,Z1304⟩,⟨(R u108 Z2289 108),(R Z5980 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,(R Z4624 u103 103),Z288,Z288⟩,⟨(R u93 Z1535 93),Z5312,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩,⟨⟨(R u80 Z712 80),(R Z4783 u8 8),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1825,(R (R Z5604 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2754,Z6946,Z2754,Z2754⟩,Z3818⟩,⟨⟨(R u20 Z1009 20),(R Z4896 u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5749 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3006,Z4144⟩,⟨⟨Z1368,Z5192,Z1368,Z1368⟩,⟨(R u109 Z2325 109),(R Z6020 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3242,Z4416⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22609 ok22609)
