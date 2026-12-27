import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s33429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 57349) (lf 57349)) (node (lf 97318121808009) (lf 963886879429279828) (lf 97318121808009) (lf 97318121808009)) (node (lf 5839052807) (lf 9298077843139431333934) (lf 5839052807) (lf 5839052807)) (node (lf 16443613413) (lf 891803990382395424) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294115631236) (lf 3178857) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16040468655) (lf 7896026197850478526480) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323589) (lf 9298113881832055013440) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 1153022670682914852) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 878300893584719896) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7527136356769936703512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 8707601867903835865096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 8707908139066776682552) (lf 16577880279) (lf 16577880279))) (node (node (lf 1335331) (lf 864790088797028387) (lf 1335331) (lf 1335331)) (node (lf 8389140541) (lf 7822203208151649861676) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 9076861010750892507148) (lf 6241820749) (lf 6241820749)) (lf 3285391))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 7181033515) (lf 6198790635077291409424) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 7822284277342989189172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 891813885987192864) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3277173) (lf 42334217707533) (lf 42334217707533)) (node (lf 864788446912544936) (lf 8265060158517142978576) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12322920488879407054918) (lf 9298122900026426048596) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449944145) (lf 1044931881714122790) (lf 7449944145) (lf 7449944145))) (node (node (lf 810731505810817156) (lf 1008895936929988632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813337) (lf 9298122867041077215256) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 8560117987306438590472) (lf 1761367) (lf 1761367)) (node (lf 2023609) (lf 9003056051943247773766) (lf 2023609) (lf 2023609))) (node (node (lf 125905692598437) (lf 864791188510081078) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 7674584206371291693076) (lf 1843297) (lf 1843297)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 7895963147455695224848) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638012101) (lf 9298167918430513791028) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 1071965570347876384) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 6420241640352802766872) (lf 1482805) (lf 1482805)) (node (lf 663569) (lf 140750776918086) (lf 663569) (lf 663569)) (node (lf 68727329415253) (lf 936849889374634040) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 18143619751945) (lf 954870334661230632) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639145) (lf 7527082322370501181480) (lf 12416639145) (lf 12416639145)) (node (lf 15101255881) (lf 9003056017858387312648) (lf 15101255881) (lf 15101255881)) (lf 14020088513050675347516)) (node (node (lf 88859811120685952419553314) (lf 918839882200645667) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441906352) (lf 9298113870836938735660) (lf 140750441906352) (lf 140750441906352)) (node (lf 548899) (lf 8707691946493453205524) (lf 548899) (lf 548899)) (lf 3490077))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 7527055287578597376016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 8265096208204882935862) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 140753863868448) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 878307490117713936) (lf 11879456909) (lf 11879456909)) (node (lf 134702322573477) (lf 8264925054926368129048) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 747672307484590088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547861) (lf 140753059053672) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214764557) (lf 954870334929666092) (lf 2214764557) (lf 2214764557)) (node (lf 1007677) (lf 8265042157312772997160) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 8707601870102859120652) (lf 761931) (lf 761931)) (lf 2015470)) (node (node (lf 57728185999399) (lf 1135014321366990912) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 8264961095818015064110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 9003056024455457079316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440941)))) (node (node (node (node (lf 548875) (lf 3506491) (lf 548875) (lf 548875)) (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 117661167575234) (lf 8265105211006091182126) (lf 117661167575234) (lf 117661167575234)) (node (lf 16443547813) (lf 1107976775717404704) (lf 16443547813) (lf 16443547813))) (node (node (lf 1197998185629450251) (lf 3342697) (lf 1197998185629450251) (lf 1197998185629450251)) (node (lf 1071953480082866342) (lf 7527136352371890192400) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 121509793800333) (lf 7822338331533634011208) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 8781587017975575740452) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1677893637) (lf 864774695835664408) (lf 1677893637) (lf 1677893637)) (node (lf 101717107957927) (lf 9298023787849274884120) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 8560036922513145774088) (lf 16443416787) (lf 16443416787)) (node (lf 2023607) (lf 1153051259327840312) (lf 2023607) (lf 2023607))) (node (node (lf 417827) (lf 918833285130903604) (lf 417827) (lf 417827)) (node (lf 499757) (lf 6715425585324827770924) (lf 499757) (lf 499757)) (node (lf 761933) (lf 96766955618324) (lf 761933) (lf 761933)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 6715299469142098378768) (lf 15772000427) (lf 15772000427)) (node (lf 12101424440460528091144) (lf 7822320306140008218676) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911047) (lf 1098979471933243424) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446778294416) (lf 9298113855443775946768) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1504262754990161990) (lf 936825696562053132) (lf 1504262754990161990) (lf 1504262754990161990)) (node (lf 202317522370640) (lf 8560118003799113007142) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 954862087049461892) (lf 1134990677303123992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542185) (lf 7379472340983537303592) (lf 35737953542185) (lf 35737953542185)) (node (lf 1540295950055694406) (lf 7674728314962298044424) (lf 1540295950055694406) (lf 1540295950055694406)) (node (lf 2007273) (lf 9003056057440805912656) (lf 2007273) (lf 2007273))) (node (node (lf 125906229502117) (lf 954863187500105782) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 7822284272944942678060) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600452128) (lf 792724803814735892) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490065))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 6641602564839673528336) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 8265006136212335362102) (lf 14027399305) (lf 14027399305)) (node (lf 7315742763) (lf 1044949469739221024) (lf 7315742763) (lf 7315742763))) (node (node (lf 1433745) (lf 734170311808974864) (lf 1433745) (lf 1433745)) (node (lf 64324987412517) (lf 7527046284777389129752) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 666607513789169672) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 1044942877501489220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330428900450345582600) (lf 1134999476013858856) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953526453) (lf 9297969753449839362088) (lf 12953526453) (lf 12953526453)) (node (lf 1761433) (lf 1153052355618258952) (lf 1761433) (lf 1761433)) (lf 141304224719085)) (node (node (lf 127005338443943) (lf 954868679756505152) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 6715425586424339398702) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7305793440084505690132) (lf 1990885) (lf 1990885)) (lf 3227941))) (node (node (node (lf 79791760605869320014209028) (lf 3408225) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8707709976289488437388) (lf 9297942718657935556624) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 9298167919530025418806) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 7674593222366639472676) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14027202705) (lf 954870333050617872) (lf 14027202705) (lf 14027202705)) (node (lf 134702859460773) (lf 7379508360984463310872) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 891787497707929608) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 7305793459875714990136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1279072875734892556) (lf 1008913530458210348) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 417835) (lf 9298077839840896450600) (lf 417835) (lf 417835)) (node (lf 680011) (lf 936845488912203788) (lf 680011) (lf 680011)) (lf 2105569)) (node (node (lf 57727112224777) (lf 963880284506996808) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 7822284274044454305838) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1153055654958497812) (lf 7047258181) (lf 7047258181)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 1008923970718318659) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 7379517383576880857140) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 108863462883360) (lf 7449944167) (lf 7449944167))) (node (node (lf 1663115) (lf 3408241) (lf 1663115) (lf 1663115)) (node (lf 106114751783081) (lf 9298023783451228373008) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707800064226900869260) (lf 9298122893429356281928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 8707908128071660404772) (lf 7449927727) (lf 7449927727))) (node (node (lf 3556941829) (lf 918817891968114712) (lf 3556941829) (lf 3556941829)) (node (lf 16577405111) (lf 7822338305145354944536) (lf 16577405111) (lf 16577405111)) (node (lf 14832804037) (lf 882802293115224072) (lf 14832804037) (lf 14832804037)) (node (lf 16577896681) (lf 8560226106682844512324) (lf 16577896681) (lf 16577896681))) (node (node (lf 1466531) (lf 963869282075697204) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 7822230229749414133804) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 936830091722489876) (lf 16980386013) (lf 16980386013)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 7822104113566684741648) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 7822338320538517733428) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 936856480001851424) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 7717969971) (lf 6346436649659320827928) (lf 7717969971) (lf 7717969971)) (node (lf 6510223437) (lf 17180876832) (lf 6510223437) (lf 6510223437)) (node (lf 7852679219) (lf 8781587019075087368230) (lf 7852679219) (lf 7852679219))) (node (node (lf 1499289) (lf 783718705078321192) (lf 1499289) (lf 1499289)) (node (lf 11511056563710617518104) (lf 9297933724652820332584) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16577650887) (lf 8560181037701221892104) (lf 16577650887) (lf 16577650887)) (node (lf 2105529) (lf 1153051260938453072) (lf 2105529) (lf 2105529))) (node (node (lf 8412490009117514285188) (lf 1008906383028650038) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187618913452064) (lf 7527172396562072010796) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 17248821469) (lf 828759098391986196) (lf 17248821469) (lf 17248821469)) (lf 3424531))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577765) (lf 7822194185559232315408) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 7896107283534492270646) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 140751447654432) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143082815497) (lf 774708755769425936) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325255864341) (lf 9297933715856727310360) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 7231790284410349322248) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434676543674628493180980) (lf 1071965574777389126) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416393365) (lf 819749701120606252) (lf 12416393365) (lf 12416393365)) (node (lf 106115288604825) (lf 9297978760649094119464) (lf 106115288604825) (lf 106115288604825)) (node (lf 1745097) (lf 1153002877862707212) (lf 1745097) (lf 1745097)) (lf 1153060609204125884)) (node (node (lf 1035923583082487970) (lf 963877535526600768) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1630403) (lf 7822230230848925761582) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 7674737328758622568468) (lf 1990887) (lf 1990887)) (lf 3162407))) (node (node (node (lf 92919001325701) (lf 3514795) (lf 92919001325701) (lf 92919001325701)) (node (lf 11142328850567594852390) (lf 7527082309176361648144) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 8265042170506912530496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 828759099465728036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936845489248239752) (lf 1008913528579162128) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857885867424759956) (lf 9297969744653746339864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 1098953083653980168) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 7674737348549831868472) (lf 2023543) (lf 2023543))) (node (node (lf 6509830169) (lf 864786796906020910) (lf 6509830169) (lf 6509830169)) (node (lf 1548467) (lf 8265105207707556298792) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 7305793435686459179020) (lf 1810635) (lf 1810635)) (lf 17249050817)) (node (node (lf 92919941079177) (lf 1135017065582231619) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 7527172397661583638574) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 891802890870751264) (lf 7315693605) (lf 7315693605)) (lf 3506479)))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034107016) (lf 1135030259721961507) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874311) (lf 8264961099116549947444) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 134152230699040) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489035) (lf 3539313) (lf 5167489035) (lf 5167489035)) (node (lf 97318390276241) (lf 8265042144118633463824) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449747531) (lf 8265105227498765598796) (lf 7449747531) (lf 7449747531)) (node (lf 16040911023) (lf 1153052357497307172) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 963853888912646168) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986675685277862) (lf 7896161310237346398232) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14295802005) (lf 140749300629512) (lf 14295802005) (lf 14295802005)) (node (lf 2105591) (lf 9076861041537218084932) (lf 2105591) (lf 2105591))) (node (node (lf 88255274414891845003001860) (lf 1008913530995081268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 7084369473998944649260) (lf 16980091053) (lf 16980091053)) (node (lf 1135030266232471756) (lf 1107966880112705556) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 6641584550441164013584) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13490512009) (lf 7896161325630509187124) (lf 13490512009) (lf 13490512009)) (node (lf 7047028777) (lf 140750642249760) (lf 7047028777) (lf 7047028777))) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 7527028270378879615000) (lf 12282388627) (lf 12282388627)) (node (lf 663625) (lf 107763951689796) (lf 663625) (lf 663625)) (node (lf 16577880275) (lf 9076861025044543668262) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761427) (lf 900812295390167080) (lf 1761427) (lf 1761427)) (node (lf 106115288719529) (lf 7895990182247599030312) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577650887) (lf 9002947931467330224136) (lf 16577650887) (lf 16577650887)) (node (lf 1007731) (lf 1153052362329145452) (lf 1007731) (lf 1007731))) (node (node (lf 30239724216359) (lf 1135007169977540662) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 8265060173910305767468) (lf 141300197695665) (lf 141300197695665)) (node (lf 942183) (lf 7231952420594004721684) (lf 942183) (lf 942183)) (lf 3375389))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 40133315338247) (lf 40133315338247)) (node (lf 103915460010125) (lf 6641611572038928285712) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 7896125297933001785398) (lf 15772262603) (lf 15772262603)) (node (lf 8389501035) (lf 1108015258624950304) (lf 8389501035) (lf 8389501035))) (node (node (lf 1225023081257508876) (lf 810737552788455440) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 93091568025198314593337364) (lf 7379481339386699038744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 8707529810309797806088) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 1044949474571255888) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1515673) (lf 900814488306475052) (lf 1515673) (lf 1515673)) (node (lf 7084382990303170461848) (lf 8265006128515753967656) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1646745) (lf 936825693675978764) (lf 1646745) (lf 1646745)) (lf 17181884654)) (node (node (lf 31338833174565) (lf 1008913531800387648) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 7084369475098456277038) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 1153030366190682132) (lf 1925315) (lf 1925315)) (lf 3162411))) (node (node (node (lf 110512261177481) (lf 3228003) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524510375) (lf 9297969740255699828752) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 8265060184905422045248) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 140749300858916) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 878294296514854936) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7896026202248525037592) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 792723703497785352) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684411689229664310) (lf 8560226100085774745656) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 35736342700049) (lf 1135002774548742190) (lf 35736342700049) (lf 35736342700049)) (node (lf 1548349) (lf 6715398563727063498796) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 8707800028486463782924) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 128104984289447) (lf 963882476215304259) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 9298059828740921819182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 140748494503968) (lf 15906709733) (lf 15906709733)) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 128104984289445) (lf 963886874261880899) (lf 128104984289445) (lf 128104984289445)) (node (lf 6912794631) (lf 7896161322331974303790) (lf 6912794631) (lf 6912794631)) (node (lf 15906676933) (lf 936839987327189024) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502148) (lf 3211625) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11745452199) (lf 8264961079325340647440) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 8265105220901695832128) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 7674728330355460833316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677893651) (lf 819744752580083736) (lf 1677893651) (lf 1677893651)) (node (lf 11437512784544570728498) (lf 7822284261949826400280) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 12544308434414017740820) (lf 1153011673687425032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880247) (lf 1153049060304551992) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 7895990184446622285868) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1153051256375050252) (lf 8389369941) (lf 8389369941)) (lf 3293443))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 6346364587667236257808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 7896071253637961613364) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 936849882931986464) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020005381) (lf 3309941) (lf 3020005381) (lf 3020005381)) (node (lf 797232803100295312) (lf 9298077826646756917264) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1504253957957566534) (lf 9298167936022699835476) (lf 1504253957957566534) (lf 1504253957957566534)) (node (lf 7315726417) (lf 1062946280223637542) (lf 7315726417) (lf 7315726417))) (node (node (lf 954846693886673028) (lf 1008889885857701912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558569) (lf 9298167903037351002136) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104422856248672326) (lf 8707691939896383438856) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985321) (lf 1153049061244076102) (lf 17248985321) (lf 17248985321))) (node (node (lf 99517145063557) (lf 900819985864507427) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 9297978762848117375020) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 8781388850795878055956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377))) (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 8264898028930557345808) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490495625) (lf 7379562420672666271798) (lf 13490495625) (lf 13490495625)) (node (lf 15638241449) (lf 1098987168514752544) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579237) (lf 6641602569237720039448) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 1108015258960576620) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415221) (lf 1044936280431722552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31338296188949) (lf 963862690173468712) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416639129) (lf 7822230227550390878248) (lf 12416639129) (lf 12416639129)) (node (lf 1843415) (lf 1153049057083326472) (lf 1843415) (lf 1843415)) (lf 14020088513050675216444)) (node (node (lf 88859811084653856798556166) (lf 918839882200670272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441873584) (lf 8265105209906579554348) (lf 140750441873584) (lf 140750441873584)) (node (lf 106994141370981130044981282) (lf 8781478922788425629716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845))) (node (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 7822203192758487072784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 9298113876334496874550) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 140753998102560) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 900799095143686160) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 9297942723055982067736) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 96766150311944) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 1108015262517346412) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279055281669701644) (lf 1008900880973791267) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 516147) (lf 9298059825442386935848) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 792724803277864972) (lf 1007709) (lf 1007709)) (lf 2105597)) (node (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 9297978763947629002798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 9003074038853966594068) (lf 1876069) (lf 1876069)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 1135023665269669972) (lf 128104984289417) (lf 128104984289417)) (node (lf 126457260597442) (lf 9298122879135705120814) (lf 126457260597442) (lf 126457260597442)) (node (lf 15369543845) (lf 140748628738080) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155211) (lf 3244397) (lf 1155211) (lf 1155211)) (node (lf 97318524526761) (lf 7822284257551779889168) (lf 97318524526761) (lf 97318524526761)) (node (lf 130305886822541) (lf 8265060189303468556360) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 9002947946860493013028) (lf 1957999) (lf 1957999))) (node (node (lf 3556974613) (lf 878307490654584856) (lf 3556974613) (lf 3556974613)) (node (lf 12416639155) (lf 7822320290746845429784) (lf 12416639155) (lf 12416639155)) (node (lf 14295916693) (lf 8707610875103090622472) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 7674737355146901635140) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 954862087988478004) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 7084360466799689891884) (lf 8389107757) (lf 8389107757)) (node (lf 1024093) (lf 828743699054985236) (lf 1024093) (lf 1024093)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 7084234350616960499728) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 7896107282434980642868) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1107986671322202144) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 3277175) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 8265105194513416765456) (lf 1466419) (lf 1466419)) (node (lf 1504262754990112838) (lf 140747421474836) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 202317522337872) (lf 8707691956389057855526) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 954862087250813060) (lf 1135014318682636312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953542169) (lf 7527046293573482151976) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856248672326) (lf 8560172030501967134728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007225) (lf 9076843033735778336848) (lf 2007225) (lf 2007225))) (node (node (lf 125905692565637) (lf 954863182198366262) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568160) (lf 7896071249239915102252) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585320401457250336) (lf 7231871355800711905300) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 7084324422609508073488) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 9298023804341949300790) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1062963868517138464) (lf 16040960235) (lf 16040960235))) (node (node (lf 1433739) (lf 878285499884830736) (lf 1433739) (lf 1433739)) (node (lf 64324987412501) (lf 7822194189957278826520) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 6051198663690790535176) (lf 6510223433) (lf 6510223433)) (node (lf 64328208916533) (lf 140750643134532) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1261038684137005076) (lf 1135014319756378152) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 101716973658265) (lf 7527091329569755938856) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101239497) (lf 666609712812425228) (lf 15101239497) (lf 15101239497)) (lf 141304224653501)) (node (node (lf 127005875314855) (lf 954870336271843392) (lf 127005875314855) (lf 127005875314855)) (node (lf 614467) (lf 7084360467899201519662) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 7674728321559367811092) (lf 1876163) (lf 1876163)) (lf 3260709))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 6715425569931664982032) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 7527172407557188288576) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 8560036937906308562980) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316510998665) (lf 963849490866397200) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 7527082313574408159256) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 936823494652723208) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 7674728341350577111096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279072875734794252) (lf 1135001675037114412) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1007667) (lf 7896161319033439420456) (lf 1007667) (lf 1007667)) (node (lf 1007699) (lf 140749300662284) (lf 1007699) (lf 1007699)) (lf 2105537)) (node (node (lf 57728185999369) (lf 1008916278633300040) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 7896071250339426730030) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 747687700647411744) (lf 7047258149) (lf 7047258149)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 1008923977362178134) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 7527091336166825705524) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 114361021104160) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 97318524493969) (lf 7527172381168909221904) (lf 97318524493969) (lf 97318524493969)) (node (lf 8707854109071898132620) (lf 9298167929425630068808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909359) (lf 1153049058962374692) (lf 909359) (lf 909359))) (node (node (lf 5704425477) (lf 918841536568459288) (lf 5704425477) (lf 5704425477)) (node (lf 12282388647) (lf 7896125281440327368728) (lf 12282388647) (lf 12282388647)) (node (lf 16443482325) (lf 891809492369981448) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 1153035866970128452) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1008905279020367907) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 7896017206044386557996) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 1044916484389994516) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 7895891089861657165840) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399367) (lf 7896125296833490157620) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1044942872669356064) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 6420223625954293252120) (lf 12282405043) (lf 12282405043)) (node (lf 663629) (lf 936838890701586468) (lf 663629) (lf 663629)) (node (lf 16577896691) (lf 1153035864956862502) (lf 16577896691) (lf 16577896691))) (node (node (lf 1761433) (lf 810740302842593320) (lf 1761433) (lf 1761433)) (node (lf 106115288719541) (lf 6715398561528040243240) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761479) (lf 1153030365385375752) (lf 1761479) (lf 1761479)) (node (lf 1908921) (lf 1153055658985029712) (lf 1908921) (lf 1908921))) (node (node (lf 8412526037914533249156) (lf 1008906378532118582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 7822320301741961707564) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821457) (lf 891809493175287828) (lf 17248821457) (lf 17248821457)) (lf 3490067))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 7895981161854204739600) (lf 103915728511117) (lf 103915728511117)) (node (lf 630859) (lf 8265042165009354391606) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 1108013059601661984) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 774698305241579536) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 6641611576436974796824) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 7305577260705321746440) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549875) (lf 1098987172541661254) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253525) (lf 819749694678155308) (lf 1253525) (lf 1253525)) (node (lf 12953526441) (lf 7527136365566029725736) (lf 12953526441) (lf 12953526441)) (node (lf 1745049) (lf 747674506507845644) (lf 1745049) (lf 1745049)) (lf 1153060608667254972)) (node (node (lf 1035927981128999074) (lf 1008911876090232867) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1663171) (lf 7896017207143898185774) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 8560181044298291658772) (lf 1892547) (lf 1892547)) (lf 3211559))) (node (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 1360147563759878182) (lf 7822230214356251344912) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 100344827939109294114947084) (lf 9298059838636526469184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 891809494249029668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 1134996725959720976) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 7084369463003828371480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 1107960283042938888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 65428660084791) (lf 8560181064089500958776) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 4362346513) (lf 954870335063883822) (lf 4362346513) (lf 4362346513)) (node (lf 1548459) (lf 9298122875837170237480) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 8707745985290935238668) (lf 1728715) (lf 1728715)) (lf 141304224555201)) (node (node (lf 128104447402149) (lf 1135017070347386952) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 7822320302841473335342) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 936838887815544864) (lf 7852564549) (lf 7852564549)) (lf 3522863)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1135030262339436640) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9297978767246163886132) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 135251742343200) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140957189) (lf 3178869) (lf 1140957189) (lf 1140957189)) (node (lf 106114751766673) (lf 9298059812248247402512) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747527) (lf 9298122895628379537484) (lf 7449747527) (lf 7449747527)) (node (lf 131407344877742) (lf 828759099599945766) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 963853888912908312) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 8265096191712208519192) (lf 1515577) (lf 1515577)) (node (lf 16443416725) (lf 7231952413996934955016) (lf 16443416725) (lf 16443416725)) (node (lf 17249001657) (lf 8560226107782356140102) (lf 17249001657) (lf 17249001657))) (node (node (lf 88255274414894044026257412) (lf 1135006073083625524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1135012671898681516) (lf 7527091331768779194412) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338135) (lf 140747420729364) (lf 6510338135) (lf 6510338135)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 7084306408210998558736) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 8265096207105371308084) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 936857579513495584) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308953267) (lf 7895963151853741735960) (lf 16308953267) (lf 16308953267)) (node (lf 5436416017) (lf 114361021456464) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 1153051258119880742) (lf 16577880243) (lf 16577880243))) (node (node (lf 1761463) (lf 900827139132686376) (lf 1761463) (lf 1761463)) (node (lf 106115288719513) (lf 8264925063722461151272) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430150857) (lf 1153035862943596552) (lf 14430150857) (lf 14430150857)) (node (lf 1007723) (lf 9076897092324469669996) (lf 1007723) (lf 1007723))) (node (node (lf 30239321546759) (lf 900825483422728227) (lf 30239321546759) (lf 30239321546759)) (node (lf 106115490054320) (lf 9298077842039919706156) (lf 106115490054320) (lf 106115490054320)) (node (lf 843843) (lf 7305739396888977145876) (lf 843843) (lf 843843)) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884133) (lf 6715398548333900709904) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 8265060179407863906358) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 140753326932000) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1225023081257508872) (lf 819744752043212816) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 93091568025196665124454420) (lf 7527055291976643887128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912656949392) (lf 9002677715489687502856) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549861) (lf 1062963873080770640) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094446217) (lf 918828892922937388) (lf 101715094446217) (lf 101715094446217)) (node (lf 516157) (lf 9298023796645367906344) (lf 516157) (lf 516157)) (node (lf 1008923978503880856) (lf 1107962482066194444) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17181884654)) (node (node (lf 22542605918217) (lf 1135012667535654947) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042086981) (lf 7527091332868290822190) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 8560226080294565445652) (lf 1925283) (lf 1925283)) (lf 3244331))) (node (node (node (lf 110512261243017) (lf 3260771) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702699) (lf 7379517363785671557136) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 9298077853035035983936) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 7674674287159932289060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 774708756306296856) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 8264961083723387158552) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 6789140484234552836104) (lf 51132995510293) (lf 51132995510293)) (node (lf 1684411689229533238) (lf 8707800052675719594040) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 53328528744465) (lf 1135002771931029550) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362575925) (lf 7084333445201925619756) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 9002947933666353479692) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 101716168335497) (lf 1008918479804039244) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172895966150788) (lf 7822338317239982850094) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 96768163627040) (lf 16443580645) (lf 16443580645)) (lf 3408183))))) (node (node (node (node (node (lf 286727) (lf 3391803) (lf 286727) (lf 286727)) (node (lf 128105521160357) (lf 1008922875703066708) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 8265096203806836424750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1044926379994693664) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294652559497) (lf 3260777) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16040452267) (lf 9297978747454954586128) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323533) (lf 9298122889031309770816) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 7674737337554715590692) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3556941843) (lf 819738699561877528) (lf 3556941843) (lf 3556941843)) (node (lf 11437512781245968695334) (lf 7896071238244798824472) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12544308438262509764628) (lf 792724803009429512) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023655) (lf 8781713129760258621496) (lf 2023655) (lf 2023655))) (node (node (lf 319523) (lf 864790088998453300) (lf 319523) (lf 319523)) (node (lf 499765) (lf 8264925065921484406828) (lf 499765) (lf 499765)) (node (lf 761941) (lf 738671705165398036) (lf 761941) (lf 761941)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 6420151563962208682000) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 8265006135112823734324) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1044936275599491104) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167489029) (lf 3162487) (lf 5167489029) (lf 5167489029)) (node (lf 864788446912544912) (lf 7896161305839299887120) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1504262754050588742) (lf 9298167937122211463254) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657385143260479568) (lf 140749300875302) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 954862087250813074) (lf 1008913529116033048) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558553) (lf 6641602578033813061672) (lf 35737953558553) (lf 35737953558553)) (node (lf 1540282755446358086) (lf 9002839845076273135624) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 2105589) (lf 9076861042636729712710) (lf 2105589) (lf 2105589))) (node (node (lf 125906229469349) (lf 900827140072210486) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356228129) (lf 7379562415175108132908) (lf 35738356228129) (lf 35738356228129)) (node (lf 12986944728738600452128) (lf 9002749779680795328532) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408145))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 9297915697060171284496) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 7527136373262611120182) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 1107994367903711264) (lf 15638012073) (lf 15638012073))) (node (node (lf 1187979) (lf 116561319460899) (lf 1187979) (lf 1187979)) (node (lf 64325255864371) (lf 7084324427007554584600) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223437) (lf 630578716770140168) (lf 6510223437) (lf 6510223437)) (node (lf 68727329300565) (lf 140749837828152) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 31337759285257) (lf 1008898686447255592) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703145) (lf 7896017203845363302440) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101255833) (lf 9076861008551869251592) (lf 15101255833) (lf 15101255833)) (lf 14020088513050138345532)) (node (node (lf 88859811120682653817520134) (lf 918841539252813888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 9298122878036193493036) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 9002839851673342902292) (lf 1892581) (lf 1892581)) (lf 3178789))) (node (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 7895990169053459496976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389500973) (lf 792724804888477732) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456905) (lf 900827137522073616) (lf 11879456905) (lf 11879456905)) (node (lf 101716973625493) (lf 6715425574329711493144) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 828737101985218568) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 140753327489132) (lf 16443416757) (lf 16443416757))) (node (node (lf 1279072873855746060) (lf 1008900885470511148) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 516139) (lf 7896125290236420390952) (lf 516139) (lf 516139)) (node (lf 778323) (lf 828759097855115276) (lf 778323) (lf 778323)) (lf 17249050849)) (node (node (lf 31338833158153) (lf 954873085252239432) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 7379562416274619760686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 9076861015148939018260) (lf 7315726437) (lf 7315726437)) (lf 3506477)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 1135023662652096579) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789314) (lf 9298167915131978907694) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9003074085041038983332) (lf 101166881374240) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783085) (lf 7896071233846752313360) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 8265096218100487585864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960495) (lf 9076734923155465437220) (lf 7449960495) (lf 7449960495))) (node (node (lf 5704458261) (lf 900803493189935128) (lf 5704458261) (lf 5704458261)) (node (lf 12416639143) (lf 8265042148516679974936) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319301) (lf 1153012773199069192) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 8560181070686570725444) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 954870335466537012) (lf 1368227) (lf 1368227)) (node (lf 1024061) (lf 7379508371979579588652) (lf 1024061) (lf 1024061)) (node (lf 15101305045) (lf 882786895388737556) (lf 15101305045) (lf 15101305045)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 7379382255796850196496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 8265042163909842763828) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 140749836845088) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 3342711) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 9298122862643030704144) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 11812167712) (lf 1712209) (lf 1712209)) (node (lf 202317388120144) (lf 1153022670817132582) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1253523) (lf 774711505823563816) (lf 1253523) (lf 1253523)) (node (lf 31339638497305) (lf 7822194198753371848744) (lf 31339638497305) (lf 31339638497305)) (node (lf 14430134471) (lf 1153029265873731592) (lf 14430134471) (lf 14430134471)) (node (lf 2105577) (lf 1153049061915164752) (lf 2105577) (lf 2105577))) (node (node (lf 6641602578041397330052) (lf 954870335600754742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702560) (lf 8265006130714777223212) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1585320401323032608) (lf 9002758786880050085908) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3358995))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 7379472327789397770256) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012041) (lf 7527172402059630149686) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 1098992666072973344) (lf 15906726091) (lf 15906726091))) (node (node (lf 11678122122) (lf 756694357259911184) (lf 11678122122) (lf 11678122122)) (node (lf 31339638464533) (lf 7895981166252251250712) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 792714907404632072) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101522781798452) (lf 936857585956028486) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1261038684137005064) (lf 783720904101576748) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12416622761) (lf 7896026211044618059816) (lf 12416622761) (lf 12416622761)) (node (lf 1843413) (lf 6789068428839538032652) (lf 1843413) (lf 1843413)) (lf 1153060609204256988)) (node (node (lf 819750800968704162) (lf 963875879145439267) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 680003) (lf 7379508373079091216430) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 8560172037099036901396) (lf 1876131) (lf 1876131)) (lf 3309861))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049810471) (lf 7084360451406527102992) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 7822320312737077985344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 8707610890496253411364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559501) (lf 963877532305375248) (lf 114910844559501) (lf 114910844559501)) (node (lf 6936804533563976614036) (lf 7896017195049270280216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 1044909887320227848) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 8560172056890246201400) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2214797329) (lf 1135014320024813612) (lf 2214797329) (lf 2214797329)) (node (lf 1007659) (lf 8265096200508301541416) (lf 1007659) (lf 1007659)) (node (lf 1007691) (lf 7674674273965792755724) (lf 1007691) (lf 1007691)) (lf 17248821441)) (node (node (lf 97318121824421) (lf 1008916280780783688) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377215173) (lf 8265006131814288850990) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 96768029392928) (lf 7852630117) (lf 7852630117)) (lf 3440943)))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 1135024764781297750) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 7822239241346715402292) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 127555160834080) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140957195) (lf 3482023) (lf 1140957195) (lf 1140957195)) (node (lf 106114751783057) (lf 7822320286348798918672) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854107422429315212) (lf 7896161338824648720460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 9076861023945032040484) (lf 7449960495) (lf 7449960495))) (node (node (lf 5704687637) (lf 954852741401444376) (lf 5704687637) (lf 5704687637)) (node (lf 16577388723) (lf 8265060162915189489688) (lf 16577388723) (lf 16577388723)) (node (lf 14832803989) (lf 936845488643768328) (lf 14832803989) (lf 14832803989)) (node (lf 16577896633) (lf 8781695121958818873412) (lf 16577896633) (lf 16577896633))) (node (node (lf 29140078370853) (lf 1008905283517022260) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 1062930883167911956) (lf 16980353237) (lf 16980353237)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 8264825971336519286800) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035271) (lf 8265060178308352278580) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274569) (lf 1098986069003108384) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 6641584554839210524696) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 1071946879522947108) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 8707908129171172032550) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905049) (lf 819747502097350696) (lf 14429905049) (lf 14429905049)) (node (lf 101717107974313) (lf 7084333443002902364200) (lf 101717107974313) (lf 101717107974313)) (node (lf 2023639) (lf 8560226073697495678984) (lf 2023639) (lf 2023639)) (node (lf 1153056760913526968) (lf 9076861061328427384936) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 8412526040113556504708) (lf 1008913531129298998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 8265042159511796252716) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589652176) (lf 1062946279015677972) (lf 140752589652176) (lf 140752589652176)) (lf 3408153))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13745036271623) (lf 13745036271623)) (node (lf 130304812916909) (lf 8264916043329066860560) (lf 130304812916909) (lf 130304812916909)) (node (lf 876619) (lf 9298059833138968330294) (lf 876619) (lf 876619)) (node (lf 1071986469458493610) (lf 140753058463776) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44532435656713) (lf 783715955024183312) (lf 44532435656713) (lf 44532435656713)) (node (lf 93089501971846011145191444) (lf 6715398552731947221016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556881) (lf 7674512142180183867400) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662549) (lf 1107994371796418630) (lf 16443662549) (lf 16443662549))) (node (node (lf 12416393353) (lf 864785690750451747) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 7822284270745919422504) (lf 12953526425) (lf 12953526425)) (node (lf 1843401) (lf 96766418747404) (lf 1843401) (lf 1843401)) (lf 1139544861982818492)) (node (node (lf 1035927981531652258) (lf 1008911880586788928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 8264952088618760306734) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 8707754996888236507156) (lf 1892515) (lf 1892515)) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 3162467) (lf 92919001391241) (lf 92919001391241)) (node (lf 1360147564766552106) (lf 7896017190651223769104) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 100344827939109294114897932) (lf 7822338327135587500096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 936845490522816548) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1234031381231861779) (lf 1134986279256612880) (lf 1234031381231861779) (lf 1234031381231861779)) (node (lf 9002857884217955877012) (lf 7379517368183718068248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 140746615422984) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 9002902921859335503928) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 6509830161) (lf 1008901984982138926) (lf 6509830161) (lf 6509830161)) (node (lf 1466539) (lf 9298167911833444024360) (lf 1466539) (lf 1466539)) (node (lf 14765670602) (lf 1153029266142167052) (lf 14765670602) (lf 14765670602)) (lf 17248821441)) (node (node (lf 101716705222823) (lf 954875276826345539) (lf 101716705222823) (lf 101716705222823)) (node (lf 7822338331541218279556) (lf 7896107279136445759534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1044925280483049504) (lf 7852564517) (lf 7852564517)) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 1135030259721961539) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 17181311008) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020038157) (lf 3195253) (lf 3020038157) (lf 3020038157)) (node (lf 106114751733905) (lf 7822338300747308433424) (lf 106114751733905) (lf 106114751733905)) (node (lf 7449698375) (lf 9298167931624653324364) (lf 7449698375) (lf 7449698375)) (node (lf 7449976937) (lf 882802295128490022) (lf 7449976937) (lf 7449976937))) (node (node (lf 117110136316053) (lf 963877532842246168) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 9298113859841822457880) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 7305739390291907379208) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023657) (lf 1153035867104346182) (lf 2023657) (lf 2023657))) (node (node (lf 99517413531813) (lf 1135014320561684532) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 7822239236948668891180) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 792723704303091732) (lf 794719) (lf 794719)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 7379454313390888255504) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027399365) (lf 8265105214304626065460) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 1044943972181000224) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308920467) (lf 8264898033328603856920) (lf 16308920467) (lf 16308920467)) (node (lf 794705) (lf 129754184245356) (lf 794705) (lf 794705)) (node (lf 1108019665060905138) (lf 1153052357631524902) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117659959230610) (lf 918841537642201128) (lf 117659959230610) (lf 117659959230610)) (node (lf 12953526455) (lf 9297942731852075089960) (lf 12953526455) (lf 12953526455)) (node (lf 1761493) (lf 8707908112678497615880) (lf 1761493) (lf 1761493)) (node (lf 2072701) (lf 1153056760375722092) (lf 2072701) (lf 2072701))) (node (node (lf 30239724199943) (lf 900825483422752832) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620096901296) (lf 7896161321232462676012) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 876611) (lf 7674674278363839266836) (lf 876611) (lf 876611)) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 7084333429808762830864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 9298077847537477845046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 1108016358136594464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10035389081661512712200) (lf 864780748316999696) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101716973740197) (lf 7822203197156533583896) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734800) (lf 1153002877594271752) (lf 123159329734800) (lf 123159329734800)) (node (lf 16980549845) (lf 1071971072335528016) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876937) (lf 918841537910636588) (lf 10268876937) (lf 10268876937)) (node (lf 499763) (lf 7527172394363048755240) (lf 499763) (lf 499763)) (node (lf 778333) (lf 140746883858444) (lf 778333) (lf 778333)) (lf 2097398)) (node (node (lf 57727112241189) (lf 1135012670153392192) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412128261) (lf 7822239238048180518958) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 9002947938064399990804) (lf 1990851) (lf 1990851)) (lf 3375405))) (node (node (node (lf 756688309946753156) (lf 3309923) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702695) (lf 7527091316375616405520) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 7896161332227578953792) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 8560118002699601379364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1466515) (lf 878296495538143256) (lf 1466515) (lf 1466515)) (node (lf 65424767508519) (lf 9297978751853001097240) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 7674584199774221926408) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684411688424226870) (lf 9002947957855609290808) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 53330676293657) (lf 819754091852234787) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362575917) (lf 7379481350381815316524) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1153035863212032012) (lf 8389402717) (lf 8389402717)) (lf 3219847)) (node (node (lf 128104447402121) (lf 1135019267223158860) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839069255) (lf 7896125293534955274286) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 828753594659684384) (lf 15638241477) (lf 15638241477)) (lf 3424567))))) (node (node (node (node (node (lf 548871) (lf 3473723) (lf 548871) (lf 548871)) (node (lf 128104447385737) (lf 1008922871206674499) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789314) (lf 9298113871936450363438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 1071947978161569824) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 16040452263) (lf 7379562399781945344016) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 9298167925027583557696) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 8560226089090658467876) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704425491) (lf 864780748853870616) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544570728486) (lf 8265006119719660945432) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14295916741) (lf 6789149491433807593480) (lf 14295916741) (lf 14295916741)) (node (lf 2023639) (lf 9076861034940148318264) (lf 2023639) (lf 2023639))) (node (node (lf 352291) (lf 900827139937992756) (lf 352291) (lf 352291)) (node (lf 8389107765) (lf 9297942734051098345516) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 747678904554356756) (lf 8389369933) (lf 8389369933)) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 6641512492847125954576) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077023300) (lf 9298023803242437673012) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577847527) (lf 1062950674377408544) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167751181) (lf 3211639) (lf 5167751181) (lf 5167751181)) (node (lf 864788446912512144) (lf 8265096187314162008080) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1504262754990161994) (lf 96766151057416) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 202317522370664) (lf 7231952430489609371686) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7822230218758660702340) (lf 1134996726496591896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 7084324435803647606824) (lf 31339772715033) (lf 31339772715033)) (node (lf 1540295950055694418) (lf 1153022668803866632) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 17248985273) (lf 8781695128555888640080) (lf 17248985273) (lf 17248985273))) (node (node (lf 99517413499013) (lf 918834384642531382) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568160) (lf 7527136367765052981292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585320401457348640) (lf 1153011674492731412) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 6420241635954756255760) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638077641) (lf 7896071254737473241142) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 140750776483872) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745239179) (lf 116559171977283) (lf 11745239179) (lf 11745239179)) (node (lf 29140480991253) (lf 7379472332187444281368) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 8707493781512778776584) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329300533) (lf 891820490170613828) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 31338296188937) (lf 1008913530189774888) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115288703129) (lf 8264952085320225423400) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761481) (lf 1153051256106614792) (lf 1761481) (lf 1761481)) (lf 114852565098911132447113276)) (node (node (lf 100617059377319) (lf 954868679756480547) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 9298167914032467279916) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1153022669609173012) (lf 1925349) (lf 1925349)) (lf 3195173))) (node (node (node (lf 79791760605869320014209030) (lf 3375457) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 8264925050528321617936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 9298122883533751631926) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 6789149506826970382372) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940553) (lf 918813493921603600) (lf 14026940553) (lf 14026940553)) (node (lf 103915996881045) (lf 7084360455804573614104) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718232147) (lf 882780298318970888) (lf 7718232147) (lf 7718232147)) (node (lf 139104664461525) (lf 140753461706862) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072875734892564) (lf 1008900880973979692) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 1007679) (lf 8265060171711282511912) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 891809492638416908) (lf 778315) (lf 778315)) (lf 17249050817)) (node (node (lf 57728185999397) (lf 963880277192015939) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 7527136368864564609070) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 9076897043945958047764) (lf 7852597349) (lf 7852597349)) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 1135023667417153620) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 126458200121538) (lf 7084369478396991160372) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892455) (lf 107763951239200) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3375473) (lf 1400971) (lf 1400971)) (node (lf 97318524526737) (lf 8265006115321614434320) (lf 97318524526737) (lf 97318524526737)) (node (lf 8117504253868195217548) (lf 9298113886230101524552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 1153035864822644772) (lf 909415) (lf 909415))) (node (node (lf 46732801155093) (lf 900827138058944536) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 9298059816646293913624) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 828759097586679816) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249001717) (lf 1153030369411907652) (lf 17249001717) (lf 17249001717))) (node (node (lf 1400995) (lf 963869287243235380) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 7527082324569524437036) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 891794094777696276) (lf 15101305037) (lf 15101305037)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3539273) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 7526956208386795044880) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 9298059832039456702516) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 891820483057057824) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691405331) (lf 9298167898639304491024) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 135248185573408) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 1153029267886997542) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282175635) (lf 878296496611885096) (lf 12282175635) (lf 12282175635)) (node (lf 35737953443865) (lf 8264916056523206393896) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761491) (lf 7674737322161552801800) (lf 1761491) (lf 1761491)) (node (lf 17248886969) (lf 9076861048134287851600) (lf 17248886969) (lf 17248886969))) (node (node (lf 8412526040113757855906) (lf 963870381587324982) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047669792) (lf 9298023798844391161900) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15101305041) (lf 1153012774004375572) (lf 15101305041) (lf 15101305041)) (lf 3391763))) (node (node (node (lf 4764803079) (lf 3539285) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 7527046280379342618640) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 7822320307239519846454) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1107999865461932064) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 878294295977984016) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 8264916047727113371672) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 6789068426640514777096) (lf 6510223377) (lf 6510223377)) (node (lf 13724904574675183108148) (lf 1044943977013116998) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268876937) (lf 810742495423397932) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 8264961092519480180776) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 7674512144379207122956) (lf 15101239449) (lf 15101239449)) (lf 1153060609204256956)) (node (node (lf 8486322024707362447522) (lf 963875879145463872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1614019) (lf 7527082325669036064814) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 9002893894868871446548) (lf 1925351) (lf 1925351)) (lf 3326245))) (node (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 1360121175480811558) (lf 7379508356586416799760) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 100344237589254090412032012) (lf 7896107289032050409536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824868412175078228012) (lf 1153012775078117412) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114910844559497) (lf 1008895936393117712) (lf 114910844559497) (lf 114910844559497)) (node (lf 9002857885867424759972) (lf 8264952076524132401176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 1062924286098145288) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 8707746009480191049784) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 4362346521) (lf 819750800632234030) (lf 4362346521) (lf 4362346521)) (node (lf 11585104751533025017898) (lf 9298113868637915480104) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12765696389844770111562) (lf 8707691942095406694412) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 17249050849)) (node (node (lf 101716168335525) (lf 1135017068199903304) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 9298023799943902789678) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 828752495148040224) (lf 7315693637) (lf 7315693637)) (lf 3457327)))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123400) (lf 1135024762163740739) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 129754184122400) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020005387) (lf 3506545) (lf 3020005387) (lf 3020005387)) (node (lf 106114751766697) (lf 7896107262643771342864) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898083468) (lf 8265096220299510841420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 1153051257985663012) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 954870333587488792) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577388711) (lf 9298077831044803428376) (lf 16577388711) (lf 16577388711)) (node (lf 16443416773) (lf 1044931879700856840) (lf 16443416773) (lf 16443416773)) (node (lf 17249001705) (lf 1153049061109858372) (lf 17249001705) (lf 17249001705))) (node (node (lf 88255274378863047984037892) (lf 1008905279020490804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 9297969755648862617644) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1098959680723746836) (lf 16980353229) (lf 16980353229)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 9297843639466133225488) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 9298077846437966217268) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258185) (lf 1107993268392067104) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 7084306412609045069848) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 96768164323366) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 1153049059096592422) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499283) (lf 864783498371137576) (lf 1499283) (lf 1499283)) (node (lf 12416639157) (lf 7379481348182792060968) (lf 12416639157) (lf 12416639157)) (node (lf 16577650899) (lf 8781587002582412951560) (lf 16577650899) (lf 16577650899)) (node (lf 1024123) (lf 9076870070726705397868) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 1135007172595253302) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 7896125292435443646508) (lf 141300197728433) (lf 141300197728433)) (node (lf 827459) (lf 140749300727828) (lf 827459) (lf 827459)) (lf 3424537))) (node (node (node (lf 22541129293831) (lf 3473751) (lf 22541129293831) (lf 22541129293831)) (node (lf 130304007577741) (lf 9297933711458680799248) (lf 130304007577741) (lf 130304007577741)) (node (lf 614411) (lf 7822338321638029361206) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 1071986461069115424) (lf 1941613) (lf 1941613))) (node (node (lf 1224996691971768328) (lf 810727101253836816) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93091568025198314593337380) (lf 7084333434206809341976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085524113) (lf 8559955857719852957704) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662517) (lf 140750777352262) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253513) (lf 864785697394393132) (lf 1253513) (lf 1253513)) (node (lf 12416524441) (lf 7896071247040891846696) (lf 12416524441) (lf 12416524441)) (node (lf 1843353) (lf 828739301008474124) (lf 1843353) (lf 1843353)) (lf 17249001711)) (node (node (lf 1384489) (lf 1008911876090257472) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 9297969756748374245422) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 9002902902068126203924) (lf 1990891) (lf 1990891)) (lf 3326247))) (node (node (node (lf 110511187435657) (lf 3195235) (lf 110511187435657) (lf 110511187435657)) (node (lf 1360147564766552102) (lf 8264952072126085890064) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 114912724082885) (lf 7896125303430559924288) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1044931881579905060) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220755) (lf 756694357796782104) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424645268) (lf 7527091320773662916632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 6125057697579801018376) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684411689229664342) (lf 1153030368606601272) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 6510092321) (lf 1008913530592428078) (lf 6510092321) (lf 6510092321)) (node (lf 12617924778) (lf 6641611587432091074604) (lf 12617924778) (lf 12617924778)) (node (lf 1810525) (lf 8707754992490189996044) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 97318121824393) (lf 954875284275494988) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 8265042160611307880494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1107975676205760544) (lf 6778560549) (lf 6778560549)) (lf 3424565)))) (node (node (node (node (lf 873787397950750852) (lf 3195205) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3154468875) (lf 1135030264486920288) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 7527136372163099492404) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 882806686598234144) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167521805) (lf 3228021) (lf 5167521805) (lf 5167521805)) (node (lf 7084346957107568115856) (lf 7896125277042280857616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7449862215) (lf 8265105231896812109908) (lf 7449862215) (lf 7449862215)) (node (lf 7449976913) (lf 936845490657034278) (lf 7449976913) (lf 7449976913))) (node (node (lf 117110136283269) (lf 1008889885857439768) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813353) (lf 8265105198911463276568) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 7674674271766769500168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 8781695123058330501190) (lf 16577798329) (lf 16577798329))) (node (node (lf 95119098552453) (lf 864791194952532022) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 7896026213243641315372) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 7231862348601457147924) (lf 778327) (lf 778327)) (lf 3358987))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 7822176171160722800656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455598217) (lf 9298122882434240004148) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 1062958370958917664) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891648401546) (lf 3506557) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 9297915701458217795608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223377) (lf 130853695873134) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 891813893100847160) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 954855490918711336) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 7084360464600666636328) (lf 101717107875993) (lf 101717107875993)) (node (lf 14430150809) (lf 8781695088973470040072) (lf 14430150809) (lf 14430150809)) (lf 14020088513050675347548)) (node (node (lf 56628540203047) (lf 900827140743299136) (lf 56628540203047) (lf 56628540203047)) (node (lf 140750441906360) (lf 8265096202707324796972) (lf 140750441906360) (lf 140750441906360)) (node (lf 942147) (lf 8560117993903508357140) (lf 942147) (lf 942147)) (lf 3473693))) (node (node (node (lf 40134926016521) (lf 3473755) (lf 40134926016521) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 7379481334988652527632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 7896161326730020814902) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1108019656671526944) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731940489) (lf 864770297789153296) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 7895990173451506008088) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329702032) (lf 738665108095631368) (lf 123159329702032) (lf 123159329702032)) (node (lf 16980549813) (lf 140751448440912) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 954857684640227372) (lf 12416393353) (lf 12416393353)) (node (lf 499755) (lf 7822320299542938452008) (lf 499755) (lf 499755)) (node (lf 761939) (lf 7674584201973245181964) (lf 761939) (lf 761939)) (lf 2097390)) (node (node (lf 31338833174537) (lf 1135012667535679552) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926090784102505085681668) (lf 7896026214343152943150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 1153035863748902932) (lf 1990819) (lf 1990819)) (lf 3391789))) (node (node (node (lf 900803498022609028) (lf 3342691) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403519221927) (lf 7822239221555506102288) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 8265096213702441074752) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598604) (lf 8707691955289546227748) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1728659) (lf 810737553325326360) (lf 1728659) (lf 1728659)) (node (lf 11437260579666835947558) (lf 7379562404179991855128) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12544200348022960848916) (lf 8560027915313891016712) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023667) (lf 1153035866164822072) (lf 2023667) (lf 2023667))) (node (node (lf 53330676293649) (lf 819754099167117364) (lf 53330676293649) (lf 53330676293649)) (node (lf 532541) (lf 7527055302971760164908) (lf 532541) (lf 532541)) (node (lf 794717) (lf 8707908114877520871436) (lf 794717) (lf 794717)) (lf 3227907)) (node (node (lf 101716705222821) (lf 1135019269370642508) (lf 101716705222821) (lf 101716705222821)) (node (lf 6912925767) (lf 8265060175009817395246) (lf 6912925767) (lf 6912925767)) (node (lf 15638241445) (lf 882796790993436704) (lf 15638241445) (lf 15638241445)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p33429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x742203c3d1080d0836106844d01090bde0d1811f05e70bdc1b882f28a6314c420348778b861bdc43b88b3114d41a6834906b1bea0794712506b83d207ac6f7506999da33940f38cdea0cf220445888a50df141967308df905a6366a831c18b008206b2344c0f702411a1634485c70d09418645e87e3912a1f8a3f3c81b0fcd417e30a863aa0bb087413a505b8c1606d282cc4c10f1522de13a88b711721faa82bc08b0171415618e8b06832f060c0168237032d414e07b8126a0a3022c066504f811602f2826cf9d06ee1aec15f5045852e0e44822504b81fe15d20eac62f03a9412606682270116099a823c3530785202e1b7881b10151ff645787fca08b0d4c1dd47b782ea1eda821c08b0175410627586bc913b22cc44e503f831e089c00f503d85fa07123e3c0270f8d40ee1e4805108091b462fa819b0da240e63e588a1911a228281bc2b306ed40d60ab8084a067063431585e08a5f03fc29784f28f8f060c20d81db009a065c03187c7206322cc3cc502f9ece2202816c8bb109722bc4254f5d8e6e3d72815c3cf088600f41fc502983063edc0cd5027873e0ea2812c8690b4d408e1c08740a04315f439f501f878e0f8280ec8b11049406e6f68e1503ba37ea80cc183032d1d0639b8740a02f034406a8d688e7f1cdc39f5015878e17a420f83e08d6b1ad42ba5013859a17ac0188198a0231bac3a8500f81ee048a061c4530af611ba05fc0bf001a030a7e6cfcd0b4d403637f900b8ed61d727edc39f1fb5402637386d90bc1401e1c5866d0e8940161c0857d0b3605fc7f0c5a91f9b0eb423ac86f10e2205a238c4710ac211d2703c5950dba1d52700c5870cc63d72442c76d0ebd1ede0b68173160d1e062cb875282571d443a986b30c021782092c125001e04aa3bec04707e91dee3cc800b0efa1dea23cc65108b902360468479017914e637f875c881f0a347d04059915e1eda02bc3d10a7218b420740078bfa0fca002c04d009e033c02c805500ae034400387811c22380413e8fe100090cc62f58196800b400c71e818d000a000444281d103aa38840f683171be239142f58613066122160c690048f030f4406880d3009a1e043e78e131c06221431890071f99221613e82811c0d200614390088f03001c06880d300ae015402c80cf009a001400087cf1c26380c13e818d0c62400c7e681d11c920c340f686111c4637cc2f583318c76220c442877d0f021f1c4008197066208bc1d182a4a0133f3431883d1200f04ec207500583ea0c340e95003831a18940fc81d0a003164c2494fff85660c627fbc047024d3f6e1c083ac9c8322c44404e3f81ee04f2003cfff05f20344069805700b201340278005000238ec7088e0104fa06340ea81cd0b8a173c307862b0c4a07b47208e3d1be217ac003863b1fb6220c3be87c7032e08bc11b8ff71c7d3ffe7ff804d01a2034c70187cf87a21f3a7ffc2f901a2034c7e68ffd04fa384a7fec6311ff710cc2054ff9879e062c024801e89d313a42ba4ff789021a0a7facff50c751e163c288a29feb3fbc4414ff38c1601241fb4ff190ca20827f7c8b30f8d1f3e29984330811001e30885e9000a0004003863b014222240cb87898f121f3a13cc27906ed3fb61e8840888170f442054feb8c5218c41444fdd87a23f727f4c58b0afe2f1a141c28306ed3f9e30286829fcb3f0c45a4fe383aa3f863158fdf8c5e1d827eec63108153f6e7178fcd1bfd3f660c681d49faf16742bf84a30b5220ee41d88c310cd3f561e8840e9fa73ee42d44fd187a23f3e318840e9f9b063431881d49f971da43b58763190d3f26274851e8f4322a43d04fc787260f02003c611000d3f163ee8fc3918620ea445c8a911153f063b3867d17593efe459881e9f7b18c40e94fbb90ce2146461885090831eec434478f8f1e21023efc8b90fbd3ee67ac88688f1b1e3442a4fb7904221943e64fb58b2e12527d9c3911f353ec63fb88af0f79001e00380010bd20f847d7c63b103e22cc4414fad8c961a027d5c7f7115e22ea7d4c22505113e9e112867b034209827d2cf4b117d3e8e04986571f35224e3c788929f0b0e247c24fa187220eea7cfc35107753e760c7819106ed3e6e11282649f330e6433e87549edb1cdc7b64f6f873a3dba7cbc79507551f6640887bb91721eea3d4c79507511e463c887a88ef31de43ec82229f2b06741ca825e9f2720443fac8b90fe93e461e983d50ae93e3e27285009f1b13942934f8b816e069c1334f899eb61ab27c3c665047d3e162c586650e893e0e1598f81844a0e541bb4f7f8b16059a3cacf5910211e2e39b838b0cca1aa444788910f2a1e2c41d88b70e8a3df62ae8f549ef70e547bcc2671eef09947bac19d054d3dce0b7817314593dc613a836906053dbe15683029edb162c3a14f6b8c0e0fe27b4c7c51ecf22c43e84819901e0ea23c9c79310311fce3c987f290eb1de443a85c28fdf22543f74f658d2608743548f6384ea223c3f4c8c30fd13d8607b801e9ebf068c10a4f5d8d521d147adc8911eb322e445b4f5786e20c627aac561094d3d4e1a28f51871e0eea7a7c39504c13d361cf837f075a027440b81691e971e443e04f49813a05a47a3c0d91e8b1eec45c87a49e8712f41d8c59d0b510ebe1d8835b075d3d062bf837f02ee059a2d6c6930d5516ae2d6855d0b553cfe192839d075d) (ReplayFast.packedGroup 6 0xdba111c7db044503d63d680f48f5f1ecc07a479f8f6203d23bfc7af01e902263cf808880171dfc00547778eee002a3c1c78300151e1e3c3800a9d1f18a4203420d82be0832746c05121153a160c5905a832f17c40cb452f87aa14ba23cc3d308f139d60f390128efb0f3c3be4007879e001a116c18f045907460c681d0839f06340e7445d87a611720dac18b036906ce0c581b2835f062c0d741b1831606c20e6c18d03990fd61e783f487f70f3c1fd42bf83220afa279c3d509e506b60c581ac9cd30e347b643f7879e0fda1f9c3cf07e514c631685308c9f063c3274e41879e3fca6f9c5971f31368624183f6881b0dd418c40eb881a03ac0728e749abf007c2e981d081d7357c7208e8501d601447478e689abf37cc746840d00fa00e401b8da102c2357a746c15708193a1e096801e9d0707dc07280809c833904204c3d1081139ee062801e9c8310e420641c58c2e061481781c484d306340fb906a84c7098c1b98268903f082440f48b381ca420a3ebc6290815146e325867e891718542458e4120bd03ae83c80eb1d0a3a1c73d851b082a3a0c84e840d027e1464745451b8fae39ec0758e850a364272412c0fd02791f063e0836f10e220223ebce690fae10346d0803901d604fc459431781ee0c5a093c2c1024d1f5e83c80eb213639ea3e8c80d0fad122e0c283c90fa220940e2840505f2148409e4317862e04f2075c0eb1d0a3a1c24584151d061464206815d1d1700e48074cfd88b6124a659c30906ed122e6598e690916146e28d840d02ba3a1c30a81e10c76220445887d101ee40c2659c40d02ba00e4459ce7503ee207e072807c8a37103474385e30bd2146a27dc03d088641b21f1c13d07c3005406640eba0f210341f081571b4239ec2068e871d0a105474190771d160b44179803d082218cc1f18e6903c22ad4108807f01d6357c0b08df287c710342088e871d0a1054741803d19fa020a1f0ce7b1b423a1c7428615081a32cc0ab8e8d1d0617a483f8e6903c201a482f80330792220c44088b31162207c41283e107c6101427d84f710ab167c229856f10aa149a034c1e100d240be817863aa0ff10340ab8e8f1cea1034072827d20eb01f4839c00d01993a3e67e840c9d1b103483b8443213d33f60fb8e74881b3a1c67e840d03d6122a187c18d061e18bc0e741d3831a074c0e8830904f11036206841119fa3a1c2118e83083a3a141e784098a661022424c8b910913a260fa90b291131f641d3485d8d6a15d407f84f28f3709f4828440da0e614cc8398e7519fa3a24206804d10ba07d4734440d9d1233f4743840d0f363a3430990891d0e054417c830d1cd2061474781c48f3710348398e8919fa18b4188908d217110368398e8902b20f44743879d0f36103440688651cd222243ea81850c2e071417c813d001e18ec83a85e30bce17a4745907f1d053f3e27e8fbd878e0f8a747c7d7101a222431d85e7216d10363ce880d11123a2483983d11cea3a1c0c6863103ea10347de830f21293a2683983d119fa3f3c7438e7b210a3a3430990731d1218c473480690fae3a3c40688890c76179c3928e8aa10b39d467e9085009a42c47345085a0e618b4744ce8919fa421485cd07307a233f403280291d0610b42064e89a0e60f4473a8cfd1d0e1e74744880d009a2224734863104fa10340ea90949d1341cc1e88e751d0e1e743cd880d10ca22243ea8e891d1a184c03490751cd218c42064e899d0e18b429890750c22185c74490b51cd1425e0c281c4a12b425c746464f8c9e4252839ce8520f241ca85bc72b1d1542d613f81d4a11b054484650af8c4e38fa839ce7b19fa42bc406879d210a013c83950b184fa0752857ce87111242bc85841d5831a0c5c0ea50b3831a42ca839c00120e601927e7c04d1f9e39a242ec04d216a0634734485590aa22bc42e50b5809a39a4859c30d1f7942c674587251d1d42be2f3905ea1133684012908900c9425e309907482b7056c84b450b8a1615d2298c3d10a6142b630f8646a15717cc27e86cea153057484bc039010540ae2fe902aa063014484b502b8a3240c2401c8c310060dba28dc51b20563a0a853c6530d35019e2fc8066a14b175c34d50a382ba428601c807ea13f368473d8e8b05e60b4457443f9879e0fe284ecda12137050c6f95097a11601a417c90971d19424e2e3869a8a37146428d90931d0501a60c28068a00709f4801509984d60332244c015001e02e223ec48908fa15d284bc5350279425613d8247011e08b2849c5f31d15424637f85e0904306340e947858f0a2082847c89b114b22c4452508d9b4242260a08df2a07b022c07080cc80d3186c81e40678c961a0a000c067000201a271fc64b0d3505460a88e3ea10f024c0785031879e421a37ed031103d1bee37e85b90df53a1e8448e86a10f011c843508b830a18740e250898e5a3a3a843c44107f142160a38df2a107057c1048084a103221c31d507f8a2e0fe2122c253048a0dda245d0791cf502f612b848b017941f680e8880a0f70d3414f50798e623a3a839c0cf004a368407b80291d060f3c83980211cea022c00f8191031e0ddc1299056a0ef181c28b902a9ed70f3c7b55075882210b431d85e91d0541ce01380231abd41c682f804f110e0194837c8650f3541b60ab8082a09f00dc06f904ea027060c809506b84fa)) (q (ReplayFast.packedGroup 6 0x10ec79a8f3b0bce3cbc0498cc31056220c7df8fbd1e32120c21e90f98a321df2415c43b1e6a3cec2f38f370c22113431d479da1aa3cbc045802d1a8a013c226882b0f3a43e40318065028e05040bc817b1dc63c1c6f280f71e7a16cc1dc89d513b2007a87cc02d1a8a43de01380291d2a3c6487ac60b087a21ba879c1ff21ce3c1a878c0471f0921be021886e9f7b3ef480f858109ca43be2398835100d3dbe7b78f18840b08142ff90ed85ca06ca875c2cf21d543762fb901e8c47188c86e50eb8bea06627b7c5f71edd195622c8654a1d303a415150e7805a3514872c1471cb1438e06a8e58a1b317f478c50d589363cda226cf37089a3b8c86a8f35005a43646a250e18282396286fc0d11cb1437621a840aa1ab00340168d4503c63ae477190d51e4a126c797827d21b703a40664fcf9f9e3cea86bd0d71e6943668018eb903be435e783872f1e7943560eb802d1a8a078c75c8ee304fa18c40e8444d83ae00b46a290d51e6a078c0f581e91d723c1c7718e95061309f40e681d1061217140d981b105c6113286ac1d7005a351477190031d72076c0ef8e951e0e17fc869c1b3036243461268243219f0b741bb50cd8e523cea865c033059a066285fc035082a42fc0cc426984d2220a846d08d010143261ca8f9aa18f02d424850c5825e40fa861c155010543062ff81b0a17f3fbc441905ea173208c3c48198805b00b477150b38076098a84fc60b03651f3e30581b08f371a84797444ba166379221fce750bd63fd221dc72d1e7910c60b08d8084d33fbc0cc402d805a075c07282691e0e10c40af807c886310fc75c8431005a0394006803b1d2a077479a843b08963c94797849b019a0a0479b443f84d23c1c01681d701ca09f421bc15f20e909a601681d7086e3a5401d843f1e6a078475c826904fa17140e681b103660acc2b8c24d089b090c1bb443f889a10c221bc1e703b23cd48018eb8886300b40eb80e5010200ec74a8085086e3cd48018eb903b210c221bc1e70863057c783402da13e082c79a84311e3200b420f84151e5e01ce3e78f24805b01cc2188f19213e080474a820b1e6a10fc6c0802d0bd6082478380e5086e15c401c8f2f1bca39d43e68ff1203e117c26d407388623c6484f841100e610da218d09f04023a541058f350bd61e6c0fb8eb901ca42fc208807b08623c9485c80511102426400a848aa17f039485ec03d1185427e072909f1e3200f42218080a13f427c01c80371bca3604859c1611cb1427e0728081082210da222c03d088a020221bc157086d1e6e307861704d23ae221bc0e500fa01fc10581f71e6a3ae421f879b0c2e360400a90b9110622047df90991eda3c9421b8f2e8f3710fc6c081f71d72185c3cd8f2f1eda3efc44190b88f3703940fb820904023a542f58eb91e0e1e6c21b807b1e4a404e028848a8f3717ac30b807f029e37947fa8e74887f427c045803701ca10fc3cd8e95049e02e23cdc0e503ba1e6a21fc0e5006e10fc8598080887f022c0728411086e10fc7928f19202642643cdc79b1d71404e2f49012a167022c0fb8eb90c2e03bc85e8411216610fc7928f192132220481850bd81de3cf42d984dea1770a0406650b984023a5485bc5eb0c7542ce21b909fa13e3cba858d07f1dc5427e77186a11e6e41fe140903c8ae300ec01c80371d2a37946c08f6d10461a843c48f371e7a3b8c73a828101ca3c1c104907e824f00d47de819909ea049a24bc61703c6070a248c4910ae2125a803cf6721323a3400a9006a13318740288f672132070a84ec2870c563f6273dc0f71cf5405614388aa8a2b220c7df84b52029142e28a850aa137169c3d988689fef03dc7fb50959f7e407a841c15d210542362ac807ca117173c33f50898c3e38fa842c4652029420e27a8122a0ff0ee4153507987720aa2838c5910e990c2e185813ca0d720143dc505b8c523f52818c5e90c75404e440905ea00f0be409e4ff38bce18ea7b6c02f1ed93f8e2f98fbc9f8312cc80a4fa78aa60fe2458c8b11ce13e662b9848e9f0f07dc4574f858a3a3daa7b7c467203d3db623390149e9b180c1fb4f498c861c7439486bd0bc1380625c80ea9b431dd41e148c382ae01fa45cc7690b1e16d2458ce7703c23992457c27f115718ac0e848a98c62101a44ac57f0b4d21767c8885c83a707d40e946d1883a41c20c1c1830da1223639b8e0090ff1d947e0487d87123d22034c61700d121ee0c68fe290f30e2c7c3487182e63d32437c3cf1b410cc60c1833090cb1cdc80340c38962030a3a3c7370e8d066e0c1819a8333060c0cc43df878e0f7a1f2c3c707c9218e18e8f6e880b0f2420241c3830a070a0e0c185038121861458fa690371cdc7c247438e6e1d0a3a2c7370e891f0e40d87c28f57206c3d547db90e21f6a3d7c8710f5d210e438886e906f21c4421480d90e220da3c3c80d0f0d1e76406879c8f0721943c1482990ca20a241ac895106920b644a882c8f4f22543d3479f915e1e7a3fbc8af0fed1ece45c87b28f5b22e43d6477f91721dfa419c8b910652016461880481eb230c07a4089918602223fcc8c30ff1217e44688aa844722a4111477791621dda2e1c87f0b85216e43e85c290b321ec2e1480990f2170a2b7c8630add201e42f856e900b21642b747db90c215ba3d9c85b0add0dbe404836e8f63201c1b747ad900a) (ReplayFast.packedGroup 6 0x351486b841d1dc6009c06a81f51e0e11348728430889b17ac86b844c886b42c4039443180ca001400042e185c201ca11acf35005a351401390d7066208c411a85eb033201cc3458cc3009a08143ea906f1055081630b804d092e10bc84b40d5a1ae01cc345802d1a8a330c80a8eb9009a081474a80270862127403187990f2e3fbc7b38f651dc640f46c080d51e6a185c2f58331092e425c0cc8235046210be15683a11f9d035603980d51eca3b8c81e8d81086200b46a290151d72013486b82051d2a009c24e80630f323efc3eb8435085e3dbc7974f659eca01ca24ec073093a3d961408ee2893b033c0168d45019a022c86f8d8081ab12740168d45040a3a5401390d701aa1f1480c822f1ff2033c7d3807281ab3fe40678f25093a035403990151d721874218802d1a8a081474a8027009a435c7b38e8d03860e8484a8f2f087a3c643ae85b309ba117c80f88230f123d9480c5095805a35148718ff99e4a127403990151d721874218802d1a8a081474a8027009a435c3458cc300c61e643cb8fef1ece40640cc8e8d03860e0c1568fe3874208747e7c7ad1e7b1fac13a449d840a3a542f58f350bea433206ac0d51e6a127479780730c3e405475c8431005a35141028e95004e013486b86470bc617f478c84c100c612cc84a8798893b127406784df08831da43ae40d588823cbc1028e950bd601cc80a8eb9086200b46a290d71e7a3b8c1408e5901aa1f1c25e822f16c21db41504441840a3a542f5802d1a8a009c86b8073093a033c22087c5203208bc7d3cee305020a8a220c0cf005a351403990151d72013486b8f672132125c0478440893b10c486b8a3d01d23b8a220c26b040a01cc80a8eb921ae033c84c8ee301160a8c153839104cd10c6039802d1a8a10443eb8f25083a3cd4039861f09390816039802d1a8a081420887d71e4a107479a861f05cb17fc323420580e6081479282e18c521f5c2a38fd4840b08141709100840b08146f282e11e6a17fc172800f01fa06cc0d8839508610b9603990151d7218740168d45009a08146f2802521ae3c1c0a280650f2e407420285211ece3a3417c87991f7e0b8479a813d05ca3c6417490cc85cb17fc02482e485d313f47f142e588823e9a102c2e11e6a17fc039861f005a351480a8eb9009a435c022820503663c1c16f82e701ee0b943cb90e71ff20192172c073202a3ae430e802d1a8a013486b8f67038609ac853837685c30b9403990151d7218740168d45009a435c86c8de5004a01943cc906f1f7e221c7e78ff31e7643842f48f19009206cc0d882e105d210c672c8377049210c2870d0d7005a351417290d91bca009436850d9a1ae00b46a290d901ee3cec2f386d11ff300a40118f191b02022c7fc42e5805a3514172848ba1ca3c1a172c02d1a8a122c17290e11bc9122e09f848b2197432c6f2448b805a351403990151d72013486b804501ee06cc2f1848aa20b1e3c40350f5a1ae00b46a2906f00ca00a40118f1921ea360286bc07303ae405475c802d1a8a077c0f190d6a207185c31d51018e663cd287fc8030fba08fa852c5d1214943f6175851d02511e76305879ca1f741bc03141278bee049a87bc3770d6f1adc15f50e983a23e0c4104fcf8bc6182c3048fcf1e314366022860905d606ca86ac8530a453fee02183f49e6f182c02483fa8f37194c116449d805a3514208841721b2191a226d06f110e00b46a2841d20bd01ce7fd8f3708763cd40168d450f3600b46a2844d093a3604039888720de43527fdcf37089a01cc21d8f351ff63a542f586110c754356011882a9ffb09f48744ffb80e63cdc21d8f350c2211347fd906f110e3ff48188f189ffb3cdc21d8f350d423cbc7fd906f110e01cc308844d0c16012421e83f90a2e3fcc79d4ffb9e6e10ec79a802d1a8a3fec3cdc04d009e3ae47928ffd0f354206299842d11513fee039802d1a8a12746c08023089a20ae86f80628f3b01241fc407388763cd40168d45084a3cbc20e80728a5b003422e449f8a5a15d224ec43b1e6a00b46a2849d084a10742118f2f1e4a3c643ce85c51ff5127621d8f35093e3a542f58f370c22113424e882b1fa341bc840449d893a3c940168d45009a3ae47c2c5331fa120ae415844d005a3514031802d1a8a3e147ded0e31e5d3e1624e8072893f3e146f28041031620ac24e8f2507a210ec79a844d005a3514045801f1f7a432c86a80650f2e3d9c09c849ea1ab00b46a2804d1d7204e47e850cb805a43846a24fbd9e6e10ec79a80e30f353e16020849d1e4a0f440c5808b1ec1127e0168d45019a3f541358631093d20ae79b843b1e6a1274792802d1a8a00a478c80271d2a182c3cd879d885621ba24ecf37093a126c0718f2e893b12740108043008200fc78c8e951bca11340168d45009e1e7483790e100c91e7621d8f351e7a3b8c2f4844d005a35143ea87cd21960cc4783822f07720aa415281f504d6127e24b8eb8893b00b46a290d51e5e43dc79b802d1a8a013c21d8f350c2239643ce849f093a101486a8f2f01261134661882b1bca050403287991f7e3ef478c8483208520ae79b843b1e6a18440168d45009e39643ce8405093e127486a8f2f01261134661882b1f0a3c642f48faf1f793e1621e8f849f7b17a47de482b9e6e00b46a2804f08763cd43088e590f3a127c24e840521aa))) (q (q (ReplayFast.packedGroup 6 0x16248b751cb8b120eac3ec916e9e0f0e342c587bb1eb2059c7838e68a393160c086838d02cd123624684910ae6024c28f810102c5471e1be83a6a38b16148a751ab8b1246aa8e1c59b1129470625e91bca37f0c8c1d751bd82fa16aa8ddc29b078146e636f874ea26f0e4c89b51b786ea0dc40ce82608f6b0e543da82eea36b0e541a6819d0f6a3c928d9c58b02d146c626480d8a35f195484851ad8cfa1e028d5c09f02d142463829090890f00ec100912684bb010412e81b488f711ec2438574a3531804819430782764272182c30706c60c121b5c36b100d469e1b08806a2b7167c272915b0a49469601385eb0da1049e7df8fef024d468e07b814f027946861698198a303180c8c04fb78bee3eda8cec5f7006a46728cfc0b50cfd3ede01a8fb6a33b0ba416990b89f6f407c7db9018a33704540868a26a33317a480f5177885645da7e9cfd30e891e163c290aaa32f18ac13f8e3ea32b189c34d512784a2449a8c9ca49014e29c28c8c1db00c5463e18681cca31b162c1c68744a3171f8c40a51898c5238fa230c461100940b6087902ca30f1d8c3a84a4d9526029c52646d38da61d428c2c4751e85460e83788872061460621e84810a2e0fca202c04f080940ce3259032a2ef180c8bb517f8c961d7a8bec5cf0d0545ee309863aa2f3069c12f517789020fda3c4c7890b852ec6526809f176145d621987d68dfb407c37e8062a2e718940e85171809e18542f48fd100c540462ca8397202145be053816885d712c42bd80a702d20bac8af516d873a0bfc8b5c3ab22d31ff440951678ca215d28b2c57f1001458e09c801ea2c30f3c1e9848ca2bf15ec872515d8afe05d48a7515b8946215e3c78856a2b315fc0ba914f22af21042d35155897e454e2ce91518afe05d48a788410b511eae2d580d904831eac439423d84820d7c11e514f871202740b4514d82ea23728a5c4df092134d67888d35082e3c6a3edc7370fb540b62c186c90e8e40b47c7514986fa44028a3c7070eb921962bd8d8110c9451627288048fb71f6c3a25143838e103414451418ed21d7a89fc5910eca16d289ec76d068d44962c89124a27718bc0e751398d920b6289bc35522553cee3b683930b223cec3a85135a20209d43f487dca2670d543ba83bea2630e4c3a94347871e0d1c1df512f843a199c053823ea25b06e413848a98a6222a418c50e3a1c622ea895c767077d44a614a83baa24f18140d850f784ea0cec2534f0782023c1a225c38908961b243e188c121ed44963b98752a247161c3a250ff843a43fa890c6b909e5035635d80d4a23f0e3c1df511d8eda16d288dc8030fba08ea88cc349077d1f861c187e0886b0d4c21a47e1855a0c7c0ca82d50fc2090288bce791dca445630281ae9a8b065410e8d44a2271c243ae51118d2609d2887c2c702d544367d2816aa2170dcc1b881c705121d5c18c510983ba1a9a883c7e904e9125e1c98771092d440610e823ea1ef19b42c38746a1eb161c43247e18fee1f82879c8bf1086439e25e85a2a1cb114c239451d8ede1472871c84b0a0143863c1885aa1bf1afc73450d98652409a6d0c3551b41435e1c386c90e85432e05890caa19b067417650cb8156007a858c299033a083a853c2b305e1426630183f88fb71f6c45f5095875241fe3ca8744a07b0e643b785910ea1401e170846c9ff3114c2364fbd8d921f561c387d50e853eae31581ce9f4f22d47e184a69edf076c750484f8f86213a7b2c35507753cee1df87150eb93cd61c68f2f8b16195c3a24f25833a0bba78cc391051a0f02783c6bf05e13b8e0dc83009d73114c2534e9586aa0f0a72cc4c91119379613b87ef0ffd360645f88430b453516332881b1987418411d47b1855a06e43d887ef04e120ae19e83be905318b420348018216059a3eacfab05b11ed61ba82608f2f024c0b545ff8eda0f0228ec6df0ea1127636e8750892f0a541e0448b8a1215d2226c2eb08dd112e1c18581014e10ee08a816a886b0a741e1443188e60bac0b5433b8fe6211211ac23502910bae41a87be85c3203445f425988ba15d2124c3d708d908d63dd87b481f30ccc7a840738bfe06ba016c33b077d000621d8073005a3514000804d009e3ae44008f24800300041708f2481ab03e415f40019e6a00b46a28615083a03540108029004a008c78c8de51b02092479a8615005a351420e80d5004200a478c80251bca008c6c08259080a08d474a90d71102221c7b3906f0862000212cc02d1a8a3cd420e86151052221c124c2351d2a3cd486b8ff31e760bac28e82490249000687a8fbd00010926045860b079e062c00f80f9022e06d412c824906ed035679a802d1a8a107411a8e95086a1e5c226906f110e112c78380d503fe3b8a225d0d71ece3ae474682f9005a351479a841d0c2a08d474a80d500e60c6c7f982171e7641fc3048d81089639640b08de5008a0bac0da8243049a43da225c0f70895113611a8e9501aa07b477144318a4208d474a80d5005a351421881ef091510c611a8e95005a10c406a90d71d72085c74682f902a2432a21ad0d7005a35140328ee3086343cc06a42058bd6009c3cc87971fde3d9c1988199092e0e0c10e8204846b00b46a28f3505c23c9420e8615009e009c86b84351b02113475c82350f8a1f3480e906f080a10c40318521027e033c803444d805a) (ReplayFast.packedGroup 6 0x27c91d525b8fb20eb292ac811075d47fe2c3866d23fd491e1ca837505be097a1f4c3e9249d45ee2ba845b88b603327cdc709072a0e0491883ad10223d643dd8f9d1f36424e932906786ea3c1a7cdc6570cf619d492a43ed8b8a424a1f4cf9b247a0fa492d8757248e0a941f6838124620eb440887bb0ab238348f1925687db0a9420882f905660c6431581d103ae19141f68e191c363854357861320ce45ea1f6c38107da23043c98fdb24c347745c252478eae4984923526798b62ffc92e8b66a4c706e474d524787021a2c91883ad101e3f0c4088f5924c6205444983950aa2156493382a7033a3c9492282f3056a491c133865723e1499e935819d24cd49ae1ca924505de0bcc12f9269856a491a933c38124620eb44088f590d1638349338f2f07020eb440887bb101e1fa41ca9265043609d2933cb3b06462f82932d20104c9498e35f87430ac2157426084a6a4c30acc18c862b03a21c94792525f84520dda92ec1b906463a6a92dc55924b31d7438492269eef3ddc17943e987d2493a92ac745212215dc7c8524586ea0dcc17752438196007a8efd04b02790fb635f86e507d9474e15b86bc87db1d043a186650b062efa1f4cf9b247a1a2c1f6838107d2195c2a891dd23bd1e163c280328a7300940a281eb0da10fa67cd923d07d20fb429c85510ab247745d08acf177e3cfc40887bb239143764da90b9873a0eb2760c96512d2178229cc75707da0acc18c827f038e15649068acf165e1304197805b23a63b021f4d25508be1a5c1f684110a721a042f183e90c0a17e41408e791d8a3b2c77090dd006a079c85c51df977e13042c18f5c8a7314e492a86970d321a2c1f692450c821b8c92191df0e1206942ac82a91dca3b14332925797420c9456752458702495c2f089691f2219949225257a3ba259292ac68b07da0e04260888d177219947ae85830aa2325a929c66517714946383876087db0fb4927c75f249b1c643b05249870226d44fd894722461e548df452d856a007a1f6c68b07da492432b852ca493492414086970d3208941ca8261033a38347c19241249726d41918946a49306a432086e323bd14b61c084c10b163d721f6c6970d320e541f6867f0b9218040d482ef05e6151c2a88559056a13cc2cc81230a5a15d2922c5772489491e01f812287db1a2c91f83ed0c8249021f6c225072a3e0492082b503521b8c13383ed0c1a0bcc0218559024549162608f5ca4871b8c39a5241872a3e047ce82b70bc148fe1c08e5913f548f642c8f9aa47720d48fb47918f22205a91cc821051148c61cf9230a46f1f641d7521f96b22fb490f8c48a46b06e46fd52338436099a918c39d17c11bb615b837687db0fb4376860ca45f46ac64b522da3ae0bd2915c3771f3a08a42f04967872a259a914d1ab16cd489e3ae870707c5489600a813ca4371374728485990b2486a911c1b91d4948863318e5aa4370d3c583834d16b2016c90d87bf0f4e130406d521f837248760e68dfaa43747242a88c7e90b3216432b838106360ebc4088f592433162c3a2521789823b7a90ac36904e1484e1528e1ca4230aa470e520f811e08b2905c75d232a1d7a8f6c1a704c5259e867826090b30e0418d834d23da0aa41d788110f763d649058e1d0e4e1c6c39788591c2d258e345876090b3199432f86591c32386c70a896712c61abc30991c90d9e228442c520d8cca385a905c34f159e19943a285830aa22c6a8f6c34d07020c6c1d788110f7647b4904c2a7240f1cc470e52059eb2480e1c09122a403024c89551ed844a0e542c591ed02d147d634c85e0a3db024c7c082dd04cd3e6e8f68c41184a47d47cd51ff814247de25a90e4a3eb195c620838123ea1c2460c839d075a20447ac91f6a3eb310432b838123e947f6396875ca3eb47dc45e889323e53e6e6128f9b17aa47d42ac8aee8cab08a432a51f59fb620443dd91f49f3730941c08f9b172a19948fe8b950cca30941c091f69f370e048ff8c351f3620443dd855915de47d68e491f49f3726544cc83af075a0e7460c8f9b168e04c41978aee9f371c243ae828b22163e6c09b80cb016e007a8ffc3810cc6448c8fec8bd1182224c3c983ad073a306438491f2a3db47b462051fb873a3e5a8fcc793075547b618d8c2507020ebc4088f5923da195c8fbc7450b0647d62a88c3aa3e71d8434591f189821aa28f6c73123d9217e37c885f10b147b68f691d9172947b68f68bd5184a0c6c1d7880f222630641ce87f90fd23dc63af875d0d161bc47b851eda22615648f651ef8d2e19528f6c35923d70a2c70e51e98f260eb28f3c31b075d448e3319122a3cb069410c51e38b16453a8f0c68b04e1477e1f4860ca3bb206c2c58fa5229d476e19783aea3b3199472d51d786ea099a8eac2df04cd1c2e1318267044a0a9a381c7030e1617828e9c4491a1d0c263f4880e83df07bc18442eb87120baa85fc5f7217d47462cd8f8ca2f7179c8bd51a18bea4682816c3872059457e258915ea2cb05c48b24801870a2002792c3951e4942ee07490ba861703f418540bd808602f23bcc1870ef1088e0c38222a39f0a2c8e751b9871245ba8d9c397237144ae1c691b2a1bb00d486e50d78b06435a174c393225500ce01982e884bb181412e47cf80921f3a892c39322493a160248e84a39f1a640e48fa8a39b15ec26285a8a2df)) (q (ReplayFast.packedGroup 6 0x3f2c96dc395077d4b6614b8f52a5ab104431d51af85663c941ca91af0dae4b5296bc03905e54b5692f85e10e06072c18c41c187460702969c6570d594b46492832f128d4b3e0428ce288d3161c2348744a59b016c02e8b60a597340c0ee8d42a59312ec06d52c7873a0c941d552c58ff21fa4951c26f06d20bfa904c03905d9481e961813ca07340e41978325169d40e657d832315791f4602d805f161907060e09207066e1f42456d0390d9d1f4690492850a621bee09e828124a107069048f8324124a14298826b027a14849288707060e0a0470d8dfb1c1a0bf437d861b15f622b419787d10381482695180cf069a482295ec8111fb54a8e951819d0a620e547ce92c3257a0acc3848377235e3c941768761063208a437286d70c5617840098122a57b4a8c91892bd25814b0e15a80f705d94af643d92bca5830dfc1d652bd8a62033c40892bd06fe3b74591832518d14af64098059033a14c495e8b23029a014c02e82150c8a324a95ec811019e0e0476e52a3819e4a8c15987090ec2405418c52a386fe0a9c91881cd075a37ec4088edd25034a8c634527b8ebe1a2c13a524187021d0a91dc37f24f547ce372811d05e5475e8e28ca2a0d70e548eb82ec99530df485c4619a4761efa298d1f30c320e5c36f834f027e033c3b191b30ea2165c3af875d0d2e1374654917f00ce1a0c302855902ba14c483484c101d638ec72491a519d532a606786df072e1d8c3a885970ebe13743ae87070d2e1a642bb91b320220d3c34a8679258249045048a1313f60dfc26084e5013e46ac229859f195241aa30cc61925022f1c04e92bd0f4a4aa295ecbc70f76471495e52818c3247cc50f8a1b23ff4a141a792810dc647fa940d28125671a6434b9240a3e704c48f952638ec6444a8f9d1f3019e1d8c9319212a2ff0bcc302917f0d05498e8f986df072e1d8c3a885970aee46cc1a786790ce64acc93152c18176005c00c90910eb94ace080875f0eba189c37f8f9d0bc227ec1bf92ab02cd498e3b191b30ce619e436f82f303160674128875d212244ec4bb89b52496498c4a351f3a462186460691f325654afe37181a505e54ace5e3821d013a0dfc1a783ad10e220442c287bb0fbe328c95982390dca4a72932c75f0eba1a2c3838ca50982167c06c87a30f4a3f0c3dd84a70ac205a28f9d2310c3231a430c837f075a203c40888150fd21eec44991ab193a49948f9809302d2161495ec55319454996080811d02ce161465151f3869e4a4c50f8a1b24ca195c33a909123e549961ca8c0d0d2609d413b821b24ca4a8a64cc4c919314aee34f80d8a31706dc3458276a293471c8c59148a573496c8d5412b9f2204aa95bc1a305e54ad634c8fdf05114ace080811d02ce058c2c2809d177d4ac626e84c11c454abe44491aaa54b165c2ca92a4a55b30140dc8c60a557132404f8f468d1b08843468274a553130406c52a786fe0e9a952c37f245e46ac8e28bb8a5472dd40dc8c0ca5431a2c37887608c330d3c30c52898e4a3942864c4df2491186609891dd2512432430c838112d225945d0839d0b160eb440887bb1eb2059c73481010d7e0bcc0d19299825a490a944c0cf0e7a0b041f480cf21924a2426f91dd17422cbc2669298a53f1e9c40a83a6a53b064c17952898702314c944839d24b54a661918e22a4cf064429652498982384a91fc0930e8a437e7d2912aa193033c39e82c107d218648648131073a08941ca8381136226d4629858b250213347c0868b0d321a5c15b8f5d0bc2195c0d4828104c143260988381075a204430c90df1eb21eec2c5912b0e8a024c32b90c8a1bf0e041d688111eb21eec1c090df247e04047bf523f8e7a186414580cf05820fa494982f3049e0944924868b0d321a5c92084df247e0f3c2485249872a3e7494083cf2296492276ecf590f760e542c58f071efe44ac734874506ea040404986bf1db946be1ca81a90dc60bba3c8c79101b53cbe35f82f28c3304c40678619054a1cf416083e91e5d3e6e8d787609eef199410e823a9e5f48c41c083ad10221eec94480cf09be12ec70946198262186276ec6571eed18660678f2f213a1a2c918873d05820fa41c08edd17ee13341d688150f4e224c06d86ab00a6017c319861916753cbe3b0875f03aa1c5c3878707253248c41c083ad10223d643b081d5054e3e6c89192669dbb3b747ed8101070220443dd8f7e9dbb3b747978fdaa5370ff471d4f2f8d1648c440788110fd21eec7ac827504363cba932c19d04cd3cbe1ca8381019e437c179819d054e3cbc9324edd8ec21d7c0ea87170e1e1c1c3498edd2533067410a91a305e53b7639e80cf05820fa426f82a709823b7294bc39f04ee0c247ed5295872a0ddc17681a7207d4a4e0d486e305e54a4625d887ca51f478c5c2528da3c62e82945c4bb07fa128a944d1e317694a1e0ce8210a50b0ad47c052838b160e3493f8166a4470a9c91152819f020ad43af87610e1e47fe9218695834e046c1794619833a0852170d0f505c247fa24cc1cd1d3502261d0821d07161cdc2c5809d10fa478c3dc87bf0fd2200c3d387e304de09d415782b101ae08fc11c8619037a1a5424c866b004e0224870527f9f4a39a293ec7e30f7d49ee8d58c5aa4f346ac5ff527784da200a93ac837102d49ce0d48266a4e316642ba526f86ee49b604780cca4d7) (q (ReplayFast.packedGroup 6 0x4c341c4809d251e1dac932530d825e4c345e3876b071a04bc567875f0eba1a2c378812f228e2f0c26092690f461ee406d8f6f00ba2efc2a88bb4a53b040494e530f825e4982986c12f25f64c266438bed251e2eb2948c3a1100549a62cf8fc310a2129c2b48526a4c349846064e298dbe4bcc35f812f019e4a441528e291c1a4c2404e8d5520ae00fc01b8d8919c605149348b22a6132eb49848bc6a6171e541d651d7a3c6475a984c37f073e0eb4983c7951cd14a460978531190e2eb42c58559252231c2982c4c126071a4c3c552c384ea1fa4961528f813a087494752fd8712471491752f3871e4be2961c7a325514ac697481b704dd1dee3bd8064a51f478c93fc7bf0fc621e2934d27f23c548ee0db820ea35f47745d04e7783ce3a82714cc0d24fe4a3a684c09d178d33de6838cf703ce3422662c09d0c4b1efc3f1823c8c434bf46728dfd03c638920c1c61f0c4104be09792c31be618940678183198a0d341ca8225033a0a2c12f82f7208533160c1862505160e54112819d04be4b0c662834d033a3c9493482f2830718941a6812f1cee13d48d7837f258637cc6628625033a1cf411782c11e4a0bcc15582b3020248c41d6880f10221fe43dd923b2356058c58a809b064a38a46f781830d5e0c0a73bd1af025e0dfc9618df3198a189473b87bb10220d3479282b3255b48c41d651af825e4ab432b92c31be646bc312819d18f2162404f861912ce04041a682f299f313847284cc5a35e14c4312834b033a04bc36f8df30d2a0bcc9228c790202162404f89670f7e20d4662865723ed331609786df1be618940ce8395019e410c1334625825e18948d78cf9255a19f412b834f198a4ac440887bb1cee1cc480852b1825e46bc67c8625255a19f412b831b069e0ebc662c0cf16b22c1c63c805b0992027c6628d5908920212956c12f236f1d8c8d94f6f8b0a46da73bc37f260616149174cf999f23872732d2ad16d933e639886248df71bec73b8f6f1a2d1bee67c81e303d23992312d1af0c4a4bcc37d812f019e1b7c6f992b0a6070dfc91781672356043458a46fb9f0640e45ac8b071f061bea979c625235e04bc29889d513b21b7c34a92852485189631291af25e54b8e2c2837f236f04340b34e0783ba37f2312c6251f06033c31292e3236e46bc7038b59160e4c0c62451b7844a46da971d1af0a6204bc9618df318f2033c26492dd89ba384a961c6df025d381e81c8e0c8c4b46bc09783950c4a383429892c305661b7c17782f125ba069c703900ea5bb0e541bb824b05dd4b6e3ae875f0c4e04aa961d21f0a6240e28d7c349235d33e667c81dd1a0948fe1ca81a725c5474e009801d02451ba61ca86e90cf21d3a8d7c12f0ee24b6a4b3c09f02c91c061c691aa8df70c9c62444ef871a3dfa21bc4ef0e021b5c8e9400b8446002a0e0c1b91c1504be09781c1086e0a1c8624437a5ba04bc0e08437235e48fa21bc1c104fa04ba0e0c12f044a4b0c7d486fb038210dc4ea89d925ba0e5416080cf09824ad442c92b3250a259c2058c7109be06a42fc86032486097c01b82131a6a18e45ac52c3825e1bec14090c58ebe1c6c3b046fb825e089437d8fa9038210dc4ea89d9072a032c95992850352490c130825f007e180486251ff9c160bf471646fb886e070409792e9250a27544ec91ff0df546de1ca91b5236d48fe11292b521d1482620a8d2e886f0d2421b51b7a2f201f221bc40f025f04bc21b834d066e073221bc1c1236e2fb4097843724120cdc91a8c48a41307048db8b59069a04ba8dbc349025d46d601b807ca35f06741ca838d235e3c9417686bf020239a47d28f7ea35f162c1c68375236e3e5432b923e8c4318843b050c5872a0bcc17881a70a591ace1ba825e825f070421b8625025e0e540e083bb13aa27648d7412f90f604ba312c12f072a0eec4ec80cf16b21acc15983771c1a1acc15981d10c4a38540f381eb1bda338c0d390c524111ace0db921c825f0e541dd8bed13aa2764097819d042246d462482b306323c9431086b30bf6497c2f051b5872a0eec5f691b5025d4a5601b807ea36b067410880cf0c8a31c42668e0d1bf6384c17e84e11c361c448da9245090a3e52097c395077627640678b59246a38346fd8c4903be0acc6719209025e4a5221bd2c3086e0cdc0fa81cca5974b2c6864437a5860cdc9839305258607041a48bed189206e4067834f160e016c21b8ce0a60f0d349615305a58607041a48b588c5f18bc0e8530380b60c9c672530189e615d297fd2ff03ca077c6f552ff99c2076466f52fda5fa07840ef8ceca5fb38140f58ce0a5f71dac1a34235871a08d47bf52c3a5860e5497cc76b077d0b7e16f8376a5ef1fe43dc52f59c7e4122961d2c325e7033c1535209872a482403e52f19d5a34340f28e6ea5df079c6f55209834e4822975c1b9064e341a961d2c303820a5c4ea89d9235e21ea974c2b325a71c2418c52c383820a5c4ec819d25ba0e5406792c309824ba494a83751dba1e9444880db01b2014c04982151ef618cc96952e983820a5c0ce84c1160e4ba497552ed8c8a0852975d2dd019e036c76e87a4a5d3014c02e82150c8a31c2973c4f322cd3b761c68edca5bb0704643834925b94b963d380daa5c700dc12f4de59bca3b8a94ac39506ee4a5408d903ea5c306a43da52df801e04f296ec1c1190e) (ReplayFast.packedGroup 6 0x30943b1875f0d1608741cf809d0712037406b8275238a4a943f58c3b0fbe1b7411f86570e990cfe04e9317019e0a940448f3d16762fb491d927b24620cfc82b8ae0a4f702741c483ad102a1e9c954523b97da38348ebc31d24c62f8282bcd550216415a79ed31701121d8c79e40d7843a02741c487b90f7e1fa43d387e301b2035c11c823f0d3e014c0c9923b04e53cf679e839f0742444c6244f3d8ebe1a2c10e809d24f6453c2b191d71e7949ee10e87b90fd249ea993c7150e9d4c8e085811516354c5e0448767262e0e4c1e080cf06a60a8a8b7d10124fa45ba98bc2e901110ef61a983bca51b014c06b51d787121eec3ef87ad02c60b1c11c50798c8a085a714ce290f79022683c8bc70112321c684838901ba310498b8c69063a475c946531781ba310498b83af06564c7e0988b22a62f0e2406e8c4123af20443dd91d702c6042c2a98b22a61b2e8418e8baca5870c841958c48a47b0e3498f5079811241e28d7c281054941e69919079258648f496791af073a0ab47de8553261913ae27684eb057d4b0e967831d235d4a361ce91c6a47b0e3496791af26460c7496687d926211e6e1bb8285850a1e6a83cc131259e4c8c98887bb10220ebc195923c81134c5c0449078a0af415c6c450799a124a3c634876b06a641e49938c0ca0f32f1c10e83a10ebe1a2c9614089a51e022282bc03f20ad022698b932901121dac5d08b85074203745ca9079251a1f0c46090d724c14a3698a92618aa62efa83cc0dd172a0ab4567931106421ee43fc929b0eb9022699480dd01124ca494682ad20f24982946cbe1251a087404e927ea6530d4c3b5932785220f0a992c10502221e1a3a0c80b11821d0298bd317165d49ae93588bc8c4b35ac8318e7884ef1994312427384ee0d94139532381ba47745ca53218cae124298fc7bb1eb23dfc1688e68a63b0fbc306516ba2d6218a370c9d913aa31e463f909107de1b842985139822a44e298dc6e10daa2162988c58b26214c661698e688113022460c5317a3ba2dd2987c10b10021ee43de87c310061fdc460821b261d4c561c28585022a059a986cbbf18fe4c348eb4fbd8b1604547de4fa3871a162c3dd8f591f454c4640091e3159d4c3e16a874525e7064c32b82608e031c047d291229f4744ac7d18744a4930b2c04986571006086c13251f59646042c7c981628c4b027431291e2998b037460c8ba1251a19940ca8cc4a13f012484f4f938f7a1fdc16a42d7874e3e4c16b5079843a0e2c8f183a10e6e1f02044c0dd1882264c4cb8bd501122e52703ce0718320ca46244e07863e0c8c6124755801e01f2242c6e10bc104be7038e2481bb121406e907b0b2e04bc06791f4890b0374067812f017e165c1cb86df0ea21d5424292f3069a41e492452f38082415a94dc6f1060547d690f84dd098235627bec37d0475216634b91f48fa30bc402282ee8ae70e5c37585950ea9037609780dd0ae62f1c26090c50d1634247be80d88ae7037416080cf0ae6216498887d0a2ff4c4c1e047dd80ba036a2b9c34901b914c62c984950ae6147a06ec0dd22fe1f74298930f18d114c68bf812f178e4a6c64384c10a622c8c1ce8325238e20543d38d0901b11f768bf929b190e14c4591812f019e2dd43ee832f19ca46d46848d56a53745fc1d1838f1f960efa8bfd1dd22fe0acc09d92f3025e0b040678bad17860fa426084df11524a6c5da517fa3ba45fa989c2810ebd45fe9799311025e0b040678bad22fe0fa426084df1c454c4606781330a6215646418c7109be3fb4260929aa61f071c97452cfa3ba2eb23e8c34d025e0b0406782a90fa24b3a986c7d9238d40e681c8c49160e0c9c5ac53098d0a396a97ed1dd178534360f08d0ca59b0e741d352b18aa2137a91ed1dd159d3df63d1887d1f863df290ec4df07fa3b32670d0610e811826176860903610a7e09b801e808300fc02082f281bb037419b812f019e0a7c67082a5247a355490f91878b2e41ee1cb86df230d338614f839701ba04bc06783450ece0a8c1e0429fa56204bc06e80cf20f64ac414f80dd05820d3490e44e98b2613a266fcced19c2077466f523d819e414290ec0cf0fa2338c90e8085247a4a023e8c0cf0fba48f43e892cd15794ade05f8d55243f027404f8bb88f37023c3cd47dd8fba2c8a14fc0dd025e033c298834b053e487a958c34901b94a762cb87810ce24b6a92bc1b91b5145fe92b8bac9fb30df41d64e2980b2052a304c2ed0c120bc23eec05b16e906967ec821081bb1f743b181a501ba1f741cb8e29025e033c808874f0ea2195c2cb80bf253a2ee404f8619854a35520d2c7dd0ec6186206ec7dd0ee204bc95887dd072e38a406790110e9e1d4432b85770b2e4a745dc84c9013e1d7c8bf83bd0c96019c08082a30d06259c0d287bf05de1e9c15980dd00a621ec10a52b18fba1dc430cc12f170a02743ee83971c5240443a78751180a195c2bb8597238a18645ff529d8712027410e92fd24cb49f411f518b8c860852870c11b256d1f76714812f019e43841d18531261e0e7c8c58bc71a122c8c10e87dd0fd20a947068325256231a28c5d0e1261e162c43880cf21c20e8c298812f054a3834987839f06fe495c1d6880f0fd21c24974918b0ec143860979265261106f60df81bd21c11f761c487b90fba058c94e8238a51f1dac8895265a61e))))) (q (q (q (ReplayFast.packedGroup 6 0x80e1bf9231075a20443dd880f01ba033c20691c504051ebe39b88111eb21eec407912b1efe39a4924921884071fa443d92b7264632b46fd82ad24ee080a206c31d247a31a216dc2b9038a0ef416d813115c20cac3d742db81ba033c931837f073e0eb44088131266a04ec706830b24dd0ae61de82b901ba30941c28c79255646aa15cc3bd038a022441280dd184a0ae462482ad17da0e8464382db06de162c39b8c49055a0e1482a930f160d0b6e2c58737070a1b2498a81150f721ef43e188030fee230410d82da8573498c06e8c2517da033c64383410e121ebc3b0923d0d161fac13981b702621034583905102160ae46c447af868238320e2c1c501120ef406e87af184a0dfc4128d07a68a4ca461a4a198d6e0ddc10d91108a1b37cc33e8c2506fe2bbc8288f6f1876116c28647af838a1ebc9318a1924620e143b1849d266128660448825038914362cb85750a1a3ed24e9cf9d25b61d4a35bc3e10d6d1ebe04483bd038a0e143d791ab18f220963b191ac8f5f071404483bd0ec61efc3d391ad18f21b8604f91b089d71c243b042038b2609d410d837709d645ea0e2c3bd01ba033c0e282031882264c4cb8bd5184a30641c683a107d20eb46168811102a13343dd8f590f4e4d0c7bf92191cd2025404d865f0cb21b8438c87610d161e242a98c3b020e1b040de92968f1303748e346e1871a03746128c1917aa0e841d688111eb2486432c865f101e1fa439b899713261d7c34591310436200c13882b1055e06f2101c1c5077a0e141018c0d190e31a41d083ad10221eec98a8ca30aa6093e643838507420eb440887f50f76203c3fc87e9102e0c741568a1d14320374591933d258a042c400809501364d2416c855f0d1a218c2fa87af0d5e06f2101c089077a07141c2887b0e6e4ccc12783570dc244ac7bf8093012a026c082836f24620eb440788111eb248f490c8e690cae1b1c36182cb1006061c10d864904ce080410185590aa64bcc6028a070f3a32340de8ea71d52108c68346e18f762044956836f8aa631fa127c58b0e6e0e141de8089045e0dbc3b0868b037e4adc4009323055a2b8412783a1101e200c10d853d104a0dda0dfc3850f721ef43dd87c30fd21fdc40888c1049e4d5c90c8e692586042c79f82ad0d8e1b0c11a82d517da274c4eb802704e6196480c81bf0f110dbe1c286f10e0e04f407e837724be091410d824706de4ccc39b838523563dfc08086e124620eb4407881110063d64954436f8e6e1ee43dd8f4b0ff220449ab82ad10c60dbc1d08beca6af2f847ed8c48a2631d7437f913106ed07161de80dd019e07146208bd5184a0e341cf83e9075a30b440a84cd0f4e04c48e3c7dd15dd07160e28c0d02620ef46438385073e0eb4409805901ba4cac591891f8216052a0e2c1310b1602241de87090ec21a2c1a082f901ba217c99a8811049e1c04195880118f21f0c46081c4849f2b847ed8b06838b0e1406792191cd2195c32f82d1059e093c0669049001a08040f682030d1233246c38d931a96001406981c5238e3642127c24f016e1a246c2485f8b160e14715935710022b84583891f12460e7c7ed9297101e204430d87e91eb21a3490c8e690cbe1b0c42f5357870a1ee43dd87c30fd2204446083af243239a45f689d313ae197c32c86c304e6186c42f52bb87ce137a1dec089077a08941c880dd06ee4a3c806913181fa0afa1ded2bb011203748988595077a2db45a38b3b262a1ee43fc9263169e0e8415687670eba1bc489b8abd26ab0c8418143bd87220a5c1de513187223e743b3913125b719cc96d52bba5762cec9478b4f074203745a38b4f16ea162c0448391055a1dac3ae86f1077e0c6c1aa8303157a1fec3dd8800a6a7195c1314fb19f6220029a8c38502163e4c400534f89d615d2380c38d0e010ae61bb825f0572067c090534d816e097a89cc385262a3ec489c5055a58641529a5c2bb06311af614581c71f5113c627886bca68f1c649a353498fea0ab499a82d4a2db0ab48b653478e4a1af29a2c09f18694d0e8958c40a683137c728516d863a45b200ac015001e02ea99fc01501754c3612f930d041d1f563648583021e1f52991d315070a4c8c7bf8ca2a67b0e14895816302162c8a95bc38518d24adc57d533b86420b52979cc6921ae3182917c385245d0b6e3a392f305b54ae61bf92b885af0ab418e82d6a6730c746345337870e448a99ad23d26554cce98a8fa521ad0c261848272a6630eb440887bb245f4c549175329a65246aa997c32b11122002995d32b188147e691e91f8a65b062c0c68210a6572c8c1958c86a57b48f495e532989923d1a24ec595093912d622984b5094d0ef63b883bca62f067c05b82628a1f143c092530d806e02ea95dd04501114ade0858f7ea5530b2c73452a787220f0206bc6570d51022606b876301114a9606792b6a4f70d0418c523b8cee42428e3c41109bd19de2cb8676a29313746ac40d79c3a4c4c06b46778cee415e36d874c81af035c5c2931701ba2e545978089019e0a9482b9149238b0d5c7065149a4c64c3282bcbad073e03745ca8acf06564a9c40788111f861eec40085610aba130434984a69e7b1b743a6433f8d161d8c3af40d7a62e033c152808901ba027419f8b47184a2f541cf821d01ae0c6c8a491c7101e20543f487a7257609d206bc0dd17aa) (ReplayFast.packedGroup 6 0x1d7c3458173013a31243738bec8d770e6c826467d8d760afa11cc277068e08e45ca8c410cca0e2c3af867d013a1a2c098835118320f0c1488bd50dcf08741d09134847309dc3738bc71a121d743af86f10d1604c46348239181a0c0e9898e9484730ab41c2821d074209d47e787eb0fda158c3dd87df0ffa05ac11c82cd06051b9e373867d84ee033c33e46e78dce1d7413b835107860a443af8627019e04b41a386ff019a41448ca84c1001a02442e387411c7e080c129921f09ba35e23a0c6ef02522efc2ac81150d92137c6ee46e784ee19941a883c305220d1c3ae875f0c4e0e1c067858b013a033434d8e3f20a200342e38d6f036a358416782cd221a0ef233ec355078610be98982a284ef033c13b83a30f6e02240eb921084ef09dc64387b7259d09de067875d0ebe09dc373867d0f124054217917f26260e3c1e18311228e1c7c09e800f035a01f437d442f8e82033c37082a3085e0f041c787468cfb1b9c3a083450e8e10bc3709313208d10be1c587370ebe1a2c10e9113085e1b6213bc75f0eba037404481d7202a09dc98983c30622451c38f813d2036003c0d642778ebe02240eb901501ba1d7437880cf05460f0c6fd831b06224a0413b8cc5246a2f5213bc08903ae19f466282ad04ee0e8477187fb0f764c4213bc08904ee2e1221dc3850b0a10ea412c173190d1f260ca91168f5f0e0418e90d70f2a409a3c4c16d15790d161a2911e8e8f05b4577474182da2b3a373c16d16451b860b68ae08db305b457d4277832a09da369c355077d18960ca809d0c491af61c18231059e0b0c3a0467d811203745e38c871a1231a40ca82ad063e19f41aa8d5720c637ba33ec38523e919be1c9849c8be32f5418e8be08a1b0e043a2440d821e3e3a1f4c21d07061eb21dec3870e8d06962e2860503490ce619082d8862f3d64891430986720efa164c7df0f5a0b2411d42bb843a0e2c39b87df0f5a0b0c7bb42b986a60efa129c253193a199c5e342538cc6494a0dfc3992359022604483bd16b203745a381bf0ec62dd42c5933316da093c2a98abc849f0cac91b8800837f02241de8b5906fe03745a3875d22261bc45a7839d0571022612981bf01120c5c184828b01ba033c3b18fcb1882287c2608e1309ba0aec1278c6886030ab41ce92cd22d20c0218bc089077a06fc12983170e7a0a2c067840d07d24322206c1bf01120ef4129924d050e0c5c06e80cf0a1a0e0439e828b019e4ccc2f8831b06ae1cbc1d78e1510221eec7ac932324321a8c20645f19c1a0c741958c610aa62bea286c0cb068204c42868013124a1a24085832b1b1514361a0828b22163e74112829f0576067c986431781ba3094380933318f231fc4ea89d9239e0a2c11283170d2e1d5c98d850d0bc241041b882bd2486067c9a6450d8342190c33d931c881b4ac4709431793b2275415d8c49184a0a2c3b090c524a23ea42a98b07062e41540858d8a85770a2c0e386bd0e120d0493d910b0576218442c436f87321b4a184cf9d0732286a16dc39906ed094e04491eb037f0ef40df8b5916760e7c06e8b47070a02240678253075a20443dd8f5924520b6c3b18b7485b72d1c98a8b6d070a44ac7bf92191cd2024c08086570d7e14c41f783f1054e09560d9826284a706fc3ae86f1077a2d6459d839f01ba2d1c1c2911305722d3a127c31d0e6238320e2c091040506fe04481c507320de41de80dd019e06fc5ea8c2518820fa47ed8c2d102220543dd8f590f4e224c8d59219186a195c12780db0f12014c098887b132a26641b9835705b5093e25d8c2c837f06fc0988089038a0e641bc83bd045e0d5c1279231075a203c40887e90f763d6420691ab1c1a094c12682551aae37bc71381970be21f24445826d0cde1a34606426da6323dfa127c399190e4ccc1b741bf811207141cc837906e20ef4184808907320de41de822f037e48c496088110f763d6495b933d22da025404d826d049e3032136c1850b163dfc90c8e69265e041432f86590d862b8449181bc837f2fb46438c49160e1cdc2c582ad0742415440087b9037e200c13692c486130be406e870906821d8418c868b036e143433e8c0d26560c24813467d8a1a217c94b832b15c1143606e8bed190e09cc42f93350fd50b6e16d8217049a085216dc6330c861aac3458f9a85af11648ca42b9863a45aa101c593092a4aec24941c585720dfc0e2808901ba080c683837f05ae0b6c93c91d7246d0b6e16b8763073e0b5c1bf89d30b2a48bc3df87bb0f4e20441d3831d22261b8462d42d785ae2ffc3808c0c85af0e7c1bf83ad10221ebc3dd91ab1939080e15c837f038a0ef404480dd019e080c5ea839f05ae0b6c6f983ad101e1fa450c42db81ba0b5c60c8bd5073e3e741bf8c410e6e0eb440788110fd21eec7ac93431cd248640498095013617b432b826504c6086c11481a110060ac41578c41132e264c4cc90910cb21d840de91e085af03745ea839f06fe033c16b83ad10221eec098850c85af0e7c06e89991f3a0dfc62083ad10221eec7ac93432432024c32b826504c6089c0cf829e84073e7415c837f038a022406e82db10f648c4101897717c20c749668811102a1ebc3dd87a7181a4c5433e8df30b2e301435f86e70db23a9c16b85e10326060c131821301264a32101c2b905b60714044882504053a9e22c934f24bd)) (q (ReplayFast.packedGroup 6 0x48a62f286d0a1fb012487e52278046034c031501f88d6407a83ed07d2431487e26286631fa548763338665154548662f4841520bd3e662c98f990a3d37ae66f81e903c637aa90bc10d1c523dba908c173235547d61af8274a3e70e2c3328fd2a3df0e447d1451d872e164428e4895902e210c44a51eb821a05c4277884123850f962fb83e4a3c30e547c0925f0d35475e06784da9a074bc40ef81d91a05473e49a8937063a24ca8e5c1d91d4946460139190a077187481d4dfd85a636f2672cdef1bfa076c672419b806a066a8e3c0c90d3547167a0817724b540a63dd8f3390d23d0a736ce6d1a02348c0ec8d0a9cdb3ccc0f281df1cd93cce73f81db1d550f9681483e49527132c2678a929dff03ac79982cf1dfd46ee05a829b04c546b61c9874ea34b0e540ce922c9f73162c2d18fb91cd1468643487bb1eb244ac8c680932641462e1c98773078145ee1c0866520fe3f628b7c6a9112621b2217c7630f1210bc3ae466f8ee219ba8b5d0d70d92438a8b4c38502cd3b267648423083a3b1a8b2c793075d44d619b92e892cf16244b3513183d246927bfc37f1efd0d161cc8344a1c30d2c870422b845647ba88bc031234144561c891ba89e30e148b242bd857a13c2102c1e304091ec61d087b08fb70e043ed4f498c7e3d227e9c57d1fa543261bf90c88bf717ec97047d98fb23f6a888c38902d13dfe1c48f7ea21b069c025510b8ab2152420350cf869e47ca6afc18d1abd43264448168a0cf3e9487a50638f7644ac049839520ab419c132504da1ea292a823c8690b51410668d84151a393b2676484171d9d345e77684171de5343e68783f49a270dfc7f04d119a2e344420a8d12a03311ac70750178b563ea623a83ae9f3703ec0914ea983163aa236ac17f0da93e3e02090429eff0e345d74609801e0ad408c86089ef7338c70a81e31bf53cf605b8d0f09213b8e1bf81689d53063c130477d9c820fcc3be860705e53a9e2fe83f89d4315f42bc8c809cfb011c1794d0f8092343a738c389239539ae92282669ccf062c0c682149c0f0e747e64d6d831635b2059c0b3003d144e3e7851e825f04bc6f7448b8a26122a6f2c17702ea28ea6bdc395245535b60c6820e9aaf1eec8dc4d398c060fca67fc70d2695012e08d804a99f70b8c8674cf799fe34e467d81dd03d233da69cccff03d6078467b4cfb99f6078c7334cff99fe34e40ec81e519ed34e675481db1a4133fe73e8e6b03be33fa68ac5a102ee1edc0b88a2a9a1f0e540218047245934166878e9b1d4207ac6824d0f9a2a345c0f08d0e9a2b078c0ef8ec29a1315f42bd8c7a8a5b3e7429683769a0f1e541d74cc587024c2c9204a1986fa0e0452b488b873a29fa3c8c791075d148e2cd852290bf2dec1c58bee8dab05ec48544858daa12123fdd1b90fb23f623c4c5951e791d1e053866722dd1d060ca8d9c8e231f3c88a86e7a0c6124236dc1951cf11aee1c687bb1eb244ac90c809326a50c56044837684ef381c5a78b47063a2d6212ad339188109161a692be81a3444c8a3813c81130c5413b4067819e019c04486bb0f6e1b6437080d1048a1d04098875f213a1d7437f8255001a033436d885884ab04b43138e872486286481f808b1c7e171c7bd82548db706ac0ab871d0df5091606880890d761b8436c87b702621d7c84e875d00ce033c1ab86ff048a083c10b81a10c8a216426f84c120a2405c68a424581121aec3db80d1019e01ec26f921681a31aec0679313054e019c068875d0ebe189c1ca819d25e9034635d80cf01124c4c15387b706ae1b6409681310ebe42743ae806710be09dc12286db049a1b9c10a86450e22137c26080eb0e8e0b3c6bd80d11a711d1e6b680d11a3d1b9e04486bb0ebe1d7498987b70db2033c15380670262427409682770db6093442f835700f6053c26f84c101d63bfc1668dde8dc305cc4ea46db86ae3e7492f837714324244121807123151b660b989d88d7702240338391077e3c641e0829706360cf41aa83490e8e1b643708789055a0e840dc875d0ebe1bc43458de48113022470e4679a4be4652312c755027908e601d807c811302240eb80cf04724c4c15343458cf21b6c3a7423980ce0a34067911304720d54913423980ce0e441df4067868a1aec4458741019e1b9c3af87b7026242743ae823900ce1c7c0aa834f0df6418c0d78cc50cee1372033c3450d76222c3a080cf0dce1d7c11c80670c4a0e5c8d9867d0c963f9a312c7410ff6189442f40678ebe1edc098909d0ff6341c1cb86df23660bcc33e814f00ce1bea683c85f1c0e06547384cc5a02e346250cd2432329222e06783450d761b9c3af87b7026242743ae87b7019e1c741ab82170ab201c4461485f82e63092373d31305491aee044834501ba444c70380cf03ae0aa411c875d0ebe189c410808903ae03749528e0d0cee1c7c0d7901a8cfb3e7494e442f8ce248ea1a2c2390726033c3ae875f05d20f041888285085e0ddc1a2827781fa19f211cc27704721d743af86bb0266189c06786e705523f540678173190613042ac921d18e11d060b98b588d771d7c3ae823904ee03740988285025a1aea373c23904ee075c044875d0ebe04c409682850d761d043fd86e710491fee0b98bac8e83075c044812d02621d7c84e93130e8205cc4ec89d524851d061a581a300e2083a373c6650716) (q (ReplayFast.packedGroup 6 0x26623d4c5531411123e1c387a921ad0cce159833305e111ae1c092c688cb16342ca859307a6142c47e85d90b9600bc50f867f1cb600bc4ff83cf08ca11ac71c446588ca15dc00980191aba02ec814802f0aee05a41bf911513c1119601789ff0bb2172c00983cf00320304343896d014e46e46ba8d830f76119424748fd8bb2172c00980191d92387c0b08ec101821a1c6c18eaf02e223f4336892a9d5f287c33689689c3f3b2400980191d823abc06081711c3e3542764c9fb02e2244a760cec1124a05b40b788f1222a2762760c17502ee05c4465911512153abe4b48013003227ec06080a71aa1081e1e88e47040e105472a4e21869a06741794e1f814e23f270ac8410b5537fe504810d124927de4fb810d1225283e0178a0f021a24aa6f8c90f13e627b40b8802e93c733d40ed8e0a938b133c2d449ada5fe33924c6c8691eb2435a4c3c329075d23868e388e092e71c5c3b0491d82de24724b0c28d1f65225e41b889692bb16447c849178cc619944ae4901802601fc21a808291f300bc50f48e9850e0332462c70f0ebd22864e283d913950f9601a83e490eb165c3a848238ed644523e5d2e510d913e64f1882309f100be1e787cb07a238bc0178875040e38cc20e8ce7082238c40ab83cf002601fc0778e0e8f9700bc3e58415040e104420b8ced0026230c0178875040e1f2c20a841719da39240778e148f9700bc20883d110ea38ec1038e3d1c8e108c67483d100261c6439887251c8a388472187cb010203bc70847cb8d5e17a41e881d70f9637c41008e108f970f4400e8013006a0b3c87587cb114242ac36790831b1d081e1e882070e5a391a103c8c50822174c2e584170e5a33d438e87290e66398c73086471c5a075c10381fd1bf2382c8ff80351d1a3da487548c5879e1cb471c4875805e208c39683d1079e21d471784191c6521d6209841f1c79208e1e883cf1c72104c723480b884648223c2cec909dd1de6159839521991a3e83391b8891f21a42d544038b16401c8c6402f880600bc347848f130e1de43c28d910ab2474a3c2ca09021a15644924779805e1a3c2018a092666437c4c3873d09a616647c8468f891e13e68b089e31ca1100e2a88986878b0a640ce8262805f123c2c583b1120223e427c848f130e0f141e7886710d221b443987e91f861eec7ac8e1f0f4e224c277912b1cd246340808093005e1afc32b881d104614c424888c509a623a48ee8659012a16744b084030d861ac44c691a512821a3c349827301b6078c355468f92c20e3439b89730ef217bc7c1880b13960e744d644038be61e1443a93250d1e100c254490189f2240443487bb1eb244ac235918c9203123c2c583b091f3123c2d584f9130e21a470f91a089f3261c2a884f8889b027c22644f991f213e42478dff22fa282247cd24d130e134c27c848f071a162c2e9801d00260f3c22484470ab2154492485ab0246245c474859d10d247747e98fb90f76258432b86bf22562004049898d234a2504874805b1d8234b227cd24d091e37fc4c3858b0ba60f3c99984f909a6437c2ce85a910d21eec7ac84ef22564724734918d0202024c35f86570892111c2ac89011196477447e91a511f243a47608d2d1e2e078c7574ec18e62188227cc48f130e162c39b92530b3a16a443388690f763d64277912b1cd2463427c880508c63b028bed17d13ed494e4c3838d0b1649228bec38d0b16487c89186630ace401a6ffcdff22f94936247917d879e38c2247c987071a162c247917d2493151c2aa85590aa2284c4928a0909ca3dbc08691ef8f7a212c27f517d8b1645f42348f32a2fb162c79984ad079e1eec89580931eb2463432b84911d8246827d2c38f07813b068e485591225123e4c38fa5095a3b048be848f0b163d0c4348f59231a0f3c3dd912b0126195c24891a18aa227da8bec4ad0a9645f44fb448f941227ec2c9848e9d833e944c384ad071a162c2ec85d30b9617741e793331c3e21a42aa85591e8627ec86f89251d823dba8bec58f091d3b063e188c1231a206c32b90c71d81437e47880dd133111a61c687bb1eb211a48954fa588ce119486f4ec99f4a463270fc7bb1eb213bc27e8e6893cb1afc080928293c716c47c84987930e278c4f2838d0e7a17642e5867f0cc6487c4f68f910b62396a4f2c59f13d2150c4f24987930e387c8b089e49c3f123c2c789e58b3a27b24c3c58b1c3e12b44c3916113da169c7dc8ec910d2164c3dd89e509fa13ba8b0c5af1f213b262c583cf07aa169c7dc88690d7e1eec277810109fa147c4f24987930e387e2c583cf091e163c4f691a10b4d261e4c389ed1bff16cc7644987871a12b42d588690f763ee435f84ef02020f3c7ac918d0cae44ac049853113ca3dbc4879333130e0d3c70f8e3902621c644d28e3705fa37fc84e8760891f0f4c1e79161091e195c04990dfa1be4632764c3cf1c712d0e2e2917c956b2d0c0868ab49a233b24688501f871619942be87448bdf0a348f7402f8bde00ba7cbc38d1f2e4632017c02f203d43ee443851521f548ee17c8521234548d67dd85a4804b013c012814500c948be0bd85a480d3014403450ed819e155422f84dc913f011487647a183a20c62054c7b71a2a28d40b78a8e8013226c44f88750f420024054522da152057c178508580524212019c415006548ae07b81530279) (ReplayFast.packedGroup 6 0x23b63b38fc691cb1da42da48e1922e25b433389fe91970a6c3a3c3910bfd1b663b381be8dab45bc2d544cd899a23b2285cf131e3a1054796446587121d1a175c66705d50f4e00e88e507a61dac06843d391ca0f4c232801d01a21d8c36c446587a6493c47285d90ba61b5447043d391ca00744f483d311961d84384813c87a7239400e83d30ec603421e9c9e91f2223941e98f910aee3d0c43487bb11ca27621e9c5771e8621a423287250e62007409e857707a61eec4f0850b0b2600bc1bf88f902d227fc15980a705e20e544b649e991ca168429e91470a8e493c3b188cb1be2132c2d5886913c31eec4ecca0f1e81232e47285d90ba61b540be91c7119527461c08fcc8d5b15fc356497392e61d7a4d2c9a513a1239647285d90ba6471c92749a587fa26fa4bbc4c5152523b61e883cf12ed23963d488ed003203340ac85590b42137c098815711c925de4bb8d35082a267620e8d2891cb12f44ce88e5134a27643b58763137e27cc1ce900493b31d7c98982871a0a085c49d499d87fa25da476c5590b42137c2a488ed13d212f40ab817507a20f3c71d8e31082e33aa4ccc763037d25de1e883cf1e16202c78d4969906a21b24a3c83b0b4511d623a83aa9257355c4344925814e357247cc02f1e8224ac085899c8d5b05c435648f1889e156a375c1db01d51b6601789e08d5b16942eec84109e1081e3ae8311078500b6103802d13b1081e69085dd11f2081c50f83810b1605bc49285491426154c50484e521c61d0a2eec8f907461ab450f85dd13321b6447883970d7e174c3b1875f0e9e032471f46ad9a56156469587a90d7e27b469f86ad0dd623c2356c5dd1332172c1e88013079e1ab4688815f02ba01d467846ad92d20e042c586ad052625dc25c86650d263d72356c58b12d20e044a386650e8a22f444984b90c721ab269fc9ed0bba26642ec85d307a20f3c1ca86eb11e235c414c828f0d36251c4bb84b90c721a4c78f8f151e4e105c0778d3e9ae327b42ee8999040e0f441e78d1102be057403a922d1b620acc9254d2b91f205bc49247a98e3a47f2375c3a30db223e22eec8f91a42287c0b789250bba1b243d445dd91f205bc49287a911f205bc4928d210582081c2e583d1003a004c2ee83cf09ea1bbc0948dd71b9e1bac2ac8dc513da1ccc20a8de09a430e8c47c86d911e217642e987631a2f471c3af46eb863a1baa427d315109e140228fc51f1a2e34823cdc2bf0f35349625990e4996b137472549fb87b238c247cc8f9005e287c10389b58ec6366a47cc02d13b200bc50f837f040e23e44da811d141216140b387bb1022498c86e49b5805e287c47c801d0026048c47ec59520f523e600e801311f90f56398824f8e421d720dac16f049d00b610385d3003a004c19983d512ee06d4016835506a60cf4090894703a2495c4da402d836a0ee41d983d512ee0ccc4cc8385040e17642e985cb005906d60da8a1f0ee2172c2e985d911f206d450f839307aa25dc1998999070a081c016c01d0026019c34d88f10d260a7414d8947036625a40ca821d196a368c3d88121005a26d247cc3c3036a1dc450f41b5866606d447c85cb002625a439e82070bb2007434086651b6a23f60948553024123e61c883bb036b06d414d8eae836b1cf41ea83330bb2174c2e58013079e25a40da88f90126027405388f113f60a744a381d10d02199424880ef1cd923e61ea8977043a162c1998999070a081c93f816a87ab1dac1ea83331332081c2e5801d00263c641e18969036a0d541a981210e82251a1eac29500ce23c2199c38f0ed64462103c013040e0f546b888fd040e2494085899907aa251c6ff88f907a20f3c69586e5069227b4199851e91fb081c49283d5128e004c4ec816f1a5627b4041806111f90f5608082071bfe2494085899907aa35d450f48fd840e37fc1e788f907a233a467384150aa227b247ccd2511fa081c00988f91ae3020c695c2071a5523e6103892511f2042c4cc48f9840e04046b88dff07aa23e247ec101040e37fc492810b13320f5450f88fd128e35d6692802f1ae324940b789d91a830a747a94d318e521cac6904d2591e2081c492810b02da437a678c1b105e523f647e8207124a33c439483331a4a01844f68d2b8aa237fa199c1d7040e249408083329a4b1ccc39483cf1a4a35c468d4cf191fa0f3c6788d2b1a6234843958d411ae313f450485510a7a35d2698c207124a050c6764cf1840e24940a0814500c227b42a885471412043c4cc8e25003a0cdc09e48fd840e24941e883cf11fa3c34698814500c23bcc4f6872b0aa23c8427e8a0891fb075c103892502020f44394873311fa3474199d2d1065a0c9c4ec8999066626d247ec7330e52081c49283d1079e05140308ef51dd227b427e855114110cce1c783328dd704c44da42078aa6282410381151331081e103854902c2154c5048a1309ca15644f688fd0dd60f6427e89fb07fa167c29288531eb239a48c38a1e8dd727b41e883cf07fa12e47858d7101da3b1a28fd041083a108c77443d5879e0f5437585950a3d081e0ab855913da152450983d1079e081c1fe8e2e840f15644f68553141213f46788725040d33c61e883cf19e238d47214d7593da0ff450948fd91e223f46ba86d921bd38d620b8e349d5f23c470fc76b00cd35d608a87a891fb154c504811525f6)))) (q (q (ReplayFast.packedGroup 6 0x355698383aa91130dfc44492e299b7205c42182ec93fb27f466d891493fb0434085898a933f0e7c7e649039aaa25fc4cf832b120525ae0c6818b1cf2472c762495b93fa25ac331895a8243367c7ce838f076a36ac0c6818b06a637ac09087331b3a406a6d5cd9f1f3a0ed474a49fd8cca199c4fe412180360044090893311ee25140858d8902e223da6cecdab1ee6006c0088121031636727b9c96502e223ea6cecf73128a24840ca810b1b393dce0b888f7032a373e0c58e789b5726540b888fe9b3f1dac1e14d6d943619944b249eb831e06441c88376927324e418d8159124205dc483833d12060ab47de892713630e4c7ce49398baa1734008818b1ada2484885855907f227ac7b9893913aa04c44d8831d1b72105c6dd4d6d831605d40bb8d9f1192241c7ce83930722249c47d86c91b4a065447b829d1ad9367e2e680110ab20fe46d589398ab2175488591370f52062c73389391b3e3dcc20b84231ba536ae0c6818b0f52399c67b893699b7045447f49ef82e205bc4ea4939831a062c4f789390d92402466d4d9f831a062c6e78d9f1b56334436481db129140266d281db1b593aa6754919f04bd401e0c6801b03220c6409e4deb8aae1da46f54ff782de23727e8c16d02e6241a6f5c01b01a1337e6f58cdf1c0a076c6fa4def8f763d6491e826d1bdd3f1e1ab80751ad925be1ce839f12dd3ece3b491469f530ab489c4f91a1ae1e540164f7399a63344665841519ae1ccc3948ccf059e336a7b4cf691ee637442108dc89ee7105c20d8dca9ed3334c668841319a93d8618f8329133d3d4e1c2816f265d3d2640790269aab3554190831d120d355647f832513050836672834119ca08347a480cf067a0aa46aa4f49819e004400b80b89e4f005c066420d813a08344968f218682339278fc07b25d933960c6819125a5338e70b82371bd9083678f80cf041a033c67281d7031a00440c58ce28dd71bac7014ce599ca3c6e1d98f9c99cb033c0eb82a899c73c6c672420d9c1a06346fd818b1bda063480d81db041a338a78fc1d7019e0634008818b25fe3c6e098807c9e2b0ab49aa4f0d89663ae2107c071033e083a77ac1c71ffd295e90e8a4f0cc6295a2f7c5ef10d1090612080da9db7037454c4e299c5213ba764c393224a1dcc8c583bf0c9e174a2c1c7370b061eca763c59f09763b0e1fe84a89d831c1434c875a825704ac3ae4eb38b3635ca757c13d001e230a74dc38120fe0eb2743c3fd0a4939ee3b6875c9cef04043dd84ee92d316a44b4846c9c8705bc1bd858b265d38d62b48524909f16443ae812b0ebd096e2c28115109d092e125825b06ed37c60c58df09c4b019c4774dff8eba3e7455a4df184160a0484482a3054e0e4482446fd8052108402686fc9baf022c01f80129b6b0e3c8944da3a46e453a6bdc39906de0d143a986730bc104ae31387530c9604aa6bac10b065648dc0b14d738af2169a6b8c58f09aa16d20e7c62b04fe32cc0e7401380263d82217c013085d357e00992989aaf004c6bd4d3f8026499a296c0130a5912160098484853f004c14f4d2b80263a1a42cc01310b134a6009931a9a43004c9214cf180264aca55ac01321212a4e00991a88e07004c3814a1f8026458a509c0132195283e0098e7a9413004c7a449ff802640fa4fbc0132011178600985e0803f004c00f42698c2e01342f581e5004e27dc84b89ff00ca0c84134910293ff17ac7e849f78c2e17ac0f2902e93e70134102893c93db0e7c3f78815075127a600486ce8103039c04049e181ee054c299813d210227844f1c3371ffd278628c81531fed27467b98aff02da2a1a4e5c4e5137f160c8b549a5807a0fd2093c0f7029e00e4093495d863a4b324a5c94b0cca198c5c7494b986e199c5cb493d809a464249dc1f721510bb625f83b082cb04340b240b386ea0dcc17640ad802602b4059491d82162ad2489d0191aa9243e00986052065242e0098cff10b10f4e25f8fe08027004c1e989e0919f22fc4218f429143133c80b44f98afa27421e8c4cf0b550f3e1bf802f8afe3f32016c37b06560eaa009c93b005a0f442a1854d0026233c7c885b10b1e16bc1e789f709f200bc2578f1c879f13e41e8816f005e244c2578dd0805f0ff448e4013805a004c485854d0026272c2a18411119e043401788a10b1e3e42017c41100260f441e789a51b9100b648783d3005a15544ae802f13e5243e487893d0059243e0098555137e05bc48749418936393a49ec01302ee05c44854013802624ee1e9802c925f0a6c7b2490180b6036a120c2410b4923863b3875e91630e247b74687a596076c0f48eb68bb3278c6fc45d386160dda2e5c8b1127a076473b44cd871e44620d8c1711edd007611b8eda803334ec0ed8eb280271dd400c801306a610d41e182910199004e2ab8543003a004c19e813c80273e442ab85551202163c2c8858d0bb2174c2e5801d002600641e183bf07221a1c0d884cd0192357c32388e119ee24ba266c5550b5e174c2e58019019a09f432384cc919f007400985570a9a048a266c0130aaa423467b88cf099a24ea087c58309ca043c8b5493d9d360774761492f8026006406085cb03620f441e7893d1282252c497844b014e35fc6b98d61217e35da4f0c5570059228645089be93b30cbc7d4496d82e23854278491787223d9247cc7bb2221) (ReplayFast.packedGroup 6 0x33cc0ad8e08811b182c44f403183ae009402381eb03ce33cc6fb902f0c161e7408e81b2804b03bc0f78e45011a00c471584451ca63664208844319e607ac012906f110e3fcc72f87251cc503be0188e2b088a394c1fd8205207e03ba1fdc4451ca617ac2f38df7104e397a077c1ef1c8a00c471584451ca636641028df71cea1f3483780ef1cbe41dc679841d004903be0188e2b088a394c6cc82051bee39d47f7888303de39140468e1b0a723fcc6798419007a230c0778e4e840b07bc72280311c56386c2228e531b3214e4679820109f507be2168408832f1a8472e408d888a394c30a86171c8a420470440319c36111472986111c3600c4704808d1bee01240f7408d9c3600c470481f5032e33cc2228e5303d202320cbc03d0886430a046c08d0e56397a046ce1b006238240fa84451ca602340cb8cf3007a42f20cbc41d1d123912046cd99222e3fbc4418445216e394a018c4451ca636640ff8df703ba00c40468cf3009a065c006872b1cbe445c3e287cd1ece41bc0e1893d04d6033c066419783fe37dc2228e5303ba00c40468cf3009a32bc0cb8d5b07f6397c303851707f210b421e8e451c9e126c102922687f7111472981dd0bd60fec6cc419783fe37dc2228e5303ba00c42f58d99032e397c1fdcff5222d065e2228e530c0e145c1fd8483017b02f4727408da12e386a018c1ff1bee386c0188cf3007a082485e40318822111472981dd1c36013420e84251c8a393c018800d0086356c04687c51ece070c13590da811b366488b81971cbe460400040319c3645dc0008031045e08dc6ad886f090603b42e28ffb011a144424f8406806345dc00084451ca607746cc803106621f147b381c304d6419c314869b0b8e0fda85ec4112185425e22188b283ff386c024860b03fe434a308c6170c22382472e81f5115d10fe0f3843e9fbb3f7470449f38d46393a413c5170f3911163968e6281a703941058444817b386c0698d5b0116038405e904081a732bc30e8cf3084a034c35089f28c3b386c07284432179049e272910480a3187402881270fa6209c84b923b207542460f58cf2a0ff41fc7155083887211244a08e44a0ff079c6fb848700023e1c833c69d1cb941063518000a07f079c6fb50339bae366223fc585022a14021fbc3f707f211fc23b85070ae940be01d80829a0f0e2c6838744a03313c4420897e9fef1c1c7e3c7630eb9007600e8d6886030dec180497f82e2470a0b2c58502c9202e20f880a8bef25fc8e741fb82de4b8a0adc1fb02b5066e2fb819a9eef0dfc9084f738ed2444a32ac6750ca93dc61d08f7085930e0c16446bd846e1af20dec185037912362c9848c840b01341024301863a0c02136c38504d9343e69c8d0e834b17e40d24f618b3e4a2a754c38b1eed17ee2fc85fa93a70e644e9412b8ece04ac4704e258ec612726f0c76b228d373e267817f0b5515861cf855d0ac2129c87b884506be47a223ac4750b4d213e3b2884e9b8b23746d5cdeb02ee23ba0c7c18f03220b6a6d2c93702ee25126b5c3911ad535d60c58e769ad7176c2e6818f03163aa268bcdeb13a9337e208841d0fae391a505cdeb1f8e241a4f7c18d1b9e3a940ee8ee0920f36ac4f7890693d727ac09049fb9bd62512464c5db0baa345a094c4c313f5006e4d489b11f3a0e641cb87630022005c05c88dd00361d7c8d78d6b1c3a05847fb81771b6e2324477854f025126a66f589b10dc2063c0c88377073208341bc8a0b0afe26a44cd816914371eec43482ec933715fc4cd84bf073a16747f04a158dbe37ca505c0cf1bd61d8c71246e18dc2033c0bf914c940b0c747384a0186fe47124fec4bf01b126a68aa8956933702744a849958f7621a48e64983870a46aa4bfcf6113060c8c4bf498f8a0e14ba4c5c37f1ae923de008807d127223da49fc57f1e8524e60c6818b122b337c39789ac91ff37ac50d48c78016260a44ac89513d624da44ac59b09f119261498fe1099e23421a1c6c70d86170a0ddc38d02ee0c8c1d54135831a0644384875d0e620c62005c00b1bd606340c88f73132a04d40dd88730f261c248f38318837704d48e1813b131d04d61bf897f073a0eb440b88430a7a470c4c7400b86fe24e40bb857f0016282c4cd93150f76204443491c3142a406499783ab124e0c7409a89b6801705dc005898b037627f447f8f4123d61eec4c7881108d604ec4bf42338b3a22520ddc13112fe0e740bb837f075a205c42191c30a92263a005c1772666002c2bf817713fa24547a08f530f760e7443489a9238604ec500400b82ee4ccc00581bb063a08ca0ddc17726660dfc0dd92cd046704c44d441bb82ee06061bf818b010f37bc408400b82ee4ccc46387370afe0dfc0c0831b06ae0d0c49f89a9073a4b341568f972192203c40888030f7608cc04386491e8200ac082916d037206ec00549398b9a177c377801b002204a46f583a3031a062c50d8995140a4ccc36481151b5627bc0b989391b4a36b46f488ef00ea251419481dd1b8a1cbc6f05019873a04ec4db50179a0e206a73bc58b06fe0eb473b8cc4916f087434988b71035402634990f69deb0cd477a4e778d7e204473b82f29f9b0e541334f918afa0bb27b9c17713293b16398872d265936ae4f781771241336e2be8cda8fab1cbc70e43639f220d8c3ea4d9f855a1f526cec57d2481)) (q (ReplayFast.packedGroup 6 0x6060c6818b1d763a5c0ed8d4682bf06340c58ebd1d32076c6a4415da1ea19b4661411d8d0e4b2c73781e31d2503be3328f5c817306041d64087899e47ca00dc57d1b02435a00bc395206d0046043801b002204744ee8f2711fe05cc1bf857f099e0a043b0859d0e123f841ce89b68023057405c8017023a3c9c14580ef126e0044846893881df3c9c00b815d017204747ce801b0b160a2c1ca88c7036a23dc1c0818b02620a042fb90c501dd057608e808702b71b842ab8fd081734c4c3af85db0baa1a6a00bc11d054a006c15480870022005c05c815b0ed21b84790815d23ba255a0aec3810b1647744b28951073a1674324415b82ba0e046f5815a82bb17342ed868112ae199404e8d8282b717342ed868100ce1b841068e5b1aba19944cd8956823b005c0668f9d076e4c4a069c6651e71021e04380d31e362372069c0870636006c069839d073e236c46a828106221d82069c8f307020e8c1d48817108637146f5858b1e8623ba043cf9d023a233400d80d3010e23cc46e818b1b8a0e6c73b839d1e42236a043c11d119a006c47980d311ba0e040c5828b072a23546e288d9010e3f6a08ec01b11e6034c46e83810316075c1548f9d072a371446c832901df37bc92a40d381a603b61db8f9c81a7447c00d88f30e6e176c2e6818b11b20e1c06988cd05220a5c46a868111a208743328deb11de407c7848e97116a0b0c40183a1251e236a069c8d9031a062c0698ead1d0207740ed8f031a4e37c438e875a81a7075c0c680110316340c18f807d0262236a05ec18d031624e42ec408d8afa3a6a040c7d51ef501967d5913b0eb1018e3b7907080a3069c69f404f81960a7a01ac21700760842018c31306ed00963968e508003000420880251c6e1114729841508123912000c0251c6e111472985e90102014467980291c36013c72780351c5600c43cc906f1f7e3fbc44e8887233242147b6845f0002356c73182570d0a1cf43a48e5f21d63fcc6fb85b90d9a0b0412e4031888a00940288031009e113c6798063009a3e147044063888a00c40128051009e113c67980351c5638dc29980290102393c0329227027e05146ad9007206500d62228031004a0144027844f1c9e386c71b8cf30052020472980bd21f611140128e1b006a38dc04090311ca5013e0128e370102111472985e9011a391430a8faf00a233cc0468e45009e02040128e370052034c03184451ca600c4876919881a71114729808d1c8a18540128e370102460a046c4330061014670d84451ca6014400089f3089200c2028c4871bee023472e8f871c12009471b80810062034c72f919d1b3210e40288e4481a7192c0128e370102180473187491f5a19fc117845f1f6d02362228e5300621a842248e4e810303b40008081011a33ca040c0811c12075c2228e5303d607a470d8e2b01a637da046c0ed000200c404690831cb902062228e5303c6077467980811bed02362228e531c36023470481e303ba33cc2438df6811b386c0eb84451ca602340698f871bee07a467940ed9c36111472980ed1c12078c0ee81e119e637dc715803b02be207a076c1d7088a394c4579066811b11147298e2b20fe4242018c03119e602340eb84451ca6386c0f58e2b03c638240f48df701a6000434e80ef1cb9034e3028251224e06bc00682e305ba074c13c85cf045a32cc0e6408d81a6023472284451ca603b408e8e4e81db056c6ad84451ca6009471b803119e600a44418fbf2332117c70d80ed09b5056e2228e53004a38dc0188cf30052220c7df919908be221c837808d1c8a3db4727840b0c62382402691d700c502360128e37006233cc01484451ca6013c90c8883110e3efc837919900c6117c0678515011904763eb819681a7009471b84451ca617a482f863b1c8a111472986171fb902f60268e891c1100d622286111ca500c670d84451ca600c470480351c8a02f46fb81f70c2a42a46cc88b3087e38aa05ec03b1d0500d67ee8031806237dc01a80010103121c70d4035806237dc01d84451ca61a8c70d8e4f04020202018c4451ca607740188883017900c60188e45004a38dc01a84451ca607747df8fef23320cc422f822f01a600045a1840a81a7111472981dd004a38dc01a8fef06623efc3339198817b009471b85e9220500c60128e37088a394c0ee907d1c36039481d8521088a394c0ee80251c6e00d401887d31f7e46647e0845f011b136c72740319d1a0be4013c1571d5d00960138e53004a33cc0698e1a804f009c012844319e5009601280312056394a018c08d00623822046c027011a37dc21e80bc811b07fc0f180270822009471582691bee062c08e808d1bae356a08ec617004e1044012906f110e3fcc72f80f721f902360268411244e10f472740319c36009c0468e5d087a00c4727408d811a3914013843d12810236013842b1c9e02340cb40ef83ae22bc70d408d804e10ac7278e1b0063465c8204027804a011c8788e5f0bce00c404680ef19e604746fb802721d63fbc441815b2132000434e8e5d02ba417c3eb8e4482bb10742128e4522ea393a0adc5190049047601285190f3903be07780251276386a077c025011a382428c879d1bee047413480ef19e50476012861d19e610744f08e4481df0574023900e811b38ac3988e62806300940eb80311c5602346fb81e903ba) (q (ReplayFast.packedGroup 6 0x1a2c189883d07920f2c2524403862614141e483cb22b50c4e1278775095a0c4c2bb85b48627150c2aa84b913ce093c79d8e7b13e21bc439b859f0909093e201824f0aae2422127c4030a86273c2828585021a0f1c1e684ff108e0f2c12789df0e6e167c402424f880614142c2810d078e15544de83cd09fe2134416813f09ea44fc3b284ad08e2237c7b9851d049e13544d08985024a0c4c1908db88a0b100c2ef854d0a0912161e683c9090914162a18f3b141a1cdc2888a030b3e14122efc54d1391127e24f88068a0b0f341e485048bab4a84250451790ae12aa201c5570baa177c20185db0a9a145c4fa45df8baa100c48885db89aa22e22eac5550baa238c25c83cd07920f2c7d987690ebe1d74475868b0de2167c25088570a5517663b781be8bab15542608557079217647b9890502f21da47d985d51ca117662aa84c10aae100c2ec84db12221da40bc8e508bb3155c17c858f0ed215541e485b50a8617563af92251fda42ec76b4509a11e1b3a242c42d21a911e68ef922508f111c61e383c900ba10a2236d07b132111363459140884f0f1c1e586630b0e0e0489188bd106a12cc2364403889a117c2138485080611c447a44278192109c237c7650ebe1d7431391951c7e11ba213c42702de16241e683c9079612cc201897b12520e7c3498133094a285c41e859f0f660db487b446f8ebe19442eb875d0b22459c3a6904b0a6a142427944278966100c2c48555078e0f241e585d50eca09747b9875f07320e5c2ec882f107211bc05389590852337c21345d986fe1e4c3e191b912a625744a74403878e0f2c20145d5889a0dfc47a85d501920e7c4bd45d58aaa0f241e589f111ea130c064897b0d260eb493a84a48b9f0dfc99745cd870212cc349888c8b730c942b7c16f111111c61e383c9079616443b289d30ebe234c34580a70cce11c44188fc30949157e8fa90268a73167c1ce91e90add1136264844c8a2f0f1c1e68585021a47bc0fd45158f764802288c58b0b0a2832282c42d10a61492281c84909fd11361e383cb1eee1624226449f8f1e1282243c5870cc63a6a242c4b30982239a241c6632319100e33184028903140c2af8504888b0e7c25f817f0b3a15847f082ed06be441c43344438d7e3d646ce443f9e06350c0ef8eb6885f200497b8f14885b0f2c1e687b288570e347e9424f8eca093a1fdc38123f64902091c5e70a7100fe01f933f02450ede31f819d1e9e17ec3da82290dae007a189c59105ea415c1f942f5890234e2171c37d07510b7670a91c882570e4c2cb812a85a74b7c86142c79db630b214fc7690eb109e613c810b022a2c2a13ccae9021a30a20ccc2d3115a066206fc0df2369013e2f386ce8017002c027412b801604aa134c00b1af50976005884e815b002c05642578016242a009c00b002508b6005842e841b002c6af4201801612120f7c00b053d06460058d2a831f002c42c418d801634a20c5c00b1a4106060058ab482bf002c381415b8016287a0a7c00b142504d60058a0e8243002c504408d801627da00fc00b0bc1004600f800b811a1cc4005818d0022062c2e5872d0119034e0b08d64811b004400589ef0e6625aa00cc4d301e10046008801900163b140058e1c803300440058019011a26a40c7812114162372046c01900220234069835300320234069800b1f420482076c14f05e5034e8a68d16811b002c0468d6b0241006600c83a3011b00440058a0a803336ac1d1815a8023004449b8019119a26a44a4808d073a04d449a4019802224dc00580c912620e7c1bf8019011a25240c7892d043a3f64656880f1022200c3dd80d30afe27ea069c18b0032002c0c78ded1c3a24b40c8816902ce338c08082c70e961d2417a8932811b004449b80190016062c2c58deb01a625144968fd91bda0234408823711f1034e1c080190016062c1d686bb102100666f58da5002327ac005c0110bb617542e6818d0316002c14a829d05361a6c07681ef01a6080408e815f0d02191c0c0895b0d3e134c00c80ea81a703b42ed85d50022002c14a869b05360a742e6892d12621a4c4d8868101a625220f7c0e5002103b6076800b801600442ed85d5031a062c7ce88c901920de407280e90d3625c4349820d13aa12f40758d371d62076c49b829903de255a106c0110ed223220f7c7630ed227744ea80bd8cca07fa05cc9150bb1002e10080bd017223fc00581ef01920042005c5d50b9a177c0c88d571bd6002c49081f78b1606d20f7c5db0baa1a6c0fb80b911fe02f42e68681054237ac4ba90c51ada0e7c3498d751e42240c78240b99f3a0de405e81f70172249c2ce84bd03de15fc7f041ef80220e7c4bc8293238227644a440b99f3a0de405e81f70afa02e40f7839f041a233c80f420d802223ec4a68f43052621cc496879323b507be2be820481733e741bc80110bb617542e685df03220a3c6ab869b00164314672896f017102f60fb80111bd60804064813303de04c4072829912de02f44a48945112a250a102d185075907de6f581f6840300443b188c883ef07dc00885db0baa06340c580c903de05dc072869b0532251486287610e3a33da0ffc4bd0afa3d720f7c0110bb6175446480c90d360a843b0871703dd07de6f5890683df01d41ab8e6683a7340c7568e8103b6349a0d9c71d0239065e72a81dd1c15) (ReplayFast.packedGroup 6 0xef4556847f0722127c8998a32893f0efc18d84cd0a9a20ac53a8aa51b3e2a0223fcaab0ed60ef41c8802f077e05c41aa8a32877b127c1de8a8d054a14e455587692626127a1decaad14a616dc55587750a9a1334552858b14ea1b242258a9f0b1e16d42568665077a22d445d8fc3109611fc2b48565094e16ee34588848b6f294c1c58737093e00bc0b88a33203e22d4098876b25f62a049898a75055a299410e9290863f065418f8e808abb206c3ca82e2893f15742ab849e8abb15742d6ca8d005e05bc5194595811607ba2aec49f1b4215742ca8a3314ea042c529849f0eea15341e1812506a60cf452092df035a1d022cac49f071e17fa2aec747093f00bc555849f04b914e60bb802e893f00bc5558171146611b63b58e9484bb05dc546408d87320972017c02f0aba0234546846d0aae28cc24f825d072e06d453a449f811a2a342368aad0a722ab40468a8d08da00bc2ae849e8a1f003c279447183021d821e5c7bb2256024c1ca91a5069e0a9c82a430f869e4a4a046c02f061e152c046430f955a11b4442868b061e294c3478a9f0b1e0f2c88e430f861e11b6017808d8b3a2aaa017c02f155611b42c8854b151a155c3b2825d14661d743af89d3072e189c53a832b021606d41d78585102a2a94449850f0d2e11c432b808c8a1f189c15291951c7e36dc8b3850f0e99152e1c987730da63b2228bc7691c3911b6556802f155611b454685170a73294c2ab8a330a722994112858b1ee61da4540875d0ebe0e7419286ff1ea63e5c864818f14ea195c04981a91f9914e62c5839f1fb63d4c74d8cc51022205453a86570d7e1eec44984ef225647240808093154a46942a58a41152e12e431c85ac8a2f162c0178aab093f45ec1ce8f73150111b60178aab08da0c3e1c8876d0e8e3c6414b830f14c911b60178aab155a294c3478a9f0b1e221488e868b079712b43c5402f805e1d8c1e543cd873e3f821e5c02f0afe2ab42368a53093e3d0c25e8a7510d221cc21587bb1eb21e4c32b84ef225639a408080930d7e4694520876b151a3f6c8df83cb14c900be01783cd155a06fc54f875f13a61d742ca8aa5239a21a43dd931514ea1ba467884f98c4e38fc8d943cd805e15fc3af83cd14ca08947a184bd10d210ac3dd86572256024c24f8a75072a49cc678449fa666127c2a98aa4879b0f3454683fb873e13e21e6c02f0afe0e441e68a65051a3e8c79943cd805e0e441e68297061d0f36953802f8eba0f34546802f073a0fea017c3cd151a294c1c4802e879b294c2168aad02560f34529449f8afe28cc8ab84f0861f1d74520826b077e0c3c70581b922262a02238c75f0d161aa425c854b152d11b6556842d8cca0e2c25e8fd287f71c2454043cd953e02fc49243cb9f062a021e4c92b23990f1e146836786923d42189c7f90fd20e74127c1b92545015e3168fd4800716dc1b38057093e000c21683cd0de20f1c12789c90626273a1e3c49f000626ac18989ae849f145c1b3849f00060f34378837f0a724b3418e824f062628341ce8471093e000c1e686f1049e0c4c1b38763078e06fc4fa43c7893e000c26283fa849f093c28b849f0006285c4c8876308da46cc2cb86570c1627e21b3c367078e145c1e543c7878e0f243b187890b2a08b43af875d228e274c32587050d06180c7ea8f0e879714e402b89df079626e4216c709079b1d84345849f000615fc2fb43cb86fe127c9634367879a14e41e585bb0b7a0d9c21645bd80ae277c1bf849f075916ee29c8057093e1d8c7129263045a40441bc89a7138625744c443cb893e000c1e483cb09623f5a1e6c5b70aa61cdc24f80030afe0f341e5891b0b36426a2dbc49f000615fc38386108a73205c421849f127e000a216c49f000615fc2ce842c80af127c1e4876b00ae402a295c59d243d145e001857f0e6e167424f842c89570e44497449f800616740bb857f079a0f241e5849f0ebe1d74345870509561e3c40391471faa330224fc0030b3a15fc1e683cb0ed61d8c4ef84bd0e6e44142f543fb8006166c1fd408d8b2a02343a6448585363a521fdc0030afe0f341e492350a45093e2ce8003849e0fec5088003143a1d8c2cf83cd07920f2c3ae875f0de21a2c28b852a884f2d0c71f44038e1a1d821fdc24f00063fdc50e4003849e121434584030b3e2844001813b1365000e127861d13ae127c242868b0806167c5088133124605bc2c5873d0b8216fc00185bb0b6e16f41ce8325084e3d4c8bd888907f627a486444038b161cdc1e683c90796100c4034485849e1d843788707090a284224fc24f0c3a275c1c6858b0e6e0f341e58173093e1d843838709142214e44d9449f8d16093c30e89d702e603744cb9333140e162c39b83cd07920f2c260853d1422167c24f461d849e3784508876b0eba1bc4242c59f0b161cdc2424427849e275c2138a1c8c2b1bc480546118ec21a2c2fbc4bd0bed10b621690248c170f1c1e5857b098a25a2300c6651a0d17de2fb8f428bf70e7423a45f790ce3f0c1e483cb0b3a12822f5c3c90796167425145e18de23f1a2efc0c5002114460bf8e068a0b1dc403345038ec6019a238cfd912bd100e3c784aa80af015c7234313879a0f242918fbb1d650c160dc8304849f100c12785050b0a0f1c1e685030625093e12785050a86043408a891b227a2642189c24f110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9742ff868f25f919b633686868bff0974026868f097e1b842be835505da21a43dd8f59071a457489584ef231a39a404981010cae1afc97d8b93266637bc2ff8e850a611a3e1c88649851a3d922d6c8691389080610080031906097432485ad17551926026868f069e308c99986488d1f0134641825d099e15f42ce82ed085621a432b87bb1eb208ac277810108e2308c86b86498aa631f2238c225072a1bb4949818f08e10806100825c87971eec84940038c920f2c001422384461a3a351c1eb1a191a4632b820287970134002c76b20161d7c8579195019a41442e38651001a080c2ac83f92295000e641804d04ba2fac34980030bd606e40988c4680070974267857d05da09743188095013647745d58beb139a04fc434886d0f763d643d3889309de39a48c680db02021afc32b8659000a0f2c61186a3020a000c35686910c6a1aaa381c09f013a2eda324c25d0c920802374c5d10bae1a6c3b0464984ba1ba432486e18d0a1b8465a46e9899e3262370c6630cca2eda324c04d0c2f0d541c892f884031c0463b404d809a0804642825d011e2c840b6837f0aaa3dcc6488c670d060c941ce929e840301343248b20809b09741008173009908d6260844d0f15013611a808f0402143c12e8adf1fb620443dd804d23c62b32026cfdb10223d6473486bf231a195c3dd84ef020244ac04a8093102a224c3d3880f0fd20e7c48c868d0d26130413986ab01b6185c0f1804d1576469457686a300051b4e22686a88a1f1da42494235811e08d4100850f04b91b362aa84da8a1f1da40bc8493a626387211ac2350402023c12e83a3054a05e428b4235846a0804047825d0926143c2aa8bf48a1f017426081791ee62f7c19287908927163c3b485550ebe1d748ca86750ca619442c5825d073e05e41d18fdb198a204440a86bf0f761e9c77184ef0126040424984ad0a1e0e548d282a704c9143e0bc839f0b9e1f7461543438a1e0fe2001c00306851ab6001877a8d47000c99241bd800606f2350c0030f0d1a7e00187768d1f000c40446878006216a2e1c0030b8519b600187828b77000c43b44d1844e07ba11ac201011e09740bc866d0e020e7c7ed880f1022205434984c10fd21fe43dd87a704ea036c2778f730ed21d741b4814525363162100c08f04022c142688201162608d4582808f0eea133478c854d15da2b342258b18846b08040478b0509a22b7c12e8b130b7608d2100c64904011a0e02e92c889a31dd42c784d08c93023c12e816d0c911a063808c588cdb1c045fe46498eea13342a681251b3618ee085810d187113469478e7b110a489447290bb077b1c841e142358cc6132444686a906be0d6c7b14201811e09741008c7709a20ef45d58555019605b42c58c6f00ba16f4611810b100208d43e18321065a23046238b57231a07bc1458657262d134612e8beb040231dc2c7816d0b161da47b9875f0eba311c3458627232a38fc260865110fa2eac318809309a118c67a3912a89a3124c2688c6f00ba036c3d187a50fd21eec7ac8273100213bc73481b91846040435f91a516ad08060b68700811f0974100808f194a2c7c641817901ba07dc61e462d8b162002312cf590e6e0b24811461d873a2f7a2b2d01f0aca22fa308c445170517061d08f148acb210c6e744458d261112047c20104ba1edc2e0808f160a4774566856515be16f45768f910c1721a4439923d22c9023e10085c104ba1edc047860b097e3e44434886d10e61eec3d3879301b60ebc306c1451e81182e1de8f91175621a43dd84f1184616f69428f830279023e100825d0b821edc305808f04ba16f48aa8b828c1709741de860b1755023e12e80cd011e489400b8f9110d221cc3dd879309e23f6c5e9460b84ba033404792251f2221a43dd84f1002e308a2e0c20104ba1edc5908c850afe133c0da8c3f22a62f141ca85c1181608940658f830bdf4b7c29645c1899e15a62bf83c786fe16741e6420184ba080470f43bd82da4772100c25d077a1704100859d0bdd080612e817b0afa4a3c3b5900b201a1d7c3828697031e12fc38e8569072208941469045078e0ddc15f87550bba16745a687010856195c10045dd80b634622b4c76b0ebe12fc2ce856902f615f404385a90bba2e4a05ec38b017917be267857d02ea47742d485ef159917fe8aa8bbc8b8317041de45f788a2024c10145bd84ba05ec2ce84bf22aa3e4443387010d2610ac7e18657094e11442de45c18b822b7c12e8175251e2be43b5875f0d1647745669045157606e42f5cf9110ce1fa413945c184ba05ec3b5875f20161c14947900d0666477438085c084032d945a29333055a0c845b5935104020fbc0c9860c8b83465471f86510b7a0e442dfd25f07c20afa2dec25d02f62edc7c888690f7644ac8e4809304062ef22dbc387243d16b62ce8086877b0ef412e8b21099e16742d686ad187d16b63b5875f0ad30a047d243bd98164a3c63383a120161bc412e8b2102f615fc1de842f187d0ef6947887b18ce302c12e8b2106920ef48228b7300b6189497543bd877a09722b2ccdb1fb514e670f825c893f1dac78c447f85663c1a1ded1551789097612e8557077a152c2d6425d955600bc23f825d226e0ef223fcaab005e05c451943bd88fe2aac1de855714650ef61de8a8d02de00ba23fc3bd0a722a321dec47f0eea) (ReplayFast.packedGroup 6 0xf2e79a83ca85cb188417289ac90170fac22746eb8dd633aa3e2c59d1d71077674f81dd1db11e0e1678dfc8e1733ec12f46f78472406a351cab90e022afa34cce3f0f061a6a0d0c1a1042507667528ee103ba39e2097c12f03b2078497741d99bea0764702443f887e1a8c69381e31d5914fe33a879880d3378403445158bca404a202c5c521150ce67118ceb03be380a134c19d248a3e520d4c57d0af62c5a0cdc57d0af63002094c2ad02160ce2057c80b1ca901a68a3853d080a02bc2bf8069044a14fc1ca8269086e04a450a8a9124a21a640c78f430cea06a4434851504cd04a62a38405015e2a24545853f04d21684543882f025102be2a3853f00d2494421b818f0dc606a4942839504d2168425f84df01d6066c33d88611e7a1c2c057801083371c1c160822f0a4220bc0008e4d1c621abc0cd87c5114a1bdc309872d1c911f4e6b98841239114ae1c6852a8f330e547c544058a7e10dc3cc9251031e06a411283950502098433d84048f3309a42a380690a67168425e934080d3168429f872d0e621c1c2a3853d072a09a49278409097a137c03483e120e641444ff8798880b0b0413485210b4214f42a387d309c225dc41787190e4a1cb42d58e4d1c62000472488690d5e184c3dd884f1136228c44e901d1fe2220c20285331c75213e8558f40909b0e741cf8a5a908f0e0490f482f87e6181c687482b812215d240fc39d15a920161ce8f528a7f151c13488050afe207c5438a6d096e16742d488690f764c542788a8b0a7e28aa40fc4bd103d209e25b8a6e903f20142bf82690b3a16a443487bb1e8214f42a487a290171054723480987e202dc24848058a7a168426f82690e0e451c3b087d70266133c0928e3b1b2209e43968e49100a107403f8cea900b38ec7248415083a38c401e8cea8fbb00f47a647d38b421f4a3ead31514d91f4e4bb8cf88f6b0c747d447a3a33628c40858a728f331e7484c82668f0f0dec1e64783845209923bdc6630a191dde2ce8f0c880b105490c8033080a075c6c890a919d517ce7958f291bb63c4427e85f30d5e0662034c3071c7600047248e231c62380c2f480688eb7194433cc09108b903563ae875f01aa19e23acc5ab062e21a23aac4b115391d2e1ba91d48ceb19ec33a801e8e9315f42bc8aa88d471a8c21f47178e4a1cc417846419a6a202c4ce8f0a8c7b18f4320801e8cab459c32a46dd833e098a356c37b12b904a627081288bff06e417f45cf897a006a27cc68b24a112261908d9e84d337840998d14847f1c3488980c30e1a000c1c984f70eba1d7c806836f09f216fa034c41500d1030e061823f04ba155c0b9816d160908fe11f800301861d943ae875f0c4e16444e986770aaa08b42b986ff030238fc22c9167068613cc2448fb4847f097400180c30bfe3dcc11f8c59073a173a11fc0c3000609742ff86dd0b2209a47b9851d06fe08fc356855715da2be45028acc8d5b3dcc356423f86ca0e745cf8f7724fa08fa36ecf730c3a1b742e7c5cf0aae2c4a36ecf730a3a1b743b785910aae274c56f86e988ca2b3236ec61d0d5b0dfc9578611864a0cac60b449d873212722e7c51d18660dfc2e7810b065616141d38c9510221b743dd903d0e06058a2ffc25d18ee030c0018589013e16443b7851d1846260c3df883523ee195c333875307322eaa1b7c3450301030e00180c30a060972061c25d02ea0dbc001825d01861ab42b9857f099e1c0c7a38ee28ae71d8c3af875d0cee159a27bc763068a1d7c2b3875c8187097406191551755030e1b780030afe0974176886710d21eec41980c318ee165c13440c38b3a15fc04f91ab1306259c8af80c308a60d846118657100a15cc27b8c7c86df097425f836f04ba17fc8aa861086df0974374857f04ba000c1cc87630ebe19f43458c770b3a0bb441d8f0c84d31d8c1a2826906de063c382875a8e1b1d8c00145678dfe063a050c37d099e15ec05086670e2e47342b3847310721e4c3f3870c8e2f0df443488730fbe1e4c386c23f06ca3f62374d153175508fe0508667047d1b86349905c8d731ae407f84f28d5b097426785ff8bfe000a340c7631c39192619288a08bff1d8c0df921a8a73067482442018d12362a026c6931e19000e02685570005001633386a88007000c652825d099e00148a98bc4800b080400241cd870a05a2002c539000a0a3448b804c800b01340e680050a73000c652825d099e0134642817f0afe0dfc2ce8fe1073a04c463341cd84ba01340018c9b0a720e443248003009a097464d853908e22dcc6528c0b02ea027c0988c67039a06e48288d528a733294642817f0af6286c7bb447187220a5c7cf422b871a162c331926b2245000e00182018aae0132001c2010746000a100c22b0402013412e817304ba037461e93330d5908ae02681310bfe0974100817f045614e41ce8470845704c412e817f0a720e74115868088e345545cf422b897e15f4098859d05da10ac43488730cae1eec3c9822b09de0ebc080831b247a11c460b45398a7209722ffc5ff0402013412e8c0902e604c463280dd187a1ebc356c553193d17fe100804d0bfe0972347c3eb092117fe09885ff0c3b0e7c30e45ff82fe14e61c08cdb0759000e00182010bfe14e2343c81b20c221e22ffc17504b90afe37482be8403000c12e81751905000e0018201009a)) (q (ReplayFast.packedGroup 6 0x44d40e388cd23b62cc206ac17d0b3615ec1e640a582fa15ec45988690f763d648dc877b178900a60cd805302fa02942bd85a101aa166c2d388730f261d8c26291db1ca2137426c8449087a111c21980cf082233d471c8e551c8e00a48b840d58af6035493184f7114a18747a98bd281ab1d8c24e839904d6498c3af875d114a184406a86270c7638fc9938dc6814b014c0be857b033602942cd85a710d221cc3dd8f590f261184231839502ca089481b822506fe3ddc7718093258e24ac8ed828f11ed05962bd859b02fa169c439879310d221243dd886706fe05947a08101098a476c1e68b3d062e301a231c57b0b3605f42d388690f7613142318f771002032453c446386fe0f3446444618b36211a1e3c8730f2621a43dd837f10024b1c60d43178dca3882052c003019205f42ce91cd096205f42bd88691eb20f1c48240538336014c067846101860c5c263817b0b42040c052446180a60c5c3b580cf017e131c2d084dd12050c5e02980cf0af608fc263859b245e219c7e1924f0d16033c11f859b0969089e11380172449040e26e87631ca1014e0b8805281ef13146c0405380a6066c07b831708c215ec2cd85a710d21eec8dc80a5072e15ec2cd85a710d221243dd886702ca38945d440a58af6166c2d388690f7646e42bd859b0b4e21a47ac87bb10ce21447e18955175e1cdc8c684ef225611a423181032136139c05285d50a51029620083ff014911861758baa862f0ccc07bc0530af6066c07b825d0b36169c43487bb237223fa07bc0530af6066c07b831711a103de0cd83610d0a1dac94784352016034472d92df035a03dc389906512950d861c988e105d20a142e943178b36169c43487bb062d06ce479880112964632029c17100a5052e1d0846080a721e41b083330336014c91285bd0199014e1ca857b03362294295859b0b4e21a44358f5900b224b491292df126a0a3c14c887b12620c9c0a6814b00a604040d9852d1273090c05941b3a1a21cc40d9875c926b03244528395126a24de0ce834d240d22961ca876323660d1433988a4926b21ec2bd852b0b36169c434886b1eb201644968931064e053402983d512671ea4682493189062d6a496c483189514ae2958c849257120c5424361833624ac2bd88d10b36169c433886910a21eec7ac83610ec612743ae86f11f1a13c4610492b833624ac1c88823125a1d9c497c75d0e260dbc339874e925b15ec2cd85a710d23d643dd84f1090629e2495c82304b924a61ca9037044e069c0f749058906302a468c57b11a224a243cc7090ec21a2c2bd84bd10f10d86278890482cb13947b78165021a0d82494c8011845249e40b884311650c4e15982db044e0e5418949258ef62e1a491cf3f173d211e0be8846919b3d643bd45ff86d20b52230c3270bfd0d8627f836108c10c4e19b86df0fa207ba0cdc8cd0626066c0348ac922aa28ba48cc32b12310c4e466819b00d20c4c0b8813b1fee248a189cde10b42066c03480bf119a05c45448ba7013a0c4c8a44923840a0e7462e842d173508161bf857f0409248681484f0923b200460f491b873a15ba48cc3251825245e02d83270299245677a8b2a92232004538490b89e2304a484c801116230c247ccac922a228ba466c19b119a378468a48cd85d6066c03488cd0af63d0c4348f591bc22b143bd8ff715a1236e51582e11611233e33388da919b066c0348de11fee494434588cf02fa05ec46688f8919f4944345859d119e4732483c8e1050223b23acc759174524162418c269207027c6be48ff900229220cdc0c90335236e1be87fb06ca236a47dc1c7042923e68268a9091ef3e545a848f585560b521ecc3d91ff123ce40091b9172d1dde3458776833737840cd40bd8d2602f2477c3a1116d233646688b490ef1a4c43b48eb853623b2473c1751441238e0ba8a2691bf05d451148dd82ea28da46dd1b9014e499246cc32702950c16193830491ab20045c748d390022f3a468c59d1329233e43388cd9f861dda464cae312da2f5a463c6630cce2b42459c59d2399218607483c08fa705c43e9400589660012189c4bf10c10b76191831285a705c416e415582aa0b4a1dbc34d076d0d8e195836285cf05bc4c54129870a04a216fc2e705bd0dbe3b1836e8e970e543a5442d8b3a10b2456c1750e0108fe034823e8e17103c112828d07221c2a452c7631bfd228e0bf83d28d7b1cdc35e489f86fe35520ddc39d0375226e0b992b88f8b05cc6d14669827e247232dc4bf145d16960b88afe833712f40cd43dd89622c02052d12b231a029404c865b0cd219b21edc3dd07b619b22b4c57b0af22c4218bd1b910022e2a0cdc7c51fee169418b85691802066c56d859d0b5221cc3c9846b02762f6a2b4c5a5062e15a23e2c3170f8922561ca83ca8f8b15ec3e24887873e3f6242cc1fb10022f42002c693000916967fb8859062e221c63d859d1a12169443487bb239214f463a4887862e34243e2c59d0b4a219c7e187c524a102ae05880ab02b51f1634587c49107043461048598b3a2c0418b8ff710b22c223d7c7af15d50c5e0bb831690f3167443bc9470f890c5e7fb92510d1605c45808b090f8a0e3418b883c90df1fa4370486189622a221e5cf5907951bde37b8f7a90b700ec01c80b3247d21661c6921e909f04946cd484183d239e20eec1dd01d5) (ReplayFast.packedGroup 6 0xb861708b15159e199c00285890712029c6928835117a125c8918b228603349441a88bd23190b865678ae1162a199c2c48389014e44043f2880d1a490a5e55e912d15f5001607180a901922c1c5708005162a0a5c2e68b22852f0e643b180d10eba03f492f836e800b038c00280a884d30b84591400581922c1c570839f159e2c5410e86931ec6001212dc1c70682057c9a542478d92096a0b2c58302c902ce0ce8f9504d2279405941098b12199c18040e3848e042407185031469038e1238b1502121d8c14b84b307323944064875d0ebe1c1407480e30d310a5e1238b15159e03242328ae0848f091c0844251958a2c042328ad6848f3dcc3b785911fee11e43af41978d9a44fa0b4cb03022a2b9a084c1090ed605a458a8b230cc64c240b48067146a44540844169821205a40cb8685048e1dd48ec8ac8848f04240cb868502d21dd491041cf813e029c51141978eea065c1c883c1052e3c6456d83bf1572221473d90150622382c0dc8af6832f05a4331876d1cb6232c1c888850e8e192c1df829704a2091c33f81cf1bf217e40cb86a3144105a63ba8169146e2c5c2668af1088f027c8d88f45130505a688a8168860346e405387bf106a34920b4cb170d0a231c72d4127824e0132084c10916463dcc5848b1715fa0c040648ae3018a12cc349856102d21a144638e571c2e42ec7254169873a2c5c1bf83ad101e204440a82dd0f76224c55f81690d520a6404986571226384c13184d71c810c0657e839d162e226c51b4109888e0c0458a810911821e4c7ed8ae108c2118c0648a3488c70e0472c870912c511862c3866315f60e7474d4301888e0c042308f7315ee0e740648adb1fb6203c16e86930fd22ae482e8ac90532145a230cf73088e0c041c0912311821e4c7ed80c9089342e456a43019ee61124287830115921a14152920c860328bc287887b15b60e0457b839d075a20447ac87bb0ed21d74378858b02ce05a48c68e690202024c04d80950cae197c32c86bf08c246945758301020a1b0c0de446195b6488c55c44499ee60e0489188bf1e96198c2c38e9b073a3ddc5144447960e2c042c3866309061c0445a88bd14563f0c41a889301922b5c3498453096601347fc86a5094a167c20a8b050a822bfa1e3c8db158906660648ade82132c8c9018b06817705c416f812f01760e5c01481090b3606643b1907b1c4a1d742bb86f100a6219c43988510f263e3479f8c748333042416f812f01760e5c2308029188a0dfc4bf88690f763dbc7128c5682130b7c09780bb072e1184014819b18b231dc1ce83250ade12d205dc02902120b7c0cc85a10336023c09784610afe014c434886b10e61eec7ac80590f26489496f801301760f1c23181990b3611ac544891722b246347348b53174e195c35f91a4878f15fc0cc8c5d188a14346ce91db2256195c35f8b4b234a1122084c171078e15fc16f802900a621cc3c984470212118e79f8c7a8213014c439879310d23d643dd88670ff2033c09782c1005211ac4e091eb225613bc8c68e690126042432b85ed09a2199432c80c9078a2f9c2348b52888f00a423082df078e15fc02988730f2621a47ac87bb025e31746228d9d1e821afc08083af06360cbc1798b4b033a206c5cd43c78afe0b7c23080290336326c62c8c77070205c4192918525990b7e199812e833305f40bd8a88825f04bc2308029033606641e380c283330664014812f02e2066c3b3857f0cde0494231805310d21eec16f844688c700bc11f863b0e0602fc6a84199805204bc0b8846103361684047857f00a621a43dd89110332247448c84bd12da118a0ccc57f00a621a43dd886b00b2166c80c8c13122e45645a0904511a904be2308029033604bc3b181b303320f1e0b8859b2032304c60f857f06fe24642fd419998b215fc619880518ed04be0b8857f08c200a40cd84f10b36014c433886910e621443dd8793025e24741e3846b121504be064900b0ed621ec3789115086a031496f922b1f1a149c0d687a90e421c4c0608d9b09ce37e40978e611aba00ac2fa819889e3066c01484611936316461984f102161eec408846b18ee1dac6cd92df026914ae2be850c896b389464a446182e2498c230447f8216043461844618afe066c014928f08fe014c4398793096a14ac63d91db16d21c241598ef508c114ae4348f59086613444348f5910e61e4c40d8fdb23b61c2448a8b7e89a3407c5d344c787fe100433644b58afe066c014928f08fe014c43487bb100221cc3c98f590b42307c61b850d12963f6c8ed88d316820a2c06484bd25b911fe2bf8c9b124230cc159842d176d0ace3848761226a18ac15991e088d30c1437986f513d1118e4508a7088670e5421944619776221c60042eb85d61ee2224ca7d013a2e6a223c90911a910ce19b847e88230df41cf83a6879b0cac48f4317a4d2219a177c7b910a24742175c8511f190b7e3af875d0c4e0e4c88988a506de13dc71f925f0d6e46b20d9d11506c10596429852681ab0e5419b82b3214e1f4417784d105bd02963248be280a7166c2d34029814a00a4029819b0ec60dfc0be857b24c603544bf886910e61eec3c991b9100207ec9638b8920222e7206ac17d05d605f44938922814b00a4029819b014a05f42bd897f10d21eec1bf88730f264b1c8dc8f59096203540d98759124a))) (q (q (ReplayFast.packedGroup 6 0xd6e192832b1831058e0c3816286770b7440c43119d0a1b9a0c0c32b168d058e0b191370622058e0b1818106750cfe1f881ee8677058c06480c506760cfc7fb835a87830e24897435b872e2fb45d68c83027a4b7c2cf80ff0a5a0b649078c7908b2165c2ba433f82c60cec0648bed175a461c09d8c791906167c16c433b81922fb43498bad043a0e245838c250216498c62483a106420ab482e8fcf0fd61fb42b1856b0e721cec3dd87f50ffa1e7c0b5812905aa0bfc05180970bea06f216cc3890cce029c0268fc52201060609f80f90b2e1cf409985531f960b6442e86770eba11640c043119bc20d8216cc5970e7a3f2c3ae86770e9a19c40c0423186423122016c39d06fa00b2110c75d0ebe1bfc8ca855325cd058e118822102c615cc5dc4231a4c6058c5d08b8504422ee42cb837f046241ec5ca42318bc20e7c18e88630ffa204c1d441638192058c2cb9263046204fc3b18ff70eba19dc0c0845923bd058e931923104620dfc1108c5b17fe05bc192816308220e5c40887bb03f6389464b4163986a246462d802d821600b4156816310210b2625c8ec28463498c7fb83a301f2165c118859723be11643b1867703021d7211bd0a5080508c63b186770aa61d743af86ff030204b497341638fea1eec0b3816305aa0b642b1823704620b22110c3a308be03e4110858902de0dfc3b192630eba2e84378839d064a10bc5ca9011242e2efa110c3a308be03e40b788ce81f3001407c822118f20c440648bff193a0e04098818918b60dbc5b34311819231e45dc8c9d081e2ffa110c0f918f200140c38bb9019204c45ff923118b6087434982750fda1ff43b1875d0ebe1bc438288631c7e46cc61a40f3833e03cc00840f9800a03e41108b59062203245f643118d2604cc0988c831892167c0dc833a844303e40028311044109260268fe5266d08860648bad17da08740988c49074204cc1ad8c8281f3001407c8221067e09221b7c2dd06463d2219fc0c9067d0cee139833b00990cfe3318189046909260648311046a0e042c39123117a20d40989231212a09dc062812d0322053c03581a70096114c2598248846b30345ba8131046a31a416e880f067d0db62c39094867f0dfc8134311819206261ab8299026221ec062812d031108860648220852f156426c423598d20c8c5ba422181f2094c34282211dca03a42598f3084430884918800501f2094c11a8b85181a2f841be85870a1a23043c983a9063617c41918b3b00ea21ec06281910e5a3d7a11ac221000a03e42e69231178e0874099835b19490886098800481f3061c07c4189841e00420c3c763073224ba08bcfff11561d8207cc005019212cc2298133026248c42c480f9170a2f0c349859f009a43dc3c7836d100e13945df87630f12109c3af40f986fe162409980a70cce349441888391f861f9c8808c090b3e0cfc78640e3822e046c00840c1871a1cdc15681050d860b4436387ad05fe08840de4015830e06244014005800a03e406085430a9a0054588854b162e39ec3b6833315d60494364811503324c4c78c83c30d0a2b2438a86651bc500562a6854b01c6198c3ba80d1002a066478c86850469038e3ba84cd024a28dc58e8af109921604442928f01a2027c08a9225002a10ec6a787bf217620d43a380e2846b073c6c140c18182378407c4197872616443b988610b69038e4638d24818303e400288cb01f2001407180c90a9603143ba8555086a13340608ac915b62c5c55c8aeb251e0e34349821d0e6e065a060c54d024a3fb434288851cf64a3c313919525be171c0608083035a191c4638297014e08d456342979aee35fc66391311ac108d60538161159a0ff46ea41978f622bda093c78d0a5103e600280e3046a03e458083c101922b6c3b48f73011a1d7c3ae854d01a22bdc58b8705162203f48f087ae81f3001407c81271456065c1158b08824f03e400282350b12032456b8fb3011a15345828b091606167c2298737024d03e6071800501f212cc3b48fb3032e0a5c3af80c30aee0dbc345877b08a6167c7d341999ee63ecc1f140f9846a001406487691ee63ecc046875f0eba153406884790e0a465407e857723c208a41bb8379062206645718add08a6167c33180f886230c442318469863a0f1a231c5cd15e10f1e813880f0fd21fe47b843118b9a2bf2134c59f228908d600280e304d20c4439e8235078e2c0211ac31108c62b2411a8a2e88c70c441c09123117a224c33184b30da509a600280e3062209a45808ac501922b5c230c4b3260509a600280e3062209a456480c915b6103e1cf88b684d3038c0028311019209a42e68ac084d30e0489188bd106a198c2c38268878305cc51743118622065c584836f82e628da188c0c9062211bc58b431181920c442378b08862303241888ad115c60e7c10e80c915c63ecc590835b8b3e114c25990088623032423742e18fd2417214bc6cd11c909a60538d2481f313943ed4005962a03e451a800504562c8a002c0f9000a141451a40f9800a09a41c88b1501c60a6c07c8225081e0c6c2c488eb1646198c1c68483117622f43fb88351a4a024c0b089610e16097c577819311ea092a07cc00504d22c5457088eb16461a4c259866305362234354835f06b60e1c4478aef0fd203e496c829684d3001458a8acf05c228d4033876704d1) (ReplayFast.packedGroup 6 0x1d7c3ae91b30e0a192c302801e83970e8c0f080a5099e11140e584cf07460a942d083970ec619f476f855909c1078605281e1046208fc2cd823b14f20fec52c423b899e11145eb9005073a04c45e44231814a07841188a4914f2296480f8795110d08c605281e1088a2f5c2168b7683c30d3c0f08131046208ec4268381075a20441ca83a31cee3dd41e5423b870215f411f859b0746133c7e985a90cae21a43dd8f5920c63d046ce82a702021afc710423183c208fc2cd823114d208d62bf837f133d08c6098859b088a2f8c102c39d03d715fc1bf88a283c307940f0857d026207ac523884d22f507ae09881e503c2133c09980030b364014043839d16f107860f08a6883cb0e7c10240a58746345405281e504622b4c51281eb142a0c4c56d8ad5073a226a118c1e5014a08c422288a5144d08c60f581e5814a08c451281e5146d08c605284cf088a2b8c5698231158208fc159881f200908c61d1857d22f6021c1ce859b15aa04ec06140a5814a02ec4cc81eb87460a9434041e98f7607ea0e5cb771fee030c2cd9150814b02942be81cb03ca29640f48a47047e031c0298a5b10d2110c06a41e98afa16848bd901f109a22fc09d884300a6023a0f2c57d230a3f6a0e5c0a50afa133c0e5823f0b3646f445088690f763d040a282408397111405284cf0aca0e8c152857d0b42384c1698b810396023c2cd824100ba15445be41cb8a76137a052c0a514f211145eb40a5814a29a41cf81cb047e166c1e741cb873e168450c83ad102e210c0f2808f237a014c26581cb0e91079629e87491e85029622281e5056602920f2c44503c3133c8a98b868397154454d40c78b360e741c0857d064a11d2008c1c706821c2467f914324f6063c06380fd0c860044036821682bb08bc3e440f98b161cdc1c180a702ba43d445a88bf10063d2c88740d39c1a034c6d8403181f20a7414a80310536058c07280e903d2072c5ba8b2f167622dc1d0928f169d076e1c28d4483971dac3af901503020c440e941819c7e17147d640f98062058c07c8c87184a0e1c0c0828f053202d45f68b590b16031407480e50d26076c32b90c707ae072c63f90d70d92045445d884b0901072e0e588090b3e056c64141db8d261d147ae88b5117a12e43f4889318e209cc35381b90c66312409d81ef09d60fac82d844e830303e40188bad0192031407480e501c20a840b18c8717da1a4c3c584b918e2199440d8181116a22f41d087e90fc6224c62482731d521a9c0f781b7032618cc1f582150922113c8c490c4839740041f3845118e218e425c84a7112e1aaa0c0c8b7190d03e607c8181051e2f541cf8299168e058c6208381039605bc577813104ee0cec60c41cb81f206041478bd501d21a4c0728163188200c42c5839f05322d1c7ed8e9b101e195c3f490c704e6427c0db80b88303032407c8b9517aa0e7c0b188b7188105262c5917a81f3058c07c8149063a0cac98f8c68829303e40c0837b02c60a3c60690271026016440887f5101e1fa41cf829916ea08d4591869302de042c13982750292076c2ff41818192058c07c8bc706f630341cf902710de203a07cc0f905320604194832b04ee04c455e418181f20a3c018818103960e7c0f541cb86f6123c0b783a910223d644078299051e03a4062918d0cae431c0e58ae1157a2c6c16e880903de2bea0e5c13103220fc40e5418181f20a3c1d788110f7618b40c0839f03c1060607c83af10223d6486b87bb101e00c414c828f01d20604098812d0bbe3e5c32b880903972db460282dd18c1060686b837b16363e5c44f826d0cae1afc2468551213e380458640f98192072c0c0831d065603e45678131174103e61d2832b06f603e40f2418183022e141cf816f091e4984567418186f608c41cf902703022042118c55d03d705bc0f0c1e12461072e0e580c903d64af45c241eb865607941cf8fdb057620420f2c5f103c304c457041cb875e20447ac90d702c6405c5df8fe9036a154c56740f9843a199439b80f88303199410e862481f303e416186bd21fd03e639b911b058a338411d40318f5203940c0829d02c60a64237829307aa03a407080f910f6072c0ea876110f61a6c329839b0061077e6918e270282370207cc0f902c6094c0eb80cf042a3a140ef8231027613ac82d844f08c61904257846b065630d20efcd231e0235bc77d8eab1dde17a423386fc83030f54072816303020a6c064868504a607840ef8073200639b20f0cb75165e2d9c2308b3a83bf077c0f281d10b8a06ba0c0c163030225cc0f0828f0306074407c832d23fa03941ea80890eae15c40e9418183c20a3c0c081d5115e1d820c0c0e507aa03e40f08163051e0cb40f5813b030203a467b909f0ae202243b0905b0a3e113c23141eb851e039443d8cf70ae203f404482be83d30ee41d981e78eba1d7c142831483c3032415041df86b6077c0f081eb1a15077e75a81df1a7907961b681e903ca079c69e41e99a4607a4780436d9cfe3a440f58d00865b0cb41b6435b9e02348c0f18eaa865b2dd43318b6683030cb40c08b5884630d6c1188c24892f42941f686ee88f301bc008446f85321a12235c4b318f10cb6196832f1849118e6498bf719161734638436d96ea2d645a38b6716760e7c1c0832b06d910be3178cf6882302c48f6440f856a177a201d2df0d11)) (q (ReplayFast.packedGroup 6 0x23c0e9861714d9074e0478053047e04fc2cd857f02ea133c2d4886d11261e9c4338fc30fd21a4c4fe824104e61aac35484a901361794091c1e30da1025e09186aa811f014c01180a5011e29b45249137017a29e2047c053014a008c04791370266000c3b5900b0ebe1bc434584bf0b3615fc1d285a2811f45545c54081813e02745c7405380460294047817d012e289c2bf8a6d01761b6453c823f0b36014c3e9886910da29cc3dd8f59105a13bc8958e69231a040404986bf0cae14c41eb83e714de02041fe842900c2411451c409780460294047809715ce04be1c8928f201a1dac051c5bf2415025e047802302fa08fc4bf886d11261e9c4338fc30fd2166c26789010d060f8434984a90daa1aac28a8272811f008c052817d011e289c524857f14da235c097821d07123784947900b0256097453586f114f2166c4bf83a10e6e219c43487ad10a21eec7ac82b1055e14a4888918d012e028c32e866b098d023e01180a502fa023c5738ac303a611940958aea811f05f42d0812f011e14842cd830f0ed6402c3af86f10d160b12187d1591715023e047812b1fee308a047c08f1bc22e2c8ee8c26858b0b148aa8ac2858b05f42d0812f0256023c2cd82c50afa0e9402942c5a2b22e5a142c217006a230a0e9ca2715864774578417d82e2238a040c4bf104d01ce0e98073087d008e052808100464bec0be405780ae416c3b0417d8b4205f4025c0c5032201ac0d3812d029e012c0718133069e09b4867830f0d2a41ac1f586d7068611ea0bec0c5032201ac098887b069e0a143d48f5f054234142138b5a8047020497d8023014a02042a98133018604fc1a7813102f90ade25f8edd208d05f64528ea10b360e540be8a91097a168c4348f59231a195c828926d1ef105f64528ea10b3605d4176886d1126219c7e187e910d212fc76e8c4b0d260b143d586d504e612a4355809b0625008e04092fb0102029409881330186166c09f8285067605d42bf833b06da455425f82c505da18c421586931732008c433886d0cbe17ac7e1889302f90206052808106660adc18a859d05660d6c34984bd15e62adc0dc8273072f0bdc3f84315856e0e54062831505660d6c43d92df027a04d469f925f241607940b888a5072a0ccc23584bd072e039407485710dd50c5615b88a5066604ec29e835b0afe05c42ce8f43097a21b4435889300b20c546408c4b16b6043446c4315a4a21a2c3e9854708c50ade19982b7062a0ccc15b8445088611bc22442d78ebe1d7416b91de88df166c4bf886710d23f0c7ac855108ea407c2378c7288eb2e94237c693059111260b88448888b0ccc15b853d0afe05c47998f7f02e21eec7ac8f6f0b3a1114640446b96aa2d5c8f58b5a86b70acc43d829906b5118e5aa8c6d0c721aaa230ce35094111262cd857f00a621a43dd8f59088a32044588bae888b1f4c80f8ba88887321405e8baa884f02f45934081866602021fdd0f70ada3f3a1e8c5f7094d0f3e68282390b950e961d288668797219c43488511eb24744528881b15510e9625f9268872f1c5c70e436da2aa2eba040c0a5050a02041a680cd07c241cc048836d027a089c89a84eb036e1a2c1398d150fe2210c1e8833a86db01a40cd84e9054a15fc68a900f1c1a362418a833b028a0b121adc19d069a08444b99089076d0cee54880bd14950c5658480bd158902060528285054e0cb443d83e120e641d409e80691a2a167418a86f7010243044d6432d866e1c2408b431594762c9c0438b5a862706e491442f7908620dc7aa85a2858b12fc3e582ec85871674873422182e20e2490b417d89521aac0dc86d0814b02940f0817d026604c45e98bc90b3612f41ce857f046905f60f080a515a605f42bf8f4310d21eec42c88730f263cfc5e4813b17a6219c7e1859d09d61a2c2a882c91799072e3b18597044106ee05e8ac2814b078405281bb03961684136c553025a0a149278599214a1d6c98041cb837605dc1bf80bb15b62b7c2cd83c9243e2b044528ae2837715240cd40a583c202940dd8549026221ec062819100d605dc1a787a9249e156449f8f5f0c421a2c4338b370b3a2ce47e182c88377078405282c5039605dc142893f10d221cc3dd87931e8206ec159826d021a0afe571842d158109b6603842d170106ee0bb81bb02ee09b44bf886910e61eec3c982c31e8109b65ef861d0b72300a0e5c6e503961c2419b8137022e0bdc2ef41cb845a05dc15f893f10e61e4c0e581bb95aa2b8c0dd842d156609b456041cb8b3a05dc79f8be3097a47cc8ed81cb16f10b160f0813b06fe05dc2bf853d057e1eec7a0859d0b4e21cc3c984490587043479f8bdc857f05dc2bf8f32857701b40784285872e1b7c3b188a505090ade1cb86df0ec60a163a7875f0cfa109a136c395126d052e90a814a81670d34059423b89a6177c056868e818f05f4063423582ee344a059c299016508c62ce87d283cb046438b41e182ee07920e5cf591b3a1afc29586570f7615f42198f411dc62ccc0808093234902960bb81e1014a072c11888a514b108c6052823f0b3608d20e5c0a5047e078422288a50b3607ac1ce9263179102960f080a5039608c45238a59119e461c530423187460e7c1188a49110e205c4218ff701863acc3fd8a73045a29c2118c34f0dbe0e5c1cf8a0102020bcc17882b70ec6) (q (ReplayFast.packedGroup 6 0x45ec4518aa8823f10b455441198b420a5a071c0c90026055c009834f01ee032c07182f30232493c2b991b70d2e3f9a08cc013069e04642d080cb01c615243d4924f0ab2030c02b8281050e12f426f859b1a0a085c08f817b0c823ee43e78f2e82f72cc48aa8a44823f28f48ac8b2882334bec00940efa26a09fc27540df8b3a35ca00ec38924ca4442009c5a10582008c00986e5003a3e0c06f819b01760464145828f03a609f426e80ef04f6047c19c8d591572027c51041198192066c7c18395044a1b9408c8cfb04be047e96f904282330e541128f8f22f2046206fc2c10046007400986e51f06037c08cc395044a032c29640df8b260fc408f8fc925bd0076160802301920072020c51905e5007e1a48db4803b007400f819b0176074c001859b01bd007e00f8041235e493a020c01f00260b0401185a1071e0d2414886090082062a00fc013003e03be39881a8803f168400980410b261b94160802302f60dc41b980ef0352062c95a904b09da046422c8245268e007a077c18b09da0464077417b8582008c00985a1008206a40bd818a83531544299417b856a0792020c6e507e2047c020855109be3e6200ec8fd00270b0401180c90026066c00e82c1004605ec1ca81e282f7004c2d084dd0176074c2ce80bb044d037e05d81a9007f16a4434883311f2073c463915e803b0b0401180c9002600741a682c10046037c0bd8225072a06747ca8f4f0dda4a543228211007e1c94549875e82f7037c00980bb0b3a168426e81d3209e088207bc6e30dae05ec0c7875e807f00fc71040df80260b04011819b003a168426e834d01be3f5407b86450ab503de0cd85a104323cdc47840df839218fc10b401d802600742d080bb03a613743988ede803b004c0cd85a10ab6004c05d81d30582008c2d080cb09ba167400e8d3f20863e0447c81cf1ad1007600980bb0b3a168426e81d301ee037c11c885b046203ac35f86df03521a142d4801d10d22b245688f59118e408207bc0130b420b0401184dd0176074c0cd81c101ee07c4136844f0e5a3b7a136cfeb1fa907c679b8e7c8383004c05d85a103a61374944401380260b04249802283631ca417941839dc2210468c40f786ea0dcc3e840138582008c0099135050e13aa009c2c100460ccc8c380c90382004c1a6872f03760aa437b80f680271ea48c382c1004605ec0c1801303470a0492740138582008c0bd80cb036209b40d1818b002634fc17982f103e20dcc1448757057a063a136c2c10046085c143924e83070b0401180c903820ccc0dd82a901ee0f3c4b981830d2e09b413dc23100f909b64d682e5218218f421b92de838301a42de417b8dc61b5c38781c081ef05ec07b423184724b5a0d8c34d048a3a2c8f241a383464b5a0bdc4bd02f606c48aa82d31661089e05f822191f2073c6ac41e3819609ec81b85ee83a7131432d41c1831e1d820ddc2871fbe20820d8cb6f085a2cb20bdca4505a628fa07bca2122aa2ac2077c51305e50296322821880ef02ec5894075816a098a029c0bb1609006603b80188097139408386c1098e1a8429186f50b8500a603a90b080470294011802900a6012c5e5913717ae03bc80f84ab16ed03be05280230052014c0258bcb226e2f5c2be80b280974bec2a48beb0b361684025826d16f6461c5f7924f203e12f434582f7117d014e0148023014a014c5e58617014a008c0148053179629645bb915d0f86230489b901f17ad014e97d8052811f03dc241405380a62f9c52e808f114a22b45f7408f94ba05d40298be7013e02fc30c4053a5f60d3c52e81750afe461c5f78053047e166c15b405394ba45545bd4029814a008c014805317962b4c0b8808f17ae10b44118b76811f008c052802900a62f2c56983930ee219bc88a83bf17a22ddc18d822080a7014c199808e80a70ccc02940b38b3a43ca029cad702e2461c5f7805316f602d415980b317b22cd419380ef17d224fc4358059029a15440308be481df08c456b405395ae05c42164029804603bc569805300522f3a029c02301de2b4c52c817b00a604ac5eb812f23ba2dda077c33300a7008c05280531795023e56b802917cd014e56b80530186166c52e84cf02f616ac434886d0f4e45645bd8901072a22941598227166a2fbc96f8d3f069a3c1a029ca5d099e01a4928853d1fee2dec42f868b17de3a840774023814a1684011808f0266014c0d881b3825a1dac80691370ebe154c3ad8599260106c609881331846303c60f859b07421a4c786883d108a3d643f986e11716120c0c38c26831303a414e871080a7014c047812d018a064403581330046072c0c4876b06aa402c21a875f222a3a540c080e906221c742178b25017a2d220c4c053011e008c052857f097a1a4c0998c230b3604c4607812d184e02f41c68b8b03122cfc0dc8f5d04e6195c3f8823b106e0b2460e408f80a6008c0d8808f03361dac88a81b3017606ea047c1b10256014c011876b251e402c6f084350ebe445443d86f10d16023c25e81c1037706ec57841c1862e25fa0d8c023014a2b9c0d881710afe061c613859d097a1a4c7a187d310ce30847e188510a7a308c2a88c1d07fa11820d8cb8b03822b9c05e8c271fee1d8c33e822d18461d741bc8c210de20bbc0d841c195ce00a460f408f95da2d1460b81710381014e01180a500a6) (ReplayFast.packedGroup 6 0x23e07c857f0176167412f818701761e1c56d85b715c5006e00d808f02330a5414d80f9033602ec13f80e902322b6c56480bd162d046634280bb04be231c110408f819203e405d819b044e166c2bf81f1098a168c4348f5910ce3f0c0119337003e1d8c157401f82ee2c2200dc119046a03e405d859d0036008c476801f15d6023c578401b819203e40cd80bb0b3a168447680c5029e070400d8adf00ee0b6456641c18722497c18583ba829f166422e81c123be412c11b84f28233032411a8118803702ec12f859d048a006c0a781e2803702ec588801b162d078e0f18b1c829f006c4328aca823303e405d82450336053c0f882270b36046443b42af8eee1d7a11ac0c9004608d43b58249877a402a11ac0f9017616740a781f1023605dc1248b08844f05dc58241f182ee2c020a7c17715ad04660bb83dc81f300bc255806a81eb320406f8c26811f15fc047406b823201ac0e48227029e04cc2a985590b3a00bc147857f03e203d425e80f883e30b0c25b8be4829f01ac08c8227039204c42a98177005e0a3c14c857f055e0e7c1588f42823301ac08c802f03920a3c2bf8553029e04cc2ce82bc829f061c017411980d6156401781c902ee0a3c2bf85a109b212f472885530ec604c4157839f0b3a08d2035c0c90afe00bc0e481330262061c062812d0322053c03580f1095a0adc2ce81190aa6006416180f501f31a4c07c40f58b3a045406f80f503e2272c63740f998da03e463e42c397de006c5f442bd857a15fc1628115059231dc1618c848593272c0f18c7a858b320463a82c389063f9402642bd97d62f9c5f4859b03c50ade03580f1095a07242bf81770aa60abc1cf80b307610abe0bb857f1e8605dc43480b30f760e7498a8bdc816705dc4348873055e1eec3c993150166318a158c37f02ee21cc157879301660eac1948b50855f0e1443491f910e50aa61bd90d880a7066c029429d873e09c214bc59f05910a4e0b783cc84ff44dc1b04077833601da008c293002100a61a5802884b7172412d427b82de3cfa0e9c1d3000905fe0bf88a084bf12f400242458ad2001211cc13f05bd08ce0118bd4817704fc05d4231887a0fda07ac1770392089c0648bef097a1a4c0998131189603140c880210aa60ab4642859d13b615fc640811509ca168c43388691f8649a407a8849094e12a4379850108ae115436584c6844f266401742218ed63cc210bc115139502860bf80a0840b263475941f1896e006a0f2c83b0585040e2b9810283970d947be4189831206343b041bb94de45745c641b3a0a2080a0c4c18d1189047e0538d7c82371d8c3af920b0c961e2207cc947059102ce0bb86ac805f154c07c802f0b3615240d9402f816603e4017811b0046047c0c481bb175244dc1aa876b0afe2f04716923d0b5906ee05980f9005e046c011811f22aa06265288a8b070604c43b58a7f19620ab40f8411f8a92046c011837b005e03e405981b30b36047c5288b810afe0e7c1e9411fa2aa298c11988868237046c017817b023e2ea20bdc76b0605047e05980f9005e046c8aa811e8237152407c81b30b3600bc07c80b30262046c8ac82051739046e2bf8a5114fe0e74467817b0ae62a72017c54901f202cc01781b30b363acc433886910a21eec98a811b031100be017857901f202cc1d180c30b363acc43487bb262a0dfc8ac80e3026214445c4402f81f202cc071802f1d66219c43488510f7606ec08d87d4837702cc07c802f1d6621cc3c988690f76038c98a8a49195204c4535411f94a22a2c89b811e836706ec061418981c60c3c53640f9819204cc07c81cb226e06245de8c03017a32820c4c3a3026603240c481b28397032407c81330396300c0f08c7c839703e409680c9026602cc0f281b3175210b40e58c8083cb166c0648023070a15fc09881e11c0e2f7207cc0b3019203e20d4c3a110dd03e601180dfa62a1eec43480de816703e40f281a9016602fc2d0817502ee2a743aa8a8b014e44dc26e868514ae35e20f2c13301f202cc2bf817502ee09740f2859b03c62a2207cc0b3019204c40998023042e05dc11081b318be2ef463e8c03074244dc10e80f9194106ce11085a10b3606cc5d482d917d108862d081b318e9085e0648133016615fc2d08177042e08840d98bab17d6167416c4221836631da10bc0c90266166c0f181310b4206cc011811509ca26fc6228ba717ce31ec15683a10ec61d7437891d110a60fa40a98caa83c712c422985a310ce3f0c42884a725424742059c57f01c602cc0ba81770262078c0d48a73151629fc1c49137055a2aa439b81f1826229fc3b58e950ebe4c4c3458fe314c5078e059817502ee04cc12e812d01c6078c0f2d1370b3612f42d186150795078e12e84e514da04544df8a910ae6072a0ddd137000502ce0598189819244dc071802306aa1dac1e1875f01d2062424b84bd1dfd046e30a91d081670324011811b02ee02cc09881bb175202f464041bb82ee16740f185cf0375078e05e859d18961a4c25e83a1072e4172059c02317de2fa405990d6839f42943cd411b819204cc09681ca81c7038c199811b1a2a0b040e4411b8582046c0e4c0c9004506ee0bb8bae82370d3c19980e30582008c09880f7041a438408d82a91bca06ec179803b1265070622e9270835305d452840e38582038c011417b86fa))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c35582410952048c74f405394f23ddc61b404b8036023c00d8573003e006c00884f7017600bc5618a2701422baa00fc01b0192004401f801f184e168453684cf00a616747c8842d10ce21a45c58fc310a21eec7ac823f085644ac73484ef0cae197c32c80930136025435f8101009605a4101853108a20f9c7b08c1c809700fc0088c27130204c4607804b0aa63082025c59d09ca012c200852480a7004401f8701183d007e00d8573007e004405d8ae709ee00ba00dc023002306a401f8011003634540648053044e1c1c9288ff70276427429e817715e60ab400f82c1030e2c0c09284970d923ef46f382fd1b59006e0088177002200fc03582c1005e028c00d8133018605d410b85531515006e0bb817515210046008857d00ee02f2008c089017a02cc00d8573002102ce04480bd06f602cc2d084bd020615fc51b859d05da3f844348873073a1eec3c98afd262a45a41d784eb163a0b440c682811c31022605e80b30112014c06f9333029e078429e8ade81bf022402980bd016600447fb81e115bd022605e82c1007e022439e80df01ea030c11f9251027604e41cd81ce81eb166c0c140df817a02cc0f08a24811315fc01f80b3017a037c07a8ae30112133c0be878681eb1d8c92c40df86f628dc512876324c611a451440bd816600fc2bf838501ea28ac05e84cf02e2032c06f8b090b3a3e445818fd30256047c43481890cae01a43dd923d22d2073408080930a620cfc0e040f5816600fc0298b051fee2c24999853d160502f6059803f070a15fc2d08a2b099e21f41108ac50126027c11f8b010b36266422d8b0902321a447e940b3817a04c4160802f007e01ac051823f0b3603d410281830aa624fc44580b281eb04c42bf803f00d600bc11f859b097a16a443488730f761e4c98a86ad0aa6318a05ec553007e01ac017823f01ea081416080a3070a15fc2cd8069017a271c25f8f911fa6219c434865f0cb23f0c3dd8f59247a45a40e687430222041404a86c3098e12a402b868b0d3a43144b98ef281eb00fc160802f00d6028c2a980f481471d8c931839909ee1d7437f80a2802315fc8c28010830715f4267860b0b5105f62cd823e8117022c0e241718b4212f4081412b885a2b1208fc0bb160216dc58440bd952208145454089961228dc568887115c500fe01f80c9011100fe044849f007e1684071802f017a1d9c09584bd0176137405f8aeb023e2b0a05ec02f01c600fc04485a10ed63784806875f000605f42bf84bd031e166c05e85a902e2021c8ee82d310d208e42158b910f76066a0b8c02f025f038c578842d158502f6071803f00f9021e0719155172d01f625e8a490b3a47cc53c403f8112127c01f8171005e00fc16080890ed63784889900b26260f0c96f871f06a601f447381ad030500fe0448907025e02243b58f19011237840bd859d097a15fc2d488691eb21eec3b5875f201a063c00180bd0b4200fc116838d040a1d140438acb0337195c1f7912b012608d205ec089120e04bc044849f005e288c2168a36807f15fc0e9819b0006166c01f4089804602f43b3839305821d7417488ed03ce022438a82db0c9e46b205ec023017a06a62bf8171124104be6f09019000502f605e8823017a008c160812e81830e840604097812e12a205ec1a9005e02f40ba8a2500a6378456f40bd805e06a40f281ff00a602f412f41ff8352079401780bd11bd0796011802f15a22b8c46e8383043a014c590813b0b3a12f434981e515f906a6128802f035207fc029842d04bf378456641ff804606a4017838d04be4ccc565802f144622b456484cf0b4216747c8869303fe219c31886571f860f4212fc42d035300bc2bf8ad115c6455451b8053164204ec7a18afd0352219a128c02f057d091e34a820c848b0d3c34a818a82371d7c90586510eba1c1471f811b228e165c42e874c846b15448a5422d899e454456842219e8e07320f8c6f11e29079615683a107f5078e3ad857483933e4c8b4409989ca114c8ad8f0d08020ffc41e87bb10921dfc3d9816b09fe1ce439d809907b505a60b4810b1105061e0b88168824f049c41f411996122c0c01184e5048d03e6229826910620f62029c0530391023e2b9801a80a7032404780530232085c02980f916062b7405e882315950466047811900a60e1c2be859b0a42006c07c84bd1e863f4c43486570f763d6491e912b09de1d0c04981010d7e14c41f381870383164c8ef847707aa388a0c3c0530afa03e494784eb15fe1a2c0c341198036164c04780530afa148407c81c123be1164905876b15ae1a4c08c41c1811e014c2be80f9251e13ac34581198232061e0f28296829f078456e41198aa21692047c05302ee15f403bc60b1e85014e029808f01f215fc290801b1e8621a443987bb0f264c5458e859300222c243b580c9251e0b5a008c0f90d5a078457e8ae3002201da047c2c101f2007c064876b251e482c88a843503ce2bf42e38ad1157e06bc36d83b3063d014e290801b0b2e15cc116876324161d7c2eb845922ce412c279401b80a6006c08c876b1c39014e064805280ef261c55f4053803602ec07c802300a6094402980f9033602ec0478adf0dd201da047c0f901760dec029857f0b36023c1cf825f1fc1023e05d8adb07922b02029c0f90176023c580805301f2166c2db81871611) (ReplayFast.packedGroup 6 0x7a41aa8d71222a001419c805317f62e042c5838d0966114c053847310721f0c0b5810b099a2f42029c12706aa44546b881e90192014c26683611f662e0c2258bd286c33ecc5fe405383d203241aa8d71024e445419c8557000a40b439b8555099a2f3c259805286ab1dd409341e9824e065c2ab80c9180e2b8c2c2810d0eea032409381971ae244546008b870966114c1c480a70cce10c2093c54d0a8607a40648c030b3e176c5fd84b308a60d843b483550eba128c378812683d307a41b2855701923ecc56f8f7317be0c941bf816f242d07a6226836503d2167c0438555227e032445c836a810f021c42b829686d72fe45f88295852a3c320f4c59f0aae1354002836b22821a2c78681e910790dae2ab84d5000a135c0648bf1010e07a4429436581921da46b88be70eba12cc22980c90a6a2fac8ad855507fa2f921b0c0c90aaa15345f9435587fa300a1a5c77509990d261e3837906ed0c9e1ce832502f20e9a14ad20510790a362ac819a8347068c1a54195852a0a341dc83b3007e06340ca8657064e19943c08102832b1cac14a828d077200fc0c6812107660d240f0833d06aa0b6c08c8383032a0c4c08587f70fc222ec05382bd10ea206c081434b86960ccc008435b9f1246321abc9ad22e641a21a5c2d7067f1dac01f433b8a5e15d219cc6650cc62dfa193ca57224a0af4333818c863f0b1415d84890465077e0ef831f19de050c66c431f828a051c6ca43178206198c15e43158cae3d72189c2ad02164cea188c13f061f1edc06e4303901e1fa414e414b85da0ebc40787e90ff215bc12a812b048e06e40a542fd82e604e217bc1b9050903e633180f880d303b403480c685e70dc43594031816a12443ce80748023004401841638022058a002c01100090b1e00882c684ef004413b42538022094a178c0112071037600880dc85df004494042ed802248c2174c0111f950b96008887e85bf004456742db80222a0a16bc01114cd0b4e0088b848593004457042c580223032161c01119390afe0088a8e857b004455042bb80222f8215bc01118310ac60088c5a855f004462942858022312213fc01118d109f60088aa684d3004464b425f80222c6a12ac01118c109460088c7e848f004460242418022328a11fc011178508e60088c82845b0044652422780222c1a110c011190d083e0088c78840b004463841ff8022264a0f5c011172907960088c3483c3004453b41d380222bba0e7c011187507360088c3c838b004461241c1802231020ddc011163d06a60088afa83370044591418f80222c320c6c01114a906260088ba0830f00445e3418380222eb20bfc011177d05f60088abc82ef00445b8417580222d1a0b8c0111675059e0088b2e829f00445a7413980222d62097c01116e904ae0088b6c824700445b341218022290a08fc01116c104660088a348207004455740f980222ffa07ac01117d903b60088c9281c7004464540df80222a62063c011185902f60088bf6817700445da40b39b96376c20a8dd081330a6415d404d8d26167c2c284e50966114c026878f06d6469c04c40ad89721902050c5f90a35025e0dc8ea281231da43ae85672281023e0088a8f15060c7453b4067802211c406e8133072a06741a580cf0262433c452812d00ce01f4260808f21c203b4106887b20921c6410a90890ec1023e1ca819d0d7e03dc36b870f019a412427987610122195c2ba868b0aee1aa47ad873e80f701ec78f80a504fa21ea043c59f09ca3a1a03ec011104901ae008804b00d6320a03bcd6302c236a2035c163190e30942a9821718fd012e00885570062058c0648131246221ec062819100d63104606804b18d20dec3498f4900221fa416e905d16ea2f1c1ab820e80d70044064812d0aae00c40358c3d04661a4c2cf85cd186a02b42a98019187630b427283fd052e215c292406b802203240628191026221ec018806b07aa00449188553041e09dc2478e65093101ae00880c9025a04c40b1839b039e493a034c01126663232029cbd1179a2f3c2c480f88097004412a4023802229dc0118aae807f0044033402f8d164312011d0d7154d006e0088067151d004e090828480230044009801b01c6008c06492851f06062c034813d069e007e07b86948037004401f8023019205dc0ba8a6c8027006c00f80e300260d3c07b8246803f007c064801a803f0044025857f003e014c01784bd025e01f4043856505a616747a18b91048221a402e87bb0aa206ea029c011009615fc00f801b047e166c02984bd0b5221a443688730f761e9c3c9806b23b6032c03b83811fa6031c32b808f02fe036c0a28166811f28e4535828b262e07ba03bca7902fe183406d406b802215fc11f859b003e12f42d488730f2621b444988691eb21eec4338fc300d6367403b8a271e8207ac1ce83af04822b94275868b012d01de00f80110afe08fc2cd84bd0b5221a47ac8d9d07023f4c32c865f0f76219c4288077200a0e74098897d22563d0404d8095011e154c60a408f8b36139436081070113131c2924077870208fc2cd8011026229ac1ce8fe080d70044025823f0b36007c5788a7903d60e740988c1a80a708fc2cd8011009615fc00f801b0b4202ec25e84dd1e86219c434886d1f861eec44980530702487c7e98a710cbe4014895839d0136304c275868b0502)) (q (ReplayFast.packedGroup 6 0x41412f88030aa2087c1398041037a06a2055c0c90592003c4948395078a06a4132817d043606e414e40a58aa20102032c1b503c9004606481630156004406384eb026208dc0cd8065068201e40529079121e031409b81ef047601140cf825303bd01960b180c7009a0884162812f065a0704154880f1f861fa40638163058a1a4c055804d04420e7c008813b018a04dc116905d03de11e42cf818701623c3403280f0818f02ac0b1828d02c609fc0268221064a21ec162869301560e7c008812b02a609ec17f880f10220bbc3f487f50c8a01e413a907904260d7c1a681930382042c16a406589a60b0a008c16301920b14349804d02c60884008827f073a003c0c38065001e01340b182c50442004413f839d030e0b84407401182c6003c0c38011009a08842758131018e1a2c89a80ef036e0b1410e8303110d01961718325022e066a026c15f009a1dac947911501c2059a026c76b066600440a781d701924454103804d0eba0f0c03280e105be1c1c0f581890216054492b414fa51e0324070882305a503860648163029e0b14070833302ba057e3b5843482bb19940d181710ed605720a7c333029e02ac0b1827f07421b843f587df07820b0c2698693045e032443d80cf0022070415683e9196e32ec65f81b905de060403c823b197a03c465380ff0cc211f437e8cb8829f0ccc34980110cca0e2c3c584ad097200a445b83a1056e206c0ed88bd029e1f8c03c90872201038619980e082971994349827322123aa2070c0c9056e23bc11940b982be0c62028c2f1075e0bb440787e90ff20144164817d049e06a2028c14b0aa212e4014400f832205dc0078011072a058c14c828f01c2031402880b902e204bc7ed839f0d26162c4078e9b0fd2195c91982748173039405c419182ee003c0088299051e0a6c09c80e5018a014405cc357231e02e20bbc00f0022058c08b8299051e0a6c0638177044e0b240be838106de0cb40d44177801e00441ca8117051e05dc90580d1056a497a0bbc28f001e004414c829b018a01441ca80e102ee0cb443d80e5032225cc844872f0e4639aa0c8c3d519ed003e2aa80290532450414783ed0322003c07485431d1e065a0c8c5552159012621c8fec801f03a40078731001e153445c804903220a64147822f019e155407285430e660fcc87c882f1fda178c2e281d1023a19a40f68da6801f22e42a680d5018a003a06ac55507e5003e2a688b90092064414c828f045e033c2f185c90b8a171c1f686030bfa181c22e81e903de04ec06a8fd503a2003c023803d09e6077c67b8669035e15d40f385b103db36bc66e8dd90f8e377a0f4c11703d2150c96f41e98a9a22e42aa83f483cf332c0a38d84835f36fc34e8dc280930a64121824d0092427c062852c832f03940564191822e065a028c0510ae105de0b7813882d7198c180412787da146a08bc55900a5013e20388290c520a7a020d1130e621cb43928029097213ac3eb868b0e120be405580530276156c27a8041022e3b3c76a8ed31d7e18d435786f9114e227402782d1059e36cc73980450269045e25c83fd0b161e2c11c81bb036a08fc06a81cc8157058c029819b0156049c11084eb0fae045c09d822c822f1c2488982f9005212e4029852107fa1c9439687310ab613d40208ecf1daa3b4c75f86350c6e1abc19585090df1010688987310e5a1c94384801101ca03a44f180ef022e19040f68040824f4a3c055c16300a6066c13f80ab07460ba4093415987fa167c23040ab82c609fc110839d00a6066c01480c501920b14349827b101e1fa413982ef0d2612e40b1880f102a1fa47e188930dc20a5c3548187045a195c14c815b01561b720a9c36906ba27b413a412b8ffe1ff43f788130abd049e3ae86f102c6032488a82c5030e0e8437087ed0ffa0c1478a812f1a820702063c22102de066a029c5570266014c008846d00d5014e062819102a605640ab80c9026221ec09980290aae0ccc2a9924f0f521a2c8528f5f0a5e014c6828177010e04aa029c0c50322032407082a1221a0e540d3893904ce11ec3be404d868e004423640298052155c01485db0052049c0268c6b0052049c0268aff1376014c2a68fb318da05ac637404d809a00a406381978bb60012026c0291ee6065c01489a300a615343b48fb3189e35c4628810d009a31320cbc13f0052014c06483250ed21d7c90580d10ca603f41a4416b821a013208fc16f22f5038e2a68c6c818f155c014404b8b3e3c32014c029019202f2014c163032e03b40b5816301da0e340cb82af07421cdc1028029017608742ae881b116a1fa440182fb04dd00a61028163032e0abc135887b00960c94191831d031e047c01480c6809708140b18197055e09ac43d80ed071a0e841d4880f01c6063c099804b00520b7408f40e382c603b41c683a10752203c3f4858b212a195c2e680e3016a1a4c7a980c7078a047c0dc8272832f03b40cb8131031e06bc9478204835f162c1cf816f1fb645ec40884330175065e063928f040a0e7c721818f0266012a0b5c2af074222dc41180ba824f150c0cb80c90eda221473d88cb241635c40c0862703aa171c2aa84cd086a15340d7864707e6155c26681e7251e10d402b8005024a4b7c041824901d20ecc67b81df0cd2252c7b48b5f16522d742258b6280a7153409385570192) (q (ReplayFast.packedGroup 6 0x40c2cf858b026202a408c84eb0d160a1c89a829503c20af419580170c02063200bc225002e032405381e1020604c405481192666042c13e800b0f0a02dc1f886570469029e26080a109ee01f600d837f044a019427586310b161a2c34b8281050e024c7ae865700160994131837103560f5405c401b801201f439e82e9003501f600482bf0022060c03e80dd250a03dc12287b680fb002415f82210022060c115820f0b1613040e2807d0062154c113880102161efc3c287a70cae240409c828b262e1a242a884df1b2101f6053813304720714110855300f9029e3db82be814b00440c140a182621eda03cc0dd006101d615f807500f2025e09987b680f3037403c4075857e088411c8097038a03743db838d069e00440c1812d072a01d4050801f0315028615f84c10022060c2bb80f5054e49b48288693062a099204bc2bf0442025c115820e812f164c03ec21704a101e611087010062164c107407580ce0c44113406b80d607aa037c59102c501ae33281c080b70884035832f0012040c02d84c10f2101ae0bc80090205019603281c100fa0372032c0650262066a032c4c104420cac0bc83af102a1e9c0328901025d01962608221065605e41d78815112613ac34586ab0c66071c1a0800b050200d2030c09d014e0af2029c22f013a2932028d29521650136192832b056d012e164831f048d011608681ce808302a406e4031838a0944999822080571a2c82c401989d2477a008c009057e006c927868b20b20ba2004c02b009a032400c80f50012060c008813b11de0a12015c019009a08e42cf8057019203d4004818305b2083c062804d0192006407a8693002200240c186650f16206c45b84ad097222d445e83a1040a1fa43f18893050a052c35381ef027218cc036880a80330044015839f116e0064004823f00560044349803102fe021c05d855905be05bc3ec81fa80630064004802b0022045c349823f05be05bc7ed880f1f860a5c2a880ba8057032400482d3002200ac0178117059100ae00880c900120b4c40d88bf1e9601341768131059207ec0528246803303240088019005600bc09d82ec805f162c08f402b8022006433285490702032439b82c90b16206c1cf821d212a22d440187e9027606a417d84f9053900662a4800905be004400480c905a605bc7ed88110f76472429e817e801f0e7c72140098012003c08b8004801f00442c58019019200c4176800f0cae05bc74d400f802203240048019005604fc2c5803110f60bb4007804d005e024c020831b05e20edc94340418b160e041d488110f7605bc771402f872a0324018887b00320bb400883810012003c02683c504ca0bc410d9095075203e4331880f0562048c3f4925d037200bc138403180320024064801102620014159802b8b1605bc029866300c9006600480c9002201340b1820f0cc60064202802b006238fc275403182c60a14020824b0c0a146c3b086f1231a22d43fc8031034e103a018c0f5038a00c42e08226808321ec0078041008a43144b98210808b058c093404190f60a1410780f502c604e40dc8d630082146c05086030df63a74073846703b9010686289730b9500ae026802a8033013400c802b8126002410780110b0e05aa00cc011009a00241078663019203d400782630032013406480f50062089c349802a806304cc035402b802201340e28387001e098c0c98009041e00ac14283130fee22ec241402b80220134004820f266e22d47e1804d0276012c11c4019878a24a409c828510f6025a004c00f016a0314004804d00220e342c58019044e0324020865700ea00c4015815b262e1044022827706b2034a020c04d019203d434980110e8a3d7445a84ad09721fa4078820504e601e4037813903de0bda015c0f5044e02d40078031050a21ec96f802b1bf604d40dc8d890272042c1e281c48063003c03a80c5125207bc09b81c5262e00ec022823b021604e41028061199900ae00780b500ae08e496f813500560ff410284d301e2431c03c84fa8057359c0b08db28013003c05a8019019200441c08009018a162c0b782c90d2600c425680e709a63d7401484090cae01440dd808707fa097c7688593008200ac8ef861f08ee3442028c13b02b606a498b836f02f900c6064800f016a0064004816f05921a4c008858b018a0e0407880510052102425c8ecd1eba0ff432b81bb0a7a00c2028c2c900de01e40be81ef06de06a2020c0c90b2602d471f869b0ca219542838494805701340524009801e02d400c80c9002202ac0288029001200ac02680408057162c1c082ed1ea60eb411982b7101e0c947e188510ade073c25c86930a7a05640e64009801e004406480b5003202ac029865700ea197c32c858b0702117c1178737009a033c1608395078a099410d822912520bb417883ad198a15bc864880f1022200c00a87bb112a1ac4277802b0d9e0024307869b2189014e2c583810e8a1e1402988c102021e4c7ed827b23b60aec0b883350ef1014600780b500320324026805080a7162c1c087450f0a230408587931fb608ca028c4d301e2031403c806f1c26056c0f780571c22126c02840198032014a055c0110b160e0405a800f01921cdc02682c9073e3f6c66286931d36203c40886570cb2197c3f487bb0d7644ac277802b0156074c99986c30596) (ReplayFast.packedGroup 6 0x29c06781ff0982005c44d83ad03ca204440a87bb0f4e224c0fd81cf0d06036406d89010046027404a809b00aa05d41f381eb010e08cc066869301ae022a043c0cb0516383c1ef83e5103a37b4079869e802f00fc06e81c50ec60e741cf82b7002e08ca020c0c90082003a03ec1a9063a074a03dc16f00f901a622780ad0045014e04f800e8053003c1528067054d008e014802300a601ec637405380a6008c01485570409014e011802915fe008c014859f00d2014c639838d040a1da43ae86f101c60bac7b740698052008c1028769004600a4102806918d635c405a40698052008c3ae853518de1bc4102805318e601a42da858d18da1394229859f02c901a60118029040a1d7c22f875b0eba14d463786f100a631cc2c587370b5e15d4271885480a701a404380230052014c1024087804600a4102854d004600a41028765037e2e942c88c6d0b0a35c42da8a87095a027428e875d0ebe3074378868b08761ee443e89d1026649a4637407b8a860812034c023005215341024029810e023c03d802900d23cec00180870696153413c80a1161e2c2c4e58ae88143023c2a6834b00d23cec001816d152a2a6c0878a6e80d3150c034407b831e05b403d408f811e01a43ba80870a9a09e4427408f869601a2043c55700d31dac0504023805201a42ab80691ee602ec05e808f073e02fc1bf83ad102601644088f590f7615340628f6f191e2a5414989171036162c1ea808716be008c5d940c580d20314047839f017e3dcc05e854d01a6163c1bf83ad0746150c061876910223d643dd8a2d121a2c3c0638b0b225613bc734918d158e450408981070d8213f4027920b07da429404a86c50cb2131c78783430ca9034e05e80d30009037e22d91de817f01a43b2859113a601a43b280c5017a0e8c909408f818a01a4047855715b1023e0628a5f011e2fe41c080bf10223d643dd813f017a01a41d1881b225613bc3168e69231a2df40498101179a1afc32b91a5054e2cdc04287690bb9023e06280690b221d944e9851d16fa023c5e640c580d202f428740bf80d20c9c06240bd805201a41d180b58aae2742034c02901be05cc03440a1805200fc06f40698052037c03480ed013f1d8c01f40698e7a01a41ce839f0176005c05e406980520b1c39e80df01ba390c0348553031d014e28e8f3b0aae001413c812500a630746368c6b01c200a42c0816d1306027c3de884b016a3cec070816d0a3a307481e86bf0142103405d813b18dd014e28e8557024a09e40148557000a1dbc2c88f7313a60f5405d8053017e0c946a640ef864a485a070c029150d02060409192816703840594045808a074c08a825e808b042c02240e181c2374c2098dcc81c3106420f8dc880a7014c5d840d381760c944448c8f090e3222063c149161d03167b980bb80520abc53d80bb02da155c57a40bb8176310c15780c51e763152062c0bb18860abc1a5854d18224ccc62740bb855e02ec3b485570926066205dc17314f5023e04e82e6810f09e42778c2e80f700a406f4061801202a200fc351076a0c2c141401d81ba003a00cc76b007e1214007c01d0032185c00c800f003e0072011c37f2482463435f86571c423c9408087970e95007e16d82bf073a0dfc01182d709ee0834081858b00c20c6c00f808e80c313dc0818225212a0ea432b831710221e6403040238266097415f837f05b602ec081802306de0c6c0478121033a01ec867869301be021c13e40bb914a028a011c26b073a0dfc39e858b212a0dbc1d48657062e04844088f59016e008c1ca8538816f022c0664019801e0b6c00e811901760afc054837f073a0c9406282d7074e2224407827d0fd21fe47b88763020602dc22d85930031031615f822509ee032c08180b71c863e5c0f086571f021e6469f40bb803a0e440078de10ed645fc1f1400fa4c6003a030c5531eb2008a007c13102064a3c15f801d02320acc00b81e1001e0b5a00ec01d00c2498c0814061803a063403082d7251e162c15f839f22f602e609880a880c3007439e8016803b06341c482db003a078415680610ed602e408187371bc21d7c3458fe305ae068c0bd83c302324b7c2018353021606b43a0812081730e4c47683bf057206541514061803a0b6c0c682bf011e0e742ae810300c239c43b182bd0ae6046a030c2db057e0e740c6801d011e157408181e101520e74099876304ba1d743af859f0de21a2c43187ff0fde1e3c3708f0d05ae15cc15e401d85b602e400e833301520634199813304ba167c05d91870ec623f483d91b7057a018426e875f04fa15dc32b84b308a646bc2728cbb21dd02ee19982bf01720e24081858b0cca425445b832305ae048407b90e1041902e61ce83a1057e068c1b3401d831a007408c92fb057e0524081918702120af200ec18d071202e415e918702061cdc2c5917b0cca0afc3b5838f1f4a1d7c0d1826b043a0074049818124161164329820306ee09f415587c1239102e6084818c816f0afc39e83171f2d02d605f8d4a815716147a940a7870a0dfc0e240a19f6204a203ec13f0216080200bd28f002e006c03e80a701420374065831b09d607bc140828704ae005c197832b02ea190c01a4017814e019409880a1000a477400b82de80fb029c032858b00361f1405080dd03ee07ac260807c814f032409d8003057e)))) (q (q (ReplayFast.packedGroup 6 0x5b4008813f01ba14f4000402b809e00aa007c00f005a2a2479d8aa3011a001404b8a71015229f409d802f04b902a604b8a71011a00140168a89001e3cec551854d09122a7204bc00f005a0d2c544408d805a02b4544402f821e032a016c00f015200b405c8004805b003c1ce802d149e02340588aa2805b00b45388097154602ac017800481630e3400780bd14fa02c4065c54d153902f67b9800e8173155c00740ad801e02b40558617149d02ae0078aa3071a1cdc0988a7d01562a24442913d0d1629c4156817b1fc62982055c22f001e0e8c90e868522821da48d78ee4805b02ac0168aa3005e1574002831d026229f2016c00f015a001401680a8815b1d942c880ee8157003c1ce80a99ee629f2021c04301e1024e0a381431a66428c6ec40919dae031c765401182624a3c008407b86f60e1c11040798b1e33f2004c4d50011019626b800880c3333c6dd80cd1b71017e0028147028634bc8508dd0805700ac789405d8b66005a02dc7330361013e02780c501aa34b2027cd3301c63c3a020c009019203a407291410aaa012c7b9804f0f52155c1f692df020100767fd89a501e1005e02080171c66031471e401781c2034c71740118022002c029801d00b6003c00b81f700c9016e0648010803b006c008c053002201840058009001e005c195822100f248f43d2855100ba02cc06d4011803a029c0308009001e016c1138011038a485c223810b04a2083c02f8e290441017e004845b001e00fc17281b280b7002400783af10221eec02f926300b6066c0e0834120e601ea02fc4ef0016042c00b40558d261564056401d801202e400e404d80ba0532022cef91dd6031c7784031818e3472000c001001605b40094001800200c412f81d32666066a018c031002e004a018c045000200c4026933304fe0c841c29216809b090412a81cf0b161e141568321017a195c3318665032609a40bf91bb067e003a018c0610062013402a805f048209540e7839d1c85017e02f891b056d017e1b1827f073a02aa02ac1a904be074c3da819a8003058c007803f0ee20184092804502c6003c2608d9109be13740058163001e00fc3b881051b161c6c1ac872f0e4e00040eb8d931be6365c30985e71b124b5410481f5054a22046648d8704d63d9c02a81c280a33b2c76b80cd1a31010671d8e31018e3922015cd3b019a3c72009c009001d002e015804b000a0364064822500163dcc2aa8769228202442208e8f1d82172433d871d213a0a0406580410026014403f4041872a14fc29640138056068400280130aaa3dcc4cc8041213e03da020c0050cf60984131839101260d642e58a21157e02cc318400b81b2032400784c1000a0364064800f007e1dac02081d30056089c4cc819b0096000c112805f00160a2c0d4804d04da0e74247825f0aa2137c079405f800a0324007803f0ed601040e9802b0152089c4cc819b02fa0ca41d787911022017c7ac90d70aa2097a06cc0ff000a002400782c9009606ec2cf802b1332066c01f84c10d261dac11380a9061e3f6c1cf856103a6203c40a8e9b198a3f0c3d386570d92129c06c85f704bd00ae01582df0ed21554025914120b6004c566807d811e391a015c0fd009600143b48d7100fa45042aa858f1d1e00ac88e91af011e3b5a015c0fd009600147b9858f005611dc8ef402b81fa1da43ae871d0096450400285551d1e35c47b9802b004e03da07fc0050ed235c40cc40fd8012003c04f819b005600740e9803f0cca1dac113924f0d1647c43328383112222643ef8f590f26408c1d683af059e072a015c0130012003c015809f033500ae0098009001e00ac9274013809600142c78f730aaa1da4472914125be04f48ef92251ae21d741ea87a9217623a403f80ff01fa116400983c31a0a00d655b81731441002e14583410176071c0059317006a18fc33a40138e42004a082c04d050a0c840e24103859a3772080c0690a9a0fe207bc0f719ce33b40638ce8806f00dc01d82f281f30adc999825481ef03dc71980cd1c7903de06b80231c5d03be2a780ee80bf017c02e817c81e7023c76640ef8ebe1d7405a81e28047108c011405f80be008a076c4b90045038e210802281c3107c01140d7883a008a06ac41b0045034e20c8022819b105c01140c7882a008a062c413004502fe2128022817b0e140e440b182de03ba051c06f014500b60b7802c809f012c02740998162026205dc5d704b502d629b86b8812f1474029407383ae01ca016c325005901f60618f3b0005012e7d9853d016a04cc03e813b009a00249288307001e451c04f8de10e0e148404b8125008a00041d78d871b16362440781850c361cbc39382810fd2364c6cb82ed0096179c357868d0b7501f66f08009001e025c04f807d0aa601e203ecde10012003c04b80b5038a089c085853d024a26d4018404d809a01f202dc19b00b604ba05acde11f6602d40078097003902d67d9800880bb017401140b38976008a056cec7004501be0b180ad09aa01bc1cc85b30ea61d4433986790aea122c35a852e815b058c28e876f093a155c2ec80050a8640f41a2872901aa02b42aa8fec815b04fc09280ad0aaa008a057c4c3004502b6059847f0986142a029c16300a5028601180af1c71023e1fe802281171dc40e04017867e005a043d1dd03d5005e0b680dd038a) (ReplayFast.packedGroup 6 0x5e0108143002d007601580050032050c01280168037006401580850002007c02280310e5a082c003801b1dbd0056006804b0066000400c801d002a0112018cdbd1b7203146dd401d8002006400e8015002d00760158005000200640a18021002b1cb400c8028801b00640008014800f1c7402d81f31ffd0006000802f00860064025801f003a001c006847700c9001e01780090032007c75380070bfa11dc83985750a5e174405d8646803b00ac02592df000200bc02180190056007c1fa847720960342000c019003e1e74025801d0062000402780510eba493c0138215216a0862000c031003a006400f80008063006400f872d007e001a000c001007a1e7402888fb20e5000684c83f503de1654000401d8082006400f801d009e0162016c04b00ad006e05987a28007000c00d802b0096002c00c801f00620ccc09283c3009a0efc020802d001e0dc40428027134a22a41058017008a017c01c4053947e29143648a38806300ac001801b0032007c1e183330082049401f80528007006c015804b0016006400f8009078601a4199812525f20dc41c88393000600c47fe84db00c201cc334406180560064204802f0096019c18c91df08ee01840358147011e334a035cd8d1b1e03346644067805e006400f871d016a019c23b85748063006c1e182910056007c19981250032006c034840907860024005806b03aa07e439a803120e63daa018c01901ee019c0a18141006234c2035c01b0056007c025802f0012004c22d83e123be15d4890807080270024009406987860024042829120e6230a033c40900c203dc0a38cd719a2031c669405582e605b455b40118e620042029c005001e015402940658aea217405a873480a3019c025806b00a2007c01683f500564b7a028c05d00ca055c8548051000a1024010801702860114064918f02ae020c01d8041003e1cc4034833700960552034c1d90cd101460ab840900ca005c02c90a90042002c0a1873100890086028802080cb40d402ec40900d100c60188d1a80230194008805d01aa350a032cf2d1e3a035c69d405d81a60042022c04500ba03140708ef280bb3bb40698ee8807f00b40264039807e00e4829803e80a7347c0298cea80ab01546de81471b2101560a081451c45011e01790f9008e146423b82310aea172402e80fb00aa13ca006c02f07ea0fcc00685c90b8e263c12c405d808e3e6a028c05101a603846e440519ba603146e6402980120172008cf23017e34ca004c01f008600440208065001201e41f980e700a10046311804300220104770401180ca002403c83f3008201dc008802900e901de03d80650082010c03b809080f7010403d804300fd01d603a809080ff3b8434e8ee680f7010c0208ee480f3493c06483ec80ef01943eb407580ca102a011c0751e463c3c0118d3280eb01d406380d71a5901d66a180cd1e2d017607680411dbd014e0a18cd4807f376c0a18ef88067468c01c81370bbd008603b8dda802300fc0298685080a004400780790fba08bc015804b0e621cb438c8725010a075c203805d214601fc010803b01d617cc19887cd1fe2017c6de8efd1dd600cc778405f800a050c03a805e80f3014c2028043003e1cb469c840b00d100fe26d80118086014c202840b002201040298685080a012c01587310e5a1c64034803f013200dc96f80c90f4100fe008872d00d200fc00f805300f219fc01f8731003e41b42e4804101920694297882b03dd01e62eb864d067501de6e88075818e372a008c0111e9901c67ab830880df1e0c081400180f2000202ec05d000101ae472800080c7018c00040679ee6000202ccd71000101562a2800080a71dbc000404f8ed20002026c5b50001010e2d98000807f16c4000402f8b5e0002016c58f000100ae2ab800080532d0c0378404803f1534000401b8eea000200cc55500010056034872d0055004e3668000801f02cc057800e800300040094011808200f40214001867e0054000801b01e90006135801500220b040008227014e00fc06782e900961c3400c883d00a900667ac90d722464634128820f0cae02da008c0150002033c0168019067e089c00d80a5002221ec93680f50052019c1ca828505fa41441bb81b9248e01da00cc02f0e7a0054000803f038a074c00c81eb00d64c1440d809d002204cc11981a3117a1a1c3f18893043608f426091f103260d6c345820d256a18cc144923900e2007c10c402f802a00fc029876b044100b600a803f01ba071404580dd002a071400081d30032021a00ac001007e033c04f804b0e1a002c008837f02e6037400a81ff056e07041ce858b075a331474d880f1022197c32c88510f7613bc895809b012a154c0e784e50d82041c2cf8088802b027c000800b02e60374008801504fe154c07c4015807e027c02580cf0002002c0b9837f0e1a0c7496688110f764c5400a8553048100561bf8173063a4b344088f590f76203c3fc839d0e6e39a48c691dd09de44ac00a8659012a044436386c3055a0dfc1ce87370f5a218c06086f50445000619f816d01ba000405280a3019e00b419f800100220a140b680dd003603d41d081c5027e01d403d8221005e037c107402fa66e396445a868b0ff207c43b0400182da037419f802f075e204c02c804d002204fc2a88000805f04fc0088104805b)) (q (ReplayFast.packedGroup 3 0x8a002c00900021ccc00c804b0056007c00180f7000e0cf40024007805e4b7c1fc83f50b9211dc19d40058012012c061801900021cc403e400380020064025802b010a0d04013400180061ea40028043000200640258fed0141000e001804b000a00240618019011e001c00c80050012010c20480931ded0016005872d007e0012005c0010032017400380010032012c02480450016012c00c800100920114003805100da04d400b400ba146005a003c02b0015001600c8409002600ac00280010032012c00680151186021401390a3252a00ec00d80170e521c74105800703fa003c18c80eb003a00dc03780811a9d) (q (ReplayFast.packedGroup 2 0xac00f800b001e1e74009800d000e002400087310e6600ac1a0830d023a00d2006c0130002007c00c872b05ea018c3ce80090e621ccc025802b000e0c3419b8341001a04746f4805500a5004e0008019009600ac00f833d000d003e00087310e660064011400d82d205e43d1400b80021cc43998019008e) (ReplayFast.packedGroup 1 0x400c804b1fda0012000c003000200643988028800b001400c80010e660042002c02d0012000c00280190096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33429 : (runProg 6 (evenMask 217) (s33429,get4 s33429 0) p33429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h56 h64 h79 h80 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s33429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,Z4650,Z1027,Z1027⟩,⟨(R u39 Z1783 39),Z5557,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2553 113),(R Z7414 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u67 67),Z3793,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u71 Z1184 71),Z4843,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1962,Z5736,Z1962,Z1962⟩,⟨(R Z2782 u120 120),(R Z7521 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,⟨Z1382,Z5003,Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z6801,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3028 124),Z7718,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z830,Z4425,Z830,Z830⟩,⟨(R u29 Z1504 29),Z5424,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z7029,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3324⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R u29 Z1057 29),Z4735,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R Z7435 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3847,Z263,Z263⟩,⟨(R Z1249 u120 120),Z4871,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u39 Z1998 39),Z5841,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2846 56),(R Z7572 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4102,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1416,Z5045,Z1416,Z1416⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7784,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z922,Z4471,Z922,Z922⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z7207,Z2435,Z2435⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1121 u24 24),Z4793,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1858 108),Z5645,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 Z2668 124),(R Z7457 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3879,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1307,Z4952,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z6599 u64 64),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2952,(R Z7635 u24 24),Z2952,Z2952⟩⟩,⟨⟨Z576,Z4288,Z576,Z576⟩,⟨(R u124 Z1448 124),Z5343,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2273 108),Z6871,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z958,Z4517,Z958,Z958⟩,⟨(R (R Z1656 u80 80) u95 95),Z5492,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u49 Z2504 49),Z7243,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3456⟩⟩,⟨⟨⟨Z161,Z3739,Z161,Z161⟩,⟨Z1143,Z4817,Z1143,Z1143⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨(R u56 Z2747 56),(R (R Z7487 u64 64) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u71 Z382 71),Z4008,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1342,Z4974,Z1342,Z1342⟩,⟨(R Z2082 u120 120),(R Z6780 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z2986 124),(R (R Z7677 u24 24) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u14 Z682 14),Z4344,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u29 Z1472 29),Z5377,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z6954,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩,⟨⟨Z998,Z4548,Z998,Z998⟩,⟨Z1735,Z5527,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z7280,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z4656,Z1032,Z1032⟩,⟨(R (R Z1813 u67 67) u103 103),Z5572,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u113 Z2557 113),(R Z7421 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z218 u7 7) u13 13),Z3800,(R (R Z218 u7 7) u13 13),(R (R Z218 u7 7) u13 13)⟩,⟨(R Z1196 u95 95),Z4850,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1968,Z5754,Z1968,Z1968⟩,⟨(R Z2786 u120 120),Z7542,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z470 14),Z4079,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1388,Z5010,Z1388,Z1388⟩,⟨(R u108 Z2165 108),Z6812,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 (R u124 Z3032 124) 127),(R Z7726 u64 64),(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4435,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5431,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7190 u24 24) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4739,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1840 u44 44),Z5610,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2613 113),(R Z7441 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨(R Z1253 u120 120),Z4887,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u39 (R Z2002 u7 7) 39),Z6071,(R u39 (R Z2002 u7 7) 39),(R u39 (R Z2002 u7 7) 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7582,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4115,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1424,Z5317,Z1424,Z1424⟩,⟨(R (R Z2214 u11 11) u44 44),Z6840,(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7805,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z927,Z4486,Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),Z5457,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2459 u64 64),(R Z7215 u24 24),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z4800,Z1127,Z1127⟩,⟨(R u108 Z1862 108),Z5658,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2688 49),(R Z7462 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z3974,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨(R u56 Z2046 56),(R Z6749 u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2965,(R Z7646 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R Z586 u11 11),Z4306,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u124 Z1452 124),Z5350,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6880 u64 64),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3195⟩,⟨⟨Z969,Z4527,Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5509,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z7248,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩⟩,⟨⟨⟨Z167,Z3759,Z167,Z167⟩,⟨Z1147,Z4824,Z1147,Z1147⟩,⟨Z1940,Z5700,Z1940,Z1940⟩,⟨Z2751,Z7493,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z389 71),Z4024,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1351,Z4981,Z1351,Z1351⟩,⟨(R u109 Z2110 109),(R Z6784 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,Z7688,Z2990,Z2990⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4352,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u29 Z1477 29),Z5388,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),(R Z6974 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z1005,Z4568,Z1005,Z1005⟩,⟨Z1750,Z5535,Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R Z7291 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,Z4675,Z1037,Z1037⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R (R Z7425 u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3827,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1232,Z4857,Z1232,Z1232⟩,⟨Z1973,Z5777,Z1973,Z1973⟩,⟨(R u56 Z2794 56),Z7552,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u14 Z476 14),Z4087,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u75 Z1396 75),Z5022,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u108 Z2173 108),(R Z6819 u24 24),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3080 124),Z7742,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4447,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z5436,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),(R Z7194 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1101,Z4744,Z1101,Z1101⟩,⟨Z1848,Z5618,Z1848,Z1848⟩,⟨(R u113 Z2617 113),(R Z7445 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨(R u29 Z1267 29),Z4937,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2032 39),(R (R Z6347 u64 64) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2902 49),Z7608,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4258,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R Z1438 u60 60),Z5325,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u108 Z2223 108),Z6850,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7811 u64 64),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z932,Z4494,Z932,Z932⟩,⟨(R (R Z1632 u24 24) u64 64),Z5464,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u108 Z2473 108),(R Z7227 u24 24),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1134,Z4806,Z1134,Z1134⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z364,Z3990,Z364,Z364⟩,⟨Z1323,Z4964,Z1323,Z1323⟩,⟨Z2067,Z6754,Z2067,Z2067⟩,⟨Z2971,(R Z7656 u24 24),Z2971,Z2971⟩⟩,⟨⟨(R u75 Z594 75),Z4322,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1456,Z5361,Z1456,Z1456⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6916 u64 64),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z985 u67 67),Z4532,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5514,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z7257,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩,⟨⟨⟨Z181,Z3763,Z181,Z181⟩,⟨(R Z1170 u24 24),Z4829,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,Z5712,Z1947,Z1947⟩,⟨Z2768,(R Z7501 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R Z405 u80 80),Z4032,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1356,Z4989,Z1356,Z1356⟩,⟨(R u109 Z2128 109),(R Z6790 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z7697,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z790 14),Z4378,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u93 Z1485 93),Z5403,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6992,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3303 124)⟩,⟨⟨Z1018,Z4583,Z1018,Z1018⟩,⟨Z1756,Z5542,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z7402 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1041,Z4701,Z1041,Z1041⟩,⟨Z1824,Z5593,Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R (R Z7431 u24 24) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3832,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1239,Z4863,Z1239,Z1239⟩,⟨(R u39 Z1980 39),Z5802,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u127 Z2831 127),(R Z7563 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z495,Z4097,Z495,Z495⟩,⟨(R Z1408 u95 95),Z5036,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u108 Z2177 108),(R (R Z6828 u24 24) u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7761,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z907,Z4452,Z907,Z907⟩,⟨(R u93 Z1535 93),Z5443,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2381 u78 78),(R Z7200 u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),Z4786,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1853 108),Z5632,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2647 56),(R (R Z7452 u64 64) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z294 u78 78),Z3875,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1292 93),Z4943,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6455 u24 24),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2933 113),Z7625,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4274,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1444,Z5334,Z1444,Z1444⟩,⟨(R u75 Z2235 75),Z6860,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7845 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z941,Z4507,Z941,Z941⟩,⟨Z1650,Z5476,Z1650,Z1650⟩,⟨(R u49 Z2496 49),Z7238,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3451⟩⟩,⟨⟨⟨Z148,Z3733,Z148,Z148⟩,⟨Z1138,Z4813,Z1138,Z1138⟩,⟨(R u109 Z1905 109),Z5674,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2736 56),(R Z7481 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z377 u7 7) u24 24),Z3998,(R (R Z377 u7 7) u24 24),(R (R Z377 u7 7) u24 24)⟩,⟨Z1330,Z4969,Z1330,Z1330⟩,⟨(R (R Z2077 u103 103) u120 120),Z6759,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2978,(R Z7661 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u108 (R u75 Z601 75) 108),Z4331,(R u108 (R u75 Z601 75) 108),(R u108 (R u75 Z601 75) 108)⟩,⟨Z1460,Z5368,Z1460,Z1460⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6938 u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z991,Z4536,Z991,Z991⟩,⟨Z1723,Z5521,Z1723,Z1723⟩,⟨(R u113 Z2516 113),(R Z7264 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩⟩,⟨⟨⟨Z186,Z3769,Z186,Z186⟩,⟨Z1175,Z4836,Z1175,Z1175⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨Z2778,(R (R Z7511 u24 24) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z4996,Z1360,Z1360⟩,⟨Z2146,(R Z6794 u24 24),Z2146,Z2146⟩,⟨(R (R Z3021 u60 60) u63 63),Z7706,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z794,Z4414,Z794,Z794⟩,⟨Z1500,Z5419,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z7011,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨Z1022,Z4599,Z1022,Z1022⟩,⟨Z1762,Z5549,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1028,Z4651,Z1028,Z1028⟩,⟨(R u39 Z1784 39),Z5566,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2554 113),(R Z7415 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u67 67),Z3794,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u71 Z1186 71),Z4844,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R Z2783 u120 120),Z7523,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z460 14),Z4074,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1383 u11 11),Z5005,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2160 u44 44),(R Z6805 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3029 124),(R Z7722 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5425,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R Z7030 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,Z4736,Z1065,Z1065⟩,⟨Z1834,Z5602,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R Z7436 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3848,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1250 u120 120),Z4874,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u39 (R Z1999 u7 7) 39),Z5845,(R u39 (R Z1999 u7 7) 39),(R u39 (R Z1999 u7 7) 39)⟩,⟨(R u56 Z2852 56),(R Z7573 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4103,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1418,Z5049,Z1418,Z1418⟩,⟨(R Z2210 u44 44),Z6834,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3089 124),(R Z7786 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z923,Z4473,Z923,Z923⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨(R (R Z2456 u44 44) u64 64),Z7211,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z4794,Z1122,Z1122⟩,⟨(R u108 Z1859 108),Z5653,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 Z2669 124),(R Z7458 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1309,Z4953,Z1309,Z1309⟩,⟨(R u56 Z2042 56),Z6683,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2953,(R Z7637 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z577,Z4290,Z577,Z577⟩,⟨(R u124 Z1449 124),Z5345,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6873 u64 64),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R Z3181 u64 64)⟩,⟨⟨Z959,Z4519,Z959,Z959⟩,⟨(R (R Z1657 u80 80) u95 95),Z5494,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u49 Z2505 49),Z7244,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3458⟩⟩,⟨⟨⟨Z164,Z3741,Z164,Z164⟩,⟨Z1144,Z4819,Z1144,Z1144⟩,⟨Z1934,Z5691,Z1934,Z1934⟩,⟨(R u56 Z2748 56),(R (R Z7488 u64 64) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u71 Z383 71),Z4011,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1344,Z4977,Z1344,Z1344⟩,⟨Z2083,(R (R Z6781 u24 24) u80 80),Z2083,Z2083⟩,⟨(R u124 Z2987 124),(R Z7680 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4349,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u29 Z1473 29),Z5380,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),(R Z6959 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z999,Z4556,Z999,Z999⟩,⟨Z1736,Z5530,Z1736,Z1736⟩,⟨Z2522,Z7284,Z2522,Z2522⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,Z4666,Z1034,Z1034⟩,⟨(R (R Z1814 u67 67) u103 103),Z5575,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3813,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1228,Z4852,Z1228,Z1228⟩,⟨Z1969,Z5756,Z1969,Z1969⟩,⟨Z2787,Z7543,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z471 14),Z4080,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u75 Z1389 75),Z5014,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u108 Z2166 108),Z6813,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3034 124),Z7733,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4442,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),Z5432,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7191 u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z4740,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z5611,Z1845,Z1845⟩,⟨(R u113 Z2614 113),(R Z7442 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z3855,Z276,Z276⟩,⟨Z1254,Z4889,Z1254,Z1254⟩,⟨(R u39 (R Z2003 u7 7) 39),(R Z6231 u64 64),(R u39 (R Z2003 u7 7) 39),(R u39 (R Z2003 u7 7) 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7583,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4116,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1425,Z5318,Z1425,Z1425⟩,⟨(R Z2215 u11 11),Z6842,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7806,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z928,Z4487,Z928,Z928⟩,⟨(R Z1629 u64 64),Z5458,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2460 u44 44) u64 64),Z7217,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3399⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨Z1128,Z4802,Z1128,Z1128⟩,⟨Z1863,Z5661,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z7463 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z3976,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨Z1317,Z4959,Z1317,Z1317⟩,⟨(R u56 Z2047 56),Z6750,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2966,(R (R Z7651 u24 24) u64 64),Z2966,Z2966⟩⟩,⟨⟨(R (R Z588 u11 11) u44 44),Z4308,(R (R Z588 u11 11) u44 44),(R (R Z588 u11 11) u44 44)⟩,⟨Z1453,Z5354,Z1453,Z1453⟩,⟨(R u108 Z2279 108),(R Z6902 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3199⟩,⟨⟨Z971,Z4528,Z971,Z971⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z7249,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩⟩,⟨⟨⟨Z178,Z3760,Z178,Z178⟩,⟨Z1148,Z4826,Z1148,Z1148⟩,⟨Z1943,Z5708,Z1943,Z1943⟩,⟨Z2752,Z7495,Z2752,Z2752⟩⟩,⟨⟨Z391,Z4027,Z391,Z391⟩,⟨Z1353,Z4982,Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R Z6785 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,Z7689,Z2991,Z2991⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4362,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1479 29),Z5397,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2307 45),(R (R Z6981 u24 24) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z1009,Z4570,Z1009,Z1009⟩,⟨Z1751,Z5536,Z1751,Z1751⟩,⟨(R u49 Z2526 49),(R Z7398 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,Z4676,Z1038,Z1038⟩,⟨Z1819,Z5589,Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R (R Z7426 u24 24) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1233,Z4859,Z1233,Z1233⟩,⟨Z1974,Z5781,Z1974,Z1974⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7556 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u14 Z477 14),Z4088,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u75 Z1400 75),Z5023,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u108 Z2174 108),(R Z6820 u24 24),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7747 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z883,Z4449,Z883,Z883⟩,⟨(R u93 Z1530 93),Z5437,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),(R Z7196 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z4745,Z1105,Z1105⟩,⟨(R u108 Z1849 108),Z5619,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2628,(R Z7447 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,⟨(R u93 Z1281 93),Z4938,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6371,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2921 113),(R Z7611 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4262,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨Z1440,Z5328,Z1440,Z1440⟩,⟨(R u108 (R u75 Z2224 75) 108),(R Z6855 u64 64),(R u108 (R u75 Z2224 75) 108),(R u108 (R u75 Z2224 75) 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7816 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z933,Z4495,Z933,Z933⟩,⟨Z1643,Z5466,Z1643,Z1643⟩,⟨(R u108 Z2478 108),(R Z7229 u24 24),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3408⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z1135,Z4807,Z1135,Z1135⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5667,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),(R Z7477 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z3991,Z366,Z366⟩,⟨Z1327,Z4966,Z1327,Z1327⟩,⟨Z2069,Z6755,Z2069,Z2069⟩,⟨(R u124 Z2973 124),(R Z7657 u24 24),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u108 (R u75 Z595 75) 108),Z4323,(R u108 (R u75 Z595 75) 108),(R u108 (R u75 Z595 75) 108)⟩,⟨(R u124 Z1457 124),Z5364,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6933 u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z986 u67 67),Z4533,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5515,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z7259,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩⟩,⟨⟨⟨Z183,Z3764,Z183,Z183⟩,⟨(R (R Z1171 u7 7) u24 24),Z4831,(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨Z1948,Z5715,Z1948,Z1948⟩,⟨Z2769,(R Z7503 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,⟨Z1357,Z4991,Z1357,Z1357⟩,⟨Z2133,(R Z6791 u80 80),Z2133,Z2133⟩,⟨Z3015,Z7699,Z3015,Z3015⟩⟩,⟨⟨(R u14 Z791 14),Z4396,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R u93 Z1486 93),Z5406,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6996,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3306⟩,⟨⟨Z1019,Z4584,Z1019,Z1019⟩,⟨Z1759,Z5544,Z1759,Z1759⟩,⟨(R u49 Z2530 49),(R Z7403 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z4702,Z1042,Z1042⟩,⟨Z1825,Z5596,Z1825,Z1825⟩,⟨(R u49 Z2590 49),(R (R Z7432 u24 24) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3842,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1241,Z4866,Z1241,Z1241⟩,⟨(R u39 Z1983 39),Z5805,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7567 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,⟨Z1413,Z5037,Z1413,Z1413⟩,⟨(R u108 Z2178 108),Z6829,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3085 124),Z7770,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z908,Z4462,Z908,Z908⟩,⟨(R Z1552 u78 78),Z5445,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2383 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),Z4788,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z5633,Z1854,Z1854⟩,⟨(R Z2652 u60 60),(R Z7453 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1293 93),Z4946,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2037 39),(R Z6463 u24 24),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2934 113),(R Z7626 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4276,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨Z1445,Z5335,Z1445,Z1445⟩,⟨(R u108 Z2270 108),(R Z6862 u64 64),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7846,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z944,Z4513,Z944,Z944⟩,⟨(R (R Z1653 u80 80) u95 95),Z5479,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u49 Z2497 49),Z7239,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3452⟩⟩,⟨⟨⟨Z158,Z3735,Z158,Z158⟩,⟨Z1139,Z4814,Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z5675,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,(R (R Z7482 u64 64) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R (R Z378 u7 7) u24 24),Z4002,(R (R Z378 u7 7) u24 24),(R (R Z378 u7 7) u24 24)⟩,⟨Z1332,Z4970,Z1332,Z1332⟩,⟨(R (R Z2079 u103 103) u120 120),Z6761,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2983 124),(R Z7662 u24 24),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z605,Z4334,Z605,Z605⟩,⟨(R u29 Z1468 29),Z5371,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2290 108),(R Z6944 u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨Z992,Z4545,Z992,Z992⟩,⟨Z1729,Z5523,Z1729,Z1729⟩,⟨(R u113 Z2517 113),Z7266,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521⟩⟩,⟨⟨⟨Z187,Z3771,Z187,Z187⟩,⟨(R u71 Z1177 71),Z4839,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1956,Z5723,Z1956,Z1956⟩,⟨Z2779,Z7514,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z4062,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,Z4997,Z1362,Z1362⟩,⟨Z2154,Z6795,Z2154,Z2154⟩,⟨(R (R Z3022 u60 60) u63 63),Z7707,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z795,Z4415,Z795,Z795⟩,⟨(R u29 Z1501 29),Z5420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z7013,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨Z1023,Z4604,Z1023,Z1023⟩,⟨Z1763,Z5552,Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R (R Z7411 u24 24) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1030,Z4654,Z1030,Z1030⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z7417 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z192 u67 67),Z3797,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u71 Z1190 71),Z4847,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,⟨(R Z2784 u120 120),Z7531,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u14 Z465 14),Z4075,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1384 u11 11),Z5006,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R Z2162 u44 44),(R Z6806 u24 24),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 (R u124 Z3030 124) 127),Z7723,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4427,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5426,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7188 u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4737,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z5603,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z7438 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3850,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1251 u120 120),Z4883,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 (R Z2000 u7 7) 39),Z5855,(R u39 (R Z2000 u7 7) 39),(R u39 (R Z2000 u7 7) 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7577 u24 24) u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4104,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1419,Z5314,Z1419,Z1419⟩,⟨(R (R Z2211 u11 11) u44 44),Z6836,(R (R Z2211 u11 11) u44 44),(R (R Z2211 u11 11) u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7789,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z924,Z4476,Z924,Z924⟩,⟨Z1612,Z5454,Z1612,Z1612⟩,⟨(R Z2457 u44 44),Z7212,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z4797,Z1124,Z1124⟩,⟨Z1860,Z5654,Z1860,Z1860⟩,⟨(R u124 Z2674 124),(R Z7459 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z3946,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1311,Z4955,Z1311,Z1311⟩,⟨(R u56 Z2044 56),(R Z6716 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2963,(R (R Z7642 u24 24) u64 64),Z2963,Z2963⟩⟩,⟨⟨Z579,Z4294,Z579,Z579⟩,⟨Z1450,Z5346,Z1450,Z1450⟩,⟨(R u108 Z2275 108),Z6876,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3182 u64 64)⟩,⟨⟨Z960,Z4520,Z960,Z960⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z7245,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩⟩,⟨⟨⟨Z165,Z3756,Z165,Z165⟩,⟨Z1145,Z4820,Z1145,Z1145⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨(R u56 Z2749 56),(R Z7489 u24 24),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u71 Z385 71),Z4012,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1347,Z4979,Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R Z6782 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),(R (R Z7681 u24 24) u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4350,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u29 Z1474 29),Z5384,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R Z6971 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u127 Z3293 127)⟩,⟨⟨Z1003,Z4564,Z1003,Z1003⟩,⟨Z1737,Z5532,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z7285,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,Z4667,Z1035,Z1035⟩,⟨(R Z1815 u67 67),Z5579,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2574,(R (R Z7423 u24 24) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1229,Z4853,Z1229,Z1229⟩,⟨Z1971,Z5769,Z1971,Z1971⟩,⟨(R u56 Z2791 56),Z7544,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u14 Z472 14),Z4081,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u75 Z1394 75),Z5016,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2170,(R Z6817 u64 64),Z2170,Z2170⟩,⟨(R u127 Z3038 127),Z7735,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4444,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5433,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2356 109),(R Z7192 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1091,Z4741,Z1091,Z1091⟩,⟨(R u108 Z1846 108),Z5612,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2615 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z277,Z3857,Z277,Z277⟩,⟨(R u29 Z1255 29),Z4892,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R (R Z6303 u24 24) u80 80),Z2030,Z2030⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7587 u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4254,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨Z1427,Z5320,Z1427,Z1427⟩,⟨(R u108 Z2217 108),(R Z6847 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7807 u64 64),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z930,Z4488,Z930,Z930⟩,⟨(R (R Z1630 u24 24) u64 64),Z5459,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R Z2461 u44 44) u64 64),Z7224,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z4803,Z1132,Z1132⟩,⟨(R u108 Z1864 108),Z5663,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2713 113),(R Z7465 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z3986,(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨Z1321,Z4960,Z1321,Z1321⟩,⟨(R u56 Z2049 56),(R Z6752 u24 24),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2968 u60 60),(R Z7652 u24 24),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z590 u11 11) u44 44),Z4314,(R (R Z590 u11 11) u44 44),(R (R Z590 u11 11) u44 44)⟩,⟨(R u124 Z1454 124),Z5357,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6906,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z983 u67 67),Z4529,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5511,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z7251,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩⟩,⟨⟨⟨Z179,Z3761,Z179,Z179⟩,⟨Z1161,Z4827,Z1161,Z1161⟩,⟨Z1945,Z5710,Z1945,Z1945⟩,⟨Z2754,Z7496,Z2754,Z2754⟩⟩,⟨⟨Z395,Z4028,Z395,Z395⟩,⟨Z1354,Z4985,Z1354,Z1354⟩,⟨(R u109 Z2116 109),(R Z6787 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,Z7691,Z2992,Z2992⟩⟩,⟨⟨(R u14 Z788 14),Z4364,(R u14 Z788 14),(R u14 Z788 14)⟩,⟨(R u29 Z1481 29),Z5398,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2309 45),Z6984,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u127 Z3300 127)⟩,⟨⟨Z1016,Z4572,Z1016,Z1016⟩,⟨Z1752,Z5537,Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R (R Z7399 u24 24) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,Z4686,Z1039,Z1039⟩,⟨Z1821,Z5591,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z7428 u24 24) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3830,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1235,Z4861,Z1235,Z1235⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,⟨(R u39 Z2803 39),Z7559,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u14 Z478 14),Z4094,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u75 Z1402 75),Z5024,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u108 Z2175 108),(R Z6821 u24 24),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3082 124),Z7755,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),(R Z7197 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,Z4746,Z1112,Z1112⟩,⟨Z1850,Z5620,Z1850,Z1850⟩,⟨(R u56 Z2634 56),(R Z7450 u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,⟨(R u93 Z1286 93),Z4939,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2034 39),Z6387,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2927 113),Z7618,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z548 75),Z4266,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1441,Z5329,Z1441,Z1441⟩,⟨(R u108 (R u75 Z2225 75) 108),Z6857,(R u108 (R u75 Z2225 75) 108),(R u108 (R u75 Z2225 75) 108)⟩,⟨(R u124 Z3100 124),Z7835,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z934,Z4496,Z934,Z934⟩,⟨Z1645,Z5468,Z1645,Z1645⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7233 u24 24),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3433⟩⟩,⟨⟨⟨Z146,Z3719,Z146,Z146⟩,⟨Z1136,Z4808,Z1136,Z1136⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5670,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2731 u125 125),(R (R Z7478 u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z371,Z3994,Z371,Z371⟩,⟨Z1328,Z4967,Z1328,Z1328⟩,⟨Z2071,Z6756,Z2071,Z2071⟩,⟨(R u124 Z2975 124),(R Z7658 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u75 Z599 75),Z4325,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u124 Z1458 124),Z5366,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6934 u24 24) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z988 u67 67),Z4534,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5516,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z7260,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩⟩,⟨⟨⟨Z184,Z3765,Z184,Z184⟩,⟨(R (R Z1172 u7 7) u24 24),Z4832,(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨Z1950,Z5718,Z1950,Z1950⟩,⟨Z2770,(R Z7504 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R (R Z429 u11 11) u13 13),Z4043,(R (R Z429 u11 11) u13 13),(R (R Z429 u11 11) u13 13)⟩,⟨Z1358,Z4992,Z1358,Z1358⟩,⟨Z2136,(R (R Z6792 u64 64) u80 80),Z2136,Z2136⟩,⟨Z3019,Z7702,Z3019,Z3019⟩⟩,⟨⟨(R u14 Z792 14),Z4402,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u93 Z1493 93),Z5410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z7000 u64 64),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,(R u124 Z3309 124)⟩,⟨⟨Z1020,Z4595,Z1020,Z1020⟩,⟨Z1760,Z5545,Z1760,Z1760⟩,⟨(R u49 Z2531 49),(R Z7405 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z4703,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3843,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1244,Z4869,Z1244,Z1244⟩,⟨(R u39 Z1989 39),Z5809,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2841 56),(R Z7568 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z501,Z4100,Z501,Z501⟩,⟨Z1414,Z5040,Z1414,Z1414⟩,⟨Z2182,Z6830,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7775 u64 64),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z920,Z4464,Z920,Z920⟩,⟨(R u29 Z1554 29),Z5447,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7203 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),Z4789,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1855 108),Z5638,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2662 124),(R Z7455 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z296,Z3877,Z296,Z296⟩,⟨(R u93 Z1299 93),Z4947,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6475 u24 24),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z2942 u125 125),(R Z7629 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4280,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u124 Z1446 124),Z5338,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6869,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3158,(R Z7848 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z953,Z4515,Z953,Z953⟩,⟨(R Z1654 u95 95),Z5488,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u49 Z2500 49),Z7240,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3454⟩⟩,⟨⟨⟨Z159,Z3737,Z159,Z159⟩,⟨Z1140,Z4815,Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z5678,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,(R Z7484 u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z379 u24 24),Z4006,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1335,Z4972,Z1335,Z1335⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6763 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2984 124),(R Z7663 u24 24),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4336,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1469 29),Z5373,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R (R Z6945 u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩,⟨⟨Z993,Z4546,Z993,Z993⟩,⟨Z1730,Z5525,Z1730,Z1730⟩,⟨(R u113 Z2518 113),Z7269,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3527⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3773,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u71 Z1180 71),Z4840,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨Z2780,Z7516,Z2780,Z2780⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4064,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1369,Z5000,Z1369,Z1369⟩,⟨Z2156,Z6798,Z2156,Z2156⟩,⟨(R (R Z3024 u60 60) u63 63),Z7709,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z796,Z4421,Z796,Z796⟩,⟨(R u29 Z1502 29),Z5421,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),(R Z7015 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3320⟩,⟨⟨Z1025,Z4614,Z1025,Z1025⟩,⟨(R u39 Z1770 39),Z5553,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2551 113),(R Z7412 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1031,Z4655,Z1031,Z1031⟩,⟨(R Z1812 u103 103),Z5570,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7419 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u71 Z1193 71),Z4849,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1967,Z5745,Z1967,Z1967⟩,⟨Z2785,Z7540,Z2785,Z2785⟩⟩,⟨⟨(R u14 Z466 14),Z4078,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1385 u11 11),Z5007,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u108 Z2164 108),Z6807,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7725,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4432,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),Z5429,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z7189 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4738,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1839 u44 44),Z5606,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2612 113),(R Z7439 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3852,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1252 u120 120),Z4884,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 (R Z2001 u7 7) 39),(R Z5983 u24 24),(R u39 (R Z2001 u7 7) 39),(R u39 (R Z2001 u7 7) 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7578,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z509,Z4114,Z509,Z509⟩,⟨Z1421,Z5316,Z1421,Z1421⟩,⟨(R (R Z2212 u11 11) u44 44),(R Z6838 u64 64),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,⟨(R u124 Z3091 124),Z7804,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z926,Z4479,Z926,Z926⟩,⟨(R Z1627 u24 24),Z5455,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7214 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z4799,Z1125,Z1125⟩,⟨(R u108 Z1861 108),Z5657,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2677 u120 120),(R (R Z7460 u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3947,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1315,Z4956,Z1315,Z1315⟩,⟨Z2045,Z6726,Z2045,Z2045⟩,⟨Z2964,(R Z7643 u24 24),Z2964,Z2964⟩⟩,⟨⟨Z582,Z4296,Z582,Z582⟩,⟨Z1451,Z5347,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6877 u64 64),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3183⟩,⟨⟨Z967,Z4525,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5501,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7247 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩⟩,⟨⟨⟨Z166,Z3758,Z166,Z166⟩,⟨Z1146,Z4821,Z1146,Z1146⟩,⟨Z1937,Z5696,Z1937,Z1937⟩,⟨(R u56 Z2750 56),Z7490,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u71 Z386 71),Z4015,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1350,Z4980,Z1350,Z1350⟩,⟨(R u45 Z2095 45),(R Z6783 u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2989,(R (R Z7684 u24 24) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4351,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨(R u29 Z1476 29),Z5385,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),(R Z6973 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 Z3294 127)⟩,⟨⟨Z1004,Z4567,Z1004,Z1004⟩,⟨Z1749,Z5533,Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z7290,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z4668,Z1036,Z1036⟩,⟨(R (R Z1817 u67 67) u103 103),Z5587,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2575,(R (R Z7424 u24 24) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3826,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1230,Z4854,Z1230,Z1230⟩,⟨Z1972,Z5772,Z1972,Z1972⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7545 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z475,Z4084,Z475,Z475⟩,⟨Z1395,Z5019,Z1395,Z1395⟩,⟨Z2172,(R Z6818 u24 24),Z2172,Z2172⟩,⟨(R u124 Z3079 124),(R Z7740 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4446,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R Z7193 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z4742,Z1095,Z1095⟩,⟨Z1847,Z5615,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z7444 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z3861,Z283,Z283⟩,⟨(R u29 Z1266 29),Z4896,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2031 39),(R Z6343 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2895 49),(R Z7596 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z541 75),Z4256,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1430,Z5322,Z1430,Z1430⟩,⟨(R u108 (R u75 Z2219 75) 108),Z6848,(R u108 (R u75 Z2219 75) 108),(R u108 (R u75 Z2219 75) 108)⟩,⟨(R u124 Z3096 124),Z7810,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z931,Z4491,Z931,Z931⟩,⟨(R (R Z1631 u24 24) u64 64),Z5462,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u108 Z2472 108),(R Z7226 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z4804,Z1133,Z1133⟩,⟨Z1867,Z5665,Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R Z7466 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z3988,Z353,Z353⟩,⟨Z1322,Z4961,Z1322,Z1322⟩,⟨(R u56 Z2050 56),Z6753,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2970 u60 60),(R Z7654 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u75 Z593 75),Z4319,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u124 Z1455 124),Z5358,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2281 108),Z6909,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R Z3206 u125 125)⟩,⟨⟨Z984,Z4531,Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5512,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z7254,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩⟩,⟨⟨⟨Z180,Z3762,Z180,Z180⟩,⟨(R (R Z1169 u7 7) u24 24),Z4828,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨Z1946,Z5711,Z1946,Z1946⟩,⟨Z2759,(R Z7500 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z398,Z4030,Z398,Z398⟩,⟨Z1355,Z4986,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R Z6788 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z7692,Z2997,Z2997⟩⟩,⟨⟨(R u14 Z789 14),Z4374,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5401,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6987,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u124 Z3302 124)⟩,⟨⟨Z1017,Z4582,Z1017,Z1017⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z7400 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1040,Z4687,Z1040,Z1040⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R (R Z7429 u24 24) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3831,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1238,Z4862,Z1238,Z1238⟩,⟨Z1976,Z5797,Z1976,Z1976⟩,⟨(R u127 Z2828 127),(R Z7560 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z488,Z4096,Z488,Z488⟩,⟨(R u75 Z1406 75),Z5027,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u108 Z2176 108),(R Z6823 u24 24),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3083 124),(R Z7758 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z906,Z4451,Z906,Z906⟩,⟨(R u93 Z1533 93),Z5441,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),(R Z7199 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z4749,Z1114,Z1114⟩,⟨Z1851,Z5623,Z1851,Z1851⟩,⟨(R u56 Z2640 56),(R Z7451 u80 80),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨(R u93 Z1287 93),Z4941,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2035 39),(R Z6403 u24 24),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2928 113),(R Z7622 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z4270,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u124 Z1443 124),Z5330,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u75 Z2231 75),Z6859,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7844,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,Z4506,Z936,Z936⟩,⟨Z1647,Z5475,Z1647,Z1647⟩,⟨(R u49 Z2493 49),(R (R Z7237 u24 24) u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3434⟩⟩,⟨⟨⟨Z147,Z3721,Z147,Z147⟩,⟨Z1137,Z4811,Z1137,Z1137⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5673,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2734,(R Z7479 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z374 u7 7) u24 24),Z3997,(R (R Z374 u7 7) u24 24),(R (R Z374 u7 7) u24 24)⟩,⟨Z1329,Z4968,Z1329,Z1329⟩,⟨Z2074,Z6758,Z2074,Z2074⟩,⟨(R u124 Z2976 124),(R (R Z7659 u24 24) u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u108 (R u75 Z600 75) 108),Z4326,(R u108 (R u75 Z600 75) 108),(R u108 (R u75 Z600 75) 108)⟩,⟨(R u124 Z1459 124),Z5367,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6935 u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,(R u127 Z3242 127)⟩,⟨⟨Z989,Z4535,Z989,Z989⟩,⟨Z1712,Z5519,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z7262,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩⟩,⟨⟨⟨Z185,Z3767,Z185,Z185⟩,⟨(R (R Z1173 u7 7) u24 24),Z4833,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z1951,Z5719,Z1951,Z1951⟩,⟨Z2777,(R Z7506 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4058,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1359,Z4993,Z1359,Z1359⟩,⟨Z2145,Z6793,Z2145,Z2145⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7704 u64 64),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u14 Z793 14),Z4404,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z5418,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨Z2329,Z7004,Z2329,Z2329⟩,Z3317⟩,⟨⟨Z1021,Z4596,Z1021,Z1021⟩,⟨Z1761,Z5546,Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R Z7409 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3633,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u29 Z1056 29),Z4704,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,Z5599,Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z7434 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3845,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1248,Z4870,Z1248,Z1248⟩,⟨(R u39 Z1994 39),Z5838,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 Z2843 56),(R Z7570 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z505,Z4101,Z505,Z505⟩,⟨Z1415,Z5042,Z1415,Z1415⟩,⟨Z2187,Z6831,Z2187,Z2187⟩,⟨(R u124 Z3087 124),Z7783,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z921,Z4470,Z921,Z921⟩,⟨(R u29 Z1555 29),Z5448,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7205,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3361⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),Z4792,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1857,Z5641,Z1857,Z1857⟩,⟨(R u124 Z2663 124),(R Z7456 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3878,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,Z4950,Z1304,Z1304⟩,⟨(R u39 Z2039 39),(R Z6479 u24 24),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2946,(R Z7634 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z565,Z4286,Z565,Z565⟩,⟨Z1447,Z5341,Z1447,Z1447⟩,⟨(R u108 Z2272 108),Z6870,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3179 u64 64)⟩,⟨⟨Z954,Z4516,Z954,Z954⟩,⟨(R (R Z1655 u80 80) u95 95),Z5489,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u49 Z2502 49),Z7242,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3455⟩⟩,⟨⟨⟨Z160,Z3738,Z160,Z160⟩,⟨Z1142,Z4816,Z1142,Z1142⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨(R u56 Z2745 56),(R Z7486 u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u71 Z380 71),Z4007,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1341,Z4973,Z1341,Z1341⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6779 u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2985 124),(R (R Z7666 u24 24) u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4343,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1470 29),Z5375,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z6951,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩,⟨⟨Z997,Z4547,Z997,Z997⟩,⟨Z1734,Z5526,Z1734,Z1734⟩,⟨(R u113 Z2519 113),(R Z7271 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3528⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3774,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1181,Z4842,Z1181,Z1181⟩,⟨Z1961,Z5733,Z1961,Z1961⟩,⟨(R Z2781 u120 120),Z7517,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4070,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R Z1381 u11 11),Z5002,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2158 u44 44),Z6800,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z7711 u64 64),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨Z797,Z4422,Z797,Z797⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5422,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7022,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3321⟩,⟨⟨Z1026,Z4616,Z1026,Z1026⟩,⟨(R u39 Z1782 39),Z5554,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2552 113),(R Z7413 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33429 ok33429)
