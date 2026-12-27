import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 7379472340983537303592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 90169080578056) (lf 12685058205) (lf 12685058205)) (node (lf 123709622395033) (lf 140748494602276) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 92919001325703) (lf 3539291) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335497) (lf 698134917183275016) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 1153003977374351372) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942032) (lf 1153049060304551992) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14161207443) (lf 1294366) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430824) (lf 10403102742) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 112713566560397) (lf 129752305074196) (lf 112713566560397) (lf 112713566560397)) (lf 7449976939)) (node (node (lf 7896026205551489900690) (lf 6420241640352802766872) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 891813891691561016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 15838576688) (lf 134704738771093) (lf 134704738771093)) (lf 16577650871))) (node (node (node (lf 2483134469) (lf 3309863) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 7822338313941447966760) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564855) (lf 8707601867903835865096) (lf 1564855) (lf 1564855)) (node (lf 1827027) (lf 8560118003799113007142) (lf 1827027) (lf 1827027))) (node (node (lf 5033271307) (lf 3244397) (lf 5033271307) (lf 5033271307)) (node (lf 15772000427) (lf 140747891343368) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 1153011673955860492) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 1153040265016705092) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108525670547) (lf 109962706092076) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 1269808) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747527) (lf 8707800032884510294036) (lf 7449747527) (lf 7449747527)) (lf 130307497500845)) (node (node (lf 10330573028832560988168) (lf 116558433779736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953443865) (lf 936857584546742342) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426780905495) (lf 118760409858116) (lf 65426780905495) (lf 65426780905495)) (lf 17249001711))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 127004935774343) (lf 7527172396562072010796) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 1153022668803866632) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 936857579513495600) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049483) (lf 85772107743256) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884133) (lf 1098963530625744908) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1153040261258608652) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 8560262142076933308496) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230220957683957892) (lf 116560312827956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 882795697320525860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 1153012774138593302) (lf 15101206729) (lf 15101206729)) (lf 17248936145)) (node (node (lf 972878684850651272) (lf 98966515908636) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 833265998702641304) (lf 1044953871208480856) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8191327264458147414166) (lf 130855843250256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 105565196386356) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026937276964864197) (lf 8560262102494514708488) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826975) (lf 7305793459875714990136) (lf 1826975) (lf 1826975))) (node (node (lf 9961448981879698046982) (lf 98966515908636) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384971431) (lf 1071941932995690510) (lf 131403384971431) (lf 131403384971431)) (node (lf 614411) (lf 1153022669206519822) (lf 614411) (lf 614411)) (node (lf 15638257863) (lf 1153055659521900632) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879251) (lf 1671244) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407757334) (lf 1062940781927301158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 129753378816036) (lf 64327403610181) (lf 64327403610181)) (lf 2007157)) (node (node (lf 990895282651873428) (lf 95668115193886) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 76974940848136) (lf 1564827) (lf 1564827)) (node (lf 53332287332377) (lf 135255768875116) (lf 53332287332377) (lf 53332287332377)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370633253) (lf 7379481348182792060968) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4362592311) (lf 108860778528776) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905540248) (lf 1153029267752779812) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 738675560167014408) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 108861046964236) (lf 48933703852103) (lf 48933703852103)) (node (lf 942181) (lf 7674737355146901635140) (lf 942181) (lf 942181))) (node (node (lf 29139004465171) (lf 100066832859176) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 828747553654112278) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 738671705970737172) (lf 114912724033677) (lf 114912724033677)) (lf 16040943819)) (node (node (lf 1253401) (lf 6715398552731947221016) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 1071957876786708536) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406084) (lf 107764488110136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986913337))) (node (node (node (lf 4630814725) (lf 3506479) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682362613892) (lf 7379481350381815316524) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1581121) (lf 8560036922513145774088) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 8707800042780114944038) (lf 1728667) (lf 1728667))) (node (node (lf 13624254603) (lf 3244399) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981860438154) (lf 10403020812) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614661) (lf 891789696731316236) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 1153052359644790852) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525703317) (lf 98967723868206) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 13959913552) (lf 99517816152213) (lf 99517816152213)) (node (lf 6375923727) (lf 1153049057888632852) (lf 6375923727) (lf 6375923727)) (lf 1958123)) (node (node (lf 101715094462601) (lf 86871887822876) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 1071965573368102982) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415315) (lf 135253084520516) (lf 135804250415315) (lf 135804250415315)) (lf 140753999085758))) (node (node (node (lf 4764803079) (lf 3473729) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531660455) (lf 7896161321232462676012) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11953940561512800755716) (lf 8560172030501967134728) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1008927826794610844) (lf 1062963868517138480) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112710479093893) (lf 95667712540696) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 698140415144149006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668971721) (lf 90169483231246) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 8707908152260916215888) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238247673875) (lf 112162400469046) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772796967) (lf 1062939682415673380) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933395) (lf 8707836062781040951318) (lf 5704933395) (lf 5704933395)) (lf 17248886993)) (node (node (lf 221203) (lf 105563585773596) (lf 221203) (lf 221203)) (node (lf 499763) (lf 1071984265065775208) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 127557845188696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 116560447045686) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276964839556) (lf 1153049057083326472) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 12986944728738600517712) (lf 7969885253729721565240) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 86871016292486) (lf 112160655638556) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403384938639) (lf 698140415546802196) (lf 131403384938639) (lf 131403384938639)) (node (lf 128656552321162) (lf 8707836058382994440206) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040911015) (lf 9076897090125446414440) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834823) (lf 6198808653873847435288) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505339063) (lf 140748629696550) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 11140464678) (lf 64327135043605) (lf 64327135043605)) (lf 134706416615636)) (node (node (lf 34636696838159) (lf 7527091324072197799966) (lf 34636696838159) (lf 34636696838159)) (node (lf 855787295240175770) (lf 7969624018563054534664) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510288921) (lf 135256305746036) (lf 6510288921) (lf 6510288921)) (lf 3490067)))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 7527082322370501181480) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 129751499767816) (lf 4228309023) (lf 4228309023)) (node (lf 1007709) (lf 8560262117887677497380) (lf 1007709) (lf 1007709))) (node (node (lf 900803497552822404) (lf 3162467) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1044936279962468516) (lf 882790748243132424) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 129751768203276) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 1153030369411907652) (lf 1925349) (lf 1925349))) (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953267) (lf 972862741730230294) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 7969822183543728963604) (lf 130305886822541) (lf 130305886822541)) (lf 1639370194860933164)) (node (node (lf 31337759301641) (lf 7084369463003828371480) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 936856485035114564) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 127555697705016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852597337))) (node (node (node (lf 13221568645) (lf 3309873) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012546469894) (lf 7084360466799689891884) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1441187619047702576) (lf 891787497708060680) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321749) (lf 8781623047872106397734) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3309943) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 828747552983023628) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013063) (lf 7969876222341210996748) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906709733) (lf 8707800060372300988486) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626117) (lf 112161863598126) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025317) (lf 15973179502) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 114359276273686) (lf 1712209) (lf 1712209)) (lf 1958063)) (node (node (lf 119307280490633) (lf 92369446043676) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 972891879123910736) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804250415303) (lf 127556637229126) (lf 135804250415303) (lf 135804250415303)) (lf 2105569))) (node (node (node (lf 2617434119) (lf 3178821) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 7896017207143898185774) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 7969885227341442498568) (lf 125907840344261) (lf 125907840344261)) (node (lf 778327) (lf 1062968266563715120) (lf 778327) (lf 778327))) (node (node (lf 918820095354028164) (lf 109961363914776) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1433647) (lf 85221681004558) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 135249460641806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 1153055658985029712) (lf 7986864231) (lf 7986864231))) (node (node (lf 30238650327059) (lf 112163071557696) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508503) (lf 140748495478820) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 91270471270436) (lf 16309215443) (lf 16309215443)) (lf 1990771)) (node (node (lf 1269899) (lf 116558702215196) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 1071986464089030764) (lf 417835) (lf 417835)) (node (lf 48934106603545) (lf 135254426697816) (lf 48934106603545) (lf 48934106603545)) (lf 3227913))) (node (node (node (lf 40133852209157) (lf 3424599) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727112224777) (lf 117660629778496) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 1153052355618258952) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323098192) (lf 8560226100085774745656) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 783713206178758790) (lf 94568603549726) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664260750) (lf 828747553519894548) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 1153052356020912142) (lf 44535388872717) (lf 44535388872717)) (lf 1908841)) (node (node (lf 118208171532435) (lf 85772107743256) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 114359611818032) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530389) (lf 118758396592166) (lf 119311307530389) (lf 119311307530389)) (lf 134705476960436)) (node (node (lf 10551960982613777399830) (lf 112160789856286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 639585917098639368) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 7969741127546529169444) (lf 119311441764553) (lf 119311441764553)) (lf 3162391)))) (node (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 7527172394363048755240) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 6125057697579801018376) (lf 12953575583) (lf 12953575583)) (node (lf 1827037) (lf 1153049058962374692) (lf 1827037) (lf 1827037))) (node (node (lf 900812294652502148) (lf 3309929) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1044936279962452104) (lf 1044920334828765192) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 7305649320498383061004) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1153035866970128452) (lf 1990891) (lf 1990891))) (node (node (lf 86321931657363) (lf 95669054717996) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 1098963531296833558) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 1153029266679037972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130307900154029)) (node (node (lf 48929945329673) (lf 7896107267041817853976) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 1071964473856475204) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 135252279214136) (lf 65426915254343) (lf 65426915254343)) (lf 1693418338862694456))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 7527091331768779194412) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 1062924286098276360) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820701) (lf 936856480001851440) (lf 6241820701) (lf 6241820701))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90671650296583557193433100) (lf 972862741059141644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125705) (lf 8707754992490189996044) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 1153040265150922822) (lf 16443613413) (lf 16443613413))) (node (node (lf 6641530511650192507012) (lf 100067638165556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 2097307) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 135249997512726) (lf 53331750395977) (lf 53331750395977)) (lf 17248936173)) (node (node (lf 972861642219094152) (lf 94568469331996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 1071971070926241872) (lf 106115288604825) (lf 106115288604825)) (node (lf 118211661586583) (lf 17181491270) (lf 118211661586583) (lf 118211661586583)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 7822338317239982850094) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907571875973) (lf 7969930263337716285448) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843423) (lf 1062977062656868400) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026049777679) (lf 936833944174329870) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 936826793187737614) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 9076843038133824847960) (lf 7986798631) (lf 7986798631))) (node (node (lf 84022336846697872777953286) (lf 116561655005256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 891803996086911014) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 108862657576996) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 85837127663780156267462668) (lf 92369580261406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 140753461534830) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 134155988795496) (lf 5973401673) (lf 5973401673)) (lf 3457291))) (node (node (node (lf 9740205152082650513412) (lf 3391835) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728185999369) (lf 117661971955796) (lf 57728185999369) (lf 57728185999369)) (node (lf 126457260597382) (lf 8707502790911056789516) (lf 126457260597382) (lf 126457260597382)) (node (lf 141302345441489) (lf 9002983986652628320312) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10134659219) (lf 105563719991326) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 972862741596012564) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114947084) (lf 101165002326036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638241481)) (node (node (lf 118209782210711) (lf 7379454317788934766616) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 130852286480432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007239381) (lf 17181229094) (lf 134705007239381) (lf 134705007239381)) (lf 16577880279)) (node (node (lf 855771350710796430) (lf 6420241649148895789096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 7969660047360073564168) (lf 12953559221) (lf 12953559221)) (node (lf 119311441666201) (lf 891802890870849572) (lf 119311441666201) (lf 119311441666201)) (lf 3391773))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 7527046293573482151976) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 91268592222216) (lf 12684992669) (lf 12684992669)) (node (lf 1008925627905638600) (lf 8560118002699601379364) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160359) (lf 698136016694919176) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 90169349013516) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564909264) (lf 9076897063737167347768) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7748434236364146507923) (lf 94569274638376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 738675561106538518) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 134150351650836) (lf 130305886871693) (lf 130305886871693)) (lf 16040960235)) (node (node (lf 7896026202252887867526) (lf 7527046284777389129752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 936849887965347896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 16375513136) (lf 134705007206597) (lf 134705007206597)) (lf 1112522164304265398))) (node (node (node (lf 4630618117) (lf 3457325) (lf 4630618117) (lf 4630618117)) (node (lf 810742502202318980) (lf 7896125290236420390952) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819226783) (lf 747672308155727880) (lf 12819226783) (lf 12819226783)) (node (lf 1827019) (lf 1153022670817132582) (lf 1827019) (lf 1827019))) (node (node (lf 80396297311661228071944203) (lf 3309933) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11745452171) (lf 698136016963354636) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 7305658327697637818380) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 8707908145663846449220) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136283283) (lf 112161729380396) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 12349300792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436399631) (lf 1153035863748902932) (lf 5436399631) (lf 5436399631)) (lf 1067481769849749676)) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 972886381565771846) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 127556503011396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249001663))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 109962706092076) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 7305793433487435923464) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 972886377069330480) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093899) (lf 86871619387416) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 1107970729880502284) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 8707908114877520871436) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 8707836094666878156880) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230220957885309060) (lf 1474612) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 891802896575283236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 972859988790083606) (lf 123159329734856) (lf 123159329734856)) (lf 17248919785)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 864792845495894168) (lf 1071975468972752984) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798002144061571222) (lf 134154378182736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3457357) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 7527172400960118521908) (lf 57728185999399) (lf 57728185999399)) (node (lf 954875284611965060) (lf 8707836055084459556872) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1843297) (lf 7969876246530466807864) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 100066027552796) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971407) (lf 1098963530759962638) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 1153029266276384782) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1153056759033544792) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301511) (lf 1736788) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957927) (lf 1071947981182058534) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 134151425392676) (lf 48933972254741) (lf 48933972254741)) (lf 7852433461)) (node (node (lf 990895282651873420) (lf 7527082316872943042590) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 630578717843881992) (lf 1466539) (lf 1466539)) (node (lf 48933972287513) (lf 17181802604) (lf 48933972287513) (lf 48933972287513)) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 10773348923201055662084) (lf 7527055300772736909352) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4362592303) (lf 114358336749576) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627771322520) (lf 7969885242734605287460) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 747682759421771784) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 114358605185036) (lf 57729796874311) (lf 57729796874311)) (node (lf 876647) (lf 7969885260326791331908) (lf 876647) (lf 876647))) (node (node (lf 46731190509587) (lf 105564391079976) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 882790749182656534) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 7305649324896429572116) (lf 130306155323533) (lf 130306155323533)) (lf 1071986469458493610)) (node (node (lf 13745439023113) (lf 95667712540696) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 1098979474550980664) (lf 3825655861) (lf 3825655861)) (node (lf 8117540287063797563540) (lf 108863999754296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986815065))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049348) (lf 7527055302971760164908) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806208975238779568176) (lf 8707610875103090622472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1663131) (lf 1153035864956862502) (lf 1663131) (lf 1663131))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 738675560435449868) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 936825693676109836) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 1153056757691367492) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 100067235512366) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 14496784472) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449665551) (lf 1153055654958497812) (lf 7449665551) (lf 7449665551)) (lf 16040943791)) (node (node (lf 119307280507017) (lf 6420223628153316507676) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974313) (lf 1098987171132375110) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441748119) (lf 17181474884) (lf 119311441748119) (lf 119311441748119)) (lf 140753998954686))) (node (node (node (lf 1543626759) (lf 3506497) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583082487942) (lf 116559775957036) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953940565910847266820) (lf 8707745983091911983112) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6510338135) (lf 1071971067906097200) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835717) (lf 98966247473176) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 10403037198) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013001) (lf 114358739402766) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986815079) (lf 9076843033735778336848) (lf 7986815079) (lf 7986815079))) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638441930791) (lf 1071946881670430756) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 8707908120375079010326) (lf 14430150867) (lf 14430150867)) (lf 140753462198504)) (node (node (lf 1286299) (lf 7527172387765978988572) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 1099005862830047336) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 129756868477016) (lf 1777753) (lf 1777753)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 117659958689846) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 8781713103371979554824) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348696) (lf 8560181064089500958776) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95667109314694) (lf 116558702215196) (lf 95667109314694) (lf 95667109314694)) (node (lf 855780147877691534) (lf 738675560972320788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 8781623034677966864398) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 1153055660595642472) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879239) (lf 6346382606463792283672) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 101165472088112) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 101166210285606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706416615604)) (node (node (lf 52228882882575) (lf 100066161770526) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 8559919828922833928200) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 17181868148) (lf 5973286937) (lf 5973286937)) (lf 3522835)))) (node (node (node (node (lf 80273610948740) (lf 3260709) (lf 80273610948740) (lf 80273610948740)) (node (lf 95119098552453) (lf 7084369471799921393704) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 134149546344456) (lf 4228243487) (lf 4228243487)) (node (lf 761883) (lf 8707836070477622345764) (lf 761883) (lf 761883))) (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044928033423917192) (lf 891797947497889800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 130851279847436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 7969930296323065118788) (lf 1990885) (lf 1990885))) (node (node (lf 29139004465157) (lf 117659019165736) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308920467) (lf 1044920335768289302) (lf 16308920467) (lf 16308920467)) (node (lf 130306960629901) (lf 8560117993903508357140) (lf 130306960629901) (lf 130306960629901)) (lf 13429720636300764741676)) (node (node (lf 48929945346057) (lf 100065759117336) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655849) (lf 972885282054144068) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834291348) (lf 129754720993336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7852597305))) (node (node (node (lf 10000375941) (lf 3162419) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 7527082324569524437036) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1441187619047669808) (lf 936823494652854280) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 8707908129171172032550) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888523) (lf 3424633) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 882790748511567884) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 8560172032700990390284) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 1153035867104346182) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670533) (lf 116559910174766) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025301) (lf 16509747227) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448841) (lf 118757322850326) (lf 5436448841) (lf 5436448841)) (lf 16040943791)) (node (node (lf 119309428007061) (lf 6641602571436743295004) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 972891876976427088) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441649815) (lf 129755660517446) (lf 119311441649815) (lf 119311441649815)) (lf 2105537))) (node (node (node (lf 4764917767) (lf 3195205) (lf 4764917767) (lf 4764917767)) (node (lf 26940786663461) (lf 98967723868206) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 8560181037701221892104) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 1071975465952673840) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828891447050372) (lf 112160387203096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 828747553117241358) (lf 26941189316623) (lf 26941189316623)) (node (lf 7969930299079227113608) (lf 17181032462) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 1153056758496673872) (lf 7449927751) (lf 7449927751))) (node (node (lf 47830836371475) (lf 116561118134336) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 91269867372582) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 11006246948) (lf 14430134419) (lf 14430134419)) (lf 7986913395)) (node (node (lf 33537050976269) (lf 117658213859356) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558540946620442) (lf 140753327317100) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348809) (lf 17181638744) (lf 53332287348809) (lf 53332287348809)) (lf 3260681))) (node (node (node (lf 40134926082057) (lf 3539287) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 7822338331533634011208) (lf 31339370061833) (lf 31339370061833)) (node (lf 118210990497927) (lf 1153055654153191432) (lf 118210990497927) (lf 118210990497927)) (node (lf 123710025179345) (lf 9076734934150581715000) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1204243) (lf 95668115193886) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 882790749048438804) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162573) (lf 1153055654555844622) (lf 59928820162573) (lf 59928820162573)) (lf 13282128667113555558440)) (node (node (lf 118209782145171) (lf 86871619387416) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418967) (lf 118757658394672) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 127554489745446) (lf 134704470319301) (lf 134704470319301)) (lf 2023543)) (node (node (lf 10551960982613777399822) (lf 7896161313535881281566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 8707502788712033533960) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764505) (lf 8560036937906308562980) (lf 119311441764505) (lf 119311441764505)) (lf 3277079)))) (node (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130181) (lf 7822320299542938452008) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581247) (lf 6789140484234552836104) (lf 1581247) (lf 1581247)) (node (lf 1810643) (lf 936839987327270950) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 1071941932593037320) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 7674584201973245181964) (lf 57730333745221) (lf 57730333745221)) (node (lf 133056612319460) (lf 8560262135479863541828) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 99516071190675) (lf 98967589650476) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 140747891458070) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 7969885233938512265236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906676941)) (node (node (lf 48932092846101) (lf 7822338305145354944536) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543157) (lf 1098986071620747332) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 17181376568) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338057388088))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 100067101294636) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 1071931485487235080) (lf 140750441922748) (lf 140750441922748)) (node (lf 6241755165) (lf 972885277557686320) (lf 6241755165) (lf 6241755165))) (node (node (lf 9887797112474035109892) (lf 3219847) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130303739125925) (lf 1044920335097200652) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1153030365653811212) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 8707908146763358076998) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822122132367603810436) (lf 105565196386356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 747687708499165220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 17181098006) (lf 123709085556937) (lf 123709085556937)) (lf 16040960209)) (node (node (lf 972878684850667668) (lf 7527055294175667142684) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7084382990303170461848) (lf 1098992668690514000) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804653068487) (lf 118761215164496) (lf 135804653068487) (lf 135804653068487)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061863) (lf 112161863598126) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 8560226073697495678984) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 140753058463792) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 92369446043676) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 972862741193359374) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262142083443753096) (lf 972855590743572494) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 1153049062452035672) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546404981246148614) (lf 117661166649416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 936839992360697894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 114360215797796) (lf 48933972369477) (lf 48933972369477)) (lf 16577880275)) (node (node (lf 103914386137229) (lf 6641602572536254922782) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 140753864188020) (lf 1548443) (lf 1548443)) (node (lf 48934106505241) (lf 135255500439656) (lf 48934106505241) (lf 48934106505241)) (lf 3178765))) (node (node (node (lf 79791760605869319544422404) (lf 3440987) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168335525) (lf 85221547401228) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575462789254) (lf 1152999579327774732) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9445746397716005191888) (lf 9076770962947600744504) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 12013707411) (lf 109961766567966) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605737) (lf 1044920335634071572) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724082885) (lf 107762072190996) (lf 114912724082885) (lf 114912724082885)) (lf 15638241449)) (node (node (lf 118209782145159) (lf 7527028270378879615000) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 135250333057072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237781) (lf 13153894448) (lf 121510599237781) (lf 121510599237781)) (lf 16577880247)) (node (node (lf 999886538786652302) (lf 6641602578033813061672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 8707529810309797806088) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493385) (lf 972867685371478052) (lf 123709622493385) (lf 123709622493385)) (lf 3440925))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3440927) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 29140078370853) (lf 7895981175048344272936) (lf 29140078370853) (lf 29140078370853)) (node (lf 864795044384964764) (lf 101164197019656) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1008925627905638552) (lf 9002893903664964468772) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 110512261111943) (lf 3375457) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402121) (lf 698139315229851656) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 9395634188) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214430691536) (lf 1153055657374416952) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1220629) (lf 95668786282536) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 747682760361295894) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 135249863294996) (lf 121510062301381) (lf 121510062301381)) (lf 15906726091)) (node (node (lf 7896026205551489900678) (lf 7822194189957278826520) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 1044936279022436408) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 16509747248) (lf 121510330671253) (lf 121510330671253)) (lf 7986913385))) (node (node (node (lf 2483200005) (lf 3359023) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682631073957) (lf 6641611587432091074604) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564847) (lf 6789149491433807593480) (lf 1564847) (lf 1564847)) (node (lf 1826971) (lf 1153029267886997542) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 15772016811) (lf 698139315498287116) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 8707610877302113878028) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 1153049061109858372) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321931657349) (lf 116559775957036) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740197) (lf 13154607172) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747471) (lf 8707836061681529323540) (lf 7449747471) (lf 7449747471)) (lf 1957999)) (node (node (lf 101715094462613) (lf 7526983236581629083676) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 1044943975603830854) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215052822) (lf 129755526299716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16040845503))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 7822338316140471222316) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042086981) (lf 7674728314962298044424) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 1062958370958917680) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835723) (lf 92369177608216) (lf 112711552835723) (lf 112711552835723)) (node (lf 846771849111306380) (lf 140747891376140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 1153049057351761932) (lf 119310502109321) (lf 119310502109321)) (node (lf 9003074085041038983332) (lf 9076770976141740277840) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 972867689868099620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 8707800033984021921814) (lf 1728595) (lf 1728595)) (lf 15906709713)) (node (node (lf 237595) (lf 7527136358968959959068) (lf 237595) (lf 237595)) (node (lf 864792845361676440) (lf 140751985139800) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076770979996205891734) (lf 135253889826896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3539277) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 112162266251316) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878649892996) (lf 1153040260990173192) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555800657) (lf 9076680890955053170744) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 96217938911367) (lf 105563585773596) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 1107970730014720014) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 1153030365788028942) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 9003074085033454960744) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985504407) (lf 1753174) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669491) (lf 1098969578946330662) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 135250937036836) (lf 64327403610133) (lf 64327403610133)) (lf 134706483601589)) (node (node (lf 8117414155484147122316) (lf 7896017198347805163550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 7231754255613330292744) (lf 1466523) (lf 1466523)) (node (lf 5973385241) (lf 135255903092846) (lf 5973385241) (lf 5973385241)) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 10773348927599102173188) (lf 6715425583125804515368) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4362592287) (lf 118756383326216) (lf 4362592287) (lf 4362592287)) (node (lf 778333) (lf 8707755005684329529380) (lf 778333) (lf 778333))) (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 85221278351368) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 118756651761676) (lf 44535120453641) (lf 44535120453641)) (node (lf 1594336947366314084) (lf 8560181070686570725444) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 29139004497941) (lf 109962437656616) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 891797948437413910) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 7231952420594004721684) (lf 130306960629957) (lf 130306960629957)) (lf 1941613)) (node (node (lf 31337759301653) (lf 6715425574329711493144) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 140749837656120) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 114361557975096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986815033))) (node (node (node (lf 10000343173) (lf 3211569) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 1153012773199069192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 999920077649821850) (lf 8560262118987189125158) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 747682759690207244) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 972854491231944716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 7969930297422576746566) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 105564793733166) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447589) (lf 15570526312) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322848423588385046542) (lf 101165136543766) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1958119)) (node (node (lf 119309428007063) (lf 7379454319987958022172) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 1107994370387132486) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881991) (lf 114362497499206) (lf 122610110881991) (lf 122610110881991)) (lf 140753462083774))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981128999046) (lf 117659287601196) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11953940565911115702276) (lf 1153029265873731592) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 794719) (lf 140751447654448) (lf 794719) (lf 794719))) (node (node (lf 112711552966797) (lf 100065759117336) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 738675560569667598) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 118756785979406) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 1153049061915164752) (lf 7047274567) (lf 7047274567))) (node (node (lf 47830836387863) (lf 1490998) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 1098968479434702884) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 1153049058022850582) (lf 16309199059) (lf 16309199059)) (lf 130857723298000)) (node (node (lf 1302683) (lf 109961632350236) (lf 1302683) (lf 1302683)) (node (lf 516123) (lf 1108013062084804712) (lf 516123) (lf 516123)) (node (lf 53332287348821) (lf 130856380121176) (lf 53332287348821) (lf 53332287348821)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 112163071557696) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 9003074032256896827400) (lf 5839069255) (lf 5839069255)) (node (lf 1585320401457348688) (lf 1153030368606601272) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95668115988618) (lf 1277980) (lf 95668115988618) (lf 95668115988618)) (node (lf 1071961176664260774) (lf 747682760227078164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388921925) (lf 1153040261392826382) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 1153056760107286632) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782161559) (lf 6420169582758764707864) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 107762541953072) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 108862791794726) (lf 119311307530437) (lf 119311307530437)) (lf 134706416484532)) (node (node (lf 10551816850382935736334) (lf 7527136360068471586846) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 8707493781512778776584) (lf 4362575925) (lf 4362575925)) (node (lf 103971162662587912732344344) (lf 17181884534) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195157)))) (node (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 7896026211044618059816) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 135249057988616) (lf 12953575607) (lf 12953575607)) (node (lf 778323) (lf 1153040262869221412) (lf 778323) (lf 778323))) (node (node (lf 7379454317793297612932) (lf 3211625) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118005452542083208) (lf 936833943771676680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852101) (lf 135249326424076) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 8560226106682844512324) (lf 1925351) (lf 1925351))) (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (node (lf 1089971177462849682) (lf 1062934734277804054) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898132676) (lf 7305793440084505690132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726093)) (node (node (lf 48932092846103) (lf 105563317338136) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 1044942876092203076) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 130854232637496) (lf 1761367) (lf 1761367)) (lf 7852466233))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764806) (lf 7822230229749414133804) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1441187618913452080) (lf 972852292208689160) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6510321693) (lf 1153049059096592422) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143932939) (lf 3449251) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416781) (lf 891797947766325260) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 8707745985290935238668) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 8560262136579375169606) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136348821) (lf 117659421818926) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 16510050422) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 127553416003606) (lf 6510223437) (lf 6510223437)) (lf 16040911023)) (node (node (lf 119309428007049) (lf 7379472334386467536924) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 1044949473161969744) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415255) (lf 134153707094086) (lf 135804250415255) (lf 135804250415255)) (lf 17248821441))) (node (node (node (lf 4765048839) (lf 3227973) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174565) (lf 100067235512366) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 8707754990291166740488) (lf 125908377215173) (lf 125908377215173)) (node (lf 778271) (lf 1108004263508508720) (lf 778271) (lf 778271))) (node (node (lf 918828892453707914) (lf 116558433779736) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026184060967) (lf 882790748645785614) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 7969741115451901263886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 8707908156658962727000) (lf 7449927719) (lf 7449927719))) (node (node (lf 47832446984211) (lf 1572928) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 828753601303609382) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309182611) (lf 101166076067876) (lf 16309182611) (lf 16309182611)) (lf 16577896691)) (node (node (lf 10478164998020038606868) (lf 6346436652957855711262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 1099009161364930670) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 129757942218856) (lf 6510288983) (lf 6510288983)) (lf 3293449))) (node (node (node (lf 9740061028098481635332) (lf 3211609) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57728186064937) (lf 7896161336625625464904) (lf 57728186064937) (lf 57728186064937)) (node (lf 126458200129735) (lf 1153056753664835592) (lf 126458200129735) (lf 126458200129735)) (node (lf 123709890961617) (lf 1153035866164822072) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1543675923) (lf 98966650126366) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 891797948303196180) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928551661581) (lf 82473304375316) (lf 59928551661581) (lf 59928551661581)) (lf 15638257865)) (node (node (lf 100615985488007) (lf 6715371531134182948888) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 127553751547952) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 134151559610406) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575)) (node (node (lf 105014031999119) (lf 116558836432926) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 1152999579059339272) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509769) (lf 8707610890496253411364) (lf 123709622509769) (lf 123709622509769)) (lf 3424537)))) (node (node (node (node (lf 4630585349) (lf 3227943) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 7896107275837910876200) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 7969732104954111623176) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 972868784883105830) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3178861) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 1098963530357309448) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 7969732107153134878732) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 8707836088069808390212) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 100067101294636) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 11007123492) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 8560181044298291658772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676909)) (node (node (lf 48932092846089) (lf 112160387203096) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 1107993270875504708) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254295) (lf 108864805060676) (lf 65426915254295) (lf 65426915254295)) (lf 1007731))) (node (node (node (lf 13221798021) (lf 3473723) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 7527136367765052981292) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922744) (lf 140746615554056) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101305045) (lf 1044942872669356080) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130303739125901) (lf 1062934733606715404) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 8560262104693537964044) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1153049061244076102) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957885309074) (lf 109963242962996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 90170355744804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 738672805482364950) (lf 14027432137) (lf 14027432137)) (lf 17248936169)) (node (node (lf 7969822186296669536392) (lf 7895990175650529263644) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992488) (lf 1107999867945271376) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804116066455) (lf 127557308317776) (lf 135804116066455) (lf 135804116066455)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 7084369478396991160372) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 8707800026287440527368) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827031) (lf 1071986461069115440) (lf 1827031) (lf 1827031))) (node (node (lf 3154239499) (lf 94568469331996) (lf 3154239499) (lf 3154239499)) (node (lf 91277957943850287122169894) (lf 1044920335231418382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 1098956382188994574) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 8781713147352444665944) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301523) (lf 1638472) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 972868789379727398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 118758262374436) (lf 64327135158341) (lf 64327135158341)) (lf 16577880243)) (node (node (lf 846763051944411276) (lf 7895981169550786134046) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 140753998405750) (lf 1564851) (lf 1564851)) (node (lf 5973401625) (lf 17181769832) (lf 5973401625) (lf 5973401625)) (lf 3195149))) (node (node (node (lf 9740205152083657170950) (lf 3473755) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 92919941079177) (lf 108862054031430) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200121478) (lf 1153002877862707212) (lf 126458200121478) (lf 126458200121478)) (node (lf 1013431976714764496) (lf 9003056044246666379320) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161191059) (lf 112160789856286) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227842879528) (lf 1071941933398343700) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 114912724082829) (lf 108861583835156) (lf 114912724082829) (lf 114912724082829)) (lf 15638012073)) (node (node (lf 6715326495144419672198) (lf 7895963151853741735960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 17181138992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 14496235568) (lf 134704738771141) (lf 134704738771141)) (lf 16577781975)) (node (node (lf 999903581552459926) (lf 6715389554328785485864) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 82472499068936) (lf 12953559197) (lf 12953559197)) (node (lf 123709622493337) (lf 1098968476816900132) (lf 123709622493337) (lf 123709622493337)) (lf 3473693))))) (node (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 10773132750418941878276) (lf 94569274638376) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564735) (lf 107761266884616) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 9076680879959936892964) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 10402988040) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 107761535320076) (lf 40136939708425) (lf 40136939708425)) (node (lf 843877) (lf 1153056756886061112) (lf 843877) (lf 843877))) (node (node (lf 15944596496403) (lf 98967321215016) (lf 15944596496403) (lf 15944596496403)) (node (lf 11289920813158069854226) (lf 85222217875478) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130306155323589) (lf 17181081620) (lf 130306155323589) (lf 130306155323589)) (lf 15906726059)) (node (node (lf 7896026205551422750854) (lf 94568200896536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 1062950677531951160) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 2097200) (lf 134704470204565) (lf 134704470204565)) (lf 7986913369))) (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284316102788) (lf 7084333445201925619756) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1564831) (lf 7969741112153366380552) (lf 1564831) (lf 1564831)) (node (lf 1728715) (lf 1153030367398641702) (lf 1728715) (lf 1728715))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 15771984011) (lf 698140415009931276) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745161) (lf 1153012773467504652) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 1153051260133146692) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339658901) (lf 1409068) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025331) (lf 13288824902) (lf 134702591025331) (lf 134702591025331)) (node (lf 5033746447) (lf 8707908119275567382548) (lf 5033746447) (lf 5033746447)) (lf 1648378493627318318)) (node (node (lf 119307280507029) (lf 7895918118056491204636) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 1062958374113345606) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 134153572876356) (lf 119311441748167) (lf 119311441748167)) (lf 140753999085790))) (node (node (node (lf 2617319431) (lf 3440961) (lf 2617319431) (lf 2617319431)) (node (lf 819750800968704134) (lf 112161729380396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11953868503918762827780) (lf 7969876220142187741192) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14832738461) (lf 140750776483888) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 698139315632504846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 1153051256375050252) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 1153040265822011472) (lf 1892455) (lf 1892455))) (node (node (lf 17044108140563) (lf 109963377180726) (lf 17044108140563) (lf 17044108140563)) (node (lf 1499191) (lf 1044925283906158628) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1153035863883120662) (lf 5839167571) (lf 5839167571)) (lf 17248919761)) (node (node (lf 253979) (lf 7896071240443822080028) (lf 253979) (lf 253979)) (node (lf 516157) (lf 1062977065811017832) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 17181573200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 3359055) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061861) (lf 7822284278442500816950) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276696404100) (lf 8707908112678497615880) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 12986944728738600517712) (lf 1153029269094957112) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 783713206178758790) (lf 109961632350236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458746023) (lf 140747891392526) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772246155) (lf 1153035863346249742) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 1153051262549065832) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171548823) (lf 1835104) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 1107976778201088038) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995510293) (lf 17181212708) (lf 51132995510293) (lf 51132995510293)) (lf 134705544077493)) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 7305541231908302716936) (lf 1400987) (lf 1400987)) (node (lf 6510288969) (lf 17181818990) (lf 6510288969) (lf 6510288969)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608644) (lf 7379508369780556333096) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4228309039) (lf 127552476479496) (lf 4228309039) (lf 4228309039)) (node (lf 761939) (lf 1153030367264423972) (lf 761939) (lf 761939))) (node (node (lf 756688309476966532) (lf 3539297) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 828755251310133384) (lf 828747552714588168) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745223) (lf 127552744914956) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 9002902928456405270596) (lf 1892581) (lf 1892581))) (node (node (lf 46731190542357) (lf 112161460944936) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 936833944711200790) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 7305739396888977145876) (lf 121509793800333) (lf 121509793800333)) (lf 1639370194860933196)) (node (node (lf 48929945346069) (lf 7084360455804573614104) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 891820488761327684) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 118759604551736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986683961))) (node (node (node (lf 11074084997) (lf 3244337) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 6715425585324827770924) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 882780298319101960) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 8707836071577133973542) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 85221546786828) (lf 33538393350181) (lf 33538393350181)) (node (lf 110514274869385) (lf 140746883989516) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 8560226107782356140102) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 109962840309806) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 15838961772) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407054862) (lf 108861718052886) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16040911023)) (node (node (lf 101715094446217) (lf 7527028272577902870556) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 140750777180230) (lf 106115288719529) (lf 106115288719529)) (node (lf 122610110881943) (lf 118760544075846) (lf 122610110881943) (lf 122610110881943)) (lf 135255903944894))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652230) (lf 7527082325669036064814) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747322053) (lf 7674737322161552801800) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338079) (lf 1044953867785797680) (lf 6510338079) (lf 6510338079))) (node (node (lf 774704907278172292) (lf 105563317338136) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 747682759824424974) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 134149948997646) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 9003074071839315427408) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447000599) (lf 109964048269376) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 1107975678689460260) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 1153052356557783062) (lf 14295916691) (lf 14295916691)) (lf 140753327947984)) (node (node (lf 1269907) (lf 112160655638556) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 140753058881640) (lf 1007679) (lf 1007679)) (node (lf 5973401685) (lf 134154915053656) (lf 5973401685) (lf 5973401685)) (lf 3211529))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 40133852209159) (lf 40133852209159)) (node (lf 57728185999397) (lf 116561118134336) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504451858438) (lf 1153051256106614792) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1585320401457315920) (lf 7969930289725995352120) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95668115988614) (lf 92369580261406) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071952929991475342) (lf 85222083657748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162629) (lf 1153049057485979662) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 1153056760912593012) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488019) (lf 7379400274593406222360) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 108862053597232) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 114360350015526) (lf 134704738771155) (lf 134704738771155)) (lf 1103514964915290292)) (node (node (lf 10551960965571011592206) (lf 105563719991326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 1152998479547695112) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 6789149506826970382372) (lf 123709622509781) (lf 123709622509781)) (lf 3277077)))) (node (node (node (node (lf 872488965) (lf 3326245) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 7379562412976084877352) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 17180983304) (lf 12953575599) (lf 12953575599)) (node (lf 104576584825608356753915930) (lf 8707908128071660404772) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900812294652502150) (lf 3228009) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1044936279962468488) (lf 972862740790706184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 17181016076) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 8707800059272789360708) (lf 1990887) (lf 1990887))) (node (node (lf 83418980840614172431630340) (lf 1376296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 1071941933532561430) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 8560172037099036901396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726061)) (node (node (lf 31337759285257) (lf 7822320290746845429784) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 1062957274601717828) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587207) (lf 134152767569976) (lf 48934106587207) (lf 48934106587207)) (lf 7047159865))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 98967589650476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115624304824) (lf 1044909887320358920) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820749) (lf 1153052357631524902) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 936833944040112140) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 1153029266142167052) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 9002983994349209714758) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283269) (lf 1425454) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460773) (lf 16509788278) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223433) (lf 129752439291926) (lf 6510223433) (lf 6510223433)) (lf 16040960233)) (node (node (lf 828746454143238280) (lf 7527046286976412385308) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973658265) (lf 1062963871671484496) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164807) (lf 135253218738246) (lf 135804116164807) (lf 135804116164807)) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 7527172397661583638574) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 1153030365385375752) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321431) (lf 140751984590896) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 1245208) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 891797947900542990) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 1153012773601722382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798663) (lf 9003056061838852423768) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447049751) (lf 112163608428616) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161687) (lf 882796796832153638) (lf 65425170161687) (lf 65425170161687)) (node (lf 1089988771796639890) (lf 107763145932836) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16443662547)) (node (node (lf 10478164998020038606860) (lf 7379454321087469649950) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 1108016360619688046) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 130857453863016) (lf 53332287348761) (lf 53332287348761)) (lf 3326217))) (node (node (node (lf 9740205143286557491204) (lf 3277145) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 57727649128457) (lf 116561923440716) (lf 57727649128457) (lf 57727649128457)) (node (lf 117661167575174) (lf 7305550241306580729868) (lf 117661167575174) (lf 117661167575174)) (node (lf 141302345474257) (lf 8560262128882793775160) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 82814444134824463330082835) (lf 100066161770526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622125) (lf 936833944576983060) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 9002686729286012026900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15638257833)) (node (node (lf 118208171532423) (lf 7084306412609045069848) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 129752774836272) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237829) (lf 135251071254566) (lf 121510599237829) (lf 121510599237829)) (lf 13798700558169410289718)) (node (node (lf 122606218043535) (lf 117658348077086) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094009373) (lf 81372987424776) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509721) (lf 882795691481890852) (lf 123709622509721) (lf 123709622509721)) (lf 3375389)))) (node (node (node (node (lf 1409392645) (lf 3260711) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 109962437656616) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 8560027915313891016712) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 140748628820006) (lf 1810587) (lf 1810587))) (node (node (lf 2885787659) (lf 3195245) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 1107970729612066824) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 8707601870102859120652) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 9002983993249698086980) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516339626131) (lf 105564659515436) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 11141341222) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 1153030366190682132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906480301)) (node (node (lf 10330573028832560988180) (lf 7896161310237346398232) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 140750642962500) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 114362363281476) (lf 65426781003847) (lf 65426781003847)) (lf 1007723))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 105564659515436) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441906360) (lf 8560117987306438590472) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101305037) (lf 140750642249776) (lf 15101305037) (lf 15101305037))) (node (node (lf 9887797121271134789636) (lf 3383707) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 103915460010125) (lf 1071941932861472780) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 8707836057283482812428) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1153055658313941062) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230218758660702340) (lf 112162266251316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 828752501791981604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 7231862349700968775702) (lf 15101206733) (lf 15101206733)) (lf 16040927441)) (node (node (lf 972878684850667656) (lf 95667980976156) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992472) (lf 140751448268880) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571270) (lf 129756331606096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260675))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128487) (lf 7896071253637961613364) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840311429) (lf 1153035862943596552) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 140753461166128) (lf 14967038111) (lf 14967038111))) (node (node (lf 3154370575) (lf 95667980976156) (lf 3154370575) (lf 3154370575)) (node (lf 96218744414351) (lf 1062934733740933134) (lf 96218744414351) (lf 96218744414351)) (node (lf 630859) (lf 140747018207246) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 9076897081329353392216) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 116561923440716) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104703966975552176150) (lf 1044926383417786406) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 127554355527716) (lf 46734814781461) (lf 46734814781461)) (lf 1108019665060905138)) (node (node (lf 990878240020267148) (lf 94568603549726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 5460866824533992112136) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 134156257230956) (lf 6510288981) (lf 6510288981)) (lf 3244301))) (node (node (node (lf 9740205152083657170948) (lf 3490139) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128104447402149) (lf 130852286586990) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 9002686724887965515788) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942040) (lf 9076843020541638803512) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 12013723795) (lf 116558836432926) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381430828) (lf 140747891441684) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130305886871749) (lf 118757188632596) (lf 130305886871749) (lf 130305886871749)) (lf 1049465172316979368)) (node (node (lf 7895918115861830975622) (lf 92369177608216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 882806692436803640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 15570108464) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 999903581552459918) (lf 7084324435803647606824) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 8707538817509052563464) (lf 12685058221) (lf 12685058221)) (node (lf 119311307448473) (lf 1107975676205858852) (lf 119311307448473) (lf 119311307448473)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p31156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4000807ea0cb0db41265063803a112a7bdc1a51ef53f3e3fc880290a73f3c4295061803a171a82fc6d906b208d282ec6e120b712dc23c50558076415282cc6db04693e263718f88a0af109c33087aaa0ab130c2334fdb83220d347ed807ca0a70b4c119505185a203c2827c0331f51413636b859908dd412e44986f2a093109c823c66103f9411600386bf0afa119a44dc7d71082226c37950439e7621722d7c883104116ae2d785ab0c59410616a8232a07f1a643b445c78d56158422545c58b8a18842e3503d80d23d6281dc5f32073152c2e150378eaa1afc34d50358ac6112a819c6bf0afa3f0a818c3592041326e00d8017193540be36b85a108dd40b644187d487031bac02e847a86ff0dfc1ee8380a05700ac7f950298d661bfa3f3c0e1103a22bc3f350278b6611ea812c00b000e05f2811c26104663f6403d50218d9e014411a501f903e407645587f2a0370a342678096868b018c23c4341868a0f5c1a050198c7a195c33e4f3980d23ce280bc1670cbe170a80ac1290c8a1632809c5b108e9061621087aa830306140078180a02340448098d5f04da3642809c27104f23552808cc0f180a09bc600500f9bd6359c1908d06a01b00d41114771881a193c7ce476d8ee21a4c3b6500b8022030c7864823915a208a804c1df01f23c32803c6c3045540162ba862ca007029406750018eaa1daa1b4c7550d7e1daa0ffc3db07aa196c0ff436586d20d941f44fff883e108c1274ffd883a0de27fdc7b10d053fe6420889a9fef008415b820a9feb1c0c3914ff3814a034a7f8c7b308753c6e0e68f1b0c593fb60908fec8d0b1bb412746838d0a18643414839916a20e27f7c6bf08d219142c384329fdb19142194feb858e0b3c14f80d083c7072c0f14fe9814a03427f3c1d1039603427f2c54d0ebd3b7e05280e89d070a7c009434f869e08d273dce830f261e4473d4e839d061e5c76f4fe380aa11ba7f0c30907d139de3c487871ced3f7e1ed83e705893f76374869a9fb708d47ecc0ef0f993f5e08085ab0aad3f5614086e900b6092a7e9c9430ec6258a7e8c079101f203c7e7c8bb0f9d20be457882e9f9b15b43164fcb8de608cc7e4c0ef11253f1e45c882a9f8b01e442dc85b11721f327e1c4c51f8300c42334fbf8d361d6c3164fbd9e6a083a459c40b08591f1e3e388b29f7720346bfc8b910b535a66b48d7f1ae6094c6af4d7f84d6097c6a84d699aa635fc12c8d689f73000c05e4fb780b202427dac8c5074a242a7d9cb3516561e2c5964fb18d46125c2244faf8fbe20427d6c7570c593eae18e86a5004a08327d4c0f902753e9e0b3865f0401036633084270f59035606a800901b1224620f88909f3b3e743354fa58cba1e043d54fa3838e10440a581f09f43071c20980df03e53e7e3368f9d88623e6e445888d109507f60e681fc9f3319643da843f88361eb20a1c5a31e6e201209ec13d0016050a21ec02f0d820cc41438228813310fc1ea843c812f026400380969f2f00ec2314f958aa6003c2e185c10dd611e23dec7cf0f7700143de87ba9f271c242744f91815213f40694f8f80ce3e3a3fac8b50fe93e3e2de86eb08f93e3621287ae9f171ad42304f8986d60a0c1264f878d4a082a7c2c4210f51160e2d8847a8ae715cc2c1862c9f0702ac16f80e69f031bac7bfc75506de1e0a7bec56d0aee18b2765c6430a3539ce184837a9ce300ec09f4e6f9d9639bc738878b1ce53b2e7be8ec10f1e3b2a7bec7970f1a3b127bdc0f903053de601e80129eef152c3164f75895a3d923f6c8bb0fd9229645c88a49ee72b843164f718d8600f423248579106215a7b7c8bb101d3db63aa87829ed70c5c1df4f698b6612c423b4f6789663d9637084789ec716cc258847a902f00e419c813e8f8b1f1440b40af83a202ba43bc8ab10ed3d863738f518dde0bb2400cf5110013d7e3e488069ebb093c3748f5b8dda1eba7acc6ef08f13d5e376824c9eab03fc0be4f5381f205f229dc53b0cf93bd63208ef490cf193431a852d0cda219c7a8c8bf11093d3e099812100253d3608e812d00253d2e14e82f083c319140f04f498c86162a7a3c6ef08f93d16377824e9e87152c2c84f4190aa1f7e45787de9e7f22fc43347ef91561fba450c8af11413cf63aa87689e7722ec4294f398dde0932437c8bf10dd21a63fc88868f931f244344f378f8e21c279ac8571106205243ac853117621d277bc6471ded3cce41a88b50ff53cc642988bb11293cbe0e681d101d13cb614e82ec9e570ed477d4f298192078a793c29d05953c961ec82ec9e471e1c3c28dc89e4321143fcc8bd0ff13c7e10883ff05893c7607281fe9e3704040fe4f1989fa18b278bc5470b453c561848f13853a0ffc1f44f118802049c2194f0f81be23ea786c1e303be100409f4f0b825e0702448c1cd02ca07f2426c6bf08cd1f2e40680ef91722062076c0ed001a03ba3dcc7cb10991a363dc88910d19209e4568826904b22fc4124f0981f2004a783c1cd03fd3c162a5858c9e07085c14a4f0190863bfe45f8800901322344044efd87663bee1fc84369df30ffc1634ef78396033477ac40303c507860e5812903c110d634c8695039a07f40b381650f0510ce0e581e0878f10d41e384329de7071431a83f103a919c60e3864f081a07c2337c08d03811836338860d0cdd3bc638583e70c59) (ReplayFast.packedGroup 6 0x1b3c13282328a33146430e851e9e8f03bc7989059002244127a0c0271ef53cc636d805501de22c41194f1d85d21ba41274cc985d23c722bdcf31201115562aa875d020515c62bd85709033014c85447079032332215ec2bd0e0e029a6b4c30906753566152869a9033356c29188189aaf161c23440a7814e0aa240cc8191ab2016c7a34d55883210ea40cccc921e22062684c6a7013a008c15a80bd1e82112240ccd512046206425d8d589033408c7e4902308fe172c6aa8f8109a201746b48d5f0d9e1e2c3c88d09103241cc07788932162355a859c4ef1f613f266ae84b91ab135566af87971aa93e0681184af1ab13dee2b184469c0f10841f44e058ff23bca6ffc051216537f619985889bef1b9c23e4d3f8c7a162a40cc6cf1bee37fc6fe90b10dd63db44498347103134f67e490729a131b3c026878b0f2234fc35186f3112a224c79d80ef109e41cc11a8d091ef634f269fcd3f1c0e3e04702510b884e44263308f06a20f1c0c81b5105868e060a881c123020540260119008a2031aac22550ff829e11ba87ec57f08cd43ee35188aca1f300c487bc6b508c943d63118680a1e71b7c37f50f18a46356a877c28500b6024a876c64703bd410e821846ea1d7162c874c6270a2d07ee33081faa04733248709022a1cf196c0fd5023a046356a872c0f5003e02743dd50e38b0e2132870c05d08ed436e02e8e76922b14dc48a50d589ca02ba867cb430c59428e2788448a10b22548584f319e6242c27e4cfc92161420e85886a3004e225479d844a9ef70d1c7bd49998baa17a44cc5073809a0b4c3678232a0e31b9c23d50238a463562804c4f11f613ffe35d84649fb7196c7834f298c82077a78ec6e904953c36377847a9cef1b8423d48bf831e41ca45ec047204522ee1308fda9173072c80448b583963c32456c6cf219d223634f90d4911707347ff46d780a61b5a2d7c0550b5d220e02190a29103011c842487d80a241c243dc055210521e63c28e7683ab07140ea41ed838e07b20f9c1c703e5218e3238f2883af07140eb41d9838a07620f8c1c703e107be0e381ee90bf108c78e484f8936436a07bc84f01ed202e427880a8fff213c3ff47bf911a1efa420c88d11151f0e42087c28faf21043eb47c191061f0241fc88310bd1f8644187e0814722b4051483d915a218a41ac8b510691fae45e87ea8fb322f43ec4837917e20da3eec8bb0fb90c1e45c83068f6f22e43db46179102185a41dc87b0c2d20ce43e86168fd721e430b43d3907e0f4a3f4c83d07a51f6641d83d2860f20cc18340f78fd603da3dfc7e901ed028e3ec80a2800b1efc00247b78f6e00123e0c7c100091f0e3e18004a0f7072c83d50df8dce11d280cc5ef2031406e0da901aa0b3015482c437589220dd27fbc6a91fed3e9e0e68fa69f4319547d04fab84de3eaa7b4c0671ed13d8e0338f629f0701847c14ef583963bd2081c1cf020507760e581dc83bf072c0ef41e5839607920fdc1cd03f508060e6820083f307340fc4f5780ca3d5a84ac6eb21293e260328f889f4b10847d24f4580d23d1286ec50908c942661e083f907850b3e0ae801285930b241ec82cea04312bc23c487f80ba11f2173c61707a60b9c43f501f80a2426480f9020a177126c85d50db804e42ea867c25f219d436602e90d18dce11e21c0c4b90b620e02287c6bb0a1d3c5620e8f1485cf223441f42e18502016c7ea86e905c20b9c86850d7862e04fa86ac2750de542ce13190b2a1a7186c2df50d1849a0d8e1b183e8a19f0b547e550cd802203aa865c0ad01d5432600480ea9eaf0ddc7ab4fff9ffe07e2863c7bb10b943161b690c38dda0922805c6472015404e3759012a183221c435c8bd10d542fe35f8f3d0ab20da485ec317022d42ee3519034a1731bb41b68f6c82033eb431681010aad42de0348f46a00b03f431645858b0a401285ac2d9046542ce367906ea1631a8c37950af80ca0ddc34250ad8d723cf2855c019033201ea854c59b08dd429e2bf81b30c0d21c630b8871116a21ea852c36b1e71428e3679084a143018c23e509f8d46427636486f2903322e440c9020a0cb1bb48324ff99ff21f5a84dc85300f5426607a818f02b5421e0d790868b773f6403a45b78b7616da3eac7d505fa220c41850978dc211fc23c502780ce409a2b8c5710c59425603385bd08f5424e37088aea123191431648af80ba11e244fc8bb113d1f8e45c87e2915322bc454506d856a1a9c27a906ca11f3f1c17e508d81e20b4417e508b802203c2844c1b1210f00b404a48ab8d6a22aa82ac7b10cb21a02455c57f20a91fce3f988ab0fa53fc620d8ff0a10b097482945af8b36098436d85af21070d3482c5081836200b4048507f88363bf283ec6e1097611e22c9c1a30129163e2c7861b0b2516be2d7846ea0f719140ef50798c4e188c2df50778d360a9439582f09f8f3f1c40c50758f660262833c6e3050a131c8335073804e158c07a844b02b621443f8c8b90fe141c6343906f869a08d2287c0370a1d41b63808712a0d70ccc09e504d81ea056a813c6e1096e409a458c2d101d516be2d7885e8a1f144423245018a1e140431645b78b6e18b22c1c6df096e160a3bbc65d0f590dd6024904c86e30dc41ba83e88daf1b5c81785a110be1ddc44188b0a0d31b8425690678d6a1bfa1a7c6d9069d01fe21283e880fb)) (q (ReplayFast.packedGroup 6 0x148c94952a79fb201e2952c40d085d4a8e95184f309de2aca951cab709ea2e42950d29d098e4a7e94f825304d22a2a94fcb3b04ba2a2294ed29d04d6097c59d529d968e094c5af512184d6448294dc1cf03a2004a94cc2b315554a5e0e881cf1ef22acc00a802f00722a04552849f21061bcc2b48899158240b43609295032e2ac413d928ea52b07440e6835501d22a8a949cf2f15454a460a681eea3731bbc03491b8a51f0cc4112528d816e075a945c12f076e06f2944c72f08f14a1e38a871b0d354a1641c8846a5071c2431652818c8a02b4316527f8c6a482293ec53d08a6136a93dc17102ee004a93cc54b0be2162a179c33905e549de15182f0a4eb107c32f817903f91dbe34b868f0edd49ce26d84d30dc211f2938c65f02ce07f2937c73d05d949b6434866aa4d721a433652698d7e438c233926781920792932c1f324c7200433552618be6494a757ce9518b6121c757525f84720bba92ec70509d1496e2a385d10ad537d66108e1704ca37d2179c6c104550bbe17983df05dd4966094907aa487100492152578f6249463989250a4ab1ec433f52478f02491a929c1290b1513e631b84f8a42f0e6c90b5251884a1eb2927c6411e2119f632b85f70cf9493620b82ec8207154c081524b877241d2924d0951e1a0dea923c16d06f9491632c867ea487049c0ee52418d7a089a91fc4171e5548f6199876a8eb71d6c2ab523b86d601947a9523987fa3fc291bc53f0c7e41528fdc63d23f548d611c82eca467195c340523184863ff2917c77b0efe48b638e87170d3510de20d8436a457188c28d52298d76119a11fc23f06f1489e313851aa44b1afc23252238dd20922910c731084a0bb403082f0a43f153c081486d8ffe21b245bc7b9116d48761fd843aa437084419e52198a96170290bc7630f310d6e117835aa42b195c2fb867ea427137c297521180c2004a907c3fb1fe147e614391f89ebf3d7c297520d8baa1832905c6eb08e9482608681d4a40f04d42195205882e10ea901c56f0c5948060a7835ca3f7195c8fd51ff8c7a19fa8fec3b901311ff63fe81d8a3f717bc33f483d8dc609223fec83d0ff947e60178094a3ef1bac45751f58d8208928f9c4e90c593ffe01d8ffe875310541d48efaa3e300e411151ef84720baa8f6c6b7044947ae11282230d1e001c12551e98c82078a8f3c06708ed216e02384910db601ec42d846ea3cb1abc8a351e39192037c46150db805e089a3f4c4e1097605b404a44e18976436a1aac04300e90d4e0cb914502ab203c03e40a38f9e1f347b780ef1afe082c82c846f055e0ab41aa835302aa1fa43dd84e101453c2602f8f08a3c31b6c11951df9fa2451a8eed02d00f9476e11580cd027947660308f1c8b03160440b508b80be422c0c351d780363f448d851d59e3a0ba40bc80f0a3a71b3c8e8c6a50de5473e32c87aaa39b018c86851cb803a067484d85c6a39300648558853217544062b49100a38f40b444c914c9993018466451c58032127481a51c3806a089a8e0c31d040d465e3619196a37f09a4356832100ea46f6407820ca2f700e48bd4f7b8d5e3dea8ddc65f1e0d46e6361803d223946de1258f15049946d601c86c1067208a28d9c03708c543f625590fca3631a948a351af8d8600f423451ad882a3caa8d5c0a91f2546a636684930036469e3529194a34b007403d51a38d9a1bca8d0c6a50d9244348a3509d8d4a42728cfc017233b010c03c519b84f642928ccc5b309563c328cbc03d08cd465644d8078a32716b42d3862c9027204c106519189d611228c7c19d00f9463625490dca3171a8c41951898afe3e5a8c3c6af0892082c27582ab1fe5461635a84bf21b9460e01e911ea1c700ec87150dd806e4372419c44b089218dc2a384f989f220f4419518185620bf28bfc035223f09fc88f51578d6a455a820c6d5208145f615880bca2f70a2435b9179865e08a28bbc0691ee945d636a8880a2e7019c7b251718d5e11228afc6e122bd459636a801722c9428e35790a2a2df138c385516d86120df28b5c6e10689204e40981168fdf1fbc40f51698d6a130c37f51678daa011c8b2c2d900f2458e7ec8232a2c31adc37f515f89660d128aec6e1096e1bfa8adc6e30dfd4566032911ea2af12b423251558dde092a8a9c47f0dfd454642d8076857f0cb415f514f80b602528a6c48b0de53ede0d58fb6a29701343e59052a20b4414224514980ae0294798514780420ac41055145804e0c74106506f80a241ba8a1c5b321c145063608228a27f0c2420e837ca27b18642e1513b8d1e11e289cc68f044d44de1ff8f26a26b0584081513380b206a404a5131851600bc02d911ea25f1adc113512d8dde4082895c6210cf944a601486af206a0c74893c8590f8a0832882cf3b2209448e135849b22450afe15f8222a24b1b3c7c051238d5e082c79a844aa24344347c3511f8dc61adc88ec24d049608a478a8226a237051c3db511992b623440a688faa22f0f7c16551158062130404951138d86089a863c0f5013a007c8638818a22300bc111510f8d4a44367b79105912a1bca878cf6f0716083286bc05d0976024a854c05d20f9204e3f78812942b0e141bf834d1429408e0938fc98802191c2194f8180521a9437988951e763dbc224820b09d60aac8154f7b8052112c106855921ad34f63678d3c8a3f) (ReplayFast.packedGroup 6 0xf6c30f83e50c522b041a18591146942ee353826b1f0e20547b78857112a42cc85d8ab71572132c8688ab5090a468a4d9c9b3155141de55586a92532082c55549b38b064a6c00a83db07ce0b2c4d99077259e4b548ca92d79e5e2b728cac0490d3e09dc24986cd23294b5602482b5002a027444d92d1172a00f401d8b4715f609a47fb880d102220543db87df205a02e40838074a5a3121c684489b8d3e09dc24986cd1136467a967c015259e0ad45d2827725a21f3c40d882d05fa0b4496a803b15ea4ab456b907306aa2d640c581970dd2093c586836b17014b56315861f0a3a4afc5c752d18d3e18ac0e786250c3e18a40e88f3b1ede3fdc8678f79171e13d424f8448a59f18ac30f86e708f211fc25484b10a3a4b3c79792d0a59f0ad468492cf172a0b4413b82fd233e40b441852d1856a4afc56a52cf808634245ca92cf04ee0b4c28f8fd9233d4b3e0218b9516ae2e4c34f82770496477c5a0827b0f2e2dfa83bc9b3056a4a6c00a83db07ce0b2c315861f0a364b5427992a3176a00f413b8d5b236220344088815105e40b417e82d1255a2b6402192db06a926ce15a8583253600541ed83e7059618ac0e5861f07ca41dc10186a904d2451c4068815205a4b4496b851b259e01248ef8075090e12345c88bbb00760d0c57b8321136628cc05a81070f6d4b3e315861f0a3609a43549147102a40b440887df101a0ad400a83db07ce0b2c96c847f259e01d496dc0150396248c46e84f3254602d401d87b7020e2bda967c003008602f427992cea5b309a43549147102a40b440887df056a477c8cf8003017a13cc9518ad9174212b48e652d78e7e160a968d2d10e7e4b5615a83db07ce0b2c315861f0a36248a969d2d31742128c5d152d3891a12445d852d184d21aa400a84f325a200ec969847f097e12b48ef804917414b4e27984eb04d21aa48a38815205a3e2c2be873f15ee2ec40cc807d06aa1244967cad9239a2e8283bc583056a4a6c1ed83e7059618ac0e7861f03a241dc9678f79042e0a2428e92d114660f6c1f0873d087228f41cd8b8ca52f11248a9c85300f141de83b8583259e0ad42c1929b07b60f9c165862b039e187c31481d11ef200e435b851d22a64a5c947859125a609745ab8aed16ca13d42b48a44a5a7280c968c73f25454a5e15a8b5516fe097494b5153856a09cc9685077856a160c1ed83e7059618ac0e7861f03a241dc1399153259e3de428e92d194061cf427a8b9ea59f1cf45a8515384fe454a966c1d1039a4b2e17480f0a2a7160c15a92caa0ef41dc13f8283167d41de2c186dd056a0f6c1f382cb07c2332412592cb0d6e454c34c90769a1313d468452cb8e7e4b261ed83e7059618ac30f851b1ab64b0e2798922a2a7332436e81cf03a23de435b8fdd25862b4c5bf84f522a63422961c3e50c52419496152c7856a248a962c8a310ae1122961d28f0ebd28d62b4832114694b067b7882ca57f13d4491458387ce0f842c192b99e5e0bc2959c36b204926de0e781cd0312065c0c58b3f16060dac0be4583936e160c58e4f5b8c9e4992778cff900f11d465448251253e09dc12586e3168d160e7ad89b70b06094494f826904d6092c3718a988b07160c4db8b3125323fdc408882f257607440e680f11595160e7ad929b136e2cc494c861f0c4a18ac3148ef1002a2aac54086a904d2082c40680ef2566160c55680472081160e3808aab0d520054134820b102222843898f6f112a2054816880d0fe24ae455d86e30506093c55892bf2546160c34687510da31bec34d45838da21b4c5618ab50b06457c55c8aa3033a0d5295fc6b50d361d4434686d10ef62b0a95cc6c90de611fc24f8493094e2acc55a8ab9007646647868f45154a2a9c2ca8347209b01140c5904ca5670f6c1f382cb03a2073495989f89eb72aa430f862b253600c428e83db07ce0b2c4db8b31253207440e68f5b25723fdc40888a1105e41b495d80e715a94aee16b82fca57300c40e881cd168213d451582d701ce2b327adc03104a24ae45a084f514560b547ad8b3aa5730944018826b04a6248c27a8b951ed22d5a94bc4f514053f1e0788f72936f26dc5984f698dc6092a4dbc61f0c5607440e78f790a3a4a6c01c802f002a0f6c1f382cb136e3f1c5598a81154a1a9c7b48aad04961b1c3718abb04ee4a5a7b4c25d1ed13f1e0e881cd056a3f1c27a8a2b1eb603c49574f5b8c4a0f847ad824a9f8f0ad45488fc716ae092c3718b9504ee240a7e3c2d504ba27e24dbc039005e07440e78f79002a094410b92b9056a26dc5488af325762d5c16a86d5008e0bf47e38232a57709440e881cf1ef209ec13f8b7f172a065c36492bb257b22347fc807ca5770f841f2847f092612942538b8f17222e4c7a28f0d0dde3d8c2d8837c936f0ad40e584f50d4e41b451589b71466228c16a88570892113408a8aed150a09fc24f8afaa573094401c802f03a2073c7bc801515662a0455286a71ed22ab413f8abb0d924a5a7b4c1d1039a0b5436a80470466206c4108f3b205a471455c80f1154614ac1aa8525156a062c55b8f69154d4ade02492b580f23fe485852b385ae03c45515299a5624a6455e52b185620ad45a452afa55e0b5c1698b62a55f18ac312861f0c522b3c16a8f72a55b07440e680f0a5572d5c1698ad4a5530944556825304be2aac8978abaa527))) (q (q (ReplayFast.packedGroup 6 0x29ce2f9847a82ab4b9c58540b596422a7413b81550b062cac54f80b514e63c748358d5b217f148c7978acc9e3b09dc378862b0c4a187c31490cf23ae46840238043008a2ea45ac8ad7161a332478e8b8b86d60a62561cb8f20d62d02539c2770de218ac0e7861f03a23de428b84d514e62e3c5c885231e5e2b52539c01714e62e8436692b694e7073c0e581d1201213c42bd88591432272c36687d70026085c03e803914c6043457a40b5953a160c590815516562a7c13b86f10c56073c0e5861f0c52074405a8bb115862d147bc80131726145c26d8039201213c42c58af910b2272c539810f0fae01f2561c27723ae4684023804317862d749668ada816b160c5908155153a2a7c5618b1d1656160c5908a9d02aa2a7c85f8ac3002e09dc31581cf0396187c0e88f790026145c01c8b8b17322bcc36491d50de61a845cd923d256a2c2c0c58045148a03d43e787cd0f7603bc05a9041252a2d5a95ac6bd042e084c3b589698d321c8a05ac97b016a25a294ac58303a2073c7bc8b21153a09dc94a8b9d0f1a2dfc13d83310eda17fc48652958b6242b42ff8f0ca47b073c1f083e5039a4b9c0d685b3030e2dfc924878d0bfe42b45ce51d5802e225444c8f3b205a01f4522818925ce47525c5c01704ee2e2c44a88991e7640b491e900900fa29140c492e7161d2e2e84f90b10d8e1b2c5c58bd6a17f2b0c00b8277039e074438187390dce42fc3e7902d1e7622645a886bd1ef248f434d8b9f201242c488086cb17761d545de523d839e07447bc801300722bdc8048af2a3ab073c0e88b03161e3de48048b0aa17f005c03e919f00f20624023804525ce2c149668ac8958709dc15891b123ae204440a8043008a20bc81682fd00fa0b440c492e7255a2b2254fc277157242fc5618aab0d4a006c8ea87cf205a3cec7b78899041a48f43798ab30d921b2c2558abf153e16c4838523d862e2aac00d86a5089615643b1876d1581475694a8079031201148d44ac384ee42fc0e781d10d7a3de40098ab3002a00e45528ac3252a29140c491a9a5ce2a9a561c7cf205a3cec44c9101213e42c45608abf0d961b3c3818ac3155a1d547ee50bf839e074455a90b90d9a01247bc8ab31de3007495a4b2b953a2cac2c187470e762c8413b862b0c4a187c3148ef1217242fc86791a1175142fe13b906b16a142e65558ab520d701248d44ef18b061cec5908277039e07447bc906b15662afc55a801d213e0124778506b83a2073c7bc827721722e645d486cd20d542e60e881cf1ef209dc3648b2520d7005c8588899205a3dfe03c8049164d2cae5908a9d04ee055459585830e763cbc2588b2107ce0f6c1f083e505e2243449792af0dde093c7868f630b620df413d83af058a253c17b8920953b160c54e8bdd8e8e2a8254eca9d15362a542928f2f15052f6e02a88ac953b2a742c14b8b8b6211f258cc26b2361171e2d890b882ab2c842c181cf03a2171c0aa8a8115223de4544826b23422a6c54ec7391541055659082770b96160c0e781d10f2e1e443c58a9d1ef22a7c0aa8ac117162d348eb91a1008e010c5ea8b6515c60db478e4a9f84ee2b0c5a791d72342011c0218bd716ce4b345724155a15a07440e78f7904ee161c54f8b8d158a2d445ed815523612a7e2c3875503a2073c7bc86bb04ee0f6c1f2876b06761ce43a38a9f163201f45edc1cf039a06240c9819915d20dbc0be4b198d9218ac312861f0c521f3c81687ed11321bcc3528aab1ab62bac00b8521033242fc86780f50dd62c0c2de8f7e953f09dc55f8b4b15fa46c40cc8154953b187c3148b7f17362c645ce45c78b962c842c184410f2e1e443c58a9d04ee171a54ec61f0c522a3c54e8a9f16331ae48568755247a162a2e3c58316421e5c5ed85c71e7622548588b210b061e5c5ed85c71e76225484f878b0d8e1b343678b1917522eb43d08bae97b700743c587910d461f3c8168f3b1132112c84f855920d61ce45ee90ad17b541ae5eb90ad17a92b9e57387a115c92c6e024846e9633172c312862903a211f458c8b670b862f5c56191d5233e2b9258ccf8f16321e849748b1696334ba458d45c784ee00743518441109e112c2e38559164601f403c81891632011c0e58b6520d62bb258cc07d032606240e781d125e609ec58c803f00252c660e581cd16314bce0e581cd00fa01e40c4819300924bcc58cd23b027a0ccc58c52f395ea429457452f1839e072c01c813aa5df1c0c7ee52ed84b22cf26fec1cf0396187c314813b1bfa04e2975c6bb25c54ba60c9807ca2a340bc0c59150a5cf073c0e685b302fd4b9635d84bd25c7141c23252e1892e15ea96ec04904da4b7296fc26125bb067403d52db8c4a0f843a187370f594b6634a8722a5ab1d142c1515b8d6a130c8ad52cf901e01d295fc1551fed160e2c18b20a34713c449145838b062cba85dc4b121a128d613491e5102a40b403e8355093e121c24c8a34948b01140c58074946b2b7c5d38bb722be2f1a4d9d2a31245260e04e80bc8b070f6c1f382cb2536160c4d98a87130600c4592861f0c5600c428e82b5257d28ce59384851659260e00a862b07b6187c1f28a81006200bc016851d15664a645558aa521762aec36e8a350e7e4a8c52284cf2052021c146898315620cec1cf8a32948b2a94559861f0c522ae42c58563148928d65528aab1566) (ReplayFast.packedGroup 6 0x41e59082b1002e4ad405a80a102b201e403b825d04e6041c5ac8b4317023e248bd8b0d03162bd2183c7371695041e59082fb05ea09cc12e82b1039e07442908523020e3de459d8b4b0ea20ba4566410796420ac405a92b5014205642c1862b0c3e145c39b8b99020e074e5a58b8922f62bf2083c01707ce0f6c0e583e10316041c4dd89c50e861cdc21c82ed1f122c5a083c0b3021e041c22387b710a1056631581cf0396187c0e881cd15762a645da8ba5002e1234024815903a60ac45a38f790a2e13545ca89cb0166004c01c8afb05fe1f3c03c807704ba09cc0c4818b16be46a45c242ff9e761eec085844683a72aec54c8bb5174a0564024848d002e18ac0e781cb0c3e07440e98b471ef2145c26a8b95139629040098039043a2bec531810d022a01dc429844683a70564024848d002e09a403c87cf0fba260c96b41598092123400b81cf03a207342788b951ef22d1c13482b100f21f444178523211a2b72050c0b512be2cb204fc04501ea062c03b87cf0f9a1f4479d87dd0fe220bc2248447017a02fc0ad815905fe1a242b3855f022a028404f81d30ca6103418382e69417126497a8a9292bf160c358895f256a18943148f7514160a0c852915d20ca170c9398e769417425c7ba81d1039e004c95a8b210b063d9425b8a0b0e862b145c68bc504e6067403e87cf1e3a3cec5df8b9f16a213c401c8f4115fd295e09b858a9417282c2c14a2995f206745784a0b8e862a824afca9f212e2a7c2c1873714b2257c54592b515022a7c59083e7039e0f6c1f081d105da2a6c16a8a0b1ef212b41628a89056228a2505ca95150218ac30f8517152213c450586fd14ad29664af8a8b256a2a545408a9f0b061ac4590862b07ce073c1f0861f0c520744128825b253e2a3c7bc917b22ba145c5488a850b162a5c27885630e6e0bb454d82d514b1257e2c18a9f0d624ad4590862b039e187c31481d120b6094412e8273253e2ab45ad8b551ef245ec8ae851716ae162c5768b5d09e2158c4af505b96422a7c2c1905b155a011c97c92f71f5e01e43e680ef20821cdc55f52f7a5f2416c55680471642073c0e88f7925ee2b0455f80791fb2410297cd05b155a4ad455b8b21153e073c0e8849909462acc55c8f7925ee22ac8138ac1157e2a94553818b0b75416e54f909720b54bde54f92f38e6e160a95bc03b15ed46068c08b40a0bb2bdc0cb8b828b77011c2dd9040a0b72c8495a8a9f0b064adc39b8017039e074497980130072416c02380790f9e1f3479d80ef20822ee45cc8afd09e23d0482e8bc2a0b74bcc0e881cf002600e400b86e116b62d5c57684f125ee1f3c79d8f4120b62d7297bc07d148a0664582902716b94bce00b92f316b62d5c59d91e525eb3cd485152f3802e011c03c87cf0f9a3dbc0779041169647945cc52d596b62d5c59d84f10562290295bcf75153f4ad405a8b2107ce073c1ed81d115762a645da8b5f04ba2a7c5ca8f79058a2d1c14982b112052a7e023825d002e13c424c80790f9e1f3479d80ef08921a1c4408233153e2b7295ac0b525aa2cb2956c1cf039600e419781b3027146c61398b84a3534acc58946df8dbe1eba88dcb6316b214ac56750719702121c5bf4fff85da4ab27d7c017003a2aca78ec7cf1ede2a4c5cf4c9b84d209cc59f4bdd9f5e02f2560c01b002e2aaa549c26923c90bce01c82f286eb01247e28374949f1e845e740b58b06293c39d80b4950711fc8688a83094e127c2498f1c95072a4c2428a90816b160c5278703016a11fc59083e7039e0f6c0e88b2b0d763de41628ac115022a2454a82b1004209ac8d8848b10222a4c3ef91cd1506260c275872295830f6c1f381d1039e02d45958f79058a293c23f8b21039a129c13b84a509262ec455b8c9b1ab62e8415891b1239a41c4406881515b216cc81688f1013a010c587911b06a9293e05a81cf03a2293c5608f7916572cac24f84a517212cae54a849715212b0652780b5164207440e68ac115022a6c54482b104d646c4408882f25760bf48288a829583073c0e884a704ee127c252849317222ec455b8c9b1772356c5d082b12362204440a882f205a0bf416a8b5b2332004c587803b148a2bda527c0b508fe2c842c183e707b64adc1628bdd094e127c2498a4f15722aac5598ab500361aec2838fff08c23d44552857d15462b0402191bf0312062c8d44a4f975a2cc47a88277256a293c5a28b2b15b54ad65a08b2b15a9293e7a8827707b60f9435d92e50a0e00ec230857d0686293c5758ac716570ac48d892c12575293e1f383e11ea20bc400b82770de2072c97982b1159a027402182d7135602dc52792f5021a4ad24d5cb2b13554bce00b827725e61f747b78b19159a027402182d70172289497ac1090f754bce00b87cf105a291495d82fd159246649574bad802e09dc31586250c3e18a48678b8f17522e8c15891b10d764b94283803b08c2204440a8af50afa20bc8168bab05fa29143c282d105aa2c345d690af16b12f765ee8582a56f02d42c192b717b94ba605b8918a56f07440e78f790b06127c3a38b9e9ea30f9c1f081d1039a03c47a88344a56b1f3c03a5295a13e14ac56a523d95c22bf458b888301ea062c5b1815b068e093a8eacbc3213e2e4a85dc043008a2b6c7b18ac89eb303bc4414f1d972642ec5c74b2b9eb20a4a54fc2d12559)) (q (ReplayFast.packedGroup 6 0x54016895f05622d1c5a586c90af609d459f90a520ca11f423c84b90b85257e0e58aab15762afc55286af04d61b24841909f0ac6225455c8f6f0972083408a89ac820f041c3eac2b10a422d2a17fcab70562356a05fc0bf156502e61f383e1016a1b8c0018285017103c658e8267164502d617f80f105fe1f5400180b5164e0c1e25791cc816b2c840018b29016a0f6c1f382c525e618ac30f851715522c945968497060d20c631586250c3e18a455a82b1219d0bfe05a8b2900062c842c1895f05fe4abc39b883112f62c6440a885702b24024955497b95ba0b4c5af483196760b4c56642ff96522c844af83e107ce0bac3ea83db016a0b1400181cf03a2056417f847f002620c448c82b11682125c5a348318c56189430f862910623d944bd42ff9642257c1f387d507b602d416280030c56073c0e586250c3e18a40e8851700260bfc94e89af097625ee4bd8b58935f4a7431586250c3e18a47b292d512f7094c867495f87c20f9c17580b51652000c5908aad15462aac12982d3039e074400988318c56187c018851712622414299808b125d1f5659487d51062148c551483187ce1f5431583db016a0b1459480031642187c0ac851710622144430c2b1234521462918acc9063148c56a47d587b60f9c05a82c51652000c590862b0c3e2aa407892f302b2145c183848b09022e52183d29d03964a6c17fc17f03a7255c47380b7124105fe04588db121e02dc4814159839e0744018801281e30f9c1f08ffe817f0ac45a040b5800602860e881cf005e004a04fc739177d000e1f383e103a2073495a80a100062e8405f8bb9013e0bb4078852b15b1027e95a8003152a02845d08049060e2c8455b80b502b20f9c0e783db03a2027c0bf82c51ab60ac417f828317061f54009804903a600ec2438b908fab2e0c57b905d0ea34b3c8e042ff9ab60ac45d0809f0dc6073c312862903a2004c17f8f8920ca17245878bbd0b42281217fcd5b05622e8402483db07ca2e0c0e9847f20522eec19e831f13f5074e158807923be1f3c3578f6f1722470495b417f96424ad405a80a102b21b8c05f83e707c209fc05cd2b90495027e02481cf03a2094413482731ab62e0c7bc917b1f1241945c88af7161e2ef424391508007027c59080b5256a02840ac8583000605fc27881d28007027c54e83070a662c8495a80b5014205642c1862b039e189430f862903a23de439b855f0ea2433c5d4826905620bfc41688310fba3dbc816820700f201f400180b90026043401d8af48ea318ac312861f0c5207440e680490a42148c5a58f7304d20ac4078807905a21f522afc10715690c1e0e781d115823de47d7409f813e2a7205fcb210b0602d495a80a10e6e056204fc583164202d495a80a102b218ac0e786250c3e18a40e8809f091a12649698ab5171e22ac7bc8af5219e09a415880bf05fe1cdc5d442ff83a2073495d82fd20a22b5a05fc017105a20c43ee8f6f205a02f405f82070006043403a409f8142027c0e9d2931569041e2908abe813f2c8405a92b5014205642c18017013e282c083817f971e1cdc2b34107820e027c1ed83e704060b1449181cf03a2004c1ed83e704060b142298920813f2c8495a80b5014205642c1862b0c4a187c314809f219e1484183409f820e005c59092b50b0602d405081590c56073c30f81d11ef2145c0bf809f04a209fc5ac804700f21f3c3e687dd01de260c8208750813f07440e78f790396027c5018a19135e134c0098039043a2bd4508810d022a25ec2ff8a20813f07440e78f79171e29f400b81c304ba09cc5ac8b810dc6092c1268f8922f60b441a38b0d013e2bd20bfd2b503a2073c7bc8107002e2c8405a80a102b201240bf885d10c23cec3ee87d7130602fc03c807704a2097413981890a420bfc2238559021e4bc40e942ff97320bfc56a41d383a62bb46648ac682ff012431592b50c3e07440e78f790a2e041c00b8b21016a02840ac858302fe09cc03c85210f9e1f744c1855f0ea309fc428455f8c564ad430f855e85ff33245ab417f85fe05fc3a885210a46214639b862b07ce18941f0861f0c5207440e682ed1f8d1d460e881cf1ef2005c0e186e3049609347c482d1068e1cdc2b3852103a62c5c53f809e8acf14845cc417f8092005c2b3825d16aa21443e7807702fe21543ef875082ff06240e881cf1ef22dfc0e68449088e1a1c2ac8b1b25e21654578817f03162c22428c7dd0ea3260c5698cc90a422e222b3c1d1039e3de45bf81cb00f2280c4d787cf00263cec01c821d088e2bc408a8a1085ff0a242918f2f15a5041e00b8b21256a160c05a80a102b21ac415582b1020e1f3c79d82ff0ace1cdc42882890ea22e02428c1d1039e3de494d803910a214845c08b8f15ea4a3c8808baa90a32e640e98b8922024a3c5ea45678c56189430f8629217e433a17fc1070f9a03bc3e78b210562005c95a8583016a02840ac82730ace0bfc3a8c5210c56189430f86290e6e148c344cf2f1ee50bfe79d82b1055618ac0e781cb0c3e07445a18f790a2e2e3c39b844917521aac8208bab16b20bcc13f8af5135e02cc17f4567964209cc95a80b50142056431581cf0c3e0744024804716b22d0c7bc827f0abf145c487410796420ac495a80b5014205640838049008e01145ac8b43161a4a6c7c4803917022bd4139819700f9) (ReplayFast.packedGroup 6 0x2cf489791131402135450c4a038c56187c28d8a870006001c5428b7716a613cc5408a03167a44bc5004a85950e1f54430890295030adc12b8a0294fb11fc2528499091a2e9487b8b8e820f041c4fe8a5894c73c042174a5987ce0f84001806105da28f60e680ec94232dd42498b6e820f041c5084a39893e129c5c94a35944e28ce29285231751212603491549047208c4244a2b87c218943d64a278c56189430f862915b23dcc2908ad6942327f431283e707c20bc450890c50f5d28464fe800314222a1c4e58a2715a22dc42928b78944f09745678b630a4a2d6a510c5db029a2c42508c0030c4a27f41f089cb14161d0c3d64a0b80b628165908b2d04be2c7a500ca0116a609dc5af4a0184ba09945ba49fd8e722ce2487c1cb11b6000c003862b07ce0f6c30f82cb0a36240c48780b7155e2af494c91132545272e0e688ef0c560f9c31283e10c3e18a4178890501be2b4456c8f73255e14840348ad6938b42e455d49b39632248e96082fc90c3000c003825104ba09a413b8b4716be2aec5e3911300c201a400b8a0115ba4b445d247d5950e000c003862b0c4a187c314886104a209a43ea912f15562d24030806925922b34867873f11bb14ac5a54861920621840018041000e1bf437d82890506237439f8749124626cc5ec85af0e022cec3548ff710222284389906d09d611945ab49b396c216bc5e848dd950e21841448ac10df61bf400180070c56187c28d846511ba2af45a48bb714162e5a46ec6fd0006001c37d862b0c3e26ca430ca870006001c315861f11ba27144e589fd10c2019448186fd0df609fc4d98ac1000601043a48a0500ea06445804a058f9e3dbc83b8ff716a121860018007150e237448189fd139627140018007150e237443080410c56187c37e86fb140a26ce28d8465136528161f083e705d60f6c39f8749255e10e417e8a2710560e44077823116d127f64e589c50006001c54388dd10c20f9c1f08abd15be240c37e86fb13fa0bac5b082d3123127f600b8041000e019413f8b151692064403a8a350f9e2e5c3ee846509d6260a4e5c003000e2a1c46e886113fa2b7c4e58069174e14ac5e88523176e1d045e949cb95be0f9c1f082eb13962d824fec9c50006001c54388dd10c20f9c1f089fd15462aec50282eb13962ab2502c00300ca01a45538ab50322124c36692bc911b3fe444649fd938a000c0038a8711ba21841f383e1002e27f450282eb0476240a4fec00711ba0f841f28add232a2b5c0348067159e0de414b8ac9069a27f2502c919039a037c4784a01971e46545ca49fb81be27524e2c003000e2a1c46e886107ce0f845588ad3170e27145c2889b170201a41758b5513970a5c16989f8938b2e1c55888610c56187c4e2873f0a364b0c5c149c595a60f9c1f082f117120b5c48c49bb89ea28aa46ec25104ee09cc64d912f17092186543800300c2218412e827316a92186001806110c20a5c48148618006017c0308063150e010400387d510c223743a48b690b5e2f6246ec8dd16b22d8c4afc52116b523762d78bb917122ea446e8b169247000c0208aad0b5e2afa430c00300be0f941f0806106f2018c02080070c560f6c30f873f0e7a146c21c892310c22b12491cb61162a2e9c5c38bb711bb1b6c24688ba90c31cfc43089ff147a1bf437d84652545218643089fd14060e442798b8290c31bf437d8465254628e4520839120e11f56128912f253d16be16a908f2081160e24885ae8acf064c2cd885a870300a4357838123c9027e2b3809f090a126c5d14567971e2e542478b92813f027c5d240038b06000c083c747167102e635d803109824b8a05aca331649027e2418bc08117156408792f115ed000e00180b9013e160a001c62b0c3e000c05a81590a2e2c841f381cf07b6072c1f281d11552041c142828104fa0b14009802d0116021c19d81d30ace125c05f8af311ba231c086891a8acf2e544308b4687033cd4224417fa21e2c62083c00302b2041c1c0817f0abf122c24b8b8e82ff07440e7801307022c840838583016a18ac30f800302b2145c05c873719922aa41f383db005e0b140bf900910b21f1458c8acd0a462d0a1c0cb21020e160c05a862b0c3e000c0ac851701721ba439b824b15520f9c0e783db03a2004c01782c5070205fc80488590f8a2c6458e417f805e072c05f856702fe28021c0c47f2511041e2c1862b0c3e000c0ac851701721cdc5908aa907ce073c1ed81d1172a13c4009802f058a2d1c15889228173000c05a81591642073c0e580b9020e0944140827d0702157c5558abb157e2acc55880290d4a125c84f88951e763dbc225820d1f56156418b8aa5005a05022afcb21000602d40ac80b9020e0944140827d0702257c2af87d51061157e3158b21000602d430f81590a2e02e408383db07ce09f4162825105020e042af895f839e07443778013011611e21c0cab717222ee45da8b831ab6468424d848517622e841c0878d1779041e594800301422c8400180b50172041c315861f02b2145c1f383db058a4a6c00a802d13764554168895f23462e545a0856723024b0458c495f95762acc24b895e937718ac30f85170abd159e5ca826b1681157e2af91a305ff159c5c7410781420bfc0ac80bf020e125c4d7cabb05622d1a083c159017e073c312862903a2041c41886ef0026)))) (q (q (q (ReplayFast.packedGroup 6 0x2ed24e2c47f174a2ad4252849f094e2e8439d8bac82a33f7c05f8003000e022c59781cd02a228d44fe89c5153620c456b89fb13f12a6e2498491090e2f049728b94938b022c05f8a350c56189430f8629120a271446e90ce938b27f47ef8003008207344e291d7056227ec56e48dd91ba2b324fecb6f15a214ac5bc49cb8e762cba0a8c00301162bc205fc00300da022c597806900c6054414980bf135f27f44e540bf80da000c034815105260f8403183e705d60104003808b165e1cec54d80bf16be2cec5a98aad135e2d5a54dc4a925d502fe0018041017e2de45e48b4b157e2e644d7c49f23ad02fe5608fdf000601045578821205a01e454d82d913f22b1c05f849f135d2b1e5ba849f16d92abe36a904104662a7616c8ad082a3000c031806900ce0104036808b165e2b1c14b81510e762b7c54e8b7916da2d4c5688b75155e127c8b24a9d81162a7457d8ae115ba2b3c87d8ad495f72aa43e6902d01de226457c888322ea2f2257ccb5f16c6427c5ab4adf89522af254ec08b165e11fc55e8faf15362a7424f8a3916ae2c2c956888315e620848168a44953b2a6c7d78abb16262d7c4bd8b95013a127454e4a9b95ba127c56a415180da000c0348ac7052e0f8403183e705d6019c020800715be2a6c0a88add094a2b620a8c47f00da022c5978af9094a2cac2538b0f156e2d6c9148bb1002e0274169857f02a22bdc3e68a4495f32aec5898b5f12f62ed400b809d09462a760a88bc10f9a4ab45228afa9537018c03380690082022c54d8abb16262b745af897b15392a6e045804100d2019c0318a9b039a2be495788f3125e11cc49a8aff159e2b245708aa3029a005c2dd4aff955214943e68f5916c52a6e56c8b0f156e2d6c5548017013a0b4c54d4af9965e1c0c35e86e70d36018c03380690082022c57c8acf15922a8c367801700f21f3481680ef113240c43798ae515c71a843aa8ae295f301a40458aa90f9a03bc8398b1e9553467c5544adf8006018c034806701162d4c5688b75155e2c1c5b88017094a459c8cf8b790f9a03bc8188b7b0f422df2563c00300c6022c5638b7515be2bc651a89ca95bf2abc001806315a201a45a9804101162cbc56f9165146a2de256fc47f093e2af45b64ac780060f8403183e700d20bac0458a35255e241255ec5071ee128d64fe8b2e94032d6c1698ad881172cbc12892db0116280451a80a1000601a412892db011628d405080031402018455e827715ba2e94295852317921cec5da4abda5b6022c5008251146a0284001806116de2b442958523154b2de454fc73b16e128d651a8b7504e22cf251ac27704d22d1a045c08b150d282e505827904ee2daa505d1b116e9028601a80a08af7161c173c791169905660b681ba81e3068c04740a18d7a0b0c113408b82b22c7c02d808b16420284078415981162c8c12d8b208117094404581b505ce0564832857b1f6528162858fe68af70f9c1f081cd0dc6092c39b87450af63b7c178415985ce022c1288a0502b20224358c1cb03a22af400142e781160944041805b140a0566358873721e60f8431287ae8117022c083805700b6017402c8b05160e2b24586825f16261cdc2958b16820f000c015929a8117022c0158251020d022e04582e7028a09441ed83e107ca056451a805700b6017450586b1154a2a7c26790f307061d0c21d83c2953f051431286290b8237f454f82530e0d2a960e581d1154a2af67f38ab18e3e033a51ac251011d056604582e702b21aec0a282510c4a18a402b805b00ba28d4505873721e617243838ab104a62d6c5198ace95632dc45198ad094174a745054a35898e4a84505cb7525da2d4a045c2e704a21af411482270586000c02d808b140a131c38f90f881170b0c001805700ba0f841f3805b05d60cbc21e81cb0c3e18a42c88aa514161cdc95788df1266232451a808a9417282c0014aa58006015c02e886190c22dc2173c0b9028a0944312861f0c52025c047847f0996133425a804100ae016c2e08dfd0b162a7c55286bd044e0b0c5588b9515f62e941738bc095631b3c12f8ad1155e2dcc5b790c715dd2a96314861f0b1618940a285c1154a2ac455e82e7168a09645e04abd974a09645a14ab1968209645ca4aa595f609645754a9f8c52187c2c58625028a17045ae8b5916ae2bb4173c59b0ac6063c4cf41eb90a642aa0f4c1e903d60b9a409c6ad0642204a54ec017233e027454dc1510f992a56144915c846309741698191069a0d547ec823095171f2c1054a8987ce0f6c0e581d101a2035401a82c6950b00ac0494a81839e0744034801294fb1abc0148fd10415286635b915c9407095c03c41518fc603bc11880e102a21eda487c6010bee11d23eac257094a1b3c8d3457b8006001c08383db07ce0b2c2bd862b0c3e146c1f0890f16521f5402d805d05d621849548a0315be13cc9634a038a462e9c5ac84f305a624c2430c86115a11f5600181cd0faa2abc5688b77140613cc49880df11f9280e56883e707c20bac03488618a462dba3eaca870006001c1ed83e7059621843ea912f253115ee08383e707b6000c165805700c22a1c2bd890f16b609745b8457b8006001c031857b155e4aa4487457b8c56187c28d8a870006001c53e8a0314324ac415a912f22262d845d38bc710c22e5c36d857a943329f45bb84f3056e) (ReplayFast.packedGroup 6 0x2bcc3528b990d921bcc44a88991ede40b47d5807d148a2dfc0c492b316150d3e01b80350066022c597857b16822bcc56a86a5008601e43e7902d1ede226410686f306421b2c3648b9b173a0d3c5cc457b806a00cc0458b2f03961e7c7d884eb01aa0aac3ea87cf205a3dbc44c8f87213e42c457586cb220215ea3eac07900862b2a3cfc1cd10b23cec3eb889500f201f48588043008a06243658ac915ca0ddc812468d822208322bdcb4b169e2d341a7c7030eaa1ae47ee42ff80d6054c019800705ce02fc04582ff00f201f4023804503122bb458292e703322d7217fc06b02a600d4019803705ce02fc045902d11320bfc1a780470fa90d3e81688990f9e3cec0458b2f16ae2be457687030dce44048588b650d961ae45b387550d350bfe5a08b3b0d461b3c379415385ce02fc035808b165e073c0e88a810af613ac28882ff0d1a01e43e787cd1e7603bc1a78fb116ae220c009806302a51a360e781d10082004a17fc06b05ce15ec05f8a8101160bfc597851109d6022c3e7902d1e7622647d891d316ad15ee7f3806a85ff01e40238b1e85cf02fc035806d165e072c0e88015003a006c00c8a8103861aec288850f08d2035c25582c3168a15ec57541c396822bcc35e80a1058608ac1978296817f01ac0368b2f017e070c00a801d00360064173853105fe144459242ff8396074406b82c316822bac35d850f08d215fc26c42e7965e072c0e8837501ae0b0c6ad8b4115d61aec23492e50b0e0b9c5a241c381162cbc0e581d10d1a070c0688a05019e1e7415582c310b20bfc6ad479d89d61f8c1ba41c38d1a022c0e187cf1efd070e058808b165e18ac0e586250c3e18a40e88f3b1ede1e745928fb109d6035c15582c31f0e070c867479d8a6201b40458b2f0c56072c312861f0c52074435d85110a1e11a406b84d90afa0aac1618f87219e2d3402486cd0d42471c03c468d8116001c01b80350f3e1a34275879d1e761f8c561479f806a001c04582ab0f3a3dbc7c38b1c8f3b1e743e780788f3b07440e68049008e010c5ac92cb15ad1a360e580d483871a8c04581c300921b3403c87cd205a35fc44c846f10661e743cf868c869f13ac285851116e23ec45b642ff8f8a3e1a0a8c1cb03a22ac406840bf80d6022c0e781cb039a02fc1a782ff17521b240a8909f0d46225444c8f3b205a112c03c807d0ab201040228189161a05f41b58b81032e413c57a415181162cbc0e781d1171e00dc00981510082469a17fc0b101162cbc0e181cb03a2012436680790f9e1f348168f3b1ede35fc44c846f10a229fc440883317320bfc2888f870556035a419c6510d9a1a8c8a688330891220653f86510d9a02c404581c3006e00d45cc8b4b0d4645c48a6883389be20ca428c08b165e148484f8851006e00d4561485186ea3f9a3e8c2c31ab50dd6285851117210d3e59781cf03a2005400e801b05fe0544295921102a5054631581cb0c4a187c31481d1219e05445c742ff839607445cc81511695054e0e581d115aa054456640bf87ce0f8417680bf16de2de42958a3d15a1054628882c301ad02fe05f806b1662011c0458b2f0396074482088ad0b5e208435182ab205a01e400a80d70a16144417f8b90817f01ac0458b2f039607445ac8b6320d62cec161803501ae142c4af406b80d629643988a3d00d702fc0a8806b174a2dbc0018041000e054c5978739175d054e55a8ad701162cbc5d48a3317420d3c8b2815322350d3e23f849f157a2e3a0a9c2d7165e1af4045919f0fa240b4417889905fa427c1558b8f044e4b9413d8ba30f2e2e02035cb2f02a202fc0018041000e022c0a984930d9a01ac032834f002e01e43e6902d1afe22644288ac910322b6c1ba8a2715c24b9494a437580820194564902f15ca1b3459786bd01161c9438183751fba2b8c8a648518006019459785230a560dd4587873b162d0dd63668041165e40bc40c83751102214439d8bc291032ee45de87a1177d21460038b2f25ca2e645ce87a1173d0dd6366808b21610d3e366849301162cbc0e18a7b15462a9c55487cf0f9a3cec6bf846f1032149c294852315722adc9728faf23162aca035cb2f00d6005c551852b0a462afc39d8ab680d701b4001806b0d9a124c020808b0c56189430f8629039a01e43e680ef1afe11bc2ca885115a22b3c82090591ee60d1c0c08ae700f21f340778375069e2b6c0d68ad290a3124c0018041011601e43e680ef165e14ac2918aa50116148c597907322361cec5ad47e38d4611220a9c0030082001c0458b2f16ea2aec56e801713f201e43e680ef02a62c4c0328b5f04771b6c4404153965e2b7455d8003000e27e42958bc90082022c00b80790f9a35fc8178a4f1799054605f80030082022c59783e707c207347ef8ac1138a01e43e787cd1ede35fc428815105a20bac032823b0fc62dd45a38abb15ba2c4c8ef82b1013a1eec34389d502a611ba3f1c0030082022c56080790f9a1f8c6bf86cd08de23745668aab1606027407081530f6d2376045906a90a32e945b788311f0e2d0a0a8c151011627ec428906b11b921460458b2f0e7641ac4288d5a93f7000c036829304820194020808b15822cbc05f89c500f21f346bf87cf1ede2dd45a38abb15ba2c4c8f291df0a5640bc5ca86ad17922f348838bca938b000c0038a11138a124c4fcca9b091a)) (q (ReplayFast.packedGroup 6 0x1548f04a0180ae3cba4fec49d20c127ee013910093f3069491d49d58c8a481a4e5c03b21f90afe01a82be938b019c8cc49b784be41ca4d7ce7b0f0a1e343c58e7890c7072c431485f839a217a4d5c3fd03c1143635e850c86eb1afc1ba497b807a444a4b7c0691e19257e01e900692b7198406c905711221b943c14935883249c2489c63b2519237631a83f50bd219ac434927e919310cc0f180a51e9d220e09981e4910308e47fe41858cb20612430c63f0a7e19ea428c4610c8e49a2418c83110671a6c1868f12906308f43978f2c887f1ecc21f47f18c9618d43354143828607c23eac40103c11f46329814d03e110e679284388f8b173478b479d883a47ba30bc4df0c6e185a393c165083e0de21ebc3e307ae084416346cb85da0bc405292108d6300ec2c292288d13109439887a88d0b19543d587a7080e1c947af81f28b8f0f4420485c70855189620482f7053610ac1e985c786920b6a286c035058608aa27fc4ff0a1a18b21b0c01d0d461b341b0807b0f9e1f3479d8d7f0896173c58d43618d9a007435185e50bba410c225435f86c20f2c1af457b8e021c9a28fc0470a3d157e35e82c1044d0f9679d8f6f1ef50dd601d8d56869f131c849430180521abc22542eb80b203e40d18182816b0c84106409f800e11e2045d04508f101ae0358a87165e1b2c358809f016a022c312862900ba016c042808300ae01642e083e107ce0bac0e68905118a23bc489814d06ea2c1a04fc0b501162cbc1f3862507c218a4342800300ba016c02b805905d61704180834f07ca2dd45b78b0716e6027c2cd895a87cb022c05a868500060f8402d83e700ae0bac1a7830100ba189431480590b822cbc0e6897b013e0dd4486808122310dd658282d31591027e04f80b90b8e122c2508ba2869f0174312862900b217040e6892f120a24d4479808114422322180c685000601743128629016a01642e083e100b60f9c02b82eb01162cbc39b834f255e0c041458904869f01741a743018006017402b83e100b60f9c17592af06ea24bc49a846d10610b9e35782e6820f1abc0148688816b15ec05a805d020d05460488093036a0a4205ac06b150e02d40a88b271652148c7978aca82a302d4365879d02a2022c59783e707b60f841f281cd00b6015c17583010f8a2d645d08ad720e60b4c40e879f105e157c17e86bb20663f0c28782ab106215fc113822b050e0cfa3e2c057159605443ce80b506020f8402d83e700ae0bac02c8041039a1e7c0458b2f090a122c5c88b5b161e1aec7e1850f20e615fc55b881b21ca2bda3cfcf0f125d0c0602b8860816b1b2c0a88301165e0f9c1f080b9140a000c02d805705d61e7c05a8b208f3f015c56540b580b602d458f82d3125d1e761808b2c8d97001c015800285cf00a41734689a2020c84893415180d62a1c59784cb02a2022c5978003010a015c4d7468582a22cba2e3ca0116e1054601581508af701ac543437587ce0f6c48c890505160b121a9c0290d5e082a1a7cb6f16f2015c2958ad086034b6c59742ff84fe0282173c4491e6a082a035cb2f25b601aa0e1c6af06a505563579144817f02fc465810f11c102fe08a8111118101ae036808b165e0f9c0e583e100d602fc23f850f158e2cb4249849f165628e45c785c7000e0054019803515062bcc5a08b991ea20bc43528ad500860b5c4d5815500ea16ec3e787cd16ae3dbc3f886ef1e1a3d141068f630b2a0d1c084815b161505560c4818b02a902fe05f8b2c82a73cec8c880d6817f01ac0368b2f0396074405f815305ce005400e801b00322a041ba81c301ae1a243e842e782a602fc0358b2f05ce0bfc1808685165e2a0401b873b17210c0603580bf05ce022c1808a81006e00cc01a857a860301ac05f815305ce0bfc0458b2f039e07441a78f790d12356c5dc8b7116b61a94180434f96ae3cbc023834f00f11a2635d918c869f2db4957834e85ff2cbc1ba80071fcd0b9e0a980bf00d6022c59782ff05ce001c0208063140a2dc43448b5a85cf0bfc0a98b2f05ce1a1639d8b5b008e1a1404589cb1e5e1a2656c92a711051a1654f8b2e85cf0bfc351844102a602fc035806d01160f9c1f082ed05ce2d4c5b88b79008e171c019803515de0a4c8e48b7309623d4454e8a088b8f281459742e79e5e4abc173804300f20d3e3e6902d01de226428f8af885cf2b3c1738301808e22b217fc06b017e2a0401a80330d46054c0458b2f0faa0bfc57b909f0e762bf217fc08b017e2a040358033006a1a8c3ea8153165e072c1a787cf0f9a3cec7b780ef0fe21e74225884f05fe272c6ad8f870556035217fc069150200d4351879f006601b41f381cb07c20c0417888491e8a0a641d8836b05fe2cf45b88b73041a12c408a896e85ff1bbc17f80690882427c8ea8bb9247a12c42ca8f0c8603036c180434f950200cc01a86a30faa1bbc034807900fa010c0cc82ff259a0c0684f82e685ff010c85d8ad885cf18ac312861f0c521a220a9c0bf00d6022c1738153000e00dc019803505fe2c841a792cd0af61a8c3ea909f21622d2c57e86cb06a62f5c5c4836d0d0a0b442e3885510b220bc3eb87c5060201f4106842903123daa2e3d09f2202213c5ea85c723a91f5600381cd112a226479d8f6f205a112c03c807d008a06243cf8ae925664b9c514479f8d1a26da2bdc1cd1682) (ReplayFast.packedGroup 6 0x3f4616c8e1e9f8f03240ef4b158c462c523ecc11124b50fce14d83f30fb13f0e1fe8d5495971c7c5654fb3899642027d8cf1b250a0d7a337c5ff0cdd085610a82c89e1f0fd47878f1c9f5f004400780ea9f5b0e241ae4f7f8f0240ea188c31106f53dce25a80909ed7004400580d09ec702ac1654f0f822a3c3a109c21301960b227aec02b01a13d660a6819e917b124436d88bc9ea30f646ab4b6d88422db2191c1150ec60c8a2e7c5cf242d2e9e20f8ba69e971e741f18880875f0ebc83a4f41873610ba79ac30f11012d762a7854d06290b8e1718b5c9e67036c3ce47c38212044c3e14f2f8f662d42795c6b704512c7629e8b1c9e4b116c3624f1d87ea18e408a81d49e3710242174ac788222b1a78bc68f0ed53c4e3fc81d49e1f3ccc1914f0d806a450277dc4b50b8139ee01a8033067539e640d889f0e1d2dee69e8b7b01a51c9e1db87269bfb001c09d4d75805a0a3a6abc2f105da018476f4d3d801a001c0694c9b88ba04dc7a441f9884607e2627c6430a3a189c2c84bb988022ee20fccb8f01ca01640fc4bb9824e2ee49214c2d8546030c86a4c298d6e1acc1a04c258d321a543c14c198be2152c601c44f1e913006110834097b31bb43c14bd780ca0bba113c33b176e089a5eac54b0be2190c227858897a705d40b780128e4f0c243934bd18c863dda5e6cc0f180609646004bcb800e03aa5e4c3f91fe10f46323840107a12f1e3ba920096c710040988b62978b0fbc21842dd845a0b725e1c8050fea067a5dec9d50802072c323902310c629645de4bbf867e2edc7d68768977b2c045584bbb8ec2041492d4bb9976e470c19d4bb786761b0419f423f883e08fa5dac2910532016c1274b6182562d825d8c123067d0ae614d82b8975f106c79548a5861222925d6c4ef14112eae20c8f069753190c28a4ba78cbe05e410047bd8f7a01ea154c2a907d12e966128c1904de30a25d1c41b1df51c563948714970b2e146028d6b04ca364236fc6dd0dbd2e66790842e8287194c0a1410f8c720fc408781d482d305a49184b7787fe0c945cc4a8f87fe08745bb4a8d8cbe05dc1004a0b94162a645468275151d2e862428c4e973b30b461e825f18d12e6e184837895c301645704b9985760fa25cbc1fd00be3c1a5c8c3ff0262031c0ee4b8f811e2e2401681dc971b0b546f24b898056023a5c3c02b01212b063228ac0970b2e141318261181d2e166b9827918052e0e19483e897030ffc10e813106752dfe37182ec96fb488c86187a896f7002c0c14b7980b6093211fc175047d1cbe38e872e96ef031c1624b7588461cc439a8afe8ba3174478b48a582f20df244ec8a511392dce0668b6495af191456b4b7188120e3c2174b6f8786366a589c661084e2c4a5b6c7810f5d2dae1f4866116792da60b381ba8e2b1c548b74b6781622d9610882c896c7085c19d4b61842e0d0239ac4250e6a0bb45afc6ed15b12d7639482a88e4f08e43934b5b8e4a1dcc56c435b884e19841ad41ad835a07f25acc16b08e617125abc61b0c4e1472074c2a301d12d56097830b16912d4e1d183c696a31cc406c4b4f8c3248aa5a6c62f1e210b3e0b182ce9697015c0494b05819a2c125a4c15d243d0b6e41b8825045e0e3416d4b47838206ec02c8092968b17cc2a590149687073c1858f129623039458843d18262499a1adcb4124850b6e1ad83d105b52d0678380a515cd2cfe3308890967b3c1c0558ae696771da419f4b31823e04c40094b2b8caa3e8a594cf0103d9225e44b86f296473c842184b218c862b7258fc40d074a298c3e84b1d889e146258bcf0103e52c562728ae696273d74030910890ff114443f4b1181c6004a587c1fd1e36060a586c30d0ebd2c2e19e833f0072089a584c30b00252c1e2129108960b191c0f24b03815a029428b4ad58efe2b52580c11f00252bfe1768af905e12bf66ac83e895f701848324af980c2093257bc1e3086600cc7f94af59ae635dc3c28d7495e708441494af1884a3d2a577c30d07d1115622a87670d892bb6349868f0f050b36166834295d70fa4150869a95d3298c7d14ae783fa3c1c02f80ea95cb00dc2344ae38022060a570c05703f521fe26d887f09a1091e02d824695bb113c28a42a981560aa256dc44f0bfe163a56cc661084e1eba56bc13503c92b563bd869a919319144644ad3854245ba567c731159d2b462ff9252959f1bf43a64acd881a07ca565c403019a0b2a399c73322dd0f5e10883d706752b261d2842e93ab10044ea4ac782ae194c0f84ac387fe08441eb834295830ffc09a80cd03c9086610c8298957f1cac3a542dd8e4a0b7255bc3a1078d0b361f182cc956b0ca41664ab1880210ca557c21105311cbe1ff821f053a0b1a395c72b0e5e1a6a556c26923bd2aae01991da955300948df495b926a256a21cc41708710d8624283608b7709742dd4231808e08c2553c1cb25012a9602392de9547124496e4a9f84d6475a54ec49b23912a6e014912295071b348a64a7f84fe456253dc4971a7922ee02388ba94b3002480548518d7e21423e2c64b0f8902d635680b4949f10849234a458a96498251ec653252128e600c8a44946b0fd49044a3387fe486a514c26b2341289e138906a944300848514a11804e40d24ccc5e713310726026905281ef072407b47bf83921efa489c3f7122528260149170940b))) (q (q (ReplayFast.packedGroup 6 0x31e444a82b31ede08224dac6a504d6329465182b30d9a443410449218a7e15044908ca518f2327c3fe8f710d4632d2490c69f1242328c63b87fd809a1ff2490cc7b0d3e013c65387fd84be0b4c7e544f78a82436429f80d50ffe1cec3a08ab3124232ec65086cd01aa14c413586a50de622547b782090566331a104ca41136a0824105835309be18ec1fa80250ffa13da490c921091e32ea490ccbb090a24846604ab985663272559c05b005e09f40494921924200c465b492180b602442fe8463196d219601880910bfa118a3ffc741195d076629f80d50e8232bc8e4853f01aa1cfc39d87410a8214c45598ab915761b3413b804900da0354490895711ce243426f83f705263dc4778863b09ee32d443291950ffe00640ec4abb8a7e1d0439f80d519892ae62498cc4956714fc06a873f0e8215048e98cbb0dce434423a800d000e195c7c98ab315762ae465e849d23ae32ca55cc67523252ace24f84a7157219d42f784631566464a55cc65719622ae48ebc46308ca16148eac6bf1e09474e2a0895ca39314fc06a87410a8240f465d85410a7e1d0439f80d5198a471e249895ca1d3190c87485909f971b3c7e54d51979a09c41328d509f3f10343278f9e9e370e4478d51c38cb610640fe51c1803a1a9c2254fbd8d5e3ef2107c0250d5a083a407c2b304d2203a786c3311e19164e02c802d0b253ee67dc8074a37f015c04851a9802e46a2501c01b140546c602391a984ba01e27f1c6db1fc5469e27a8023258a41b2591cb231de5468e310867aa343190c2c44fbd9f7a11326fec00f1bf9467e310867ea333052c2088c1e9e0b18f42f78f04a323108c330910b03fa0574588518d885e3e6c30647a9884a1ea28c5c6e108e9461e93a88e2a2a345449064f4187da3d027afc0df1ebd460632585d50cd545c61fa81d49e8f01847b44ad18c8a2b421b0c04906c12a8e00d8aa294f7097c53d4a598396296279ac3f122e1394e1d88f3496c30edc5b04b49823a2d22399c2a50e6502d601280b49aab0fec6aa43e787ea49fa1edc3e700d61c341ed82ca9053006c6ad40a380aa028a312c8290c4907a60e381e89c63017c7a34e1d8052461a50ac145142933ae033924899b7115c85f801297330fc45cc447b8b6611ea630cc47092e318266ace1d19aa33ac16a8cda9c3b38c47298e1ca2eb0fdc0eb517187ee28fa5cccb9903ad42e608d90b8a2331ad488c516f8d7e11a28b3c40d0fa11d7e3b2875e88f7019c23d5165801a001c0674801900219b2572c51115c945767ab85be854f0a9c38542cd859a118a628ce8b188e314463051598c4e18742c64d7b990a360427a8d7aa2ab18348a8cf9b078d4536008800b01a5451627a8c8a81fb03f409d51358c6a23b24e6c6351399449e1f1830915fd089e005830b0246089a56bc40115ad448e2f39122a17f153c85f51238bd22342716c30d1c593a4e24f8e92a2372cc42195119806e119a889c3f103ad3a2e7458e9b090e3ad2628c48518a13a2e249849f1d153f967f288eea173154c85c510f82da2e6a81fc6b9207e1c8a883c6b30d6e0cf287dd0fb08c5440e35a8466a20318c453750fd9e022f12166c03d059927ce2ea85df13e543ee2008131006e07724b4c69312d12c262008b0916620cfa87ccc3f2549439685785be8cdf0edc097866ea19f302c6de8dad144e356a863c8f111b2244c47e50c5861210841bc50bf8616440a85dc6bd21b542e61859134a14b1a3c96c4e119ee23842841c32f210539ee73d80d0a14718d431989ce9fcb23c417d88f89c5b1d947f24e218c662582708c58b06721622073c009000e039a2bcc57924052ec63b28bb095d70ffc57549d18c6a18c44e84e079d5a3b042498c589c0737243668dae9be71aec2304ae58d762b926f8c3dd07aa0d0a6f7c02d06850c46210877b0621000e001862c987f0fc41f789b8933f17a44cf4c2780ba00bc0494801900207c260fc64f24c607c258bc40d162d267e2ea85df133d306e1848e0692ef2bb479e497592ea0e444bb4ba5983e309c60d825904e22e92613cc1f04f2098c5d24c1b983609946f74c1f983e309c12a826d1749309e7108257187d307e7018df304c2307a60ece11183a09641388c26983b30741328df09c23384463082571c590b361ff803700760b32835d06b11f1425e1f183d90685423e34b8556a11b059c2fc85c093ff1adc8794905920a27fa841cf710662163a81ac63314d92cee2ef85e712b127fe4969035167627fa718c2d705a638c2729c2d91ca541de34b868f0ed141ce2ef89f4a0e323cc47c82f911dd41ae47882f711e537ee65682b71bf54186327840d20bb19b440081f2a087298c0f94b3b85ea242a53bc6330c6229da484c64f081a49921d0c3a1071e242248cc33f0eaa2edc59d4905a086246417d8904a0b717a43cd505387222332828c3ef124d413e1ca894495c70034571504385ee0be4481503585ea247a817c00f000e0502790c9131e422f1280ac14d17861f42522c64514893e0e7c18370901f01ec407820aa01719140f150098d7a08aa7ffc37307d10496063812503b90dce1b98ffe979700245e55007835207f27ffc0ff1fcd0a3e1db8217010e0a3a7f3c75d06293f1e32381251f8d3cd60af8f34960b100c5824fdf84ca387a441c6450806031c4414fdd8cbe40e2787c3051e1d) (ReplayFast.packedGroup 6 0x6d42e152d987564b62956c7b120ad4a7e32c8faca4af196492b4fad8f6221826b0c5f50d05320e6b08c911f5a320c1598c84a1ff0ac454d4d738bbe4ab26afc6570bde19ea2f0c5e1255922de3cc88b7078d335e3928e5f05ae0b5466b4add8a7a2b7267bc14d19ed354694f90fe979b35445e68d7304ae357a963c653029a2f0a6c0d2c7078d2c5e58b83c69ac33eb46b082b11b013eb615b82b51aa53c3e1828fac870f0e1c78752dd8e621eba96dcb1122154b6611c8e72988714d447e4a63a21e310a178cb1105e10346006800701a107c653181f0a5af09f45bc52d59b32363c3c58d90a5a73d7c3fb52d1829a175c60f48b385ee22ca77ec6b31e79105e20b8efca59f175c33548c99e0e2e5c46452cd8c964ab2965c011001e2c22964c77d0ef21a6a3f8c5d70fe14b1e7cd866aa58b19643da841b0f554b0e77f8670a48b196c7ed8f0903f92f0e2068bc303e13d7e77f8fa08c733d7c7d0456b8c82491208ac639022a15aa429c49910a52a2e00d8257008e2a2c11a42c185760b041f440838112020c00952c184ba410295ec01d0932011c94b52b9856a02f295bc0a500663c228c7c279194b12748c7468d804a3cec7b7868d19494ad6357856319494ace0c59294a563018c23b52af936e3f641aa40758086005c03a52ad8c6219aa229c4530192145a955cc1b0f051c1638280a909d14aa6246807c975b12645d649ff851227fa878c6cf008e09b400d92a9046a43c41ca807aa1e31a9487887cea553011c352826d0036206c4108f6f205a08341cf807aa54f11e434a84e8a5473d9c0039156a043017481052a18072447a0f5c1eb23894a7e94f8c090906301a94fc49d0922367227cc44909f2112a94ec57f1ce14a660188462a52b006c022807aa52703e40d1802d07c938760198e1ca5231db41b4858a917b067445e528f80b60a1484449b58dc60a145bc48539442214c4da4a03808e280a946c281193d4a2636691d0a50b40f414951218d4e00a41599120a50300b402c81a30121488e1cc9222a4ff152c2f7858899770acc65d527187c60f6419d49b384d60ac44d94cf99a5a30140c58cf8872f0e5c934c2fb078d499e2068c1ea4cb04147795263875a44fa930c5a11b5d48c61f88f1a9b8337049188daca4b71dcc3e24e059c0a221a929c3ed073210ba924c6590f4d491e21087aca47b197490c4fd18bd23a1a72fccdf1fa2397a91dcd771bca0b6466852318a56332a915c5e90cd5469e35391a6a3af122c2528c4290e321c42e84e87a3ae0f9a173c2b305cd3a0627884ef19211e269158e871dda1e247404e878f0a1e4c743522b9d0a3bbc3c68eeaa28b367c8a28dbe8cd318d43345223a2ce3c04952521b8926311290bc29d23df10948f752119f3610ba904c5350cd919a6334886907cd481e1b78098a40717a48cc486d883e05948b6456b9e3a21b42b552018ac233fa8f7c73105e147862139270a3bf362c60284931b21476e2438c0ea11b197c84651d790d2183219ec34303660cf28e9cf011e353fee2a08ffa9c8715946994d439a86390a8ddc6570b81391632e85c09bf310648dd4ca99c8a37e415b8ca8a393196c8d2c6410cfd24863548920a33f0acc1a951798c3210ca8b1c2b1197d3a2e7458491094e127474651438cba18b2887c483091e31227dec0291f79443624d8c52a1ff36846d784871819200632784111001426e33b862c9743127c5d05087875a443a81bc42303f93fe621387b31f270fe421d44f389e6369272ac627175111362b4844c901f1aa44074d439caa16846a14ef1894a1a8c00e844910a6331a1b1c36706c534be0e4868b0e2533ee02d9086998f010c2528078997b011465e4cc181de35fc87f8234997b006c0c8826d00f532ee3548711913e1c4265bc0472352214c2cc4cb59aba35f41348c0c90cb1ae4800438189e20e022ccc6a710c915962b28d2f0b3a36da2b2c59b0b3234e22b0c56519f6158468145658aca158c6d34cb38b1648942c64ca38d52328a658c8410cd5329e352826b150522ee36d848d11753296014844a99470acc133820a99431bac81b4a81807a2a048dc4abb84ca1b3c55d4c9f836a0252078c05901e1327613280471f95320616a851e98fb0974023916323612196011886485d70d1c2ca82ea98f7012400c819700f531e601c917898ef00748594bef867214325dfc6a3093e418a562c7851bc12aee3798ff92361290684d9062940315f42559196936b005c03c486589ea11223ffc49f234913de2d991e6841312e48a141d98a7e1d0439f80d5198a076429f80d50e822fbc29f80d50ffe1cfc39d87410a82436427b8209198e03544da805710ca280434f8cbb194e32dc366805504be3f2c37982d1112a224c07580ed1e7635fc004865b01222aec660867514812aee508881918fa068c6404a4180ae420436680550de63f2c44982d11afe3cc40768fe3001200440568595169602440a88fb7050e17f40fe83dd07aa2efc316822b0d26155a4dac05710ca26d2490c2b3041521967b8803108ca118c88a886501221afc31e8291035e467c2c6420989ee150486c853f01aa1ffc39d8741124208224daccbb090a32da490d0d9197612142478c870062119423186910c7a2b14660867310ca15b4316800d09d1082629f80d50a8214c4490826b0d4a26d436787fd0de6)) (q (ReplayFast.packedGroup 6 0xc1c6f287111b8a0d3c6ed8031095e0174101822d02a24bec2508dd084a7072460a80a31b6e142c6d4834f1bb612bc12982d3136e26cc40e8c95105e143c17e82b31bc11c460e48c15014636dc2858da9069e376c35290d9017237946f082b30e0232ec66889b70e22206a65dc1c9182a028c6db90d91bca142c6d480b91bc21c041a78031095e01741298203045a2d2c1488091035234e46eb8cbb1035142e825850b1b89412e8258cd1039230540518db704a6424c6f291cd08fe12ec1c08ddb224a3252849d04b19a2072460a80a31b6e094c36a90c9070232540158f811bb612ec84950c9814636dc0e48c1500ba11fc24b8f651bb5142e8258cd10052072460a80a31b6e094c8af90d91bb637942858f87101a3dbc07788951bae427c69c849b04123742285c2ab05660ac46f08c950a1640aa825c1c9182a00a40518db700ba412c6e28a7b20fa376a825c1c9182a412c64a804d05a6036c22080a31b6e0174129822d096a43645c38de505de4104497881b1ede24841a98de10556142c49880d5088624cc52290e0a097013435781c9182a028c6db82530562479404e880d041603bc27890411b8a08d686c8de48393028c6db801b039236a48258ddb219212646e2915f046a3342864d04b1bb607246d486af0036028c6db8253046a33448af8dc525f24af46f284ef05d5412e0e48da90d5e006c24f8aba940737846f288138e7637120e4c01b008e028c6db82530392376c35286cf102641044db8de519a2473423f8aba9027006c40d80ef1ede412c58c892108fe11ee64a850f1bc1072600d8047014636dc12984ad039211ec66882d3233a1f3c3e68f6f01de24841198de10d0e143c8a38c9488f7028c6db91cd25f237920e4c47b1ba2128c0e48dc488f7028c6db84ad0d6a1b8400d8253139611ec6828d391472062c3e785bb1ede4bf46f2423585a6094c11a89211bc2204c6ed87370e8a37946e2849925f1204e12986cf093e147c077904a846b011c406881501de40b482089b7233a37946ed84990e7e37120e4c0a31b6e457c6688253230a32541588cc1009a16ba051c25300aa028c11a81c9182a12342438dc51b52461464a82b10e7e16bc6f241c9846a11fc05186db00aa094c4098da9005212042418dc51ba2406c6cc81c910363dbc98541c98466072483782d119a234e402b90c91f6d204e05186b5046a11fc01884670ab2094c5018dc5091237447db901b206622ac69c8d991bd2341401280f5031a204a501c0a300aa094c97f4235814601541298a03182a4c146e282351b524bfe05c91851bc232547fb880d01de4104660c73f1bc908d60518a03182a4c146e284cd08d6094c97f82351b320a340d480969407028c02a8a031b8a330464a8aad0d524be4987cde1261b1cdc6f24a038036028c12985211bca280c3e78f6f25f9330600d80a304a63304406930b92424c263a28de099831b6c02a80ef046607241688cd1014a03b4798805f2091028e02a8ddb0d4a4c246608c15155a028a660cddb26121b6c9828dc502fe3302984cddb0db6094c101822d08fe124c2458485091e30546e28da91ba2330401881511632015c4068cd101de0722660cddb040608b464a80a308fe124c242848f182a36a46e8802b0a1205440688d3d23661914201857f0865028e64a86a50db601541298b33166e4c2460a801b209603bc11d851f19a20b4405280eb00be34e466080a300f5412e352904aa6131a9436d825320964c1e0779149136e3342982c6db04a6148c66893031bb61a94541817f1126452464a53038a424c066f2873d1bd94bf649082eb8e6e378211ac2351a0a0554894880d102a37446bf88571fc60c042ca85590356181a11ac6db00aa4a4c40d885d046a0bac7f1509384a6424c97f80591f6e024c0488dd1051a068c97e8d98a5ff094c97f828d2036374450ec5c50aca287297fcd39045a36641bf834d128d4bf68948d04a5f70174101822d069e12bc6ed809301221a9445682910352014469c52f994063f6490852f78f26366297ac7971ba14bce3cb8d98a5e306640c98d05256e34e294bc4c3099e36a460a84ef0d4e00740249296a5db001c23b52dd839619742a5850114894b2e23284672583141427d8fcca2830cc48a04a41803a2902572c57f15c9472e24e91caa29f002c003818290d300bc8a7417f84d605fa3f8c3e710d21fc2947c39b19ad3dfe32e8f7ea4ff0fc442188451dfe1fe4338818f03a90b6e20782da95bb190c56e44538c8e114a911c3ed24451136013844ca21f12448874ba1892e2e828d4c04723513dfe0b68f7e9abf18f46af5211808e4b02078c02d01e1449e21292dca237002c9654cfb8c7a49fa382c4cf251d1ace1408cfa86431acc800420f8642083a281c5030e092b4e38c8ad2a1b312d486c40a384a6028a587cb97161d20c639788308c4b212c31245c78792171a5bdcae316f50b6e17c82da942b08b450a42cd9be60b3287dc40122352f1e1ee912697630e545e34aad80422ab20e1c26d03850c361868bb0a063275487d4e378cba4b243d54b0582522c12678cb4124b12b2e14e8aca99af48443354bdd99ae33c41698e36841700845ee820a9baf01448208de52062375a975d2eb1c3e096472d52eb84a609ac71a4b2387e22c8a973c333077d4b8e2b68fd696d317dc5b452df8352) (q (ReplayFast.packedGroup 6 0x9d43884019804a359400c8253098a02e46688057007a024c0208ddb0032094c8198de9004a359414392f686cf37441b392f284a701046ed80191ba200946b2825306cf10f410342538ace376a103c7911bd100660128d65017233440208ddb1a0a2cd460a8019040e094c6db836708fe129425391971ee237146e8857709f6464c958436780c630546bb80471bb609dc3618abb0d3e01e46f087cd01de320428f8de505a21ce4373870308fa03b42138e3684a730541038d770082376c682801909260d9c6e285211576379434f82531bc10d9e0208ddb0926081c6bb8d0500320d9c6f2873b232a37821b3c6cf05aa31f2103c0411bb6341400c82071bc20d9c8ca8db686cf01046ed85111bca1b241038de10d3e09dc0128d650172334468286ef0b5e0d9c3798dc5113240b41014511840e37840208ddb004a359405c8cd11a0a332413d8d990a2236dc8e684ab25e9144613b84930d9a223463d436789520d12103c20705af3794129c7391bd9081e0208ddb04ee00946b28b350d92081c816889904a6371425285210de636dc35091b91bd209ec6cc879714023742129c03d25ca37443c887971bd2366413d9140840f01046ed8277004a359401e8d050406371456f8abd25ca36dc23f8dd1009242aa101c277094a148451c807d1b6e34e40cb919b1b31009605c8cd10082376c682802504d6081c2dd8de10d76080c44a8f6f16323e1c64a82ab006e14447f94203982a376c135820304a636da101c0a31aee376c13582030dde16bc16b86ef00c233248ec870305320d9c23e87391c6d16ee60a80a31aee376c13580250406248440a8f6f205a22541298db70dde16bc8e892b30d9234e46f28cc9171647622d7c47f0689094e2499288840f028c6bb8ddb04d600c41038f6f112a16bc6db86cd04a647446cc847f05022d2a2d7c0612259081e1358b191f0e248464a82ab1bc2144481540b9840e02e460a84af098236dc287c5231b8902e6103847f017235940208ddb04d634140128043233a2a7c2d787cf205a32546f08f6f11321aec2888f8705563fd416bd09d1bc9081e05c8d65014635dc0208ddb04d63414012820705a20b5c6f2850f1bc224847b788950b7616bc60a45bb8082376c7ea8d9903ea094e36691d1091e094a2d7c0411bb602e46b2826b1a0a00944908815205a028c6bb919d1472289c2538d391b6e27146e8450f817235940518d770082376c6828025040e0b5c6f286e905a209ac35286bb0a1e325404e8b190562082c40a84eb205a119400380310496093c60a829914720dac69c4207840e378428789b31929081e13589210566248a0fad03d1b6d02e606d8d050d8602e400f8019192a30540fa8d7705a616bc6db85231b8a130486e41f58d8600f459a81f481731b0c01e8b35040e305405c81f584fa016c54081f5223902e61038c150d86036c0208ddb1aee0b4c4db881b0fba16bc6db85231b8a130405c8f7121ba37842758c95013a4ae22d7c0411bb6408425786e705de16bc6cc85bb25ea12bc27b45bb9b3235dc0208ddb1a0a34e41bf818d069a1e4c4c48de9206606ea2d7c287184d081e361803d0082376c6828b3504ee03d40cb818b0332366469c8dd1040e35dc4db8821205a331c8d88dc508fe124c9658db70b5a479a103c36b04f6466c032824d03eb36dc374820681eb09dc59a92af1aee03d40fa8db7237212ac13d8567a5e637420fad1950a56148c50140f584ee4abc6bb8f71207a36dc8ca85231bc2141c6e240419a0a01046688d8503ea36dc256834f182a00648bb8d77014609746b2803d1eea465c03385591a72062c07a8231147236643e782890fda42f479541f5808233440fa8dc50a171cfc103c52b1bc907d602081178a46334202ac89d0e1d0106682805500be015c03180611a7230546db8d77060e35946c2801901ea062c020800704ba159c6e884c3232e15640fa8d99051245a479586dd062e379408b87ef208107d600c88bb03ea371202acd05166a081c6b291831aee361402a828b051230546cc80190a1616ec98041f58a1616ec6604055840e359401e81f51ba2130c6c28b35230635dc7ba8db700aa44bc1558cbb1bca16bc12d825d0ea132ee36e9168993f14846f24751982a1c4664f8d9883eb3dd46db8d85040e35943888c15166a460c6bb825d1a0a066400c80470b96159c42d84911a72165403d87cd01de48446f2825d008e01ec3e680ef20b20d1c50282d1211607dc0fa8737007a1d4414481c11c611d460778a0505a244bc79583ff1e622d047b14711807a0a2c2638b4a840f34141838d771b0a081c6e2918522be12fc64a8db70e2237443a88c15050a00c45a5475184d2066424892bf26111c46158802520ce3054134804922b60a0c6cc850b0ea1081e68283071aee361401286b50e2237442619067182a09a48ad82831b32142c18e8cbb0afa118423384eb006e32541588207102220543ef902d1f7132ee6828d99063a30541018de906822aa44658049036e409c6db47119a0a0c1c6bb8d850e2232ec60a82850062024a65dc5cb00da09a42518199121a234414181c08e2334146c2802508fe131c2568c151b6e06640248521101e4c3a285c19d032e37444558d04860f028c6c242539ba240cc0e4c7931bd105460d18d048147142c6d481c9182a028c6db825319a2) (ReplayFast.packedGroup 6 0x6c8bd8d650d5e00a47c48d390dc62cd4022849903ea334457c82df1b0a0d8c1348aad00f229f464a87cf0556029401981db02a507d600c8da91b8a12647c48d39008a36141348a7d05663784292930c8177371400c8da90932243200dc0191b52366400d8c15017607d46e28499039224320fac1f719a202ec28581f483ef02ec00d8c151b3200646d48b3500c233249508d851bca07246b2819d1b8a457c3a28db71bc2121c02486d3233e3eec237419d9992379429081f48177006c60a8d99166a02ec6db84b7096601a46e892a10392359400c8da9182a3714652817f8f9e3cec5d681179bc21d0c6f640bb80363054024847f1b3200646d48b35039202ec0308cc9254236146f28d650da61abc2378aad10ba325479d8f6f1c3902ee66880410036305423f8d990a6213246e8819d009200646d4801d16662cdc29385291b0a09cc65291cb0f9e1f346f48f3b1ede35fc8da8b1b1aca1a1c407830123ca156c27c40418a1e334200dc0f100b63da43718b79083a2cd48988d65005a366400c8da906fa0c3c009801b08fe133425d8dc51b6e148c66880a51b0a32541338380803700b48774019803630540208ddb0032419c6bb40199b0a02ec00c80411bb622ac6e8801b182a131c08b85930aca171469c80a31aca45ec6cc825b1429045e0208ddb0036305407ac28b0665010607a8d650036305402084c11b8a13146e8847f017636dc3668019022e224c6bf88190a4634e466892b71b0a05fc64a411781ea359400d8c15008213046e280bb1b6e329c6c240f58082006c60a801901ea37a42c3837505e60ce48da8ef7011a04f207ac0410036305426282628177006c60a834f095e01046ed401b81ea376c08b8d39003636dc0338f748037006407a8ddb003635948bd8d99166a00ec08b8d3914fe35dc130804701f222ac6e8819d020a2ccc59b84910476334402f92b71e12325404d80ad002e01f43de88bd10b61f3c3e685950b2e1f740779059068e0d2c1a481870f7e07dc2c291af09d602ec05e83f705360f4a11dc01b1aca03d46ed8b35003200ec08b8d3914fe35dc4558dd1092245ec6cc8261033a361411d91dd1041045e00c80f51bb622ac6e8801b1aca45ec6cc819d00da05140df81171b6e17142b285831aee09fc4be81c984e6361208bc01901ea376c455801b1aca45ec6e88d99095a438c3ca8de8803703d46ed801b1b6e45dc05c401b84de006407a8ddb1156374424880490036045c69c819300f61f3c3e68f6f1afe20643698de525fa361208bc3071aee006407a8ddb1156374412984eb003600ec07c8f8900ca36640098aa30392026c3e78de90fba438c25f8dc5022e4adc6c2917d1929094e05c801901ea376c4558dd10076455c6db83751bd207246cc86b508ca12fc6e284690ab211fc1418f891a7217142b2825304df09a46c2425383264a5451187d310ee14d42f641c98d5a006c551831f04da46f207ac019008203d41ba8de9039212f413141c981ea09bc02086f100da006426c82530afe46bc6b240f581ea35dc1378db7039237141298d650582018408b425384de289c6db41c9808211fc00c84bd0a12141c6e88c951bc207246b28271257e06240c982531a7107262828509008212f4228844f01ea35dc036801900760b0423d800f00ca06fc45a813a81eb01042b3844f03921f34077851f05a203d400c803b0aee3594197895f1b0a3bdc4db8141205e43346684577839240b444c82650d9e010423f91d08acf00641ba8de90f2237442bf91af066507260e48333860e3592129c0f90076113c2848505116a3ea20e4c0f504ca010423f80190d860cbc6c291a9192a07242278aab031201f20e4c01906ea46bc1298de881eb3614020847f1b321bc40368019066632540e48017008211fc1378db700922a7c6b282c100c201946688d39032203d2199c04108fe00642b3826f0665159e378806d1b3207266bb829721e235948da81c88a2334e495b8cd0866736dc6cc83330582019469c81910ace15dc6e843339b6e36641998de500821bc403682991992334429185671b8a12f46e842c19b0a09bc6db8019166a1b0c23d8d99066637942888c95002e46546f092ef0f2637a41ba82f30eb21d5c27f87a5058114466db85111a72064497a857784ee1b34020847f003212f45728dc51bc222349544511803200ec07c80130ace37442bf81a70a2246ba2b3c06d00821bc400c85cb09b214241ba81c886670ccc97a447b84f631e2199c041097a14846e2426f808212ac6e880190f2e1e446cc8de90666161c3b640418032438c6f487930032438c6f480411aca465c129c57f04c501066cc80410032438c6f486a10076094c13783071aee0a046c28c15003611ec2bf8f97245213ac6f08921056620447b788a1112a1c4c34586f288f7094c1408c150036361413780191ba2159c69c804503262a7c407847a8acf00ec07c89f9034a01941b581830026197c2b38575207a16fa2b3c03b1f2e144652c8fa884df094c05c82810a223052129c253182a0c1c6bb826f0a23124c0fa426f8082287a131c7911ba1094e00c86b301730c1c6bb4041803209440208d99017235941388259182a1acc6bb40b98d8631e2020c251003200ec13c826f04c630546b28d7710d21b0c8cb812f0451006600c8d84807b40f46bb402584a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13346e290a9260636da03bd16100a7010460a801b01ea35da023c52b19a1010600d8d77003236a40298d990082121c24e8db71ba236140518d650d6e2a52020c01b1aee01ec00c8da9003635dc03b808f1a0a010402381eb0d4e0baa047c0531b32006c6bb917b0665010600d8d77008201ee12e8d848083379403b80531b32006c6bb8047008235948bd8d0521561f3407780dc80ef006c6bb833300ee34e40298d99003635dc02380191b5200748bd82891a0a062c6c2825d00f61f3c3e68f3b01de27ec9088de91bca3c3439b8c95196e378203bc0531b32374400d8d77204e36dc03b80411aca1adc1448d8504ba48446f286dd0e6e1bfc39f8de1252e371203bc01b1aee0ccc410902d10363cec00d8d7700a6366400c8da922f60a2468289fb1bd23c3464a91a91b09014e00d8d77008e00646d4801d16662cdc13080411aca01dc029881b10423cec816883f154a01ec6e88189032e06446828d3901f2409c2c08db71bd23f8c35586510892418c26f86370aba21c203bc0191b52007400d8d77090e127424c8db71ba23714813915f011e34e2029c01b1aee098402380191b5200748a980411aca006c6bb8261008e00646d4801d00a636dc04d8d39204e019c6e88f6713fa37146f480b90d0e1a9c11980771bc103769088d84817300646d48449142213bc2788d051bc22fbc64a409b80a636dc00d8d7704c200646d4801d20de21f436a84491bca1cdc6f084ef1b8a457c047cd8504623342029c01b1aee098402380191b5200747e2801b1aee098482c8349068e2814168887b1a7201046b28fe30b2a014c6f0873724762b6484540538ca2011c00c8da9003a2ccc59b86a7238211242a3863709be014c41d87cf1e6e2a942d14077803635dc39b8b8d1b09014e26f86511a7200646d48b33166e151c222863710763cdc2d18a111a0a014c01c87bb013603747848cd080a7152407b8616808302e400dc0191b52006c128828504fe0a0c60a8d651b3200740208487093a12646db8dd11b8a409c8af8d3919a206440a983548083010468280191b52006c13f8d650d5e0a1460a801d050636646c2825100a636dc0248aad192a023c3e78f6f194601dc6f08dc50e6e327a047c0191b5200748ce8cbd0a2101de00c8da9003609fc6b28d85050a305400e82831b32328c9844053803236a400d8285182a00741418d991b0a09fc6b280530f9e3dbc651811680a7010468280191b52006c1428c15003a0a0c6cc8d8504fe3594128919d197a334469c915f256e37141c08c94808300646d4801b050a305400e82831b3209fc6b28251032e010440a902d06aa33440298db722be371424c81c280a7121c63d404184da055200dc0530082305400c8da9003634140138d85020e3344021808f10b21f5c1aa807704d2121c24e8d651b6e28646e8408f9b0a023c9848041182a041c6688043011e014c00d8d050dc600646d48b350d4e47146e884c9205237a422689fb155213d42438d65192a36dc01a8069223d041e04780530082305400c8da9003634140138b3500c233248af8de51b6e121c02481071bc2203c8d38d6522fe3252083c745011f014c0208c15003637140478d991b0a09cc0838cc91bca06742908db7118a12dc0e041079b8a01040478d99182a3614139801b003236a424c805319a2243446281c1096e148c6db408f808230547c48d39008a00646d4849900a6006c68280270dc601dc3e78f3b13f637a4814808f192a3c346b28bad256a37846e88737096e379405dc5211b6d023e00c8da909e228842238d650ab20cc43b640538082305400d8d05032e062c6cc8f891a71010600c8da90036341401386e3166a44c46b28041192a014c668808f1b0a334464a8dc5003236a4278809d0d5e0ac44c1820b0fbe099c42a8d991442406c24a8dd0811f13343a28de1056e00646d484f5004e260c3f088152052083c6f440538082325400c8da9166a44c46b286af00b61b8c00d8d05199236146f280531b8a13343a28de109ea41b44518857205211346f440538a4205fa020c0191b522cd48988d650d5e016c7b486e316f210741a3801b1a0a00ac05d804119920b7c36590d721de023c6db847f099e057c6e88d3900a6041a05dc4cd15090106668802b00b6371405d804102ff41f46db40419a72012c00c8da9166a44c46b286af0dc62de41a3805b003634142358481020e3744267928d00820252083c565117d010659a91311aca006c68286e31b3206ec02084cf205237a205dc02b003236a459a91311aca1b8c5bc805b003634147c48d990fd236dc2408107035602ea083c02b003236a404a84cf017736146e882672251010600c8da90902041c1338d848037006c2ca8041182a1c142708dd101e21592020c0411b8a00646d4801d093202ec69c804502fe35948bd91b51b3237a40c886ab00ee1f3c79d844909de13c46f082ff192905fe13780411b8a02ec69c8045003236a424c801d02fe01e205dc01b0b2a1b8c03280bb08fa36da05dcb3500ca4a846b28f891b32072407c80191b5201046e28499003a01b4235804910a6325401980bb00f2134c3e781a707c9054e3e78f6f02a5006e020801a82a700646d487451b0a3784134919e80831d246f6401b80363d1c42480411b6d006e00d8153182a016c01681af011d054e6e280191b52) (ReplayFast.packedGroup 6 0x11ec5498d64805700740248078804f009c6f080470036376c00c8da9213e0b5a013c0271ba2008c6bb80470036376c00c8da9213e37943748001182a007401286a30de61b346db84b100d2371463b88590fae00a603c804508fa16cc69c4027808e006c6ed80191b52427c6f280231aee000460a80271bc21e5c6cc8029008601146688d3906d64762014c01b1bb61e446f487971b32008c6bb8001182a011c00c8da9153a34140148d650d8211ea014c01d0566203c2f28a9a804f006c00c8001004a172c39d84da8047000460a80191b52007400d8ddb0d462aea000c0250036376c6c280231aee028c6b280011b8a132c1b34001800237846c280231aee028c6b2802f0036376c3678047003236a4970805314f632546db8cd1014a1434161805d2056400c28990fa8003006c6ed80231aee1b3c6c28047004a00646d486a30de61ff444a889319a23cec02b8599192a45240528db7096a3714859800111623f2a011cd85008e009400d8ddb003236a459a805b00461b1c3668db7096a12e46e28dd100f6009c6f084ef05ce359413e911d0d82081a013c01b1bb6008c36482d68047008c0238025003236a400d8ddb0d461bcc88284eb004e371427792e11bc2325401484b91b6e148c6688f8120560b0c6b24029803236a4023801b1bb6008c35186f3004e37149708c95220a13b444a8f3b089618dc7b784eb00b636140128b371ba213443c8855b14221bbc6f48d05017235941a9820d25263e0415782ad1a7233444458029011a06bc4778d99063207a2014c353055600ac8a68f7a804f00646d4801b1bb61a8c44a8f3b089615644498d7f008e009426584b51ba236dc3c88a11103237a46828d3903464a4c07c88171ac9008e00d8ddb003236a40118027005232546828d6504fa46d46f4804125ed011e02780471829013e00d8ddb04ee3612023c01b1bb6026c0278de1008e35dc02d80771bca094400d8ddb166a1af401790bb1b0a08a488e855f057609d43778d991b6e2ddc1b1852b048e0b9466840478036011c6ed40779b0a094400d8ddb166a09dc12f826b04ea30546bb8d651b3200bc2af82e0809f094400d8ddb003236a46c2827704be09ac13a8c151aee35946cc8041192a34248d38cd119923792020c43d1bd2009400d8ddb166a0afc1708de5008236dc25c82628083006c6ed80250a4237142658262804b00646d48025182a02ec6f480411e76013c6f08599192a01dc00d8ddb04a209e41388d991e1a359203bc0771b6e028400c8da90036376c35186f3113240b40208f3b017637a40128c15003a2efc2ac919d19a241dc1a2404f809e1d1c6f640bb809e006c6ed8025182a00646d480411e762efc2ac89fd0f2627ec6e88d991bda341433c81b30c15028600d80a11bb5013e0278dec81431b3c01e404f804a305400c8da90036376c00e80411e761f8c6e284f1192a42cc6f0804f00ee36dc2758bbf0d4602846f286c90de6224c44c80ef205a331c6688063014a02ec6b2850d006a0b0c06b8d851662320468282031aed02ee7b780191b52006c6ed86a3041a1d8c06e8de8809f006c6ed8251009d028600c8da9004a305400e80411e76006c6ed8dc521661ce46f040779b0a006c6ed86cd003236a40128c1500823cec5df855904ee0d846e890b10d9a012444988991afe40b458d87ff0b2a0624303404f84e202846b240419b0a225442e87cf003236a40128c15003a006c6ed86a304ee427c8ce8de519a247346db836100921b345418dd108de1ffc6e285950312182433c8dec804b00646d4801b1bb61a8c0208d7700b601dc6db86cd004a02ec07a90891a0a009c07b885d112a2a0c84f8dc51bca2a143748cc91bda3254126824b19a219e4027809d08de165430186090ab249640da81ab089626b489f88590f86283a07bc0191b5202ec0208d7700b603d48448d05004e009400d8ddb0d463cec7b7844b13f615646f480f71b3206d421e89790d1a359207bc05b0036376c59a8fab1aca00bc3609077223903d60208d7700ee36dc0128d850036376c36680191b5209f46b291211bc20a046cc87931bd2421406ecf3b1ede2824180835309d61564155903e8177006c6ed80411aee374405d828125e502ee6c28dd100f6009400d8ddb00ee287489992f2804b006c6ed8025013735941358d84804b094403b80411aee016c00d8ddb003200bc6c28275004a36646e8843d22661acc2b2858f0ac2171453a408f84d600940178d6480f7006c6ed80191b5200ac016802f192a34146b2856321fd01de01e80418036376c020804784be3612020c0191b52006c6ed86a3008237846c280471b6e2f6c6f2881300a7006c6ed86cf003236a43518a8311264b849838c94808f3614029804719a1014e00c8da90036376c3518a7b009a37144568234808f01741838d651b0a00bc00d8ddb003236a435191cd1bca22b484f8051112a34e479d82091ba228440a8809080830c1c6b2802f0036376c36780191b521a8c379889511263cec0778599192a01046db8c27050e36146cc89b71bfe334469c92b71f6e34144278dd0808300646d4801b1bb61b3c35186f3112a3cec2cc8c9511264c1c6c2401b803635dc19980770dba37940208c1500a642a46db802f00f637142668b4b008d01ee03b86dd1bca010460a90a9017501de0208c1500ee)) (q (ReplayFast.packedGroup 6 0x13d604784f48a0b3e941df8d9a89f3084477c44f5874a0e6c4c644f393220e7c52e44f1884e1c5c38e92c91c6e13b639c8ad889c30e5450944d38bd2230a268c5df1295133e1c688cc899b23e44a889450a6a200225fc53511a502be74180ae86a71714256847306a601e225dc8d724a6250a23ec47d148912de2ef89628717100c09390b9071512b630d913c88fb48945a2447b8bbe17a446a446f8dfa2bca228c3e315691136184838288971c8438c869a87cb0f9400944498c62258a223c5170d62146a222c40310a20b3221eceaf1742486c74440c78182031a051c4230145103e22d91a087cb3a0c86a40c7818e49ea1e9c88f0f723d020b0c16b02c10e2e0f2831f81820c7a1c0c16b0b8201740dc413f8806186c2a980790866031c09f437580ba3dca1b8c29d05890d9e1ef8b971d050d8e32f84231e0e07f40b88b1086c317e45ac42e5853a19742128731224e1de43be82e482c3058400943559d060fa2057c0c1015e187403c4353818243ea1a7c06300250d2e8fb90388693003c003813e81eb267c6dd4077963a2b7403b916501e90cce2ef8a48863f031c0094319848a39ca002c15b203a0012183c111033d0c064cf86051cad08fe0e683ab04220c2460d9271047e2e0414f8b0085ff107491a411986e21d745ec404182ba046402042f3824a4642178c03103810bae22e858e85cf0f545a042e5a45a355c793412588060492170cfc723210b7e3d9925085af1d6c31642c38e62109414e8d57226d07b66b5883d1b2107ae206838f029607b440388051dfe209c41c884303d50b0622b858e80fb100c03e403d807a4512142c423039a1c7c1ff829d0e5e44dc57780cb05090afe8d98f971e510aee38f80cd16390abe14e8423039a198489387310e6a0fa4796875d06e21e0a156c40f1e1d0a2614e8403084607343978aef151e0a163958b4305e109fe5a18f150305081e32685e9040d09f6227860922b109e657792aa84eb18d44e94273871e2ba2137c99f0c0a35f2053c0a707d101f632091e9086600cc20f807d014a3f6a136c2b11acd02861d280a084d30e9466b42678f663f0a131c425053a0fa414e84250e621a247968d570eba1bb49168f2684c3103417b90fd1f41097e11191f50045096622e8c4e84771bac11d420ba592082a129c0b11731092e7cd8f1a848f1afc230423b88fa3e3c11ac06303f508ce2a88b0c84132b642a5866103f608242e142318152004a114c7b31f49080632f927b0401083e1f68f1a8193030c0648012812b14f404a420b8cba152c213927b15b208047ee82098b9217c48e64207872a102466b4203884e1e0445241f78f02449a0fac40303b907ae2e3835c83d33d3c83d41e386b2407a0edc4e30d3507267a6801308ba162a0e1c47508ee1a3c00384648367119467d41558f6211d49058154835f17040cec6eb068905fe2318461000e44ea0aac72d2491054e34884e882a300c402e80908273109c9224117a5da118a08ac64108063bd495b8432820f1d8c08a40ff86120eb452740fb8cb6190434040f78c7e14ea07ac4e51e99037632f921881af1bac81040bb86b22a2a05cc7670eca1a6a051cb11040102862f49154813719147a78590812b113c2ff864302522b4403b90eb0a9e153494380c301061bd426d408f87220e541c5898e808736246c884851b1500f601e804280fb196c5e981fc80f7004c09c813f0182402a03cc40303c50146028905e80ef2b743138c0280d315c430340538f722b22027c63d0c0d011e6fa80471c66095c633404784e2096461540439d02321a01ed1451d0213ca015d2eb1acd00a631e85410bf619ea013c65b24ae2b9a012c7b10ad5008e4bd80390b1d006e79c915c80330a5c017829080033614011801b1bb600646d48001093e30542428db700ba126c6e8847f011d008e00d8ddb003236a4000849f182a125c6e284851b6e43646f2847f014201740118d651b0a009440d881d113e22a46f687471bc241b464a8a8504fa35dc16a857a804b006c6ed80191b52000424f8c15092e37142428db7004635946c2802f21b2017424d8dd108fe00942d98d391bae35dc377827d068a4b5c424809524c6485c88840258036376c00c8da90002127c60a84851b6e11fc8704023804a3664000847f003236a400d8ddb090a36dc050849b1ba2127c60a8023035606c469c8d051f562034077906f0079008e000847f003236a400d8ddb090a36dc24f8c1500ba2e1c64a8d850036376c00c8da90002127c60a84971b8a12146db90d91bca11fc3518022804b006c6ed80191b52000424f8c15092e37142428db721b2379402e849b1ba211fc35181b5170e361464a91f91aca008e8a380a3056220446bb882f0dde4aec1a28cd0800336140118d77008e000460a80191b5200740138899205a46746688061004a006c01584d509b61bbc014402b804635dc0238001182a00646d4801d004e2264816919d19a2018400d8ddb112a3cec3f184eb1ede2cd40158599233e32546b280a51dbe00d4075842316223fa406982df08060fa407f80fb008345e40fe402b808e000460a80191b52009c44c902d112a3cec0128de1005636dc2588dd113fa37a435c8027112a3cec00c8da90036376c3518a111a0a011c0008c15003a2264816919d19a23dbc0118d7700fa463c9788d99192a) (ReplayFast.packedGroup 6 0x11441959158843f087c37c8454868742fc150870b0c3a139c66d8a5700250c363be8779245a0ffc10886fd058e115415092c8815f198c8918543015d02e601c808f0a06111432e854b226a40e423985bf028a143423880b9061a0c245b687290e721cf41a1875f0d350d0e10f8454861b0ffc0be8f531eaa0f0c00881cf061a2edc73d922d222e2baa05cc65d06860c245b683ab14661ca405c434384220ffc7a990251eaa3fac1a1876524591436076912321a240f4666850d1ae1140e23d84d1807244d4047844502f50f5e1ff83d6896b0e8c66b44b3928e14e44a442cd88c21afc16643e18cba1c7c321854b07fe1d243a083e10f5e02f410f87671e490f861ef83e11e320b2a05ec7a10179103e3b3840e88e7152c2df8067207111be00085bf1e8a12d4259846f1bba0f0c3c68d9a888b197c1ff910b084e13c47d78bcb1fd22e5c1a3ce8305950c7e19c8dab1f7a359a140d28b011a47da129c6151ae503161c889c2817b2b4c964408f92aa0a044a183ed018a0c7c05e8887111e1fe43dc83e7041e023c1cd92a51efe230a05ec0bd007244d41408943018a0c7c3269209120225841cd840d0e3e094c58e40c5863e250c140854b007244d405e80c5110a221c4478f3f0ff21ee477983e7041e442c082850301b63064846846b12c2193426f85350a59031632685f10a9648244b088dd0e3e190c60c8b1d11ae0474062908d08e6072218fc03911d90a0601c89430c9a44d41a38845110e083c33584d11ae60c7c32f8f4108162db4398893282271fe44438d728213499460c40bd92aa00e489a82ab088a133427982810c9a143c2068f41081a210c4228eff0ff219c40f991131de6012c04e8113021202f2140c445099a00e432f8281041e14dc4a38b6d1e821cc4205892e850313cc2668531226a21143fc91131de60f9c05881050a6a14dc4ab88d105021c7c28c8ecb02ce17cc06e8fdd22b2138c65040bd8a6a02f43db87da8a1f14dc47d44f38a6e239a266c5371279111601c9135099a193c206866d111e1ee47a091350c9e19b444787b920c2036c20681e7127a23842f3844507e2037c66b808f12520e8c14e879d120d133601c9135099a0fc4279850f0c9a23ec336839b1fa2179c443888f19ae230c3fc87b908123c740478f7f11fd143e2798039099a44d4326866d110e223c3fc83470f720f9c2a5820f2216140c2f981ae8a0749d446644f38072133449e88f50bce183444787b9246249d449c44cda26a238446c88e707da0e6c2f3864d19ae10248c341f78cba07da254c635139111f62e185bf02d64342234c3df15cd032e22e80cb0a3106be0b3865f035e405a222cf41246223821f2d071078d0e2e2f3894e86af16d48244353a46225321a8c45709ad0d1e3fc88ed12c60c9e78e8942863f254c4a0808511fd0a0647389591e3a24f2124c3f111d90436327866d1002221496189448207040c086848523b504366d8849f1811040e6ce8da30926301a06bc031007606e2021d1df0062010a060c3e5018a004a05fc0bf11d6235408689408073072c201865d007209242a5864511062c142f98a4502523dfc316847d03ca03040b0903b0b82035c23984a90a0606f41c581030779092601c91e108063bdc53b82e5048312dc0bd41ed8a2220020bdc64d0cd6221477f89011f4224da09fcfa1125901fe14e807e811f251449c88f7010b10347a0407b983e1034209892c8073197420181cb0cc600e42a58645110618b477b89d51fda10cc03c84f300f603048d584e916da1a64150808f077e0c541f487a30a2236342a185f108e641e201cc403089211ec0bd82e51dee04fc01c87810ef21df42668513245a02140f685310c1a221477f89010c9e052c20891e303e507b6224847b0a26133408183c3218614446b7834d1b19040e37e874f0f421d32057c0ed1ba633346dd87a10a4a3732042c0ed1dee11ec331860b0a8611146668dcb1b7636848f184ef233223f201cc47b02f6100c1728663027e2e4477b80390cba00041a9860b08fe02141a38b6d1f4a10848b6844d0e7a3f543a083ab109213548d78fef0a1e1e143a98d350dae36c2042c663007211ec0bd840305ca04fc1a9860b000211240768ef70cba1334289835906a20d5c05780850a622404283814b23c502be83b80af1ad6092437e8211176902be20192e7064e077421981030c360c7c23985c8810b000404283c303da1e146cb408584662e4477b86fd010a2bd438e922d1e8a11a412084d5050202ba289c945125612ac47b40afa2362e440578b08810b2e4477b8b650dfa2b0c10880c1023e004c23980850a22433a287cdd91ac636d45138c128957037c484435381da3bdc3318353199a150c3cf85371b7504fe0bd840305ca03b433180390cba04fc279876d0a1e2db43c08fd30e721d0439e85c30b92377c6678d831b86376430584ab0972369c60984ef04ee3bc2288c53512c1143e3b6808f077e3f4c6cb417b807241220b9d053119d05c61d2904e80731974201814502e23bdc2668b6d1f4a05ec0b98739063e00e40ee44cd88f611242669267120114363d78dcd080e0b6460f88f283eb0efc0478d8e82e3100c0b880c702ee13c40fa803985960b2401c8e8283eb031c0fa450b880610ca283c64f20b9141638484f5815a13a2279cfa50a0a023e27a808f09e5))) (q (q (ReplayFast.packedGroup 6 0x16be4ca888f0f7216664c383ef1e36264a222c901007205f41ca863303ee480c3278945081a11122a4c41d1fc1111648e844512890a9646c80b711e1066e15282ec832b0fc40cd8549254a1fdc0ca92c283373bcc1f8854903364a922cbc1f70071164e4af82928b1722144438eff0ff23e8c51a8913145d161e51a8913146d134e3fc84d28b07193c46e44d3946a244c4ed443f8c6648aa16fc03902fb197416f403982fa296c01c817d0f6610fc26984191f8610ec4ce89cf0c9a0fe446e8a6489a705f44f8841301be3d6c2f4899c887f48e4851417d8a6a05f21fec5e90bbe26121bfc5e912d505f60be893685ab183444387f9122623b20bec03902fa160c16a82670c9a151c4428eff1f42134a16ac3fd072a10fc20c865f175607f493a8af705aa186c1bf443f8c1a221477f843e8b0705f401c85cb0c1a221477f8267087f3e84480417d82fa197c01c8df901b60d5e3268547087e2214392835685ab36ec6e98d711afa1d0416a417d872a035401c866301da05f42c1860b0cba106c3d9843f0f56371c64b8cd30b621cec39f84cb097a36e46f18d7b1bba226c60b417d81da1ecc0be8dd28b07198c2f885430b050d5e79f83568b071ecc6e3458193163a1c529446f8c1a221c3fc891308de3a1c51241378ece04dc600457792e6279c74389a885ab0b546e64241848216fa2b4d2e911bd159e32685468abf17a42f385df132d15761f78a468ab70634702423f87fe08fa013c427004d152631a927e8a8f18cc90443438f660d0a1abc53506ad0b161d382c48a770cd45c145398b9a4b32294c39512c9054625781508a4f0a743ce451f883a4b62289c3b30ed9143e1f7862483e310340f8450d874a037c17b8b168a07037c7ad444587de09a201cc03911a611141ca864d1c424144134840b14b513c61f882698bd209a2273c63507e2335a01cc5350071111601c80538a6a29b201cc9371c42255401c80df20c100e602989e112aa014c4b9840b007211144ef40af882602ba268c6330c62266a050c913146a28c2029c05314b6014c4aa8039148e0bdc050444587de133a029c03912aa014c4c586330c9a4824442888f1e7e1ee42228a2d14aa0fbc5b8405380722554268905100a51346319864d2412223c3dc8455130d014e20586330c9a014c90444cf8bd20e948c6447185f22ada22ac40b08a911be4c0891312d9115617b8bc480a7014c44744458cbe2db45d38725088911461f788b2888b036c1ab43e588ae00fa1afc2d506bd0286050899c854f139c153421b84361b14018829287c30a4414b802f01210f6e0bc878104110c7e035831f07b50cae04686fd06550e864d78ed6872b483c01c43559fce0d521bfcf4521c902ee36c80ba86871ca41a1437d98be351c0c58d2286f72f7472f43578c9a484a1a3c7851da10d0e20d8e3686570ee414b431f8e1a2a22186c76313e9096e6b88d7d04b6363a185c65d16d90b962a884fe858f02b492e42c5872a0e7c50642ab842249c478f42a18a96093c1248090849f00c4016858a8493016402e9218848342bc2e04201a07a47dc1bf40118022002c7d78200843f00c48b74213a2e616fa0f6c19117ed05ee0308057052d048e9008dcf0ad23682086c6331339032e253849b1889030626f80df0d0900e601c8954815f037c283408f8cbe059c051407b8cba494201cc039011e0ffc1728039053a023c1ff8363043a13c4163403980f602bc01c9135019501ee0f6871f015e172c01c9135011e0ffc32e810d0c9a03b4335888f0f7205ec289830901fe1e045b6842102461cf403d82110756084c557805b06760df407c80c083db02bc2e584d082f748c4476412382460e8c7da4123878e41c412492a48197172c0bd80b986ae415a03dc30907060dec0a28385075601ec1f240af811e02e485c80af0cba47840658dd3096e03b42a5812f07023d2422e80c0819702e48f0865d015e1c7c04790b901da048c2a5812f07c20e0406580c0824702e48f08039226a090205ec12f183102e6057871f011e02e401c91350cba043407681ed0a960f8420780cb017a11cc81c85bf018205142868123183107b689a847b02f5043632e871f07fe442c21390491f5e017c5e58b41068d02e627583170556374c891847b0bbe2f54227831f183102be05c808f054202bc097854b021a00e489a865d23c203fc3bc877d070203b4162922d049e334c10f8d7925921ca46f3834305b2051447981ed12550b160768cd30cc6150c3cf85371b8d0a8605c84b71ba502e6057808f01720434162854b025e19743bc877d0f420e04916821f25920a8438583430c3a139c93c845702c10436057808f007244d4162854b202e197407f903b028a14440868900858b12dc26840b9815e023c05c854b025e19748f08381058a1df43d0847901da198c2a185111b810b1607f865d025e152c1ff903b0b7e11f47a291730f5e0f741628f0b0676084461342c58a960edc84192df179a245a05ccb3b09a102be0478503015e374c89180b91f4a0c341e18d9b0742133c7da40b9815e374c281854b01720c2c93a82c48617371c6e99123011e11bc32f82c581da05f666985e923c502e62f484be815f023c281854b00720ffc22280b90f021de43d1877d0f4248b4057821f25920a84385862b07d20c2c16280d102fa0d0a162c3ff058a) (ReplayFast.packedGroup 6 0x139c3fc838507460e447798917129a04141eb922f10d914ae1f8840b05ee3c847ce8b2312c217542f385df020a25944ae8c1912c5149e33189990c12374a28dc3ef130d143e38f8b72888b073421380d920ae442c222904888731ecc398843883b71dfc3bd928703b50c4620e8731062213c66ac82ec8393190c0e444d38f661cc43d4842501323fc41ec922120ca0bb225dce0123da44448f58e5b1fbe2e720edc5191d96116c0ed442d819610b2237c00b000e061a228c40507d111161718ffe8197111406582dc888b125425084a3189110fe6e58c11033234020c9ccff19ea064c5fb442d98c23162215c03b08c909966318ed504ca38ba187c30f023a487a210c51912be320a085c5190a3611742728012800b042c00243f5836e16d40e0411182223e82191c3f5064510561848bb887f7046c0958012843b08740094069a4ae01a21c6c2fb074610b2050c4150f661cc4050868885b70b6c421840b05f20e321e7c421030a1eb4917877b0efe1ca4368874e879b474c7d0438d871a10aa1e4cad503090e3e38b92c8855b0ab423a41df9be63e2c3a740698f62036482b8427039a196432080fb239215045a090492216077c2da850500d10e0e7d080df1012143a1abd2d312250cee31d9112860f00047918dcf0f16376216ece951d82127462d42ada5620ab216acc511d16298a156c6e7207a0bba11fc8c1016e231a116c1190c1e4662108c455148d06860218960833710843d782dd0705050e2f483a51b01046620887750285044678084508143481404c83d906da0bb203fc64b259d01e61d58b9a8087010c0508633007201e41f7807f12ca192c2eb866b110e222444787c70f7211545b883a504d20f1c1e683cf05f625343258661084e072c3198937122e1cc4893823909be497c3b987eb01c61e642a2858b033642447e9407f8c660b541f786330c9a09a420689f680f3249c01c86330142010c2fc807900fe100c157893680ff175c325866b111e1ee44428837081601fc13483c91762253203fc40b08e212ec11f891680f317e40508633008600e42eb864b0cd6221477f91670806072c08889e1053a01fc39884251e5a04647c686191aae01e2088c5d70c9619ac4428eff22ce223c3dc888710d620dc205847124a609a41e489d913ce04445d889ea8223100c1d58110808708b40508c3f0c6600e410889650c96175c3358889111e1fd43e387b916e20ab418383a5137e270c33091270ee608ec3cc905b2216412437886a101c605141bb836f17a606846b5804319390c1e116803912ca175c319864b0cd6221c3fc8913124d0ab661f86330b2d084611680a10c6600e4108864b0bae19ac44288871dfe1fe48b389a91226277a116c03901422594156829d084a1cc4176822d060e0abc56c83eb0ee641240a28377071e2532183c63305ab192c2eb866b110a3bfc8b38900855b00e40508965126e102c47686330c9613c2108c9f7032a274a0cfc661084e2cf209ac14f0eea0ab2088c211061216ec19d813513e902864aa80a11ff204440cf92390bae144416a42df829e05344f5419f8142044401c9239075219342a38885110e3bfc3fc819f1f4629aa0cfc9a712262772050c5c50141048608281330242067c0a280a28143044401c82df0142442c06d866106ad0b7e088803905be02863198a710c96175c33588870ff202844e442df822200e418386330c96175c33583fb05be270c8cc89a887f71ecc319864b0bae19ac442886f1dfe0fec39886890ee614d42bb814d147a169406d852b05de0ddc6a743fb8c66175c29a8577040e11bc4df43078c9a18cc21f88870ff2161c4e9411182220c1c9078633007225944a285d7233223e40e684270cc241245cb8ae304fe2b9a057c535015d0c1e08886330072483c1fd840312ca192c2eb866b11121fd44a2893b029e466418388f912a6109c33088c887f717942df439d863e3c52088c955075218cc01c844507f6100c2e385f90c96175c335888511123bfc3fa893b055e100c47c8a3d01b6149c485839d09a6041408884330c8a254a2fcc03912c9171e201829d0bf10fee319803907f6171c2df43fb888a0a741fd85f98e621ecc21b87a914560d922f8c39f1275111622285c5a4722552222c039088a17c42e243e787ce23b22f8c4450b02179631985c78c96175c33588870ff229841f389c88b8b16042dfc9c714be17a429a8e868b031ecc6aa4445888a160429a85d70aed160629a8633040e175c2c089be888b1114326843e888b22144438eff0ff211144f283e7134d111629a864f0bd23e8422242798dca09e22a4c2a30a9116ee18483ab04220cec5dd8a328b2f192c2058268867f0f8c1ec833e8b170c241d58b6317a622022aec91f1226239216ac2d5124d156e0a787750b45134e2eb8f58888b294433489bc85bf221c2c584d2840f104c96840398072267401c839505be15742cb8e21040d0b7e16f803914d9081e1038948832b0fc431a864f081a06543358cd70ab6307a1c4c40d07de09ca183c389060d00e62df84bf072a16fc01c844502fa19342dd45bf8a6a16fa1c7c38f1f6116fe01c81f70b8a16fc1f784cf081225322dfc39520a216fc48e45c582fa25520cdc505033613a2222d275088916fe20484ce888b11144b980390c9e11140be81f7072a12fc2ddc6330cda)) (q (ReplayFast.packedGroup 6 0x2bb411e866b11121f1c4428eff13261e6c563820312f909ae0ca823d002a0c5c03f817d03ee25cc327823f8b5e19aa11ec631134106562f4823f17920c5c03f826b074a06544ea8fc9020a4b1c137823d03ee0dfa137c64f074a2f0c0a592c7081a09a41f78a3b03ee29320cac26b074a08fc20681950c9e0c5c03f8c3f163e335c13989c303ee09d2135cbc912a9096e0a2925a847f0054480423d8c9e18c48808a4b071229a210bc97b212d080e13582771c2a436c632410f884a1e843bc810e83f325ec2bf834083db3c4c44341dd98a20b54745910f2219060e7b090a0826f186c913410f9ab22bfa07ac02f1bdd01e61f183d90093441c5854019831a07b200ac31700fe2d4400c81a1002a16540e6831700fe198c03c8f152216038c07284bf009210044ea8af70b162cc430280f50c3207e40ee87490a86449c11d84d7006e034a024c1a1097e165433180d511a608fc6428c8b0e8e1d242a18c91191e11fc34f85d5191a181425e84b1099615646438c8917c2012413b8a4080f3006400a8595062e01fc03c82890802442c82480e3229e3c245bd81dc80f3198c287831700fe00640d080150b2a108c0e682d1097e198439891270476442c824885f184a2bb4071914f04fe13a43918ff311a62c3c11f86491916324c6448c91021e1d242a186d30af60944647847f11521a7c44b401980320c5c03f807904061984893877f20924b6c1bb836f026e0c4203cc0190c860c5c03f8285002a1654211866313aa143c33091272216412442f8b0f229e043c0718f090c4e09f47b686df047a01e4601809107c20cc414940798c96172c03c888f0f7225541a988ec821f2dd41ec818280f344d43354019862e01fc88580e30846148c0878239075601e45e9821724de0062087c5230752198c00a859504de0c5c03f910b01ca2ef44cf8605021e03d433091270efe41247ab836f04b60c44226847a821f14c429e87490c1a0ab404b8dc9110e36bc60687f904ee124c08745238cc600542ca826f062e01fc88580e5133e181429180f50e62151c6e685211b5d148e0728bbd0c0a0a14168853d0e8e1d243a082ad1b96380c6e68661224e41242bd8aed229e229c8018467113e32348368da08a1f0c5c797807e8a1b0fdc31a81d4844f0eac7a541838786089c0c140f58cc6181407a410f92f2285c50d810f1359085e10b8d7524e112ae3308baa88f7198c48a890c8417152c0e686432286138c105447185d22d7c57c445f847a3c0a1ebc7e7046d0be66768eb90a463b1a118c0670a8d08be15190d4802b0c5c03f896500720d8c00a85cb040e11ea00ac31700fe00e41b1865f08463c1c07181fd10be005400584eb05a20c5c39891270efa1de42da85bd250e372c6e68daf0e6608bc36992c90af6117c11088a71b42357479d8f6f1412083423f8d5104a2025a117c6a70d5236847bc8d5c840f152c64d407f80fe0ea4103422d8c6a25c2103c1c7040e01fc20d87b320fe2df40668595030224dc4b9899302ae3504117891682332b1c0ab8eff110a48348c0860f0cca0462103c1c700fe24dc06683a91202081c31a823113aa08b44e14231840e18c41168a6880ff033449b81c700fe08c417c89730baa12ac31a89d512e10be64b98595133e268431884aa8463265403fc1c7126e03340d083d7081601fc3e881951dfe210c2388917046227544764231840e143428789d080ff0f5c0d085bf13aa16ec03f8887111e1fe43dc847104621c7c4ec82f9135116fe1eb81a1009601fc443888f0ff21ee41188ef713ea043c4d4423184620f5e4f7820707ae12a228dc64b0c62173428d8f9c8a1b104c3e88eff110a210c103853922021154525411391da244c089896287fb49b448942118a6e25720e3cbc90b7e24dc0e380af8c6602ba0e3c5bf07fa071c294821084833d141204211926e3d7c421821087fb071c81a85bf14da02bc49b41c7838e25921bfc63114f1071e49b85bf0b8e0dfc07f83fd0a52071c255850d017a037c7d090611dfe14dc4218455148514367d08eff108611541c1c5df1249071e0e386110c6a270c1c189b887fb408c1bfc52907fa275428684ab1f423bfc421845506fe06544c3450d8c9e18d44b8850d13710ff62eb84ab04c20ff22ebc64f0c6226842868a4a8b8f16fc49b85c713aa12a42eb80bd071612a428145d78a0617a44ca45038826140a2e3c64f1f423bfc4428d7314dd16fe06689008b7718d44d4423188aa277a025c63113e9001620686350c9e177c6b9890909ce307c443804b07221fe400240b387f6070200fc65d0a9602f485c81cb0c8a2b5c56883951a7a18b422b8230800b0fdc8ba80b303aa007c002459782ae0462116c14d0bd208b22c3c6971e2d033606689428aef2f2c8df4547847637dc56c444d8df221fa13ec62704f903367fc80cc84fb190c13e8590819b03344aa43d78c622754537420b88ba116c105435b8baa268a101c16f217d05e62138ba70616080c3c08179089a0eac66442b987de0bdc15c40cd926e03344a142f996ce444a140c5d512c903361eb828106b60e544b2864b11ae06840668ac10892050c17c871f16ca245a140c35b050114ae5e58ff28503414420588d70c9a09a44ea844881bb152c2f9816701ba0a0480b43d7a26a102c47683f10c9a09a446b852b124e14a48c085d5110e) (q (ReplayFast.packedGroup 6 0x33e7f285bb019d04ae20881570b2e183c60f411b8bbe299a087c44912aa03a6327840d20a2335a06ec9650baa112432580dd0cd6221477f8ac7129903767f2804b019f19ac44787b916a627ba047caff01d20bba03cc30902d201241fd403d80f2005401e81c1037e008c398811b084a023c1fd81870546197457f82ed0dda449a047c05f17ad01e601e801503820c240b483fb03a21094151853b01fe259448b85d51969019688386fe809307442a4403d802a01240d380cf0e621094011803d08de01e42ff808f09ee0194614912f0dfe49c45bf406580ca040c48640798046012400a81a7019e00f423784250e62198c30180790dea44bc9388afe819f19741fa912680f3245c032d011170a01940c3824d001644e201ec0150092069c21285cb0046105401e85ff011e01e461490f306321bfa03cc309084a005407f8ceb0c9a2ebc0a28103139a19ac4428eff00f240445c28a0b048a3d5c8938e2d0c4218642c883370d822bf2047c57d03f101e64eb8671142d00f600a80ff0c9a012420a81a70e62172c331860313a219ac44387f9122e01e461484c909861bd41888f57224e3e1430c86230e86145406a803d12c101e600a80ff20222e144bd90b709aa14c429e801501fe259420a8baf04dd012600a81b7024e04bc0958105175e1cc4212808f00920ce483b8aff0546033c03c902901b901e639889d10b96193433588870ff2245c80884c31dfa449c3d486190c461d0c28e81d4809305e400a812f0e62198c03c86030cba01ec89390130efa2f1c087833d00921b0c081895c80f31cc421281e100f21bd457f41e1802a049c097864d02562ebc06e89d10b9619ac44387f9020a1cc4920874d0a7a075611681ab9de623b20bcc731084a0f6419a82ed15fe1b8c06ed011122d023e00a81b7024e04bc4e88105175e1cc421285cb00460c2493181691ffa19341fd866b03a249dc4438f8301b61fe41f581d5139224244d44023a21600540118ae10cc2108c80380e307f603740bc808f010e00bc13b40dd80462b8400a80e307f609ac05986610846401c06e8727010e2bb41678b11047e155479e8783067e1cd206ec02315c2005407183fb04d61984211900701ba2bb486d834124e21d5413a40dd967e0052059c1ab2091008e00a80dd04fe008c200924303c24784093826b232207045768035076e3cf41804023a216005405983b704d6037413f842301c6039457d83fb042e2d545888023044208f42a580d507ca06ba110c66115da08ec11086df21e63db4160422192ca0b541a8866308f624342e981dd1c0e11742a140238662008a10bc0e5002a038c1fd80b3076e09ac06e827f042e023c3bc877d04420a2477e8300851302cc00a8217011e09ac3bc877d0442039407183fb076e2bec06e827f051211e41928b3b18390c9648681dd0efa2d445ba810f0d7e425a144c26b0efa2d4493e80d5007e1164087422188460734196832504422bf210bcb5101ca005407183fb01660edc13580dd04fe2bb479e828921e61d24939821716e90a26135801501ba09fc5768f3d0166039407183fb076e0a24180d09716e90b562ea8c1c851309ac00a80dd016608ec1db897b050b077426b895c8167005406e910b01c60394059427f861205941d6816903f6070407183fa81bb005459f80dc84df08b41d1915104330bec49340dd84d619842118015035a09bc06e919116c21d543c186df08bd037606e808f16c23cf477e821884df005488580e501c60fec3308423035a09bc13bd27116e909d639a878284df09ac00a910b01ca038c1fd8661084606b413782770dbe3db413a4277802a442c2388661084606b45c2891684eb0cfc5ba426f802a442c238826b0846023c3bc877d04421cac278426b8cc2449a047d0b9011d08fe5aa82cf00260204945423d96aa17cc103808e845b15744a841958bbe2442086cba508f501fe4739113129d00e691f8015862e01fc01c810d073a043401c83950a5206541ff831700fe0a7400a8181084a1cc491082c323de0c7c25f8f2d0e2e060c4188263236e1bb43a38001040734c42d08dac821b005401c8317021a01fa0cac039002a0c5c03f81a1021b1c7c1614039832a06841168195034200e4086864d0cd6221c3fc89d5040508b62ea823e840726744c3891312e100e60ca803903420c5c03f873109a200544cf822d040608f44ca890901b6497c11f840d1342261c4bf82fb0a3508fe01c89a2847b080c0ca803903421934268899f047d080e0ca80390342267c101422d834225ca0cac22d032a0d6c11e822d0b960c5c03f854b081e1cc432e8f8d0ef21df49648d590e2908f6116831700fe267c2af853d0e6219747c687790efa4a1c399874d0df24b22116c26b0c9e08f40ca8bc913aa08b4335888f0f720c5c03f873104de08b44c3899512e20fdc2068909071a036c92f897e84df193c0ca89d5045a19ac44387f9110a3bfc18b807f13262b1c1378105134609ce39886430cba3e343bc877d250e1ccc964876708b63d0a137c9870a1a25c2135c195002a25ca121caed21e508f60ca823d04d60c5c03f80150c9a19ac4b98203132a242406d840d111e1ee4398859924be09bc7e48c2d1662090c177426f847a30fc25a897e8407005418b807f0c9a25cc331860507f241fc1d484370f660c041c286890ee6) (ReplayFast.packedGroup 6 0x2414801810b0a322b840308592814f190c0e6816502c60574083810b16ba029a086c5310c86109c33080b3221606b47d78bcb2006042c28c806102f6257c0864119884e0734002812a821f04640878157800a10140ab904882c330947f382a882af109c0e6812b86e62daa08cc10f000a101401e84270232046c82441278c8616342c7854f08ba028a08dc1cd02ca058c1b98aed07d240041518f4d05d60b3a08cc00512ca043c89a864b007a172c885866701c603944428f4d10de4124089c7730c8605140b282cf0b462bb422e854520021642087d13512ca192c01e86430cc2073482b8ad9021e1cb439487390e8223b403b81c50baa11d45d986671d5a3b14443859f0fd613743168ba90a9a116c34d410f95b21c9482b9135007a172c885866701b609ac4428bcb0e721d0479f90031d96137429741078c8618b427281c8810302042f9854b0cbe059c2e08643035e018c075844f0a7a2c0a040c5f30a96197c0b385c108463e9c0d7806301c60202074c635127e24ec05b926b0675033e29b894680ef17fc03b40819e9a300a025c6110c260fca01ec963009602048f089652092051488580db0c9618c401e8960810341240ae84270cc22e5c8f081cd0c8e0b8458a80c9046218b4876875b034e068c82b8ad90e821cf426c84468097258c04088ed019e012c06ecf1d0ff2221c2ef80dc819f033c47640dd84a6041a067c3f1018a3c743fd87f9106a21141cd842f07960c8a062c005128502f600289c08103259429c88870ff2001419388ec8097001449a893a807b173429a84df0cce221479f886f0a5e2d6c3e240239ab21c2a00dc037169d0016025803d01020c5c00280cd003616ec0e389372302223c3dc802281030c5c00280cd13be006e18b8005038e175400d403d8faa005200dc01500961f5405e801b000a24dc25482610079006e18b8005038e175418b8015009626ac00281c70b2a02f431a91ad0035012e18b8005038e192c2ca80cd126e03144f9804b010219aa062c317002a033c00281c7018a02f2067cb4d13a103162ca8280817b00142818936811f115441182b88103223c3dc89df004711544f7801f975e0052002c023000a240200dc9c30232274a002c0150036007c047800512ca00e62ea812b12990016002801f15ae005400d83b70be6291406e803701a63fcc067401f8036001401c80811dfe007c4b29135110a460200fc039000a006c0408eff108643e400a801f017a18d406240bd802a006c00f80050072020477f8885108619bc327812f0cda09cc259923109e5020600a840d076e193c097867103e6051406d90bf036e021c04080cf002500e605e80150036193c0028039095219bc1c5866a817b006c3278015110a3bfc0748965158e02f401c8944817b0edc05e40e9910a3bfc00d80150c9e001485c85f3076e04bc0dd8f0b028a05ac04381ef0026036c067c2a323dd02f6184841d0472394c0b48379051e004c0a282a31e6607ba002c023000a2402047c3b708020c24729804902d22d8c00940058892023c140808f000a259400a80e9017a103409380cf129902f620681570502307a047c449096e005400d801f011e03a41f7864f0cd6092c4a6408f800a043c4b280bd0c9e0054093808f0cd6221477f8ac701d210340678a3a821f02f400a8005024e100400d83b7021e19741c191271212246406d83e323dd043e00d8417147d037685c812708020f4432381e5018603240b080dc81d3006c20b895481bb02040de40bd8c62292a047c5d50665007e20e80bc800b001400f8005002a48fc51f840d13723cd432789d10706242460f8cd70746036c0a283850722281c7a58a3a800b008c00289a9000a12dc4e8802313ea005491f89ef0c9a19ac442888f10de1ee400a923113d603fc1d689f7011e27641d19268800b12dc4e880050c9e19ac44787b9110a3bfc00a923f13920fbc3b889090ce20bec06d81451362089c78d89c2819f00541d68309183e3d6c0a280db227e47bc1ec8918800b274425b89630c9e19ac44787b9110a21bc00a801b000a48fc4aa4005802a0edc0c480052462023c4a640bd8472421a047c3090a3e096c440403d8c6a26e200fc02313bd006e00d803912a9006e01e89d5004600f4047801f081a193c828801b002a0e0c59d819508920bec7cf843110863bfc0f980db050242e40418c2d0a21007e00a90730baa179c4b2801f11f5023e01e80dd13aa1124047403d8036005401e85cb01ba0a0485c80cf025e152c0748207017a024c32e838081d344d461f80e90a223e7a074c219122d033e206864f226a30fc47683831676044c0418961032a0bec2188843108a3bfc3fc81f32226036c058822e807b44d401e808f81d20e8c48b403d8852008c7f288ef07460f1c425864d1961006e00a803d075a0ed41c280230036172c04781271e22408c4ea81b90c5e051483980cf0236014c40040cf8c9e07c41f78382811f037400d8015007a0ed41c289550c9e172c61f90f903e221140a287f9037204140d5401b819e005401e83ad0046043c09785f30a9606e40b584250cba1cc4893801b0efa023a087c0dd002a00f41da8385021d03760118900819f005401e83b5075a0e14011828112ca192c48b80dd13aa033c0bc84a90cd6221477f8ac7128905e63258c3f081a07c427381571385))))) (q (q (q (ReplayFast.packedGroup 6 0x209441b8211026a0aec4a6892705ee0a6c1f9830300f2066c067816f02ea032458e407985ee1dcc0ed88b701620c6c0474077814e00444b29223120101060088189003e004c18b85e9008214a44b284050cba01dc213904924ea11140fa85b515b209ac067874116821084493407781420042020c0110fe223b2008c01111ae01dc02082f3226a01dc020839504d608ec3b982f312ca1754053839b07da4604055888908121f1c2e7879b0de201e4288866111da25344b0896302ca442c04084df0146036c071886708da257404185ff06a101e603b8041053a029c1cd839512ca460439a85d504d61dcc44487c70f321d842e788870ff20fb4055840905e61984476894d12c645c40eb816501021dec08280b10146112c12c404180ee109c330831700f222442018041033e2d0406782ca80f344d41ca8965014e0fb4042893680ef029c1ca89650196040c31980771dee258203bc3ed0b7601dc03c4103872a25941f680ab081a2402065c0cb0c6644d42248b0512c1032e1f680ab010a10344f040a7803e2552008c01111ad0286480858311d9007e91c801e80f714c429e89990c19007e00f87b300f602844768b5111ae033432688dc81433554008407b81961ecc398920f002201ec20d8ff1014202646c385271bce0f64053909908fe0bb464b86fd04f637745148d668197032c49b87b301da334c06f88f481bb0f0404c40cb8f6603b40658cd323c6193448088dd01be237a065d20f0021031606f8936808307342018b97024a01041aa40bd873204447d0892710063bdc3fc83e6812b192c2f086310ec643043ec4085881602aa03fc167037101e6327840d0736410a03bc29d01b647ba021c3ad00f100fe2ee855a807b195431c40398b96032a015c4eb0085004e0c481a08023249c01e80dd0022025401c80130bfe001401f89650a96106c3d9817d045219743bb824106860cac37c825f0056245a01fc5d500fe258201cc011012a0fdc31a800501ba004c01e89ab00ee1c6c01c8105010a047409685ff0baa25942a58bd520020d8494d865d020d00e62ff8adb180615343b5401392ba004405e8635007a004c1dc803f126e05f421c8965047200e205ec03d01ba26ac4764013812a03740028013002200f431a864f0bce19ac44387f922ea1ecc1368d86812b00f4925803d01ba26ac00280950f66134c4d889bf040a031204ac03d01ba26ac05e4013a01a47c44af8223044a444412f8013000e1a3c5394011807a004400287b323fa134c04a40dd807a00143b68fd301b903a60748dfb056a2ae2074ce1322c6394206ec7b31bd502564ec809513c2031617a84ba810b193c0f6866a80ff193c31983fc807b2554002803d00fe250c042884b1082159a055c64b015500f601e896081571754947409593ce08144ec403d92aa00f43238005018a04a404a865d25ba2d1460c85f30a9629140f2836907aa11f43d74095818a01fc01e80ab12ca175430680950421031603f80ab096e193c224866a81571034002888f0f723d044a140a787aa3d42040c15f061d00f6040803d00a6193447286350cda221c3fc822c807b020447680110156193c31a80a7007a144433640ab8c6a1934621926b218d029e002891b127e14d4074408192aa23b403f80c501021034327839b1e82139c42285e70baa1fe44ae810912c9020606e896280ff0044480403f8826037c29b8506807b10341e940358282073c8024013807e47b40814011800a004449a8b3f2216004c0668bcb0f66415c4ad8aed0eaa08ac3d9904920ea069480740139e5e00462138661007a004c6788013006a109c330803d039a001403f910b02ce3dfc2a585c1002208240318fe701d602ac228407f810214440028405002600d48858faf17962cfc2138661039a2c4c0b0905715b21d0439e82e307d20c54349822b1cde401c14983bc8027020428891e10cc2449c88580e5007a038c7a68005006a01fc05380e50a8e038c7a681c1021649cc26c84570dfa0b3c009830f0779042e5a88661224e1d241a882cf00262d24187831307c609d2053cb3f23222bb401890010b1d01fe33180810a86259401a85d51b7500d6040803d221600d4295925901021444040803d0bfe00d4059910b02ae198c2a18661039a415c56c873d239a14144ae8f7d087900d601e85f30cc2109c0d6910b016602040e6826b01c601fc92c86451122464421a803515da13a47df86df0dda0a545d2891680ff02042888081214600f42f989650c96172c33388870ff222144378081214600f413587730be6259432585ff0b9641240a285a508da074c03f4081810241240ae8661084e2e5c01e81cd014e041c2a687b312b5029e0409049007a190c2138661039a069c0538b15168218b42bc854d0ada43a44ad874716ad029e7978081807a1984213810b014e0204885410ba4b20b845a040cf89da415a053c427007a07340028405021e14c405380cf023207ec7d78bcb02c2400c0ed40cf800a00f408780a70a62101432184270cc2033c08d81fb01c603947a6812706d2219472a9290819f001401e810f014e25942e5910b0bfe038c0728f4d2092133432581650226033c43987b9041e14dc4a740a7821e14c4002840512ca00f432184270cc2415c56c826b0e5a1ca439c873d00ee11d42ea810d014e07ec6a18faf1796) (ReplayFast.packedGroup 6 0x30f200dc04d0dc206ac1a28c330d6a2fc400889650a4a30ec39e87371abe006a026d18522be1cfc3a28be317e230ec61c8ff70f960132075c28304a206bc07780eb0e92386a075c251050603bc0e381af028203ac3a48e3881d7354c37086b50e7a1d243a18e4b1c921c0435480eb006e1194275916b19b239e402640eb9aa632ac075834519b103be0e381af0282354c71f8e4d1c3e46148af873f0e8a32bc66f80eb80ea1f3c3e68f6f01de3fdc0268e5c814b029476f836301d507be32b8bd083db1a3c457412b825646ea0f2c00708cd07566e38dab0366064c0ea8ddc83c33f4c05f876d1a0507763208013242a25920ead18b1b71074625692148247158409141a984f21eb2047c1dd1b6237240ca8da28097074400881a9036a075487081db0d06259429f804b0cb2074c31e929903ba023c879873f248e2bb20eec1dd034a07046ce41dd9b5e065c6d041db8f6200420eac1d1002206a40da81d503a5075e90a81d58c3612b48fb91ba83a7196492a41d1802206d47fd41cf8062118c0e4c63d1965049e30e8126811f023c69a407180e225720e3c49d12b9071624f895c8383126c4ae41bd8a6625720dbc49912b906ce24b895c80df01bc4ae41af894625720d6c5db12b906ae2ec895c834f12444ae41a5891e25720d0c48d12b9067e245895c833712244ae4199890e25720cbc48512b90656241895c832712044ae418f894e25720b8c4a512b904ce250895c815f17dc0574079826601e2087c4c302e10136026810e812b1ad404a41878f6249220bec0c5120105ee24a895c82f340e42a5821282eb178c4ae404b8096390a0b9c2b30d520b4c17e882d1056227c0778d2e82e3235c2fe8f8a8207195c081416f874a17c2051c1b9014505ae3b78478807300e426d895c82d33dc48cb84fb17a10596236895c8233108c7b08119055a0d145464163a4ae00420b0cca902c232641598cb882c30ac415a8e0c82bf0b9494340db81b60e9c1d183931321036e06d897482bb05c40b9407380e62572066c4d5019a25720abc1dd12b90516221895c828702b41a741418bd62572034d07700d104d63d88659079d04b638f80a080d304b477580691ddd04b609687850f223b8a096ceed0f0e3b6a034c78b1dc1005600a806880371184233801b10c104ae30d91a2825338ec66a80e913763942067c2a511f9028e06788d6803333e400c80a2824f188c33f403d89be00f2092c46523aa118a090c6411e5210cc5c3805703fd04762fb81b8823702b42b841199ec211e2089c13d0ae247fa085c10b0365043e36a90b4821b1abc106410b99f600ec7824109816e2492083c6f70da1040e869867e800b158c00240e59a9a31a40c58d2881c712e487040dd8c3644aa06dc3a509c10336066843d1742475a069cd371822062c68040cf8326033c0c581991a65033e606818f17f9033621e80cd0932120462940cd9892123474640cba026437c92440bd8c3a43d2057c4ad0cf9019e8af81fb212a019c8688ad881573e4c06e40a78c023fea051ccf917fa065c67a40a18a7e1d3a04dca390fe6413204ac4c71f81001624d884f10ea0012047cdc90b3636c2002c0050bd902167e980bf1a55020e38e8214809f1964341804f0d0102063d88fa480f717d432b80f680f3196c7ed8aa7248901de1ea911680ab190455840538f621112025c56524c20002024c30d13cd010e02183a1135e39f43c78ee880871d8443c89af1db21e5473f40418152034a01fc509236500e62168039007e0b7424c8e9a807f129474940258022004c4b285f70049004e008924f002500ae87381fd07aa2bda00fc6410cb63ca41738432802b41248858025004e069c0528f28802700443208595246e1ec482a856b12c215042fe815512ba258c15f8fd30eda11b42218e8e8023259c002c011005600141ff839500260abc06640138056001400f80150a52192c1ca83ff007e10943988b4305861cbc14e8f2d00261c7c38b8d5724422bc418f90b710660dc40c380db04c61bb429d8747224e18640f290a30aca000433588851dfe080c6218acd00a500fe015803f000a3bdc49b8901005644d4002852923023d7c442403f926e24040578960805700444a1401387fe0eb40248043061235a40b4821c80230c5c0088013008217a41cf803f0056029c025826b03ee1dcc4a683050812083c4218847106e1f1c1ae8799028a1d840fd80e501c63f4c2a5820b0135012e1ca804b0c9a249c49b844905ee050a025c39507b625341828409041e21141f6864d04d2249c0258936805700fc32e80a700220e7c2f48013031200ac18b801f00ee0b440fb83bf03ea1cc48938d950efa1de42d892871b161ccc6c986d30d3615ec380869d00a901de0098937017a240201fc01112ca02544b1807700220624009804100f209ac3b989650cc2029c1cf8acb0102483403d8211124e00fc1078397129a245c3bd877f250e2b3a01fc5e90312004c4b2864b0cc2198c1358773010219ac307807b1086211c43787f50f8e00fc0908799129a1d843bd877f04fa4a1c59040818c9617a40098647039606243318885111221bc3fa87c702421e643b0827d0c5a15142a785a3028a049c05186090a7a114a03cc077014e00440208965012a258c49b866107da0e7c2f48013081602147a084cf0c22184c42188450a62)) (q (ReplayFast.packedGroup 6 0x37604a82b31b621e5c04a80f9056600c475a80f71a36068c72280dd0982213415a40f7849603e415980951d6a00c40258105168e03dc10f82b58f263ada159c03100ba12bc04942af801200340494195855e06540e08d1c855f345c0d28d14855b278c4fa89ed13d20e1c4d242a98a960a3a152ce2504ba3132151cced19e61e44677429d81f20a6e0ed81ea8393092c2b94043915e47dc02140dfa47a152c0d181c88023037c00840c18182004214ad09b002100ae0158010802b0054008405380a60042040c0810021047608e801080f701ec00841dd83ba00420ebc1d70021029e0538010825704ac00841d183a200420f8c1f10021074e0e980108393072400841cf839e0042147cd3f002107be0f7801081df03bc008407d80fa0042087c10f0021049e09380108207040c0084187830e0042096c12d002104d609a8010824b0494008410b82160042089c1130021048609080108197032c0084289a4660042140cd61002102f605e801081bb037400840a18142004202ac0550021013e0278010803f007c008427f857e004213ecfad002109ee924801082ab05540084115822a004207bc0f70021009e0138010805300a4008427996d2004213bd2ad002109d694f801084e7357c008426fa58a0042136d1c9002109ae67d801083b307640084269a38600420c2c1850021098e487801084c34154008425fa46e004212dd1fb00210966794801084a7406400841ff83fe0042126cf990021092e32b8010848b19cc00842418bde0042118c5fd002108b62fd8010842317d4008420f8c7a0042104c6010021080e32d801084031ed400841f98a7e00420f5c6830021079e3408010837319fc00841ad8cf600420c1c679002105b633a801082bb190400841598c7e00420abc1571c76071461a4157831e0704617413f8cb2004207fc6e1207a0d1417740b78d1e119a058c961124e02c417d80b711c903c68e780108157106c05540d79cee001c87b40af8346082201acf910b5500960088fa5015e05b432b85f70cee035c078820102b248648dd802d01fe189c012803481af3e9405786770bee05b40df83ad0e9200947bf813f0bee06e432b91bb02ae189c06b8034827f17dc0b681b9037e0eb40128f7f205e434418541399d3e3adc0cb8ed68223063c0e38ea481f707e463240f98bee0042078c3b1009502be0b68781015e004206fd207238503060d6817512ca195c8fd91a511d502c648180b711b500f60b180110f6202c40ee88d7002203e420680f1126e004429f896101be201441c80f90312004405892390cb21ec4298803d01821c943b9924702ba25340a5835f03d503e62e280b081e31f445958fa112ca020449540b18272255449b80110cb21ec407887250f4e491c3d6853f12c203e43b981e7040e14c4476817d129a3e841f882db1006201c48b87f90f920cec07d80b112ca020c1c7807681f7194c06f84df041d03e609c80110a7e03ec07c893681f704fc7e7822c81f330fc07c89b911c60e4408840f986ae0f3448e40f183ce0044076853f0f62081c07d808102aa25940c180f901e1060e298803d126d03ee29880110a7e03ec09c8937002214c429f803d12a224c44a48fa107e2474a09cd20f0a62004429f8f990e4a07644b0803d0ad103ee474803d11bd03e606f893081e3059467240c9a07a3dc40ab40c39cda08447334015a46e005203dc60111ad01e61018ea10482319202bc011004a060c32380570866218c8f480c30271015e0c1865b07aa07fc5cb80570192058c7d74057830614fc200818321da0f5432d81fd01f201e40ff83d900ae191c13380fb01e249d403d83bb01b608c20c1c015002100ae320865b005501e6738857500f103c628c85170e862c540c180cc80af015c02c80f117123ca202bc65b21ce07f402b83d5171d080e10181a7038e3a42120c1991d7108fe2d68474825316dc905401b803604a4656423d836e304211dc42b0b0a08663478219001a11e211ccdcb1822063c0e381a71baa36949518db2846b301c0d98c0e846330146c681b71b1108be6208e67036e39d2115c1b71b4505860b081938456064c0d08c4c8457315c0db8e9082c3317c0b08d9e84533b240db8c66844f06cc0e28c5c844b3f6403a4223982e36ac0cc8db8844308746318c4b0382319a10ec21d1d3a063c751421d838a071c76a42198d22116c27441a983521eaa0f9c1f31815085e76d81711d8d05ee0bd8ea11d8e06dc632417b82f63a640d78c4c82f705ec0e38c5e83eb303c0fa8c0c842b36ac6e381931b71084e6d58ddd0366371a034cf6500d211e2108c1991881083e0b2852c841708c411a854682c3066475940e981d2069c0b042099f663bea103c541002108168af873f05dd07de0ba81f68407301c0ca8c5683f331a40e08c4c83ef051462341f58382301a021d0770085000600092d50f1e1e346e4401380262592026c0a9009907ce6de81c51b3d07c61e48729248d050e6d38db5032e37620a0c3b7009503be31e854b2432050c31640eb811e00ec178404d89fa13a200dc01b01d60a3402640eb809a012c04b404d809a06bc0d38e410e92391a026cc310336013200dc6e1003641a445780eb035e071c71c87491c7d03ae617817b009b0134619401b9aa60944146828301d6308c00d8c2f02f630cc146804d8e92) (ReplayFast.packedGroup 6 0x97c08d81d4816f076c0b04041841203e40c4918b03e6010411a409f989a05c4752409d965a2c940cb81c5164e038c543408d811a02745e081c7172902760c781c51725023654c8a9703822a4203ac607007700ec118822d012e023403a822d04820552046c13f048208b410781db04c21cfc0c39247048501d607580cc808307cc0b8822a8077076c01d4037841e072c83d850b0c5a00dc020403b846208b404b824112ca01d446b803b038605946044075811a091459c92c080e301d40888071034231a203acecd1d66471c62f4071833e044201dc073122d005e00b803b182206846df4017802e36ca037c25f021d00fe01d8017007e315462e819f18cd00fe01f817103423aea01fcec9238e3ac2001c1f901f208c401f8002807707e411c81831bc500860b682450c5a03dc971869308c1005e00b84410042088401d818318de07140c18ee68077008400b82270451008600b8021047a36fa010c749002e00848c5825b0dc20d1481e81f90e7e2584102814506f624ca010d18b04b6092c2ca91731eca40f4370801703d6079c809826302ba37846fe8c6f036e38a46a28d2106b2026c12882570dfe1adc6ad401780de008401d903d1b4a01d4719801704ba396200bd03d1c662cbc038818909ee404c6a58de106b2014440d881f1ede407404e85950496169c120904d0a02465c6938cc31c2e272c00b869d0d1e083423c83170691027603890131bc240f471984f71a960144410902d02ae15fc51c8d2680e340f47198159165e3b540d78ec909f601c46f0809d23ce25942ce8d4a813b2cbc2ca824b0c5a16e46a5835900a2207c80e904d0f0e349c8718ee480eb36940378b2f23163d94003910303de13ec129406f965e3694023c1c3049602740928009000e11e4953868f08c215cc08540458f9602d201dc0211896319c35a86e10076027c232403b82b21b8435a8b2f23163d941a2824b000e2fcc233824103de13ec62e81ad0e7a14946354021965e1bc401d8c4b0042318c0998c5d008a31b48718bfb00ea056427d8071207a3784615806f0b2a092c0b4862d008e16e40f18bfe80eb1afc12384650012001c0e192a7039101c60ac84fb025101be4b291e70b3a2ffa022c0210f22318a010c0450b6600848c480d3022d00860228241232e308435285b317fe16c46f085a704961bc4597850117da40f40108c2b008e014440d8f6f041a0c5c3c28c6d208a05aa022c1570afa0664636403b82e2050401d804500de070c597814902ae15fc690818b09ee3512037c03b02e22cbc2d9806f029236fa037d18901a501160a0818f007601bc03881711d8601141258b2f00ea10fc04ec23b1f2d01d60c7817103f23b0a022c96f1c5e1b3c8f381c32562437c6a4850919d23b7465f82d9013a038201dc171031e1bc40228ec3007625bc132896f1c5e479c90581c3256235246f0850919d201441128cbe8077063c0b880451d862cbc12581691c2609c401d820f0a9618b427d821908ca002400392a6807705fc81e8e2f007e32fc1258595165e056427d862d0b6e16e46f08d4906b2014440f8821203a40b482680751a4a33a401d80b7068901160b88b2f022e05240c4819b0b2a09042d885b3232e37846a28d5b105240f402286a504e238a41ac80511036207c7b7901d041a41340ad83171a4203cc94e419b965e045c0a481570afa3b3c0ccd0131589055e23b815708e9062607c823104c611dc0abc68f03c9045e46b823101f2045a0a4c16d048a13ec07b862d0b4e051e23b8475001e423a0a0c1710de2087474b81831d4d046e262929882233af40b88c56820304040888c570336317a088c1af034e3aca080cec718ca068475c40fb841e05648d940e181c2051c0a483d681c31f043dd88210fca08dc0a580e081ef083c1228fcc8017118c057400388c2118c34986910016155c00140eb830602ba072c24b041e3dda001c24502da002400384e90005010e0fa8043038a063c6d040df81f6044476d81c51d4102be0578ebd1d22071462b40dd8c520372057c0af032e471c62640dd8ade0402057cc6903323a92046c231045a09cc027408980da0df40b880e4810f153c303406384b2046c0f44059839a07ec0fe80632562108c86591928087010c0fa404b82ae38f472781c7186d010e6e481c71b4500960de89608047092c10782a08003092c07c827d00460004046808701f2119423181ed01bd008e0118001011a00948fb80f900860504025876d060d010e07c804b011a010a025c08d01f2092c2a5828f03460d2a012c0230002023407c808e80470a743a490a91b71001634d872b0045000607c800500020a6a002c0f90496016402e8e450c36076c0dc400181ba02bc02580f9031203dc044802d04f206ec00080051a1e343468890a90382344a002c595004a1bc410f85bd000a398c3c58e64800b00146c74025804a16f473080eb1cd100966c890a90e92040a000c0f9009603dc01681bb004a16f48548000804b012c0168279005e037405780f91b3a00947058d0b01d7158c01e89f4804b00b467e80f901ba02bc044802501d626d46ce8d6d1b5e09542b1891081d7012c04480f901d5087e7308e691cd6001468740f7840e024a057c24b01f2083c129854b0492093c14780af0125037612580f901ba094c124911481bb0374159804b1b15))) (q (q (ReplayFast.packedGroup 6 0x43840e18042802300140118203039a07e41038009005e16e40bb9095002211e40ff8695004d00be0118203039a081c00081fb206e3e540ce8577179603bc2e180fd014500460048207004607340fc8005040616e40bb909508f21a54008802789ea0a54072806880230024103802302ee11e434a85b9039a07e402392750032001401b800122120f7c013820f00220aa412d80e504d6012c3a3804d0b0e4b9c01982cb1c220a640584027804644241ee820708f207340fc8047207a00640028037000241dc021809706ea0f8407a83be8013008c00c800503f2081c017803908c600240134039841e074a017c207011d0066011873f0e920362005c023040e019a002c0232216001439d802303060362002c03702da008c1018207039a00e43168019000a000401e802f03061d2c0059037157e2c4417485ab01ba086a005c207030600dc01c80050e964734000816d0046080c0e6862d03f215dc5e5800b0ada02ba00cc001040e00f401780230406235c04b8018800b0004103816d0046080c0e6862d007a00bc46b873f0e8a010400280198076181c7eb9275206e0f0c5e5813b00310016000803d04061bdc37d8005020e1c2c1538468807b154401e40058406073400080048083080c0e68001012e15dc37b86fb000b40dc00285ab007b153430340398046442c0568026806f008c10181f9040e080404c84ab083210ec1ec8039006e02b427a850515ce49743488695249a1d2c14186fe8073258420c820108760f647c9858101aa12ac04c8203039a000446b81b9024e186c1078113017e00f45e581190072025c0e7828d0a263f4c0ca813880732fe45ef8175007100f64b088d7237e118c5fc8bdf03ee00e608480c0806f008c20c826904060734103800102da16ac3038b0f075e00ea019cbeb17d206940e08be7008e2f92017c553010d00a60fc820704fe09148c4856d006d008e01e8900803705944b240118482008a006c07311dd000e1038001005e00440018039077e0f14006870d00d604d400d8163057a00ca006c0010006004410381db001a0a0401c83bf078a1bf4017813f03e2058c076801b06da1af4149870711ae0dbc35c813512ca00a47e98927008205f466e4041a0d60ac40a68c7e807300340b181db0006004400088d702de03b40be8ce0801b00bc00a80030022003438e840500a500360ed813f04ee412400080d90e5207c4964800c800700bc0ed813f0052081c00182110072036413b842704161cdc856804103e21aec35e80cd00920d041b790468093109c00a8001005a3ea482340418092076c017803904ee0364394800304222bb4020404983b604fc01c80030422109c0e683ff03520a7c013403984be000c10889650092076c103800111ae00e409a818105be34ea01cc001000608444b2816300921bf42e5802f03b604fc0148077207e429401c818501e22ed42038df1070a041446b9015120100e60ed813f0052000446b8003042225940088773120200e44b140778006084401786bd03b604fc0f88969214a3fd43c181868093058c008802f03b604fc00080490e3a07c406d8b6e809324146c3404184be1c8a008c1db027e00a4017826f215a48e420d824d040e00040f5828104be487483a8f9300f625947fa813d15da0dbc0088fd3017e33dc480402f8082076c09f86f903e2012406c82770e524b24017404983b604fc02086f903e21bf40008049070a036c46b8ba3058901260ed813f00821be40f8800100ee060437e804900fe0f0c696407f83b604fc02086f903e2000437e80aa80ef076c10382808093076c103828112ca01040ed813f0df207c400082df11ad01060ed82070e9d00e60a686530ba221cc405916712a900ce1d58365080a0574130402f80024124006cae3004d000e103829a8003029c001800102aa00044b281ab0019006e0ed8184801b05940ed8eb88003092c07c827d0002029c006824701f23e2c0ed92991f2e006c231816301ce05f4151401b81f201fa006c1db04b5000600081db014e003407c80de802700cc0524001801a03e4053800108d6023a006c29d001a029c07c8749002642a40eb810302ce068c77e803d024627d2009c0f9014e0a743a4807901f2029c14e874903ba1cfc3a281f9001a40f48af8f6722e603fc06881d1023a06fc4ff902f076a0edc16489050035003607c82a9025e083c2a58589014e092c006832102f1003607c80a7001a0aa491e92810509003607c82a9025e083c2a585890b0e029c12588af08f2023401c800d08e607e480081530b6d000e0098209046203e40018263031211dc8c5814700821a54006809d048a05b40fc91f28007076c01782090462000c12f81de805f004c10480b703060824111801381f2004c1048231036a06c483a80d3030609140fc811b005e00f4059827b0f5a491c4fa83dd07aa25dc48c8049055a05146d3402f81a61cec0fc82090e7e02a407c80e30462046c0b68245030606d40d88013007a02cc39480cf059201dc18f802f01e2024c04182ab1e7a01240a14093855e024c274800f05ad033e0fc80cf03b102a607c80d3046207e40b68245030606d400980d51ed63d74054831f0c5a155c3ad875701c21cfc3c440e181a609140b681f901f2004c06a831f1eba02a43168f6b04621d6c0c187a681a7076c07c82090462) (ReplayFast.packedGroup 5 0xdf403740138046006c125827302be004c2e4400f8002235c015816120263b4c8c58273207a38ac7b28e99003a000469d807303220df4028822f0692206c8bd83171ede04346ad4007805634ec013800702c20004370823f036e2e7c0de903d1eca462c80983451c4a003c2ca82730b4e3aac67183590a4a3aa439b80171c7e0a9404d81731a3238246fe834922f6205c0ae8401065208cc0329283020d001e0158d3b034222ac000825f000d00b611f81e6800f43dc7c588d7000e09cc0c58e771a3d009e0db802b0002027c01388d723120222013c1b7013e01c40158d3b01962f3c038824b04e616c42d38501232e3bb427f8cc51c3240f4013803e80570014014c10102f600a4015802d1d9a06bc634402d831e04cc62f402b820205ec014821718c900a68c5824b04e606b40ac8f8a804f38d435482b70175008e7b2918b000e09cc88140219f1609cc06b401f808a416200cc00303b6013a00ad2a5081a2ca2009d119026d0046000807480170564144400983d600160118427004607e48848011058e002401181830032081c10181fd09ee07e4002806d039a002a008c019040e0024011820303fa13dc884818303f2001403681cd0e961414005c021015d00260fc80050016081c011800903b6080c03681b901be083c0e68f71008e03ec1668df301d2249a005c20703f2008c002820300da1d2400581b9041e3e2c03c40098046080c0048001039a00440dc81270226083c0f040118046081c00081f911ae0014039806d04021d240098011122d004e00a83c480130014036802303f2081c000805704ce0024009826d0e92004400ac015077d004e004802304ce0574103800103f2235c002806d030600a40b78013003e009c1ec8af68027099c0fd910909ee107c00940278012008c1338207000207e446b800502de00a40c1805700da007c01584f7004e030c0578bcb077e1cfc17f4027804607e4103800500da000446b8009030600a4133816f003e00ac10181cd1fe600b412c401f84ce05741018001022a01f402c8013877e030a004c02302ba080c0fc82070002275402a811f026222d400f860706c6009c5a081fb00560f7c00980610011007e200802300aa04c408f805702ba080c0fc826d003e1d1c57b836709f100560088203083e49d40fe91e706d60a147b88292800b008c00a80048013008c02b8001040e002427c874515e500b60ae805f256e018c45c402782ba07340638034803f008c884841f160e007c00082070012099c02b81f904da1d2400883bf20620cbc942828480230a640648296801304840169281237e07ea002c00503f2081c00c80110012)) (q (ReplayFast.packedGroup 4 0x3b446ad8e4d003b01144db40179dd633bc71a8e191a52396c05a86db2295002600380310122016c04b8013000a002413980950521002600b80070062024402d91bf02a2004c002800f1a761c1c00490330682259400e814f003e059468f401f831a39b4742801f1c45007600d8d1f1cda0c744654017800e00c48df81510026001400b88ab02560be40d58964802f001c048805b0522025a009c007232e3dc400b80130afe09d200bc001050e025a009c005232e09cc0038ab31ee200c469d8001012e0544145801b014204b468f8e6d1c4e40240c6834d218a2332007c2510002025a003c0050056001c3788071001e007462f81b3189a1bc40388001002e181c2d88c7508f24114009401d838a05c474c90131da61e140458ed0802f09cc23a400f800e1bc4038802b0dd6005c0e281711d323b4c0078346802f1bc403886eb18be31d40d98c4d001e004e3c28c72801f1a3c34b857d0ed1001e0038c5f18d2003c36e86e118e2148462b400f800e31a40078c5f0026315c1a2800718d2005c39b8c7118be14945fa4017800e31a40078c5f0026315c0108c4d002e13bc4b0401388d6006c0c982731f15003e0038c6900562a8462f8159001e064c62b86b50026006c2d4824b0c5a138c964400f8056056401640078056001c766800f1156) (q (ReplayFast.packedGroup 3 0x212004c00111ae001c4aa8391000a09840b181db02ba07ac05c890111da052c1f880c50029001e00080050031000e0b18009000a000400181db04ee025c01480070b6a0042004c0ed000a0004001825f012e235c0128ccb181603140064007800a000446b8007001234ec0f582150426017480d90811b36063468340098002004c0038005001e00c404b8151012246fc02d8009051a007c00b800b00360072005d1890016429a00dc005000e0544095801a803f001c04b8009051a00c40488151000a4114095801b003b3acc75e81331d71005e00b8e0f1a3e389c6728ebf1d7a00747234017802e067c6738d231c56) (ReplayFast.packedGroup 1 0x44a68081000d000609f80090402000c83a800503ce083c28980010c3e05741d980bd0226)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31156 : (runProg 6 (evenMask 217) (s31156,get4 s31156 0) p31156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h62 h64 h72 h80 h88 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u39 := (R (R (R (R (R Z4881 u8 8) u62 62) u72 72) u103 103) u126 126)
  have good : Claims4 f s31156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z5317,Z776,Z776⟩,⟨(R u93 Z1532 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2286,(R (R Z7511 u64 64) u88 88),Z2286,Z2286⟩⟩,⟨⟨Z175,Z3741,Z175,Z175⟩,⟨Z1023,Z5954,Z1023,Z1023⟩,⟨Z1819,(R Z6931 u64 64),Z1819,Z1819⟩,⟨(R Z2485 u80 80),(R Z7722 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6234 u16 16) u80 80),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1957,(R (R Z7197 u16 16) u80 80),Z1957,Z1957⟩,(R u49 Z2682 49)⟩,⟨⟨Z561,Z4952,Z561,Z561⟩,⟨Z1411,Z6498,Z1411,Z1411⟩,⟨Z2178,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2178,Z2178⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z929,Z5383,Z929,Z929⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6801,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2318 109),Z7582,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1077 93),(R Z6026 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R Z6958 u64 64),Z1835,Z1835⟩,⟨(R u49 Z2524 49),(R Z7753 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z492,(R (R Z4803 u8 8) u72 72),Z492,Z492⟩,⟨Z1327,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1327,Z1327⟩,⟨(R u39 Z1983 39),Z7267,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2779⟩,⟨⟨(R Z590 u16 16),(R (R Z5040 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1430,Z6570,Z1430,Z1430⟩,⟨Z2209,(R (R Z7446 u16 16) u80 80),Z2209,Z2209⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z972,Z5464,Z972,Z972⟩,⟨Z1712,(R Z6838 u64 64),Z1712,Z1712⟩,⟨(R u109 Z2359 109),(R Z7652 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z281,(R (R Z4733 u8 8) u72 72),Z281,Z281⟩,⟨Z1139,Z6090,Z1139,Z1139⟩,⟨Z1857,(R Z7021 u64 64),Z1857,Z1857⟩,⟨(R u113 Z2557 113),Z7797,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z510,(R (R Z4831 u8 8) u72 72),Z510,Z510⟩,⟨Z1357,Z6362,Z1357,Z1357⟩,⟨(R u120 Z2073 120),(R Z7331 u64 64),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 Z2874 120)⟩,⟨⟨(R Z617 u80 80),(R (R Z5125 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1463 u124 124),Z6630,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2237,(R (R Z7464 u16 16) u80 80),Z2237,Z2237⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,(R (R Z5606 u62 62) u126 126),Z997,Z997⟩,⟨(R Z1759 u97 97),Z6863,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7688,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4755 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1187,Z6154,Z1187,Z1187⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7127 u64 64),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2604 113),(R Z7831 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z542,(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),Z542,Z542⟩,⟨Z1385,Z6430,Z1385,Z1385⟩,⟨Z2150,(R (R Z7406 u16 16) u80 80),Z2150,Z2150⟩,Z2946⟩,⟨⟨(R Z720 u80 80),(R (R Z5233 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2255,(R (R Z7481 u16 16) u80 80),Z2255,Z2255⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z905 u17 17),Z5330,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1554 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2293 u124 124),(R Z7530 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z1030,Z5974,Z1030,Z1030⟩,⟨Z1823,(R (R Z6937 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2492 49),Z7733,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z465,(R (R Z4787 u8 8) u72 72),Z465,Z465⟩,⟨(R u93 Z1281 93),Z6250,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,(R Z7203 u88 88),Z1963,Z1963⟩,(R u113 Z2719 113)⟩,⟨⟨Z565,Z4967,Z565,Z565⟩,⟨Z1416,Z6518,Z1416,Z1416⟩,⟨Z2183,(R (R Z7434 u16 16) u80 80),Z2183,Z2183⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z933 u81 81),Z5421,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1606,Z6812,Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z7607,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1091 u81 81),(R (R Z6042 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1845,(R Z6973 u88 88),Z1845,Z1845⟩,⟨(R u49 Z2529 49),(R Z7765 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z498,(R (R Z4813 u8 8) u72 72),Z498,Z498⟩,⟨Z1341,(R (R Z6318 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u39 Z1995 39),(R Z7282 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z599,(R (R Z5071 u62 62) u126 126),Z599,Z599⟩,⟨Z1440,Z6586,Z1440,Z1440⟩,⟨Z2218,(R (R Z7451 u16 16) u80 80),Z2218,Z2218⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z984 u81 81),Z5488,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1735 u33 33),Z6842,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2381 u126 126),(R Z7662 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z291,(R (R Z4737 u8 8) u72 72),Z291,Z291⟩,⟨(R Z1144 u88 88),Z6106,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1861,(R (R Z7068 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u49 Z2576 49),Z7803,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z515,(R (R Z4840 u8 8) u72 72),Z515,Z515⟩,⟨Z1362,Z6382,Z1362,Z1362⟩,⟨(R u45 Z2090 45),Z7378,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u120 Z2883 120)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5146 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),Z6658,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,(R (R Z7468 u16 16) u80 80),Z2241,Z2241⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,(R (R Z5691 u62 62) u126 126),Z1001,Z1001⟩,⟨(R Z1763 u97 97),(R Z6873 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2457 u16 16),Z7698,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4759 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1193,Z6170,Z1193,Z1193⟩,⟨(R (R Z1920 u97 97) u103 103),Z7153,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7840,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z546,Z4905,Z546,Z546⟩,⟨Z1393,(R Z6446 u64 64),Z1393,Z1393⟩,⟨Z2156,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2156,Z2156⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z741,Z5249,Z741,Z741⟩,⟨(R (R u93 Z1499 93) u125 125),Z6724,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2261 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,Z5343,Z920,Z920⟩,⟨(R u29 Z1565 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2300 45),Z7546,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3765,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1037 u88 88),Z5990,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1827,(R (R Z6941 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2507 113),(R Z7740 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z475,(R (R Z4792 u8 8) u72 72),Z475,Z475⟩,⟨(R u93 Z1293 93),Z6266,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z7241,Z1969,Z1969⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z573,Z4991,Z573,Z573⟩,⟨(R u60 Z1420 60),Z6538,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,(R (R Z7438 u16 16) u80 80),Z2187,Z2187⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z957 u17 17),Z5432,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6820 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z7614,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z247,Z3856,Z247,Z247⟩,⟨Z1107,Z6058,Z1107,Z1107⟩,⟨Z1849,Z6994,Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z7771,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z502,(R (R Z4817 u8 8) u72 72),Z502,Z502⟩,⟨Z1348,(R (R Z6334 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2030,(R (R Z7299 u16 16) u80 80),Z2030,Z2030⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z606,(R (R Z5086 u62 62) u126 126),Z606,Z606⟩,⟨Z1447,Z6602,Z1447,Z1447⟩,⟨Z2223,(R (R Z7455 u16 16) u80 80),Z2223,Z2223⟩,(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,Z5515,Z989,Z989⟩,⟨Z1750,Z6849,Z1750,Z1750⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7668 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4741 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1148,(R Z6122 u88 88),Z1148,Z1148⟩,⟨Z1865,(R (R Z7080 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u49 Z2586 49),(R Z7816 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z524,(R (R Z4850 u8 8) u72 72),Z524,Z524⟩,⟨Z1370,(R Z6398 u64 64),Z1370,Z1370⟩,⟨(R u109 Z2121 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2893⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5176 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z6674,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2246,(R (R Z7472 u16 16) u80 80),Z2246,Z2246⟩,Z3353⟩⟩,⟨⟨⟨Z156,Z3719,Z156,Z156⟩,⟨Z1005,(R (R Z5741 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1799,(R Z6880 u64 64),Z1799,Z1799⟩,⟨(R (R Z2461 u16 16) u64 64),Z7706,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4769 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1198 u88 88),Z6190,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1937,(R Z7169 u64 64),Z1937,Z1937⟩,Z2628⟩,⟨⟨Z551,(R (R Z4919 u62 62) u126 126),Z551,Z551⟩,⟨Z1401,(R Z6462 u88 88),Z1401,Z1401⟩,⟨Z2166,(R (R Z7416 u16 16) u80 80),Z2166,Z2166⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z747 u16 16),(R (R Z5283 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R Z6736 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2270,Z7494,Z2270,Z2270⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z5373,Z924,Z924⟩,⟨(R u93 Z1582 93),Z6793,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2313 109),(R Z7556 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3799,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1041 u88 88),Z6006,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1831,Z6950,Z1831,Z1831⟩,⟨(R u113 Z2515 113),(R Z7747 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z486,(R (R Z4799 u8 8) u72 72),Z486,Z486⟩,⟨Z1309,Z6282,Z1309,Z1309⟩,⟨Z1973,(R Z7256 u64 64),Z1973,Z1973⟩,Z2770⟩,⟨⟨Z580,Z5015,Z580,Z580⟩,⟨Z1425,Z6554,Z1425,Z1425⟩,⟨Z2197,(R (R Z7442 u16 16) u80 80),Z2197,Z2197⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,Z5445,Z967,Z967⟩,⟨(R Z1654 u88 88),(R Z6824 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2336 45),(R Z7644 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3866,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1116,Z6074,Z1116,Z1116⟩,⟨Z1853,Z7004,Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z7781 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z506,(R (R Z4826 u8 8) u72 72),Z506,Z506⟩,⟨Z1353,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1353,Z1353⟩,⟨Z2041,(R (R Z7305 u16 16) u80 80),Z2041,Z2041⟩,(R u120 Z2868 120)⟩,⟨⟨(R Z613 u80 80),(R (R Z5100 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,Z6614,Z1456,Z1456⟩,⟨Z2230,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2230,Z2230⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,Z5552,Z993,Z993⟩,⟨Z1754,Z6856,Z1754,Z1754⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7673 u88 88),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4751 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1167,Z6138,Z1167,Z1167⟩,⟨Z1869,(R Z7110 u88 88),Z1869,Z1869⟩,⟨(R u49 Z2590 49),Z7821,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z533,(R (R Z4861 u8 8) u72 72),Z533,Z533⟩,⟨Z1380,Z6414,Z1380,Z1380⟩,⟨Z2136,(R (R Z7402 u16 16) u80 80),Z2136,Z2136⟩,(R u113 Z2928 113)⟩,⟨⟨Z696,(R (R Z5206 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1486 93),(R Z6698 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2250 60),(R (R Z7476 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3366⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3735,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1009,(R (R Z5841 u62 62) u126 126),Z1009,Z1009⟩,⟨(R (R Z1814 u97 97) u103 103),Z6896,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2478,Z7715,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4773 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,Z6206,Z1206,Z1206⟩,⟨Z1948,(R (R Z7191 u16 16) u80 80),Z1948,Z1948⟩,(R u120 Z2666 120)⟩,⟨⟨Z557,Z4942,Z557,Z557⟩,⟨Z1407,(R Z6478 u88 88),Z1407,Z1407⟩,⟨Z2174,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2174,Z2174⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z771 u80 80),Z5313,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z6757,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2277,(R Z7503 u88 88),Z2277,Z2277⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5318,Z883,Z883⟩,⟨(R u93 Z1534 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2289 u124 124),Z7516,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z176,Z3756,Z176,Z176⟩,⟨Z1024,Z5958,Z1024,Z1024⟩,⟨Z1820,(R (R Z6932 u16 16) u80 80),Z1820,Z1820⟩,⟨(R Z2486 u80 80),Z7730,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z455,(R (R Z4784 u8 8) u72 72),Z455,Z455⟩,⟨Z1254,Z6238,Z1254,Z1254⟩,⟨Z1960,(R (R Z7199 u16 16) u80 80),Z1960,Z1960⟩,(R u113 Z2708 113)⟩,⟨⟨Z562,Z4957,Z562,Z562⟩,⟨Z1412,Z6502,Z1412,Z1412⟩,⟨Z2179,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2179,Z2179⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z930 u81 81),Z5384,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1593 93),(R Z6806 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2319 109),(R Z7587 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z218,Z3816,Z218,Z218⟩,⟨(R u93 Z1082 93),Z6030,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,Z6962,Z1836,Z1836⟩,⟨(R u49 Z2525 49),Z7754,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z495,(R (R Z4804 u8 8) u72 72),Z495,Z495⟩,⟨Z1330,(R (R Z6306 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u39 Z1984 39),(R Z7271 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2785 u126 126)⟩,⟨⟨Z593,(R (R Z5045 u62 62) u126 126),Z593,Z593⟩,⟨(R u60 Z1431 60),Z6574,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2212,(R (R Z7447 u16 16) u80 80),Z2212,Z2212⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R (R Z5471 u62 62) u126 126),Z979,Z979⟩,⟨Z1723,Z6839,Z1723,Z1723⟩,⟨(R u109 Z2360 109),(R Z7653 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z282,(R (R Z4734 u8 8) u72 72),Z282,Z282⟩,⟨Z1140,Z6094,Z1140,Z1140⟩,⟨Z1858,Z7022,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z7798,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z511,(R (R (R (R Z4836 u8 8) u62 62) u72 72) u126 126),Z511,Z511⟩,⟨Z1358,Z6366,Z1358,Z1358⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7336 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u120 Z2877 120)⟩,⟨⟨Z618,(R (R Z5136 u62 62) u126 126),Z618,Z618⟩,⟨(R Z1464 u124 124),Z6638,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2238,(R (R Z7465 u16 16) u80 80),Z2238,Z2238⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,Z5608,Z998,Z998⟩,⟨(R Z1760 u97 97),Z6864,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2435,Z7690,Z2435,Z2435⟩⟩,⟨⟨Z340,(R (R Z4756 u8 8) u72 72),Z340,Z340⟩,⟨Z1190,Z6158,Z1190,Z1190⟩,⟨(R u109 Z1905 109),(R Z7136 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R Z7832 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z543,(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),Z543,Z543⟩,⟨Z1388,Z6434,Z1388,Z1388⟩,⟨Z2151,(R (R Z7408 u16 16) u80 80),Z2151,Z2151⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z721 u80 80),Z5238,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6719 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2257,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2257,Z2257⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u17 17),Z5331,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1555 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2294 u124 124),Z7532,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z183,Z3762,Z183,Z183⟩,⟨Z1031,Z5978,Z1031,Z1031⟩,⟨Z1824,(R (R Z6938 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2495 49),Z7734,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z466,(R (R Z4788 u8 8) u72 72),Z466,Z466⟩,⟨(R u93 Z1286 93),Z6254,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z7206,Z1966,Z1966⟩,(R Z2731 u125 125)⟩,⟨⟨Z567,(R (R Z4977 u62 62) u126 126),Z567,Z567⟩,⟨(R u60 Z1417 60),Z6522,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2184,(R (R Z7435 u16 16) u80 80),Z2184,Z2184⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z934 u81 81),Z5422,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1627 u16 16),Z6813,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2326 109),(R Z7611 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z6046,Z1095,Z1095⟩,⟨Z1846,(R Z6974 u88 88),Z1846,Z1846⟩,⟨(R u49 Z2530 49),(R Z7768 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,(R (R Z4814 u8 8) u72 72),Z499,Z499⟩,⟨Z1342,(R (R Z6322 u16 16) u80 80),Z1342,Z1342⟩,⟨(R u39 Z1996 39),(R Z7291 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u120 Z2817 120)⟩,⟨⟨Z600,Z5074,Z600,Z600⟩,⟨Z1441,Z6590,Z1441,Z1441⟩,⟨Z2219,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2219,Z2219⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z985 u81 81),(R (R Z5492 u62 62) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1736 u33 33),Z6843,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u45 Z2383 45),(R Z7663 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z292,(R (R Z4738 u8 8) u72 72),Z292,Z292⟩,⟨(R Z1145 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1862,(R (R Z7074 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2577 49),Z7806,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z518,(R (R Z4842 u8 8) u72 72),Z518,Z518⟩,⟨Z1365,Z6386,Z1365,Z1365⟩,⟨(R u109 Z2110 109),Z7383,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5148,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z6662,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,(R (R Z7469 u16 16) u80 80),Z2242,Z2242⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z1002,(R (R Z5696 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1765,Z6874,Z1765,Z1765⟩,⟨(R (R Z2458 u16 16) u64 64),Z7699,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4761 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1195 u88 88),Z6178,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,Z7154,Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R Z7841 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z547,Z4906,Z547,Z547⟩,⟨Z1394,(R Z6450 u88 88),Z1394,Z1394⟩,⟨Z2159,(R (R Z7412 u16 16) u80 80),Z2159,Z2159⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z742,(R (R Z5256 u62 62) u126 126),Z742,Z742⟩,⟨Z1500,Z6725,Z1500,Z1500⟩,⟨(R u60 Z2262 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3493,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z921,Z5352,Z921,Z921⟩,⟨(R u29 Z1567 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2301 45),Z7547,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3793,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1038 u88 88),Z5994,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,(R (R Z6942 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z7741,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z476,(R (R Z4793 u8 8) u72 72),Z476,Z476⟩,⟨(R u93 Z1299 93),Z6270,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1970,Z7242,Z1970,Z1970⟩,(R Z2757 u56 56)⟩,⟨⟨Z574,(R (R Z5000 u62 62) u126 126),Z574,Z574⟩,⟨(R u60 Z1422 60),Z6542,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2188,(R (R Z7439 u16 16) u80 80),Z2188,Z2188⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u17 17),Z5434,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6821 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z7618,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z255,Z3860,Z255,Z255⟩,⟨Z1108,Z6062,Z1108,Z1108⟩,⟨Z1850,Z6995,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7775 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z503,(R (R Z4819 u8 8) u72 72),Z503,Z503⟩,⟨Z1349,(R (R Z6341 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u39 Z2031 39),(R (R Z7300 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u127 Z2828 127)⟩,⟨⟨Z607,Z5089,Z607,Z607⟩,⟨Z1450,Z6603,Z1450,Z1450⟩,⟨Z2224,(R (R Z7456 u16 16) u80 80),Z2224,Z2224⟩,(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z990,(R (R Z5519 u62 62) u126 126),Z990,Z990⟩,⟨Z1751,Z6850,Z1751,Z1751⟩,⟨(R u45 Z2395 45),(R Z7669 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4742 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1154,Z6126,Z1154,Z1154⟩,⟨Z1866,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1866,Z1866⟩,⟨(R u49 Z2587 49),(R Z7817 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z525,(R (R Z4852 u8 8) u72 72),Z525,Z525⟩,⟨Z1374,(R Z6402 u88 88),Z1374,Z1374⟩,⟨(R u109 Z2122 109),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z688,(R (R Z5181 u62 62) u126 126),Z688,Z688⟩,⟨(R u29 Z1483 29),(R Z6686 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2247,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2247,Z2247⟩,Z3355⟩⟩,⟨⟨⟨Z161,Z3724,Z161,Z161⟩,⟨Z1006,Z5754,Z1006,Z1006⟩,⟨Z1800,(R Z6882 u64 64),Z1800,Z1800⟩,⟨Z2466,Z7710,Z2466,Z2466⟩⟩,⟨⟨Z406,(R (R Z4770 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1199 u88 88),Z6194,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1940,(R Z7171 u64 64),Z1940,Z1940⟩,(R Z2651 u56 56)⟩,⟨⟨Z554,(R (R Z4935 u62 62) u126 126),Z554,Z554⟩,⟨Z1402,(R Z6466 u88 88),Z1402,Z1402⟩,⟨Z2170,(R (R Z7417 u16 16) u80 80),Z2170,Z2170⟩,Z2999⟩,⟨⟨(R Z748 u16 16),Z5292,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z6743,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2272,Z7495,Z2272,Z2272⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z925,Z5375,Z925,Z925⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6795,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2314 109),(R Z7570 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R u29 Z1044 29),Z6014,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6951,Z1832,Z1832⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7748,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z488,(R (R Z4800 u8 8) u72 72),Z488,Z488⟩,⟨Z1316,(R Z6290 u64 64),Z1316,Z1316⟩,⟨Z1974,Z7258,Z1974,Z1974⟩,(R u120 Z2772 120)⟩,⟨⟨Z581,Z5022,Z581,Z581⟩,⟨(R u60 Z1426 60),Z6558,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2198,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2198,Z2198⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,(R (R Z5452 u62 62) u126 126),Z968,Z968⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6825 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2338 45),(R Z7645 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3868,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1128,Z6078,Z1128,Z1128⟩,⟨Z1854,(R Z7008 u64 64),Z1854,Z1854⟩,⟨(R u113 Z2554 113),Z7782,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z507,(R (R Z4827 u8 8) u72 72),Z507,Z507⟩,⟨Z1354,Z6350,Z1354,Z1354⟩,⟨Z2067,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2067,Z2067⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z614 u80 80),Z5106,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1460,Z6618,Z1460,Z1460⟩,⟨Z2232,(R (R Z7461 u16 16) u80 80),Z2232,Z2232⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z994,(R (R Z5557 u62 62) u126 126),Z994,Z994⟩,⟨Z1755,Z6857,Z1755,Z1755⟩,⟨(R u109 Z2412 109),(R (R Z7677 u64 64) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,(R (R Z4752 u8 8) u72 72),Z300,Z300⟩,⟨Z1169,Z6142,Z1169,Z1169⟩,⟨Z1870,(R Z7111 u88 88),Z1870,Z1870⟩,⟨(R u49 Z2591 49),(R Z7822 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z536,(R (R Z4862 u8 8) u72 72),Z536,Z536⟩,⟨Z1382,Z6418,Z1382,Z1382⟩,⟨Z2138,(R (R Z7403 u16 16) u80 80),Z2138,Z2138⟩,(R u113 Z2933 113)⟩,⟨⟨Z714,Z5209,Z714,Z714⟩,⟨(R u93 Z1487 93),(R Z6706 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2251,(R (R Z7477 u16 16) u80 80),Z2251,Z2251⟩,Z3372⟩⟩,⟨⟨⟨Z165,Z3737,Z165,Z165⟩,⟨Z1017,Z5879,Z1017,Z1017⟩,⟨(R Z1815 u97 97),(R Z6900 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2482,Z7716,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4774 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1212,Z6210,Z1212,Z1212⟩,⟨Z1951,(R (R Z7192 u16 16) u80 80),Z1951,Z1951⟩,(R u120 Z2667 120)⟩,⟨⟨Z558,Z4943,Z558,Z558⟩,⟨Z1408,(R Z6486 u88 88),Z1408,Z1408⟩,⟨Z2175,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2175,Z2175⟩,(R u127 Z3038 127)⟩,⟨⟨(R Z772 u80 80),Z5314,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),Z6759,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2279,(R Z7505 u88 88),Z2279,Z2279⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3463,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z894,Z5321,Z894,Z894⟩,⟨(R Z1552 u126 126),(R (R Z6782 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2291 u124 124),Z7528,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z177,Z3758,Z177,Z177⟩,⟨Z1025,Z5962,Z1025,Z1025⟩,⟨Z1821,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1821,Z1821⟩,⟨(R Z2487 u80 80),(R Z7731 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z459,(R (R Z4785 u8 8) u72 72),Z459,Z459⟩,⟨(R u29 Z1255 29),Z6242,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,(R (R Z7200 u16 16) u80 80),Z1961,Z1961⟩,(R u113 Z2713 113)⟩,⟨⟨Z563,Z4959,Z563,Z563⟩,⟨Z1413,Z6510,Z1413,Z1413⟩,⟨Z2180,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2180,Z2180⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z931 u81 81),Z5418,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6807,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2321 109),(R Z7596 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z6034,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z6966,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R Z7758 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z496,(R (R Z4806 u8 8) u72 72),Z496,Z496⟩,⟨Z1335,(R (R Z6310 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u39 Z1987 39),Z7273,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2787⟩,⟨⟨Z594,Z5064,Z594,Z594⟩,⟨(R u60 Z1432 60),Z6578,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2214,(R (R Z7448 u16 16) u80 80),Z2214,Z2214⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,Z5474,Z980,Z980⟩,⟨Z1729,Z6840,Z1729,Z1729⟩,⟨(R u109 Z2362 109),(R Z7655 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z283,(R (R Z4735 u8 8) u72 72),Z283,Z283⟩,⟨(R Z1142 u88 88),(R Z6098 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1859,(R Z7026 u64 64),Z1859,Z1859⟩,⟨Z2574,Z7801,Z2574,Z2574⟩⟩,⟨⟨Z512,(R (R Z4838 u8 8) u72 72),Z512,Z512⟩,⟨Z1359,Z6374,Z1359,Z1359⟩,⟨Z2083,Z7372,Z2083,Z2083⟩,(R u120 Z2878 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5139,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1465 u124 124),(R Z6650 u64 64),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2239,(R (R Z7466 u16 16) u80 80),Z2239,Z2239⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R (R Z5623 u62 62) u126 126),Z999,Z999⟩,⟨(R Z1761 u97 97),(R Z6868 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2446,Z7695,Z2446,Z2446⟩⟩,⟨⟨Z343,(R (R Z4757 u8 8) u72 72),Z343,Z343⟩,⟨Z1191,Z6162,Z1191,Z1191⟩,⟨(R u109 Z1906 109),(R Z7144 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z7834,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z544,(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),Z544,Z544⟩,⟨Z1390,Z6438,Z1390,Z1390⟩,⟨Z2152,(R (R Z7409 u16 16) u80 80),Z2152,Z2152⟩,Z2982⟩,⟨⟨Z722,Z5241,Z722,Z722⟩,⟨(R u93 Z1494 93),Z6721,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2258 60),(R (R Z7484 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u17 17),Z5340,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1556 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2297 45),Z7534,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z187,Z3763,Z187,Z187⟩,⟨Z1035,(R Z5982 u88 88),Z1035,Z1035⟩,⟨Z1825,(R (R Z6939 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7735,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z471,(R (R Z4789 u8 8) u72 72),Z471,Z471⟩,⟨(R u93 Z1287 93),Z6258,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z7238,Z1967,Z1967⟩,Z2734⟩,⟨⟨Z568,Z4979,Z568,Z568⟩,⟨Z1418,(R Z6530 u64 64),Z1418,Z1418⟩,⟨Z2185,(R (R Z7436 u16 16) u80 80),Z2185,Z2185⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z5429 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1628 u64 64),(R Z6817 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7612,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,Z6050,Z1096,Z1096⟩,⟨Z1847,(R Z6975 u88 88),Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z7769,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,(R (R Z4815 u8 8) u72 72),Z500,Z500⟩,⟨Z1344,(R (R Z6326 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u39 Z1999 39),(R (R Z7296 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z601,Z5078,Z601,Z601⟩,⟨Z1442,Z6594,Z1442,Z1442⟩,⟨Z2220,(R (R Z7453 u16 16) u80 80),Z2220,Z2220⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u81 81),(R (R Z5497 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1737 u33 33),(R Z6847 u64 64),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7666 u64 64) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z293,(R (R Z4739 u8 8) u72 72),Z293,Z293⟩,⟨Z1146,Z6114,Z1146,Z1146⟩,⟨Z1863,(R (R Z7075 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u49 Z2578 49),(R Z7807 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z519,(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),Z519,Z519⟩,⟨Z1368,Z6390,Z1368,Z1368⟩,⟨(R u109 Z2115 109),(R Z7387 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5155 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),Z6666,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2243,(R (R Z7470 u16 16) u80 80),Z2243,Z2243⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1003,(R (R Z5723 u62 62) u126 126),Z1003,Z1003⟩,⟨(R u39 Z1770 39),Z6875,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7704 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R (R Z4766 u8 8) u62 62) u72 72) u126 126),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1196 u88 88),Z6182,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1925,(R Z7157 u64 64),Z1925,Z1925⟩,⟨(R u113 Z2616 113),(R Z7842 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z548,Z4907,Z548,Z548⟩,⟨Z1395,(R Z6454 u88 88),Z1395,Z1395⟩,⟨Z2164,(R (R Z7414 u16 16) u80 80),Z2164,Z2164⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z745 u16 16),Z5259,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z6726,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2264,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2264,Z2264⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z922,Z5357,Z922,Z922⟩,⟨(R u93 Z1580 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2302 45),(R Z7551 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z191,Z3794,Z191,Z191⟩,⟨Z1039,Z5998,Z1039,Z1039⟩,⟨Z1829,(R (R Z6944 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2511 113),Z7742,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z478,(R (R Z4794 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1304 u81 81),Z6274,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1971,Z7248,Z1971,Z1971⟩,(R u120 Z2763 120)⟩,⟨⟨Z575,(R (R Z5010 u62 62) u126 126),Z575,Z575⟩,⟨(R u60 Z1423 60),Z6546,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2189,(R (R Z7440 u16 16) u80 80),Z2189,Z2189⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u17 17),Z5436,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6822 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2333 45),(R Z7622 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z256,Z3861,Z256,Z256⟩,⟨Z1111,Z6066,Z1111,Z1111⟩,⟨Z1851,Z6996,Z1851,Z1851⟩,⟨(R u113 Z2551 113),Z7776,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z504,(R (R Z4820 u8 8) u72 72),Z504,Z504⟩,⟨Z1350,(R (R Z6342 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u39 Z2032 39),(R (R Z7301 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u127 Z2831 127)⟩,⟨⟨Z611,Z5092,Z611,Z611⟩,⟨Z1451,Z6606,Z1451,Z1451⟩,⟨Z2225,(R (R Z7458 u16 16) u80 80),Z2225,Z2225⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z991,(R (R Z5530 u62 62) u126 126),Z991,Z991⟩,⟨Z1752,Z6851,Z1752,Z1752⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7671 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4744 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1155,Z6130,Z1155,Z1155⟩,⟨Z1867,Z7100,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z7818,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z528,(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),Z528,Z528⟩,⟨Z1377,Z6406,Z1377,Z1377⟩,⟨(R u109 Z2128 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z694 u16 16),Z5193,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z6690,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),(R (R Z7474 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3357⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3726,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1007,Z5768,Z1007,Z1007⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6883 u64 64),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2472,(R Z7711 u64 64),Z2472,Z2472⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4771 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1202,Z6198,Z1202,Z1202⟩,⟨Z1943,(R (R Z7173 u16 16) u80 80),Z1943,Z1943⟩,(R u120 Z2660 120)⟩,⟨⟨Z555,Z4940,Z555,Z555⟩,⟨Z1404,(R Z6470 u88 88),Z1404,Z1404⟩,⟨Z2171,(R (R Z7420 u16 16) u80 80),Z2171,Z2171⟩,(R u60 Z3009 60)⟩,⟨⟨Z767,(R (R Z5296 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1506 29),(R Z6747 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2273,Z7496,Z2273,Z2273⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3501,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z5376,Z926,Z926⟩,⟨(R u93 Z1590 93),Z6799,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),(R Z7571 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z6018,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z6952,Z1833,Z1833⟩,⟨Z2522,Z7749,Z2522,Z2522⟩⟩,⟨⟨Z489,(R (R Z4801 u8 8) u72 72),Z489,Z489⟩,⟨Z1321,(R (R Z6294 u16 16) u80 80),Z1321,Z1321⟩,⟨Z1975,Z7259,Z1975,Z1975⟩,(R u120 Z2773 120)⟩,⟨⟨Z585,(R (R Z5027 u62 62) u126 126),Z585,Z585⟩,⟨Z1427,Z6562,Z1427,Z1427⟩,⟨Z2199,(R (R Z7444 u16 16) u80 80),Z2199,Z2199⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z5455,Z969,Z969⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6828 u64 64) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2356 109),(R Z7646 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1131,Z6082,Z1131,Z1131⟩,⟨Z1855,Z7016,Z1855,Z1855⟩,⟨(R u113 Z2555 113),(R Z7786 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z508,(R (R Z4828 u8 8) u72 72),Z508,Z508⟩,⟨Z1355,(R Z6354 u88 88),Z1355,Z1355⟩,⟨(R u120 Z2068 120),(R Z7308 u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z2871 120)⟩,⟨⟨Z615,Z5109,Z615,Z615⟩,⟨(R Z1461 u124 124),Z6622,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2235,(R (R Z7462 u16 16) u80 80),Z2235,Z2235⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,Z5587,Z995,Z995⟩,⟨Z1756,Z6858,Z1756,Z1756⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7678 u88 88),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4753 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1170,Z6146,Z1170,Z1170⟩,⟨Z1871,(R Z7115 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z7823,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z539,(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),Z539,Z539⟩,⟨Z1383,Z6422,Z1383,Z1383⟩,⟨Z2144,(R (R Z7404 u16 16) u80 80),Z2144,Z2144⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z718 u80 80),Z5216,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R Z6710 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2252 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3373⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3738,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1018,Z5919,Z1018,Z1018⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6916 u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2483 u80 80),Z7720,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4775 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6218,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1954,(R (R Z7193 u16 16) u80 80),Z1954,Z1954⟩,(R u120 Z2673 120)⟩,⟨⟨Z559,Z4946,Z559,Z559⟩,⟨Z1409,(R (R Z6490 u64 64) u88 88),Z1409,Z1409⟩,⟨Z2176,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2176,Z2176⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z773 u80 80),Z5315,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2281,(R Z7509 u88 88),Z2281,Z2281⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u17 17),(R (R Z5325 u62 62) u126 126),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1553,(R (R Z6783 u16 16) u80 80),Z1553,Z1553⟩,⟨(R Z2292 u124 124),Z7529,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z1029,(R (R Z5970 u16 16) u80 80),Z1029,Z1029⟩,⟨Z1822,(R (R Z6936 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2490 49),(R Z7732 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z460,(R (R Z4786 u8 8) u72 72),Z460,Z460⟩,⟨(R Z1278 u17 17),(R Z6246 u88 88),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1962,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1962,Z1962⟩,(R u113 Z2714 113)⟩,⟨⟨Z564,(R (R Z4964 u62 62) u126 126),Z564,Z564⟩,⟨Z1414,Z6514,Z1414,Z1414⟩,⟨Z2182,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2182,Z2182⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z932 u81 81),Z5420,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6811,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2322 109),(R Z7604 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1088 93),Z6038,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1838,(R Z6970 u64 64),Z1838,Z1838⟩,⟨(R u49 Z2528 49),(R Z7762 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z497,(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126),Z497,Z497⟩,⟨Z1337,(R (R Z6314 u16 16) u80 80),Z1337,Z1337⟩,⟨(R u39 Z1990 39),Z7278,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z595,Z5067,Z595,Z595⟩,⟨(R u60 Z1433 60),Z6582,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2217,(R (R Z7450 u16 16) u80 80),Z2217,Z2217⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u81 81),(R (R Z5479 u62 62) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1734 u33 33),Z6841,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2364 109),(R (R Z7659 u64 64) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z290,(R (R Z4736 u8 8) u72 72),Z290,Z290⟩,⟨(R Z1143 u88 88),Z6102,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,(R Z7030 u64 64),Z1860,Z1860⟩,⟨Z2575,(R Z7802 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z513,(R (R Z4839 u8 8) u72 72),Z513,Z513⟩,⟨Z1360,Z6378,Z1360,Z1360⟩,⟨(R u45 Z2084 45),(R Z7376 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u120 Z2880 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5142,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z6654,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2240,Z2240⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1000,Z5656,Z1000,Z1000⟩,⟨(R Z1762 u97 97),Z6869,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2456 u64 64),(R Z7696 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4758 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1192,(R Z6166 u64 64),Z1192,Z1192⟩,⟨(R u109 Z1917 109),(R Z7151 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),(R Z7836 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z545,(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),Z545,Z545⟩,⟨Z1391,Z6442,Z1391,Z1391⟩,⟨Z2154,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2154,Z2154⟩,Z2992⟩,⟨⟨Z724,(R (R Z5245 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1496 93),Z6722,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2259 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z908 u17 17),Z5342,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1564 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2298 45),(R Z7538 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3764,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1036 u88 88),Z5986,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1826,(R (R Z6940 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2506 113),Z7738,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z472,(R (R Z4790 u8 8) u72 72),Z472,Z472⟩,⟨(R u93 Z1292 93),Z6262,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z7239,Z1968,Z1968⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z569,Z4980,Z569,Z569⟩,⟨Z1419,Z6534,Z1419,Z1419⟩,⟨Z2186,(R (R Z7437 u16 16) u80 80),Z2186,Z2186⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z5431,Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6819 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2329,Z7613,Z2329,Z2329⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1106,(R Z6054 u88 88),Z1106,Z1106⟩,⟨Z1848,(R (R Z6981 u64 64) u88 88),Z1848,Z1848⟩,⟨(R u49 Z2532 49),Z7770,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,(R (R Z4816 u8 8) u72 72),Z501,Z501⟩,⟨Z1347,(R (R Z6330 u16 16) u80 80),Z1347,Z1347⟩,⟨(R u39 Z2001 39),(R (R Z7298 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u120 Z2820 120)⟩,⟨⟨Z605,Z5079,Z605,Z605⟩,⟨Z1444,(R Z6598 u64 64),Z1444,Z1444⟩,⟨Z2222,(R (R Z7454 u16 16) u80 80),Z2222,Z2222⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z988 u81 81),Z5512,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1749,Z6848,Z1749,Z1749⟩,⟨(R u45 Z2386 45),(R Z7667 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4740 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1147 u88 88),Z6118,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,(R (R Z7079 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z7809,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z522,(R (R Z4849 u8 8) u72 72),Z522,Z522⟩,⟨Z1369,Z6394,Z1369,Z1369⟩,⟨(R u109 Z2116 109),(R Z7394 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5163 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),(R Z6670 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2245 60),(R (R Z7471 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3352⟩⟩,⟨⟨⟨Z150,Z3716,Z150,Z150⟩,⟨Z1004,(R (R Z5736 u62 62) u126 126),Z1004,Z1004⟩,⟨(R Z1789 u33 33),(R Z6877 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7705,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4768 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1197 u88 88),(R Z6186 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1936,(R Z7162 u64 64),Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R Z7852 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z550,Z4911,Z550,Z550⟩,⟨Z1396,(R Z6458 u88 88),Z1396,Z1396⟩,⟨Z2165,(R (R Z7415 u16 16) u80 80),Z2165,Z2165⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z746 u16 16),(R (R Z5266 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),(R Z6730 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2269,Z7490,Z2269,Z2269⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3496,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z5363,Z923,Z923⟩,⟨(R u93 Z1581 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2312 45),Z7552,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3795,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1040 u88 88),Z6002,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1830,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2512 113),Z7743,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z483,(R (R (R (R Z4797 u8 8) u62 62) u72 72) u126 126),Z483,Z483⟩,⟨Z1307,Z6278,Z1307,Z1307⟩,⟨Z1972,Z7251,Z1972,Z1972⟩,(R u120 Z2764 120)⟩,⟨⟨Z579,Z5014,Z579,Z579⟩,⟨Z1424,Z6550,Z1424,Z1424⟩,⟨Z2191,(R (R Z7441 u16 16) u80 80),Z2191,Z2191⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z962 u17 17),(R (R Z5441 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6823 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2334 45),(R Z7629 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,Z3864,Z267,Z267⟩,⟨Z1114,Z6070,Z1114,Z1114⟩,⟨Z1852,(R Z7000 u64 64),Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z7779,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z505,(R (R (R (R Z4824 u8 8) u62 62) u72 72) u126 126),Z505,Z505⟩,⟨Z1351,(R (R Z6343 u16 16) u80 80),Z1351,Z1351⟩,⟨(R u39 Z2035 39),(R (R Z7302 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z612 u80 80),Z5093,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1453,Z6610,Z1453,Z1453⟩,⟨Z2229,(R (R Z7459 u16 16) u80 80),Z2229,Z2229⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z5542,Z992,Z992⟩,⟨Z1753,(R Z6855 u64 64),Z1753,Z1753⟩,⟨(R u109 Z2409 109),(R (R Z7672 u64 64) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z298,(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126),Z298,Z298⟩,⟨Z1158,Z6134,Z1158,Z1158⟩,⟨Z1868,(R Z7106 u64 64),Z1868,Z1868⟩,⟨(R u49 Z2589 49),Z7820,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z531,(R (R Z4859 u8 8) u72 72),Z531,Z531⟩,⟨Z1379,Z6410,Z1379,Z1379⟩,⟨(R Z2133 u97 97),(R (R Z7401 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z695 u16 16),Z5198,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),Z6694,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2249,(R (R Z7475 u16 16) u80 80),Z2249,Z2249⟩,Z3359⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3729,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1008,(R (R Z5800 u62 62) u126 126),Z1008,Z1008⟩,⟨(R (R Z1813 u97 97) u103 103),Z6892,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2475,Z7712,Z2475,Z2475⟩⟩,⟨⟨Z429,(R (R Z4772 u8 8) u72 72),Z429,Z429⟩,⟨Z1203,Z6202,Z1203,Z1203⟩,⟨Z1946,Z7185,Z1946,Z1946⟩,(R u120 Z2661 120)⟩,⟨⟨Z556,Z4941,Z556,Z556⟩,⟨Z1406,(R Z6474 u88 88),Z1406,Z1406⟩,⟨Z2173,(R (R Z7421 u16 16) u80 80),Z2173,Z2173⟩,(R Z3025 u63 63)⟩,⟨⟨Z768,(R (R Z5301 u62 62) u126 126),Z768,Z768⟩,⟨(R u29 Z1508 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2275,(R Z7502 u88 88),Z2275,Z2275⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3503,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,(R (R Z5380 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1591 93),Z6800,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2317 109),(R (R Z7577 u64 64) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z6022,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6954,Z1834,Z1834⟩,⟨(R u49 Z2523 49),Z7751,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z491,(R (R Z4802 u8 8) u72 72),Z491,Z491⟩,⟨Z1322,(R (R Z6298 u16 16) u80 80),Z1322,Z1322⟩,⟨Z1976,(R Z7264 u64 64),Z1976,Z1976⟩,(R u120 Z2776 120)⟩,⟨⟨(R Z588 u16 16),Z5036,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1429 60),(R Z6566 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2203,(R (R Z7445 u16 16) u80 80),Z2203,Z2203⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨Z87,Z3595,Z87,Z87⟩,⟨Z970,(R (R Z5462 u62 62) u126 126),Z970,Z970⟩,⟨(R (R Z1658 u80 80) u88 88),Z6833,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2357 109),(R (R Z7651 u64 64) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3881,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1138,Z6086,Z1138,Z1138⟩,⟨Z1856,Z7017,Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z7795 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z509,(R (R Z4829 u8 8) u72 72),Z509,Z509⟩,⟨Z1356,Z6358,Z1356,Z1356⟩,⟨(R u120 Z2070 120),Z7310,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u120 Z2872 120)⟩,⟨⟨(R Z616 u80 80),(R (R Z5113 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1462 u124 124),(R Z6626 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2236,(R (R Z7463 u16 16) u80 80),Z2236,Z2236⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z996,Z5602,Z996,Z996⟩,⟨Z1757,(R Z6862 u64 64),Z1757,Z1757⟩,⟨(R u109 Z2421 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4754 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1186,Z6150,Z1186,Z1186⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7117 u64 64) u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),Z7830,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,(R (R Z4869 u8 8) u72 72),Z541,Z541⟩,⟨Z1384,Z6426,Z1384,Z1384⟩,⟨Z2145,(R (R Z7405 u16 16) u80 80),Z2145,Z2145⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z719 u80 80),(R (R Z5220 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z6714,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2254 60),(R (R Z7480 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3375⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3739,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1019,Z5939,Z1019,Z1019⟩,⟨Z1818,Z6929,Z1818,Z1818⟩,⟨(R Z2484 u80 80),Z7721,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4777 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6230 u64 64),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1956,(R (R Z7195 u16 16) u80 80),Z1956,Z1956⟩,(R Z2678 u124 124)⟩,⟨⟨Z560,(R (R Z4950 u62 62) u126 126),Z560,Z560⟩,⟨Z1410,Z6494,Z1410,Z1410⟩,⟨Z2177,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2177,Z2177⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z774 u80 80),Z5316,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z6774,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2283,(R Z7510 u88 88),Z2283,Z2283⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31156 ok31156)
