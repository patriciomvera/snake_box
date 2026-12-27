import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948911812624) (lf 1153012775078117412) (lf 57349)) (node (lf 8707709974640019669132) (lf 819754091852234768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131955422757064) (lf 11543511084) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727329415253) (lf 1080981565830070358) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79791760605864921497911300) (lf 131954482479144) (lf 8560181064089500958776) (lf 79791760605864921497911300)) (node (lf 65424633258007) (lf 100059182333982) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369933) (lf 8855401021365870575662) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 1130534358420930582) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14295408773) (lf 116553870237760) (lf 14295408773) (lf 14295408773)) (node (lf 4228309023) (lf 136352864206878) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 9371846809433940754486) (lf 7986864231) (lf 7986864231)) (node (lf 3195179) (lf 1130534362313244752) (lf 3195179) (lf 3195179))) (node (node (lf 1026915284114751620) (lf 1144030862041055299) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 136352864206888) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 8855355999663247949896) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342691) (lf 90169349013516) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1335435) (lf 98966985670686) (lf 127554355527716) (lf 1335435)) (node (lf 7010555477762724118670) (lf 1135007169977434128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 1117024660526858284) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672243) (lf 1130481580922486792) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 42334217707533) (lf 1135001675037114412) (lf 114362497499206) (lf 42334217707533)) (node (lf 31339772813353) (lf 1080958476085461022) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457348688) (lf 918833285130879028) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304291885304) (lf 16845684774) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 12282159239) (lf 1144024264971190307) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 17046683678) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 9298113876334496874550) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 140754334613612) (lf 3408183) (lf 3408183))) (node (node (lf 1035923583015338118) (lf 1144046257687216240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249731208) (lf 136353669611560) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110621361578709332567834670) (lf 131955086458956) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3375473) (lf 17181016076) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000375941) (lf 117653516083230) (lf 1153030367398641702) (lf 10000375941)) (node (lf 16308936883) (lf 1144024264971190288) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 11677466670) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9372063017957968232630) (lf 1130538755527983112) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 25840603750407) (lf 900818892459933748) (lf 17181818990) (lf 25840603750407)) (node (lf 417835) (lf 98960341893150) (lf 417835) (lf 417835)) (node (lf 1876131) (lf 1117004869854134324) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 17181311003) (lf 3383707) (lf 3383707))) (node (node (lf 1220749) (lf 1135019269370642508) (lf 1220749) (lf 1220749)) (node (lf 97926681115943859833552900) (lf 1144046255204073502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117024664621449416) (lf 1144024264971190336) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195205) (lf 1153012773199069192) (lf 3195205) (lf 3195205))) (node (node (lf 1400875) (lf 16643244048) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 783720899605282860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946257) (lf 9298239989218691383372) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391869) (lf 101164599672846) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764917767) (lf 94568939094056) (lf 13960085584) (lf 4764917767)) (node (lf 99517816152213) (lf 1080980466318344208) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 9298077843139431333934) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1130531059349127182) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 100066497396790) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 1080963973643681822) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 1144013269855109172) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 1130533261996294212) (lf 3326231) (lf 3326231))) (node (node (lf 1466531) (lf 2031683) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 900819985864507432) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792429613) (lf 136353669611584) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391829) (lf 108860778528776) (lf 3391829) (lf 3391829))) (node (node (lf 11068532865973856059428) (lf 94564442800144) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854107422429315212) (lf 9297978762848117375020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347153) (lf 2031712) (lf 141303419347153) (lf 141303419347153)) (node (lf 10939072528) (lf 1153035863748902932) (lf 10939072528) (lf 10939072528))))) (node (node (node (node (lf 286739) (lf 16643547152) (lf 1062946280089419812) (lf 286739)) (node (lf 61026049810447) (lf 98962489376784) (lf 61026049810447) (lf 61026049810447)) (node (lf 16107839688) (lf 139649520484396) (lf 16107839688) (lf 16107839688)) (node (lf 64328208916533) (lf 9372026971011221946454) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 109960357789828) (lf 138551552344104) (lf 17181376568) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 16643325982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 1135002771931267118) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953151) (lf 1130512369127571492) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14295670933) (lf 131948912074816) (lf 14295670933) (lf 14295670933)) (node (lf 8523341855) (lf 963882476215304222) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 8855355989767643299894) (lf 7986798631) (lf 7986798631)) (node (lf 3375405) (lf 16846274670) (lf 3375405) (lf 3375405))) (node (node (lf 30239724216359) (lf 1080981571400237142) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 954875276826345512) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167116) (lf 131954818023496) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178861) (lf 936845488912203788) (lf 3178861) (lf 3178861)))) (node (node (node (lf 872488965) (lf 10939269150) (lf 135250937036836) (lf 872488965)) (node (lf 8781505959783715618958) (lf 524304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 117112149942421) (lf 98967723868206) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672215) (lf 1130494775062216712) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11610988683) (lf 95668450885678) (lf 17181491270) (lf 11610988683)) (node (lf 12416639157) (lf 819750793317302302) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818512) (lf 136351521964084) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162371) (lf 137999850307622) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145159) (lf 13691805772) (lf 118209782145159) (lf 118209782145159)) (node (lf 1614019) (lf 136353669611550) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 136351656443958) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 792711608869699592) (lf 3359035) (lf 3359035))) (node (node (lf 22542605918217) (lf 2684600336) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328511995280900106) (lf 16643784744) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140203907735783) (lf 954875277631717452) (lf 140203907735783) (lf 140203907735783)) (node (lf 3539313) (lf 792723703900438542) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221666949) (lf 13087014942) (lf 1153049059096592422) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 1080976068271767568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 1080959575597252654) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956300009) (lf 1130512367516958732) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 95667109314694) (lf 954862087988478004) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 98962489376798) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 12080382004) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 1130531062167699512) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850382935736334) (lf 14227767363) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907571875973) (lf 900814488306286632) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040960235) (lf 1080976068271767616) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 1044931879700856840) (lf 3162439) (lf 3162439))) (node (node (lf 90068884478223274941366282) (lf 100059182333968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 6715425585324827770924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657386792662171728) (lf 117661971955796) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3539325) (lf 114358739402766) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208302727) (lf 100060054863912) (lf 140751448440912) (lf 11208302727)) (node (lf 846777897163571364) (lf 131948912312336) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1827027) (lf 11677728814) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 1130493676355878932) (lf 2056427) (lf 2056427))) (node (node (lf 46732801122323) (lf 954870335600754742) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685058221) (lf 112155286831134) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 9372080995515052818484) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 140754334285892) (lf 3490079) (lf 3490079))) (node (node (lf 29140078338053) (lf 16912449603) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035937878814244998) (lf 1135007169977434152) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104396091627) (lf 136353803845696) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 9076734907762302648328) (lf 3391835) (lf 3391835))) (node (node (lf 97318390292645) (lf 1144008871808172048) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 1135001672419377196) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419314353) (lf 138554572243056) (lf 141303419314353) (lf 141303419314353)) (node (lf 10939269136) (lf 828759098526203926) (lf 10939269136) (lf 10939269136))))) (node (node (node (node (lf 1204357) (lf 139646432993296) (lf 101166076067876) (lf 1204357)) (node (lf 11142328850567594852366) (lf 1144013269854748688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309199059) (lf 9298113870836938735660) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 139654620758112) (lf 2023543) (lf 2023543))) (node (node (lf 2885804043) (lf 878300894926897196) (lf 140749837336632) (lf 2885804043)) (node (lf 7010591510958326464662) (lf 810742494416699422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 9372080992216517935150) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099733975230) (lf 1130534359360454692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 30238650327047) (lf 138549404860480) (lf 30238650327047) (lf 30238650327047)) (node (lf 139650796011694) (lf 1135019264605519902) (lf 139650796011694) (lf 139650796011694)) (node (lf 15638257863) (lf 116560447045686) (lf 15638257863) (lf 15638257863)) (node (lf 3522861) (lf 2097275) (lf 3522861) (lf 3522861))) (node (node (lf 88859811084653856798556166) (lf 131954482479200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 1144026463994478632) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298226494919463764140) (lf 7896161336625625464904) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3309933) (lf 101164465455116) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2483134469) (lf 112163272884254) (lf 936845490657034278) (lf 2483134469)) (node (lf 131953275027628) (lf 16643522576) (lf 131953275027628) (lf 131953275027628)) (node (lf 120960574963860) (lf 819750793988456494) (lf 120960574963860) (lf 120960574963860)) (node (lf 136905775308983) (lf 1130517864806744072) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13758472325) (lf 95668451147822) (lf 135253889826896) (lf 13758472325)) (node (lf 136351858475188) (lf 954858784151683102) (lf 136351858475188) (lf 136351858475188)) (node (lf 942181) (lf 7896107282434980642868) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 138001864065092) (lf 3260675) (lf 3260675))) (node (node (lf 1237129) (lf 963882483530252364) (lf 1237129) (lf 1237129)) (node (lf 1613893) (lf 136353803845662) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 9372026953419035902006) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375425) (lf 6125057697579801018376) (lf 3375425) (lf 3375425))) (node (node (lf 57727112241161) (lf 100059182252048) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053954476615417994) (lf 1135039055815114792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 9371900864724097204300) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211639) (lf 7674593210272011567118) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1006706695) (lf 16644333598) (lf 1044936280431722552) (lf 1006706695)) (node (lf 31339638464533) (lf 14227767312) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 7527172397661583638574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477928) (lf 137998105477132) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 44531361898509) (lf 107214464090164) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056383) (lf 1144013269854748702) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 139650057355316) (lf 1990819) (lf 1990819)) (node (lf 3293455) (lf 140749836845083) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 786467) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 1144008871808172072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930667) (lf 14227767360) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293511) (lf 7305739390291907379208) (lf 3293511) (lf 3293511))) (node (node (lf 11745452171) (lf 139646432772112) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 810742497369554988) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074449) (lf 138552693194836) (lf 132507192074449) (lf 132507192074449)) (node (lf 3506559) (lf 90169885884436) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355835527) (lf 112163272884264) (lf 129754184188012) (lf 13355835527)) (node (lf 846777897163456660) (lf 136355548889104) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 2056403) (lf 139649654702126) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 1130512368053829652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220755) (lf 1144021519950659638) (lf 1220755) (lf 1220755)) (node (lf 16980091053) (lf 6442975262) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 954863182198341686) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 1130533262130511942) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 963886874261880899) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 16643522600) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639725) (lf 138546787385408) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473761) (lf 130851011411976) (lf 3473761) (lf 3473761))) (node (node (lf 130304007577765) (lf 11677319184) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418129) (lf 7822338316140471222316) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107209818288) (lf 139654889193596) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 1335312) (lf 1153030366324899862) (lf 1335312) (lf 1335312))))) (node (node (node (node (lf 1204359) (lf 94560953065502) (lf 108862657576996) (lf 1204359)) (node (lf 97318524477583) (lf 954863182198259728) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309182611) (lf 1080958476085887020) (lf 16309182611) (lf 16309182611)) (node (lf 69826975162455) (lf 137997836312584) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11476787339) (lf 954857689941966892) (lf 8560226106682844512324) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 11543085086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 100067638165556) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002353) (lf 1130504672680280102) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10256632915856606773254) (lf 13422362691) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028284) (lf 786462) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 16644489270) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 138004279492712) (lf 3195187) (lf 3195187))) (node (node (lf 127005875364007) (lf 139648916504672) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 2031656) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826572574823) (lf 9372081006510169096264) (lf 69826572574823) (lf 69826572574823)) (node (lf 3244399) (lf 114358605185036) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9463472261) (lf 116559171977246) (lf 140749300875302) (lf 9463472261)) (node (lf 3691421747) (lf 13422362640) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 7896026214343152943150) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 1130531058946473992) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 17043571204107) (lf 1135014320159031342) (lf 1153051260938453072) (lf 17043571204107)) (node (lf 1007677) (lf 136351119163422) (lf 1007677) (lf 1007677)) (node (lf 1892581) (lf 7822338320538517733428) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 138004279984232) (lf 3350935) (lf 3350935))) (node (node (lf 12416360585) (lf 1080976068271767587) (lf 12416360585) (lf 12416360585)) (node (lf 55530505150469) (lf 138546787385374) (lf 55530505150469) (lf 55530505150469)) (node (lf 9150666052579048063176) (lf 13422362688) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 1153011673687425032) (lf 3506497) (lf 3506497))) (node (node (lf 57728185999369) (lf 245776) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 783720897457799212) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788341934) (lf 1080976068271931468) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3449251) (lf 11812323342) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 138551552344094) (lf 1107986675215024184) (lf 1543626759)) (node (lf 64324987297813) (lf 2031632) (lf 64324987297813) (lf 64324987297813)) (node (lf 761883) (lf 7896125293534955274286) (lf 761883) (lf 761883)) (node (lf 1153058410315186360) (lf 1130494775464869902) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1225023080250851340) (lf 1135014320561684532) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1126004373065187498) (lf 12214255646) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7852597349) (lf 8855401024664405458996) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 13153894427) (lf 3178773) (lf 3178773))) (node (node (lf 417827) (lf 16107044899) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 900818886352863272) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 2031680) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457357) (lf 1153022668803866632) (lf 3457357) (lf 3457357))) (node (node (lf 59926403964965) (lf 94562295316496) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 7527091331768779194412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191877809) (lf 16644751446) (lf 132507191877809) (lf 132507191877809)) (node (lf 131952334995523) (lf 7674728321559367811092) (lf 131952334995523) (lf 131952334995523)))) (node (node (node (lf 7305658333200028598407) (lf 10939531304) (lf 7305793459875714990136) (lf 7305658333200028598407)) (node (lf 65424767508519) (lf 139654620758032) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 1117009267498057774) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513899808129212) (lf 1130494776001740822) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220741) (lf 1335360) (lf 1220741) (lf 1220741)) (node (lf 4362592303) (lf 139646432968734) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 1144014369366474806) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 140754334302278) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565637) (lf 1080980466318344259) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 954873077803057192) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823917) (lf 138555109113920) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162467) (lf 1153049057083326472) (lf 3162467) (lf 3162467))) (node (node (lf 6936768500368374268044) (lf 1080959575597105168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 9298077842039919706156) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 1117024663211212884) (lf 16577880275) (lf 16577880275)) (node (lf 117653516083216) (lf 792724804888477732) (lf 117653516083216) (lf 117653516083216)))))) (node (node (node (node (node (lf 90117) (lf 131952334995472) (lf 828759099465728036) (lf 90117)) (node (lf 8707709976289488437388) (lf 98960341893136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027423944) (lf 131952938975276) (lf 14027423944) (lf 14027423944)) (node (lf 68727329415221) (lf 136353803927638) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9740205152082650513412) (lf 16643547176) (lf 1153030368606601272) (lf 9740205152082650513412)) (node (lf 65425170161703) (lf 327710) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832804045) (lf 9371909855430677545006) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 1130494776941264932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14295670933) (lf 10939531328) (lf 14295670933) (lf 14295670933)) (node (lf 8523341879) (lf 1144024264971190302) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 112162400469046) (lf 7449927751) (lf 7449927751)) (node (lf 3244331) (lf 138002668879952) (lf 3244331) (lf 3244331))) (node (node (lf 1026919682161262724) (lf 1144030866671910996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 1135017065582231592) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590573) (lf 116561655005256) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178857) (lf 792724803277864972) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597579) (lf 107214463729694) (lf 129753378816036) (lf 1597579)) (node (lf 8781505959783715651750) (lf 1144014369366392848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262509879364) (lf 9298239971626505338924) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775538391) (lf 1130484879457419272) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 81000834017446539126980612) (lf 1135014320024813612) (lf 8560226107782356140102) (lf 81000834017446539126980612)) (node (lf 35737953558569) (lf 136350984929310) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348688) (lf 12080119860) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304291885296) (lf 1130531060959739942) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14429642887) (lf 1144024264971190339) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 963886874261880862) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 963870382258569270) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 138004682145902) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981061849222) (lf 1144046255204073539) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1135023662652096552) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995246) (lf 16644669516) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3408241) (lf 1153051256375050252) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074117765) (lf 117660831105054) (lf 114360350015526) (lf 11074117765)) (node (lf 12282388627) (lf 13690830864) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 954858784151830574) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 1130494775330652172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9961448974183116652550) (lf 900827139937992756) (lf 2097268) (lf 9961448974183116652550)) (node (lf 94905178124558540946620442) (lf 918833285130780702) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925351) (lf 9298077846437966217268) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 17181925552) (lf 3178761) (lf 3178761))) (node (node (lf 1548429) (lf 1144026466477916236) (lf 1548429) (lf 1548429)) (node (lf 117111747322053) (lf 138555109113886) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449976939) (lf 13690830912) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 828759097586679816) (lf 3227973) (lf 3227973))) (node (node (lf 3154485291) (lf 138546786844688) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 8855220876281263800364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913489) (lf 9372026965513663807564) (lf 62129856913489) (lf 62129856913489)) (node (lf 3416479) (lf 1153022669206519822) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 95668450738216) (lf 1044949474571255888) (lf 4765048839)) (node (lf 101716973625493) (lf 136353669611536) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 9371864819434403758126) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 1130533258372415502) (lf 2072827) (lf 2072827))) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (node (lf 4094074925) (lf 136351656099870) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 9298239976024551850036) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 1130534361507938372) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 2031811) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 12214255656) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792233005) (lf 1135023662652096576) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424597) (lf 114358336749576) (lf 3424597) (lf 3424597))) (node (node (lf 11068532857727317475340) (lf 1080958476085461008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898083468) (lf 11543248940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419347121) (lf 16912449632) (lf 141303419347121) (lf 141303419347121)) (node (lf 13086556176) (lf 17181081620) (lf 13086556176) (lf 13086556176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860432) (lf 96768030048292) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 1080962874132037648) (lf 61026049777679) (lf 61026049777679)) (node (lf 131955422757064) (lf 7896161321232462676012) (lf 131955422757064) (lf 131955422757064)) (node (lf 13724936101522781667380) (lf 136355548889184) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1138699) (lf 139648916504616) (lf 1153049060304551992) (lf 1138699)) (node (lf 101717107859607) (lf 138546786926622) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810637) (lf 1144009971320225838) (lf 1810637) (lf 1810637)) (node (lf 141304358887615) (lf 16845668388) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1237015) (lf 16644333632) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 112156629106718) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 1117004869988352054) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 2056308) (lf 3391789) (lf 3391789))) (node (node (lf 56628540153895) (lf 1135024766928781398) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 112156629106728) (lf 128107132035271) (lf 128107132035271)) (node (lf 9298240007368016167084) (lf 16644636744) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195245) (lf 11812306956) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483101701) (lf 4496818206) (lf 17181212708) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 116553870213136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 7896017207143898185774) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672183) (lf 138000521560072) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 13758472331) (lf 900815587817930787) (lf 1153051260267364422) (lf 13758472331)) (node (lf 136901614297269) (lf 95661806960670) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556802128) (lf 1144013269854847028) (lf 193520556802128) (lf 193520556802128)) (node (lf 3187075) (lf 1130538757541249062) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 954875276826345507) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 1135023662652096542) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 1135007169977778230) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391803) (lf 7674512142180183867400) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241189) (lf 94560953024528) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 138546787385384) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058031) (lf 8855392030659290234956) (lf 132507192058031) (lf 132507192058031)) (node (lf 3178869) (lf 90169483231246) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13221798021) (lf 131952334995486) (lf 891813893100847160) (lf 13221798021)) (node (lf 1482805) (lf 136353132675088) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 136351119310894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956299961) (lf 16845471756) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11678113930) (lf 954862082686738484) (lf 11678113930) (lf 11678113930)) (node (lf 2056381) (lf 1080962874132037662) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 131953475846196) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 1130533261190987832) (lf 3293453) (lf 3293453))) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 918828887084204072) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943819) (lf 136353132675136) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 96766151000072) (lf 3211591) (lf 3211591))) (node (node (lf 11745468587) (lf 327696) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 7379508371979579588652) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792527921232) (lf 14227865684) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3359103) (lf 936826795603918862) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355786375) (lf 10939269160) (lf 1441908) (lf 13355786375)) (node (lf 846777897163571348) (lf 16643784720) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1827019) (lf 131953073193006) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 1130494775867523092) (lf 2072701) (lf 2072701))) (node (node (lf 46732801122309) (lf 107214598307894) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548469) (lf 524318) (lf 1548469) (lf 1548469)) (node (lf 15906709733) (lf 900819985864589366) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1130517868967493702) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 109955995140136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057873101) (lf 1135024762163740736) (lf 132507057873101) (lf 132507057873101)) (node (lf 3318163) (lf 1153035862943596552) (lf 3318163) (lf 3318163))) (node (node (lf 97318390292621) (lf 819750793317302288) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388905489) (lf 109962706092076) (lf 44535388905489) (lf 44535388905489)) (node (lf 132506789224625) (lf 139654083887216) (lf 132506789224625) (lf 132506789224625)) (node (lf 4496818192) (lf 1107982275423682582) (lf 4496818192) (lf 4496818192))))) (node (node (node (node (lf 1335429) (lf 139651063988240) (lf 8560118002699601379364) (lf 1335429)) (node (lf 97318524510375) (lf 100059853537296) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916691) (lf 8855401020266358947884) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260759) (lf 1144052852273938528) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5033287691) (lf 94568939257900) (lf 7674737355146901635140) (lf 5033287691)) (node (lf 9076653869361651925158) (lf 819749693805658142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620447) (lf 819754092523339828) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099197104318) (lf 137999716089892) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47830836371463) (lf 138551552344128) (lf 47830836371463) (lf 47830836371463)) (node (lf 1441187619047702584) (lf 1144026463994478622) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 117659958689846) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 2097403) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120682653817520134) (lf 16644333664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 14227767336) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007367613317292) (lf 9371909869724328706120) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3342701) (lf 1153022669072302092) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630618117) (lf 1335326) (lf 1044931881714122790) (lf 4630618117)) (node (lf 16107577518) (lf 138546787123216) (lf 16107577518) (lf 16107577518)) (node (lf 117112082825364) (lf 7527091332868290822190) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204310421719) (lf 9127026696) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13758734477) (lf 1080959579020197934) (lf 17181573200) (lf 13758734477)) (node (lf 516157) (lf 963865983540641822) (lf 516157) (lf 516157)) (node (lf 827459) (lf 9298059832039456702516) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 138001998282822) (lf 3293443) (lf 3293443))) (node (node (lf 1515671) (lf 112161125564492) (lf 1515671) (lf 1515671)) (node (lf 46734412161093) (lf 1144031961552699422) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803301) (lf 1135043457754038326) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 792723703497785352) (lf 3408193) (lf 3408193))) (node (node (lf 31338833158153) (lf 4295213072) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 138555109113896) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374758) (lf 8855401037858544992332) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3252619) (lf 1153012773601722382) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 16643547166) (lf 1062950678941237304) (lf 1543577607)) (node (lf 64325255864357) (lf 14362001424) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 109962840309806) (lf 778333) (lf 778333)) (node (lf 1153058410315186360) (lf 1130538755796418572) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 44531361898505) (lf 1080971125033140276) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466539) (lf 100059853537310) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 8855392017465150701620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 140749837393976) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 1335392) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 95663954444328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792478797) (lf 14362001472) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342663) (lf 7674674271766769500168) (lf 3342663) (lf 3342663))) (node (node (lf 15772016811) (lf 783720896249823248) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 9297969755648862617644) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074417) (lf 139652204838996) (lf 132507192074417) (lf 132507192074417)) (node (lf 3539327) (lf 828759098391986196) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11208417415) (lf 1335336) (lf 140753327489132) (lf 11208417415)) (node (lf 1499191) (lf 1135039055815114768) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 7896161322331974303790) (lf 2056395) (lf 2056395)) (node (lf 1153060609606910172) (lf 16845537300) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12147925139) (lf 112161125400640) (lf 12147925139) (lf 12147925139)) (node (lf 2072765) (lf 131948912050206) (lf 2072765) (lf 2072765)) (node (lf 15906676901) (lf 100062001102902) (lf 15906676901) (lf 15906676901)) (node (lf 3326245) (lf 1130534361642156102) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 138546787123240) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 139646433230912) (lf 130307900154029) (lf 130307900154029)) (node (lf 3490145) (lf 9127755784) (lf 3490145) (lf 3490145))) (node (node (lf 103915728511117) (lf 954858784151683088) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192777) (lf 918828888426643500) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818463007429755056) (lf 9371909876321398472788) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 548880) (lf 114359276273686) (lf 548880) (lf 548880))))) (node (node (node (node (lf 1335431) (lf 107213926793246) (lf 8560181053094384680996) (lf 1335431)) (node (lf 131403519221927) (lf 100062001020944) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 136350985355308) (lf 1744981) (lf 1744981)) (node (lf 69826975162423) (lf 138004682096667) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 13624270987) (lf 963864884029186092) (lf 9076734940747651481668) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 954857684640038942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 819754094670823476) (lf 8523603999) (lf 8523603999)) (node (lf 141304358969585) (lf 1130511269750145062) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10256777044238822162438) (lf 13423370312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028280) (lf 16107044894) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781959) (lf 138550679928886) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 1130538761970434152) (lf 3391797) (lf 3391797))) (node (node (lf 127005338427527) (lf 139646433230915) (lf 127005338427527) (lf 127005338427527)) (node (lf 8560226109437932765320) (lf 16912449576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574767) (lf 116561923440716) (lf 69826572574767) (lf 69826572574767)) (node (lf 3285391) (lf 936825696092291084) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 116553870237726) (lf 8560118003799113007142) (lf 10000343173)) (node (lf 92487031301390908245950482) (lf 109957605818384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003799) (lf 819750796135940142) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 1130533257969762312) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17043571204103) (lf 1144009973803499566) (lf 140751447949392) (lf 17043571204103)) (node (lf 516139) (lf 1135002771930857502) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 7896125296833490157620) (lf 1925349) (lf 1925349)) (node (lf 3416479) (lf 138004548419692) (lf 3416479) (lf 3416479))) (node (node (lf 1515657) (lf 1080976071694614604) (lf 1515657) (lf 1515657)) (node (lf 97926681115943860034904130) (lf 139646433230878) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1117024664621465828) (lf 109957605818432) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522881) (lf 792724803009429512) (lf 3522881) (lf 3522881))) (node (node (lf 10920724715757726105608) (lf 116553869934608) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535388872717) (lf 7527055302971760164908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 1135019264605683788) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3187075) (lf 1044931880103510030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 139648916504606) (lf 140749837828152) (lf 2617368583)) (node (lf 93089501971846011145191444) (lf 16912449552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778315) (lf 918829987938271278) (lf 778315) (lf 778315)) (node (lf 140754200363192) (lf 138000521609230) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1225023080250851336) (lf 1144013272338382900) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548349) (lf 954863182198259742) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1080962874132398132) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 13154345028) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 12080021544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727060930605) (lf 16912449600) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539277) (lf 7674728314962298044424) (lf 3539277) (lf 3539277))) (node (node (lf 59926403964941) (lf 918828887084204048) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 100067101294636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419347177) (lf 138552827412566) (lf 141303419347177) (lf 141303419347177)) (node (lf 10938990608) (lf 1153030366190682132) (lf 10938990608) (lf 10938990608)))) (node (node (node (lf 1122313) (lf 13087014952) (lf 7674728341350577111096) (lf 1122313)) (node (lf 65424767508503) (lf 1144052852273938448) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 9298113871936450363438) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 138000521674774) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1482901) (lf 548928) (lf 1482901) (lf 1482901)) (node (lf 4362592287) (lf 918844280247222302) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 109963377180726) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 16846028880) (lf 3326247) (lf 3326247))) (node (node (lf 125906229436549) (lf 136353669611587) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 963880277192015912) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091597) (lf 139654620758080) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195235) (lf 792711609138135052) (lf 3195235) (lf 3195235))) (node (node (lf 8707709976289488486564) (lf 136351119163408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226405969936) (lf 9371864818334892130348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577880243) (lf 9298239993616737894484) (lf 16577880243) (lf 16577880243)) (node (lf 117660831105040) (lf 6789149506826970382372) (lf 117660831105040) (lf 117660831105040)))))) (node (node (node (node (node (lf 286725) (lf 16643285008) (lf 11812503588) (lf 286725)) (node (lf 1433647) (lf 918833285130780688) (lf 1433647) (lf 1433647)) (node (lf 131955422757064) (lf 16644407340) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727329300533) (lf 1135024762163822678) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13490004103) (lf 16644595752) (lf 1153035866164822072) (lf 13490004103)) (node (lf 65424633159703) (lf 6442778654) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353237) (lf 1080959575597514798) (lf 16980353237) (lf 16980353237)) (node (lf 141304358953199) (lf 138000521789476) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12147925125) (lf 13087014976) (lf 12147925125) (lf 12147925125)) (node (lf 4228243487) (lf 13690830878) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 7822338321638029361206) (lf 7449927719) (lf 7449927719)) (node (lf 3309867) (lf 16846225512) (lf 3309867) (lf 3309867))) (node (node (lf 8412526040113556504708) (lf 117660831187030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 1144024264971190312) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497500845) (lf 117661166649416) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211625) (lf 6789149493632830849036) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7158066364012550996100) (lf 100066497314846) (lf 130852890460196) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 109955995140112) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544200348022960848916) (lf 9372026947921477763116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775538359) (lf 1130485978969063432) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9887797121270329483274) (lf 810743601377476654) (lf 1153035867104346182) (lf 9887797121270329483274)) (node (lf 35737953542185) (lf 1135001672419213342) (lf 35737953542185) (lf 35737953542185)) (node (lf 193520556818524) (lf 98962489475124) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304291852528) (lf 1130533259983028262) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 14429905047) (lf 13691543628) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 116554675683358) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 8855401025763917086774) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178809) (lf 17181925492) (lf 3178809) (lf 3178809))) (node (node (lf 8486322024707295297670) (lf 139654620758083) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7181279307) (lf 117654187327528) (lf 7181279307) (lf 7181279307)) (node (lf 140203907735787) (lf 138552156323916) (lf 140203907735787) (lf 140203907735787)) (node (lf 3457393) (lf 7674512145478718750734) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 6442737694) (lf 1153035864956862502) (lf 13221601413)) (node (lf 16308953267) (lf 954875276826345488) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068487) (lf 963865983540789294) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957162926262) (lf 138000521592844) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 95667109314694) (lf 918833290969448500) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564861) (lf 12080021534) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 9371864822732938641460) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 1130512370469748792) (lf 3227913) (lf 3227913))) (node (node (lf 1810573) (lf 1144026463994478659) (lf 1810573) (lf 1810573)) (node (lf 125907840344261) (lf 139654620758046) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960523) (lf 954875276826345536) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 936845488643768328) (lf 3293509) (lf 3293509))) (node (node (lf 7181017131) (lf 139646432690192) (lf 7181017131) (lf 7181017131)) (node (lf 100344827885064449117683724) (lf 9297942734051098345516) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722695761) (lf 1135043459230433356) (lf 62129722695761) (lf 62129722695761)) (node (lf 3441021) (lf 7674728318260832927758) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9597689991) (lf 107214463729704) (lf 1062963873080770640) (lf 9597689991)) (node (lf 103915996881045) (lf 1135023662652096528) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 116559910174766) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 137998239694862) (lf 2089211) (lf 2089211))) (node (node (lf 945853788350218387) (lf 954863187500105782) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107765) (lf 1135007169977434142) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 9372026952319524274228) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 138001863573572) (lf 3408159) (lf 3408159))) (node (node (lf 29140078370853) (lf 16912449571) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 100062001020968) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 110016824881924623630630988) (lf 1144030862041055296) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359063) (lf 8560226073697495678984) (lf 3359063) (lf 3359063))) (node (node (lf 11068532865973856059404) (lf 136350984929296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1712209) (lf 94564442964012) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 17046683744) (lf 132507057660081) (lf 132507057660081)) (node (lf 95660598910992) (lf 90170020102166) (lf 95660598910992) (lf 95660598910992))))) (node (node (node (node (lf 1106053) (lf 138551552344080) (lf 140749300858916) (lf 1106053)) (node (lf 11142112669538808283150) (lf 136351521865744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 8855392013067104190508) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 1135039055815114848) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1006739467) (lf 139651063988264) (lf 1153051259327840312) (lf 1006739467)) (node (lf 135802102669479) (lf 139646432772126) (lf 135802102669479) (lf 135802102669479)) (node (lf 2072797) (lf 9298239972726016966702) (lf 2072797) (lf 2072797)) (node (lf 9445881521099734106334) (lf 1130531060825522212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30238650327059) (lf 16643547200) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325175) (lf 1080976068271767582) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 9298077847537477845046) (lf 16040927463) (lf 16040927463)) (node (lf 3457325) (lf 16846340214) (lf 3457325) (lf 3457325))) (node (node (lf 30239724199943) (lf 1144031964036055126) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455614601) (lf 1080976068271767592) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855504637150434525356) (lf 138551887888456) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244397) (lf 140749300662284) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630585349) (lf 109964249595934) (lf 828759099599945766) (lf 4630585349)) (node (lf 132503030849709) (lf 6442975248) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960574963908) (lf 810743596881182766) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905775440087) (lf 1130511267736879112) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 112711552835723) (lf 918829992434565166) (lf 140750776860742) (lf 112711552835723)) (node (lf 16711622839) (lf 918829986595848222) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 7527172400960118521908) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 101166881374235) (lf 3195139) (lf 3195139))) (node (node (lf 1237141) (lf 954875282128011340) (lf 1237141) (lf 1237141)) (node (lf 1663171) (lf 1144030862041055262) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 1144014369366736950) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 81372987424776) (lf 3506491) (lf 3506491))) (node (node (lf 31338833174537) (lf 95660598870032) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 139646433230888) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735727) (lf 1117009269511323724) (lf 140203907735727) (lf 140203907735727)) (node (lf 3277173) (lf 1153011674090078222) (lf 3277173) (lf 3277173)))) (node (node (node (lf 7231862348606289805445) (lf 131948912074782) (lf 936849889374634040) (lf 7231862348606289805445)) (node (lf 64324987412517) (lf 1135019264605519888) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108003719927611542) (lf 1135002771931004974) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775456441) (lf 1130531059214909452) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11678113926) (lf 963877534721294388) (lf 11678113926) (lf 11678113926)) (node (lf 1564851) (lf 136351521865758) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 16644472884) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 1130534360702631992) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399822) (lf 14362001443) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289221) (lf 94564442800168) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 1135019264605519936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227975) (lf 140749300629512) (lf 3227975) (lf 3227975))) (node (node (lf 11611234443) (lf 6442778640) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 98967589650476) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363565) (lf 131955623329876) (lf 141303419363565) (lf 141303419363565)) (node (lf 3383707) (lf 1153035863346249742) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 109964249595944) (lf 2097328) (lf 10134610055)) (node (lf 828761849185206420) (lf 138546787385360) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2056415) (lf 16644423726) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 1130504671472320532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1243022085866012676) (lf 1135007172595253302) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16980091061) (lf 116553870213150) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 918834384642506806) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 16845946950) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044227608610) (lf 17046986878) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 524328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057873069) (lf 1144031961552699456) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375457) (lf 127552476479496) (lf 3375457) (lf 3375457))) (node (node (lf 95119232770189) (lf 95661806960656) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 9298059827641410191404) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419117745) (lf 16913465468) (lf 141303419117745) (lf 141303419117745)) (node (lf 112161125400592) (lf 140749300744214) (lf 112161125400592) (lf 112161125400592))))) (node (node (node (node (lf 1597573) (lf 10939072542) (lf 1153022670682914852) (lf 1597573)) (node (lf 131403519221931) (lf 918834384642424848) (lf 131403519221931) (lf 131403519221931)) (node (lf 16309215443) (lf 1117010366875484204) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260727) (lf 1135043461646352496) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9597722763) (lf 918828887084204067) (lf 108864805060676) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 94562295316510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 7379517383576880857140) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 1130538757407031332) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 47832447049751) (lf 139648916504640) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702584) (lf 14227767326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 12214599734) (lf 16577847527) (lf 16577847527)) (node (lf 3408175) (lf 1130533264412213352) (lf 3408175) (lf 3408175))) (node (node (lf 88859811120685952352403462) (lf 138549404860512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 786472) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1080973869248675912) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 7674728317161321299980) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 548894) (lf 96768164266022) (lf 4630683653)) (node (lf 16107577516) (lf 139646432968720) (lf 16107577516) (lf 16107577516)) (node (lf 990909030104334484) (lf 100067235512366) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310421687) (lf 9127813128) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 918828891447050372) (lf 136351120121902) (lf 1044949470544724048) (lf 918828891447050372)) (node (lf 499755) (lf 95663954444318) (lf 499755) (lf 499755)) (node (lf 876579) (lf 9371846808334429126708) (lf 876579) (lf 876579)) (node (lf 3318163) (lf 138002669371472) (lf 3318163) (lf 3318163))) (node (node (lf 1220745) (lf 112156629106755) (lf 1220745) (lf 1220745)) (node (lf 55531042086981) (lf 131948912312350) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899593) (lf 9372080996614564446262) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 6789140484234552836104) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999397) (lf 109955994861584) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 1144052852273938472) (lf 59928551710789) (lf 59928551710789)) (node (lf 9372026984762366017710) (lf 1117010369022967884) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3309943) (lf 828759097989333006) (lf 3309943) (lf 3309943)))) (node (node (node (lf 2617319431) (lf 138549404860446) (lf 1071957878195994680) (lf 2617319431)) (node (lf 64325255864341) (lf 786448) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 112161863598126) (lf 761931) (lf 761931)) (node (lf 140754200477880) (lf 140754333827084) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 44531361882121) (lf 136351522775092) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056371) (lf 900819985864507422) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1117009267900710964) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1130512371275055172) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 786499) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 1135002771930857512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792478765) (lf 786496) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293515) (lf 101164197019656) (lf 3293515) (lf 3293515))) (node (node (lf 1417261) (lf 810742494416699408) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 9371756731943835041836) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363537) (lf 14362083414) (lf 141303419363537) (lf 141303419363537)) (node (lf 1597475) (lf 140749300727828) (lf 1597475) (lf 1597475)))) (node (node (node (lf 13355901063) (lf 116561319460904) (lf 17181311092) (lf 13355901063)) (node (lf 31339772796967) (lf 1144046255204073488) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967398977738) (lf 954858784957300782) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1153060609606910140) (lf 137998642348052) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14295408787) (lf 112155286855744) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 16643522590) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 136351656181814) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 138001997791302) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499013) (lf 116561319559252) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 918844280247222312) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091621) (lf 136355548889152) (lf 139104396091621) (lf 139104396091621)) (node (lf 3514795) (lf 135249057988616) (lf 3514795) (lf 3514795))) (node (node (lf 130304007577741) (lf 963865983540641808) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 8855355984270085161004) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 1080980466318442580) (lf 1990771) (lf 1990771)) (node (lf 1597456) (lf 1153035863883120662) (lf 1597456) (lf 1597456))))) (node (node (node (node (lf 1597575) (lf 95668450738206) (lf 1153030367264423972) (lf 1597575)) (node (lf 131403519221903) (lf 1080963973643681808) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135158341) (lf 1135001672419639340) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 16845275163) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 909820592747806859) (lf 94564442800163) (lf 127556503011396) (lf 909820592747806859)) (node (lf 1515577) (lf 963864884028997662) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 9297978767246163886132) (lf 17114587351) (lf 17114587351)) (node (lf 141304224751857) (lf 1130512369261789222) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12282159251) (lf 954873085252239432) (lf 12282159251) (lf 12282159251)) (node (lf 175926223011896) (lf 2031646) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781927) (lf 954863183003811894) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 140754334580840) (lf 3424565) (lf 3424565))) (node (node (lf 819750800901554310) (lf 139651063988320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044945627757707400) (lf 116554675683368) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438324271) (lf 117661435084876) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309935) (lf 9076734909961325903884) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 116561319460894) (lf 1153022670817132582) (lf 11074084997)) (node (lf 12282405043) (lf 1080973869248479248) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 9297978763947629002798) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 1130534357481406472) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25840603766799) (lf 819754099167117364) (lf 17181769832) (lf 25840603766799)) (node (lf 516123) (lf 1144009971319816222) (lf 516123) (lf 516123)) (node (lf 1990885) (lf 918833286473154612) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 138004682637422) (lf 3482023) (lf 3482023))) (node (node (lf 101165137297544) (lf 1080976073842098252) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681079912863791333380) (lf 136355548889118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 136352864206912) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3547567) (lf 6789149491433807593480) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786378440740) (lf 6442696720) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59928820162573) (lf 7822203208151649861676) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 1144026463994642508) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 140749300678670) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 139646432993310) (lf 140750643134532) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 17046683664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1007711) (lf 8855355985369596788782) (lf 1007711) (lf 1007711)) (node (lf 2056315) (lf 1130511268139532302) (lf 2056315) (lf 2056315))) (node (node (lf 1225023080250834952) (lf 1144021519816441908) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362575925) (lf 963870381587218462) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 136351522226228) (lf 7047258149) (lf 7047258149)) (node (lf 3162391) (lf 16845930564) (lf 3162391) (lf 3162391))) (node (node (lf 1368227) (lf 16107724912) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 98962489376808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 17046683712) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244369) (lf 107761266884616) (lf 3244369) (lf 3244369))) (node (node (lf 59926403915789) (lf 11543085072) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 7896026213243641315372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856721) (lf 139652339056726) (lf 132507057856721) (lf 132507057856721)) (node (lf 4496539664) (lf 114359142055956) (lf 4496539664) (lf 4496539664)))) (node (node (node (lf 40134926016521) (lf 131948911853603) (lf 8560172056890246201400) (lf 40134926016521)) (node (lf 30239992635415) (lf 94560953106462) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 9371900848231422787630) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 1130512368188047382) (lf 2089087) (lf 2089087))) (node (node (lf 1745045) (lf 1597504) (lf 1745045) (lf 1745045)) (node (lf 8523358271) (lf 13422362654) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 7896107283534492270646) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 1130531063778312272) (lf 3424553) (lf 3424553))) (node (node (lf 810742502000967812) (lf 1135023667417153620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 109957605818408) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091565) (lf 1144052852273938496) (lf 139104396091565) (lf 139104396091565)) (node (lf 3228003) (lf 7674512144379207122956) (lf 3228003) (lf 3228003))) (node (node (lf 8707655931444491223180) (lf 1135002771930857488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078755344) (lf 116559775957036) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16309182643) (lf 9372026969911710318676) (lf 16309182643) (lf 16309182643)) (node (lf 10939531280) (lf 91270471270436) (lf 10939531280) (lf 10939531280)))))) (node (node (node (node (node (lf 548871) (lf 16644333584) (lf 1044931881579905060) (lf 548871)) (node (lf 61026049810471) (lf 12080021520) (lf 61026049810471) (lf 61026049810471)) (node (lf 16107839692) (lf 138550008840236) (lf 16107839692) (lf 16107839692)) (node (lf 68727329169461) (lf 1117024663345430614) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13490004101) (lf 138549404860456) (lf 12348981304) (lf 13490004101)) (node (lf 93696104730989123407855654) (lf 131948911853598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810645) (lf 136351119573038) (lf 1810645) (lf 1810645)) (node (lf 141304358953183) (lf 1130504672546062372) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14295408773) (lf 131952334995520) (lf 14295408773) (lf 14295408773)) (node (lf 8523341871) (lf 954875276826345502) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 918834385984782390) (lf 7986798663) (lf 7986798663)) (node (lf 3326251) (lf 16846258284) (lf 3326251) (lf 3326251))) (node (node (lf 1368103) (lf 1080981565829988419) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 13690830888) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127393965) (lf 13422559304) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309929) (lf 828759097855115276) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1089541) (lf 107214597963806) (lf 11006804004) (lf 1089541)) (node (lf 8781505959783715651726) (lf 112155286831120) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308438262509879316) (lf 9372080991117006307372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672231) (lf 1130493675550572552) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9887797121270128132100) (lf 95661806960675) (lf 127556637229126) (lf 9887797121270128132100)) (node (lf 1405154423445291048) (lf 1144008871808172062) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1585320401457348688) (lf 1080962874132135988) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304157634800) (lf 1130534359494672422) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 118209782145171) (lf 13690830915) (lf 118209782145171) (lf 118209782145171)) (node (lf 680003) (lf 1080980466318344222) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 1080963973644025910) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211577) (lf 792710509358055432) (lf 3211577) (lf 3211577))) (node (node (lf 31338833174565) (lf 1144052854756982908) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996939) (lf 131948912312360) (lf 5167996939) (lf 5167996939)) (node (lf 132507192090799) (lf 139651667968076) (lf 132507192090799) (lf 132507192090799)) (node (lf 3482023) (lf 1153002877996924942) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 10939531294) (lf 17181229094) (lf 11074183301)) (node (lf 16308920467) (lf 112156629106704) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 95663954591790) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 1130511268005314572) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9597698182) (lf 918841538447507508) (lf 9597698182) (lf 9597698182)) (node (lf 1548467) (lf 963869282075574302) (lf 1548467) (lf 1548467)) (node (lf 1892547) (lf 117659824472116) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 16845832248) (lf 3293449) (lf 3293449))) (node (node (lf 120958896734348) (lf 1144026468625399884) (lf 120958896734348) (lf 120958896734348)) (node (lf 112713432342661) (lf 1144052852273938462) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960491) (lf 112156629106752) (lf 7449960491) (lf 7449960491)) (node (lf 3342661) (lf 11812274184) (lf 3342661) (lf 3342661))) (node (node (lf 7181033515) (lf 98959536488464) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947084) (lf 9371729710346070769708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657386792662171752) (lf 9372081008709192351820) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3473789) (lf 1153030365788028942) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10134560903) (lf 100066497314856) (lf 1071971072335528016) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 1144030862041055248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 117659421818926) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1130538755930636302) (lf 2056435) (lf 2056435))) (node (node (lf 1220629) (lf 954863182198366262) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 1144014369366392862) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 1135043457619820596) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 1130538759554515012) (lf 3473695) (lf 3473695))) (node (node (lf 29139809902597) (lf 16912769148) (lf 29139809902597) (lf 29139809902597)) (node (lf 963880284776317062) (lf 136351656099880) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 110016382146554406048989228) (lf 1080981565829988416) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359067) (lf 936823497069035528) (lf 3359067) (lf 3359067))) (node (node (lf 11068532865973856010252) (lf 1135001672419213328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750395977) (lf 136350985093164) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419314385) (lf 16644964464) (lf 141303419314385) (lf 141303419314385)) (node (lf 98966985670672) (lf 792724803948953622) (lf 98966985670672) (lf 98966985670672))))) (node (node (node (node (lf 1138821) (lf 139648916504592) (lf 7305739405685070168100) (lf 1138821)) (node (lf 11142328850567594852390) (lf 1135006070465789968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430150867) (lf 1117009267363840044) (lf 14430150867) (lf 14430150867)) (node (lf 13724936101521842143284) (lf 1144046255204073568) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 2885787659) (lf 810742501865848876) (lf 1153052358839484472) (lf 2885787659)) (node (lf 135801968320663) (lf 783720896249823262) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 9372026949020989390894) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 1130533259848810532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 47830836371475) (lf 138546787123235) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325167) (lf 136353132675102) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 9371864823832450269238) (lf 16577798375) (lf 16577798375)) (node (lf 3506477) (lf 2097179) (lf 3506477) (lf 3506477))) (node (node (lf 88859811120685952419553314) (lf 131952334995552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595147913) (lf 136353132675112) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368015970476) (lf 139651399532616) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3260781) (lf 7674674273965792755724) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1409392645) (lf 112161125400606) (lf 882802295128490022) (lf 1409392645)) (node (lf 11879694508) (lf 131948912050192) (lf 11879694508) (lf 11879694508)) (node (lf 990909030104334484) (lf 9371756733043346669614) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775440055) (lf 1130512367248523272) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11610988677) (lf 11678277678) (lf 13959594064) (lf 11610988677)) (node (lf 16711622837) (lf 11677319198) (lf 16711622837) (lf 16711622837)) (node (lf 876645) (lf 109963242962996) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 138001058758712) (lf 3219847) (lf 3219847))) (node (node (lf 10134659209) (lf 963882476215304259) (lf 10134659209) (lf 10134659209)) (node (lf 1728707) (lf 1080981565829988382) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 9298239977124063477814) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 82472499068936) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999399) (lf 98959536406544) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 136355548889128) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 9298113888429124780108) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309941) (lf 792724803412082702) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1105927) (lf 131954482479134) (lf 12349472824) (lf 1105927)) (node (lf 64324987412501) (lf 1144026463994478608) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 1144009971319963694) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 1130533258238197772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9346855575561) (lf 98966986031156) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 1135006070465789982) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 138550545711156) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 138001058267192) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572064459407374) (lf 14362894422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 136350984929320) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 1144026463994478656) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 7231952413996934955016) (lf 3260743) (lf 3260743))) (node (node (lf 15772000427) (lf 138546786926608) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 7896017206044386557996) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419363561) (lf 16644735060) (lf 141303419363561) (lf 141303419363561)) (node (lf 3441023) (lf 17181032462) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11208351879) (lf 112161125400616) (lf 140753059053672) (lf 11208351879)) (node (lf 846776247694688404) (lf 139646433230864) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 138550143057966) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 1130511268542185492) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10182981059645083369476) (lf 1135014320695902262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548461) (lf 117653516058654) (lf 1548461) (lf 1548461)) (node (lf 15638241445) (lf 12214337590) (lf 15638241445) (lf 15638241445)) (node (lf 3260709) (lf 1130531063107223622) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 17047249022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 6442975272) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 131948912312384) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408225) (lf 129751499767816) (lf 3408225) (lf 3408225))) (node (node (lf 97318390243469) (lf 918829986595848208) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 112161729380396) (lf 53331750395921) (lf 53331750395921)) (node (lf 8892402629997261095088) (lf 17047683198) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 112163272884240) (lf 7674728322658879438870) (lf 112163272884240) (lf 112163272884240))))) (node (node (node (node (lf 1138823) (lf 13086556190) (lf 107763145932836) (lf 1138823)) (node (lf 105015240155303) (lf 12214255632) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 9371909854331165917228) (lf 14430134419) (lf 14430134419)) (node (lf 65428660084791) (lf 9372081028500401651824) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11476770955) (lf 11544059948) (lf 114362363281476) (lf 11476770955)) (node (lf 9076626847213796245654) (lf 900814488306286622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 7527091336166825705524) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002361) (lf 138000521805862) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 47832446984199) (lf 139646432993344) (lf 47832446984199) (lf 47832446984199)) (node (lf 1441187619047702584) (lf 14362001438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 131953610063926) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 1130534363923857512) (lf 3457327) (lf 3457327))) (node (node (lf 100617059360903) (lf 138551552344160) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035209) (lf 16107044904) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574827) (lf 1144024264971386952) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211631) (lf 1153030365653811212) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630814725) (lf 1597470) (lf 1107982276497424422) (lf 4630814725)) (node (lf 1466419) (lf 918844280247222288) (lf 1466419) (lf 1466419)) (node (lf 120960574849172) (lf 7822239238048180518958) (lf 120960574849172) (lf 120960574849172)) (node (lf 140204310323415) (lf 16845438984) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171471) (lf 1135002774548742190) (lf 9076843033735778336848) (lf 1171471)) (node (lf 499739) (lf 1080959575597105182) (lf 499739) (lf 499739)) (node (lf 106994141370981130044981282) (lf 112162266251316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 2056368) (lf 3326211) (lf 3326211))) (node (node (lf 1515669) (lf 112163273048140) (lf 1515669) (lf 1515669)) (node (lf 46734412128261) (lf 16643784734) (lf 46734412128261) (lf 46734412128261)) (node (lf 136905372803273) (lf 918844280247222336) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 8560027915313891016712) (lf 3473729) (lf 3473729))) (node (node (lf 57727112224777) (lf 112155286552592) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 6715398563727063498796) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788374702) (lf 9371909871923351961676) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3342711) (lf 936845489046421518) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4764803079) (lf 138546787147806) (lf 101166881865784) (lf 4764803079)) (node (lf 64325524299797) (lf 16107044880) (lf 64325524299797) (lf 64325524299797)) (node (lf 1007709) (lf 7822338317239982850094) (lf 1007709) (lf 1007709)) (node (lf 136905708339384) (lf 1130493675953225742) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1224988445433233416) (lf 1135006073083625524) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056363) (lf 918834384642424862) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 9298113875234985246772) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 1130517868833275972) (lf 3522833) (lf 3522833))) (node (node (lf 352291) (lf 1597536) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 819754091852234792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722662989) (lf 16107044928) (lf 62129722662989) (lf 62129722662989)) (node (lf 3391821) (lf 8560117987306438590472) (lf 3391821) (lf 3391821))) (node (node (lf 24741897609229) (lf 819749693805658128) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 7379517379178834346028) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363505) (lf 131955757547606) (lf 141303419363505) (lf 141303419363505)) (node (lf 1335363) (lf 1153022669609173012) (lf 1335363) (lf 1335363)))) (node (node (node (lf 13356032135) (lf 117660831105064) (lf 140753998577782) (lf 13356032135)) (node (lf 31339772698647) (lf 138555109113872) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 8855392014166615818286) (lf 1810525) (lf 1810525)) (node (lf 1153060609606779068) (lf 140754333892628) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12147925139) (lf 524323) (lf 12147925139) (lf 12147925139)) (node (lf 4362592311) (lf 138546787123230) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 1135007169977516086) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 1130538759688732742) (lf 3260711) (lf 3260711))) (node (node (lf 125906229502117) (lf 1080980466318344227) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 13422362664) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823949) (lf 1135039055815114816) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539297) (lf 17180983304) (lf 3539297) (lf 3539297))) (node (node (lf 130303739076749) (lf 95663954444304) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843385361) (lf 1117004869317263404) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986913395) (lf 1144030862041153620) (lf 7986913395) (lf 7986913395)) (node (lf 116559171977232) (lf 17181098006) (lf 116559171977232) (lf 116559171977232))))) (node (node (node (node (lf 1204363) (lf 107214061027358) (lf 114360215797796) (lf 1204363)) (node (lf 131403384938639) (lf 136351656099856) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 1144008871808598060) (lf 64327672045637) (lf 64327672045637)) (node (lf 13798700558169410289718) (lf 1130480481410842632) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1155085) (lf 107213927219244) (lf 17181474884) (lf 1155085)) (node (lf 35737953558581) (lf 94564442800158) (lf 35737953558581) (lf 35737953558581)) (node (lf 17047478486) (lf 9371765743541136310324) (lf 17047478486) (lf 17047478486)) (node (lf 1157564759124410608) (lf 1130517866820010022) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 14429642899) (lf 963880277192015939) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 16912449566) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1117009268034928694) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 138004547928172) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981531652258) (lf 136355548889155) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044949476249747592) (lf 1080980466318344232) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503584177088541573222) (lf 13690994764) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3342703) (lf 1153035863212032012) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 117658683621406) (lf 7674728331454972461094) (lf 13221568645)) (node (lf 12148170899) (lf 1135017065582231568) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 918829986595995694) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372063017957968363702) (lf 137997837041672) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 25840603750411) (lf 98966985769012) (lf 17181802604) (lf 25840603750411)) (node (lf 1007679) (lf 819754091852234782) (lf 1007679) (lf 1007679)) (node (lf 1876163) (lf 8855355988668131672116) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 16845766772) (lf 3547567) (lf 3547567))) (node (node (lf 253979) (lf 1135019267223158860) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 1135039055815114782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621465800) (lf 1135017065582231616) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178821) (lf 8560036922513145774088) (lf 3178821) (lf 3178821))) (node (node (lf 10920940888539839889416) (lf 131948911771664) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928551661581) (lf 7895990184446622285868) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 1117024662674341964) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375485) (lf 7674674275065304383502) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617434119) (lf 139651063988254) (lf 140750777352262) (lf 2617434119)) (node (lf 93091568025198314593337364) (lf 116554675683344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608356753915930) (lf 1117004869451481134) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 1130512367651176462) (lf 1024123) (lf 1024123))) (node (node (lf 1543675923) (lf 100059853537315) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 100062001020958) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 1135006070466150452) (lf 7852630117) (lf 7852630117)) (node (lf 3277079) (lf 1130531062973005892) (lf 3277079) (lf 3277079))) (node (node (lf 1400995) (lf 2031779) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 1080962874132037672) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429645) (lf 1080980466318344256) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293521) (lf 7674737322161552801800) (lf 3293521) (lf 3293521))) (node (node (lf 11068316684945203691532) (lf 954857684640038928) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132620) (lf 819749696624312364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856689) (lf 16107044960) (lf 132507057856689) (lf 132507057856689)) (node (lf 13086474256) (lf 8560226080294565445652) (lf 13086474256) (lf 13086474256)))) (node (node (node (lf 9740061023700435124228) (lf 131948912074792) (lf 1153029269094957112) (lf 9740061023700435124228)) (node (lf 65424633258023) (lf 95660598951966) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 963865984212058158) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529086) (lf 16845553686) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12147925125) (lf 116559171977280) (lf 12147925125) (lf 12147925125)) (node (lf 4228309039) (lf 109957605818398) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 900819987475267638) (lf 7047274535) (lf 7047274535)) (node (lf 3457321) (lf 1130533262801600592) (lf 3457321) (lf 3457321))) (node (node (lf 1026919682631049378) (lf 1144030864524427348) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 1080973869248479272) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057627309) (lf 112163608428616) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309923) (lf 792716007184711692) (lf 3309923) (lf 3309923))) (node (node (lf 8707709976289488486540) (lf 1144009971319816208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 117659287601196) (lf 132505178579145) (lf 132505178579145)) (node (lf 1126035163082014898) (lf 9372081013107238862932) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 13087014928) (lf 8560036937906308562980) (lf 13087014928) (lf 13087014928)))))))
set_option maxRecDepth 524288 in
private def p28216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69288fc329223d43c624490f0832713fc0aa91af0325080e034815d043206820fec1fd0592080a8dcc6310cad468605f81188def16fc29246df80be05548d086df0ded46de0358368a36b145c1b443d589e20f52872c30b21c91bee39786fa896706bc25951b3a2b214a28d8c49d226946be8ac852a889f113c294511787420da20d1c15d0345108e211876f0ec31f0c3b0442b805a020a214c42b08510a3e039815d051e445a19fc321067d440e0aa81928967055427f84b2851705741459102834714740d15199865601d4223836aa2cb150c3bdc5a3096e1e5c3de877aa273120c21847b7835a015428491988f63124c89c40098a0200223ccc50d0ba614f23c5c7bd0f151ca627284210c191b860d682790dea459230fc7b30f31046e3e68729058500262a1861f0f621edc3de872f0ef61b8425b8009023546b6174826ea3570bac16c51a982ba440a8ccd1650bee187c8cc86fa886f18c414b44338866118c21b51a78c6211321aac32906a9462e237846b08911d1616982208dbb1eec36e44b384ee064a1eac329008a0f52256c4b3096212b421e918b04f61d443a2861ea2cb05548b251a58a86159a8d1c20105a609ba8d0c0df023544ae10c912a8df31be43a843d587ae0d4a1e6c3d5079a11d28cfc50306b5467631084d2a3370e1c29e51998e5e1eda8cbc20504651ed63de877b096d1d163b587b48d6b1ad43a251658a1245920d1c28d034546560e982d8a32714042d1518782aa142c0c941f389fe09dc8c39159232507ae0f981eb05b11be63b586f8a3231d448c88524a327135c29551918ed61e1a8c7c35b089f1d243c1444d889a11a4227511980ee44628c6c40f0895462e283843d06b946268bc80570d8f1e1c04182998ed61b1a14bc297059a0a628c3c1550ded1b3e3d986ce8f3705540d681910d86020a37bc4ff00be064a1b2c32b06c91b7e37b82718f361b7a136c271058e09b2881c0772205461607e84870861460e17082dd05be2f4a8c0c46708c20c34348517f8c5644ba2c9c15b008605f22c7c2fb092a451225dc5930976163a8bec65f090202848a1856303ca45ee3e3870d8f4e1c32388c73d0e2145e627e852aa2ef13d40c24429885211d28bac30b052145ce1fc83f11b3d05be0a9803103ba05ba8b8c10904d545be04a80c4a2db025405a46458cca198c35046418c8213143225063a0ca419c2df9062a2d70a243e787238f721c8a8b4c4110bfd459e04a80c6839b057c0e68024a2cb09e40c951638036134a8b0c50b06b70c8c1ad515f8646018c1ae46ef8dde1eb63cd87aca2bb08f416c515b82ba146426946c38b721b0a8acc5b90f051d7e3b5875ea2530064894515787060ddc7174e7587f2272a128cecf04a239d23b1c7b90ec517e626986670bf211d28aac50d0a75454e16187310f9a1ca28a8c15321fa05ca3e0c2f906291aee3e086bb229f1dbc252514d85c219b219ec32106791d263dd8748a29709e45b0514982a605ba336c65f0cd91c9619084db06fa0cf237ac2a70dea1eec392409983960264062514787de03628a2c4550949448e17c9122a2870b9c2b18670a2830b8423e8491227f129c22ac31907931dcc3ba8738878b0f1422a83c8a27b11e425050d78cc6121433d46af8902156486b4679891219e233bc6630ced1ab600586af0d5944ee33286210d2211a42ff5139894e1a0c89bd0c90ed944d61878694a26713740b75131855a1962897c30d0d1d033610f80cca25b0874065512b82ba144c0d05129803e031a893c24505b144962458406a2470b8418c47278dda1c9a34ac6650d29448620784748f5f0e1c35c47958f761e5235ac6b50f5d447e27a804b06a51bce3b58744833b05740ce46ed8f7a1bb235cc51106d1085e35c86f28427085c10982d88137026c06350ff88ea0b2c0a346e3a1fe1b8a1b3c32b06cd44760ae81a286d30cac1b4511986564462889d1130dc5446e2ca82268d831b0437151198a3e0da288bc51d0345445624380fd028d444e3e6876ca22303d40808024a21f072c113510d890610ba1b6c32b06d9442e88084a6a2130cac28f836c834b057428f81a48d931ecc3645107890e03f421b46db8f361b6a3c6c7b30f19441633186788e831ef43a051038a3e068a3b2c7cd0ec91c2e3e1870a8d831b043b684a6a203434c3b750ff8f9a1efa87ec7450ed61bc287dc54f0b951a3e332868e8f971d043de87848f431e842e4471d8e3a1ee43e245418396088a29fc53f09721502265c4c5099616ca3d2c4b9097616ca3d0c7cb0f9a1e8235ec6bd0f4943e614d90f785a608aa87ac15f02c20b62879c1cb03fd43c633182f10b0e19ea86fc2f721bd43be35e86d501b143b6870831497db0b8416f8beca1d71ccc38dc7c30e3543a6196832f08e9435686a85caa1cf156c0f250e5847a438e0e582e905b143868698732a1bf08e414450dd8dd616e63dd86f48b6f16dc26185b88197032c00b80cca1b71cc418a47798fa61cee18a86bf8d7e1cea355c6ab0ef212da38bc7a70e2d1c4e3e68712a1b3103c21850d78b9219c486ac7a321a71f0c3e050d1827e0bec18c814d219f1cc4866c7cd0dc5432e3e886e98eea1ba2864c7cd0f95431e18c831d8f961f34398431b892a2c72159c31d05660c6a862c13f092a0bec0a544aba18a379a254c4ab08a612a2862c3ed1b45) (q (ReplayFast.packedGroup 6 0x451c8ebc6d50dcd0e3e277803d03010dae1c7836aa3ab463c12982a6a3a7142c0c840e181c2092238ac4ff00aa0a24881823905fe1c1438a8210867f108419f40cd80de0332384c11b0e1207922e8c5d10a7947463988318a33713b48cd51cb89ea472a8e1c0472385473e27a804b06ad47363998316810700ac04151cb80960d528e4c21922dd471e1058288a38b075411a435b89f2170c1ad51c389de470613181828f5f01dc3d7518f84a6463a8dfc0750d714686274833ca31f139c0b851098bd60e4429e472787561532153c727054d43e603691668d871b0c0c8444f8a3e06821adc44f06b540a611e830b0529409e230844aa04b12e40c0502385d243ca810c10321b1406608f80e49fcb13bc0c047478e8e085c0b84fd1a23a06840c190e503013eae27a81828ea70e5c3a7c5eb0a791d3627a81808e4307bc0c046e1840a08ba25ac03d02f90f8e03586b887bb01ac1c78088871300fc1ca808886cf025403280c6851313fc0d8819084e31c84144419587ba11941f1411989fa463a001c0031f5501863b684a48007065403080690a26447413981a1040a0d9c1ca81350262000c87c838906de017480b8323203240947e88fe5230e00d406f874b0e9a1d3c30f82710dc2046425a8752a033407c1f890251fa2461c01a874b0e82409a1c4c595237d000e80f838906ce01841ca819506de405c001900480c304ec030500f894a1b76383876e895f08f41334061832a01a41c4901f06ce0dbc0989021202246fc7f285c3230e1d343a4861f0f0613f429284af00c2168c81482050a3a0682271c24509c51b3e0e984d2871304ec0ca8069026a0d9c1b7901f0d9e0e248d09019237e3f4419084db0a3e46a427c85c3006a04c429281a104e63f943c1820500b2037c36e87950232168c05c84b50d513e063c285248d9f442480789cb026a28a4152826d140d022e8c8835a800701a428981a1040a01748df91870e961d343a086cf0186022c001808d1f0200e48119026a37f401436d9024a21306540349108a34340641c790209ffb1f2c292475381721ab237dc3f91bad1be61dc8724871340641c49016832b3eac7fe83670df20dbc8df91c122c21d4c37d874f04e2142c191805b02aa04ec098813520223f947e88277006a037c0ca91a10d6d47061b38395202d409e19e84e5204d46fe1b386f921f30e3c80c50e7861a0b6237cd0e706ce0dbc7fe90190df204ec7fe91610e921e0c81090f90a56136481351bd89ae171429250e79ffa439c7d544b380be12ca873c13b21f204ec02d836707120dbc810901121ce09dc8de519f821e1aa2873d0e7202d408e1d983b9016a07d481150e789b6064a3dbc0330f6d0cfe272833ea03700fc27683528df313fc285901a86cf3eac802919f06ce1be409a90e7027600e4899901900ba0c8c8de8fd120223ff406f815504ee4584285874f0ea609c437d8119032a082c05f90250d6e1e6401a84ed202d46f60988fe48df31be403490e70072022237cc13b06ce467c09890111fca3ff487c82770df240628cfd01f026a04ec808919f07ea09b45ca8cc9054a35528ddcc67022a30d28cfc13b202204d41368a071fa20954813477f8efe400a8c4c42f08de0f6a8bec0690db5450e2188350a26701a404450f9a02240840d78ffc86cf01ac1b350e7a1ce3eaa1b5c06b06d5439e80f8135027640441368f811fa2409c0688255140d437e1d6809c8f9b3a2423a47c3861643e23dec7b909b600d43c28741067d1eee27e835a8f73136c29446f9a2c21be48bb47b787761c923cdc79b22c11ece27883528f4f11a4218479b8ea61e0637d81908eff401c0d78ff88db7086c28c81a080171b6c005436b8a220daa3bec0550f351dd61bd91888d5f197c35746e18a06168a256c0550dc1018603084ac83e706bc0f9477385ce45f23b5c66908e91da617390e68ecf09e43db475d82a644ca3acc65f2285052609f8148829b04fc0a6416d82a605b20b9c15302e505c60a9817086770c8419d434186420d0239ec29f21bd053e09f814e829704fc0a5419582aa06521aec32306b906460aa8190831f05540c7467f8cc219fa340c6610d0119be32f866e8ce3197c33846838cc21a0a36bc73d0dad1cbe3ba87728d631cbc35846b78e5e1ada1d4c76b07511ace3b586b28ea31dac3a846d18ed61b42365c76b0d951d5e3d387588dff1e9c37f46d58f4e1b5237ec7b90df91c1e3e187068e0b1f0c38247558f861d5a22fc7cd08bd1c7e3e6871e8e071ecc381472d8f661d7211dc7bd04751c063de87008d531eec35444b78f0212da395c77f096d1c663be84b688bf1d9c22f47078ed2117a1d4c75507510b0e39682c28e0b1cac161423b8e3208ea0e4c70503911c0e38181c88e031c040e446b18e0e0722005c6b100151aa6354800a8d671acc00546b78d6e002a8c3c05d233d45de0319186a2d3056c8bb44e38cce45a20b7c4e302dd458603191608cf3198c33c45ff8cce17fa346c6650d191a4633286908d27199434941a182ba06820cfc15d033d0ec619683b0830b056c0c2418382b6060a0bfc15b02fd06060ad818086a30ca41a8435786520d5a2a6c6690a9919d633186748ce7198c339436b86560daa124c161049105f60ad817c8cf7198c33d435386520d4a1a7c329069d466628d9198a25701bc89541a580ee) (ReplayFast.packedGroup 6 0x1141ab52e3813e0372970c06903394b7e203917320d14b761a183d8a5b70d142034c1b8ab6306a96ccb9d169a11fc2ad8670a5af04240a352d58b62134a969c63509a54b460e78726a5930bdc87652b3893205327d1c2fb029935ce2458d729c230bbc05981fe9ae70bbc0598137028d26766708e111c26267496884771ae60b847d1854f25913e8e709899d25a2119c6b98fa32566307c96992cf85c21d643b987c905764b1e35f8318a56735cc29b82e1259e0c645d687310e3e4b0c32b8d2d0c220a8c9634fa39ae6384c3518e0f25aa307c2ad814509164acc7d152d588ce0b8496783190e66434c91192d3891636f2968c2af1c214b3e17c82f719164394696499d933a3842966c29d05651c860218720a1ab045424c814a87e315641f890d524454b2e23783d8a57f0ba408480b3028d488e2ac92229bef040c219499d9c2635cc17092bf055e26742a78df7259319c43e486bf175a4a7c9618d2c9bef120423f8dbd1bee4a2e08492c4933b35cc1578bad0a6e26744cc86570c224b0c69682f7253e0a8c39887330e3e434c9638c1f0eb236f41ff82eb254e48fc11f874d251604c41d0528b81f648fc0a3813d007a02ac94552c7933a26649538237059a0b4c1208287030e062464592b1045a169c11152c5868610ca95fc6a3055e4afa961c23d254d4b06269862f03320a4a95fcd73175a4a9c11e8d2d0546422295ec6010f694aee18c92b985f62cea957c40f255d07f60fe8201039608ca95bc16303c518be312862f09a54ad605081e4a5630ba495852b3814236f2958c22d02ee16ae0e581fa8b4f169c2d584d2a28f0c148a351e7860e479a08cc37102311ec633087b086b70ddc1ad527989fe49e292cc2e124b148261839208a55f121c8fd46f789f21bda932c4d924c948b6186922ca55b103c91c51e38936478a953c2eb23d944262769108a38f01548e3423b82b208ea0e4c15703911ac60ab86b08e07055c381470182ae1c021d4c32507514a5e24d92a6a3c30c0c8f051d385da19d28e4c06f2391468601b91a080c7018c8e95257891a495a906c47f2419466e288919a867f00d419f501b89e64a5a3a6c04b0e990e561ca901aa2d3012c8b452ab88f60fb42534107820e051a936c23d021249b2954c7c90d7e448a953c3090d01478624b91e0a54b0b7c18952a389364334864814b04f61a02950c4930949392e7258474a53f0a8c15940db829a475c06d400b811a00bc005529d894a4a6e89b8680a3d3088c113809523d148163148654885301242149204a533161c33c519d861e16b434742c38c4e467213ac2f703860c4c161827504194a5e02181f7030946ce18780ca8513015414446f789ae1bda7ddc39507c53ebe7948fbb03623eba7d4cfa91f5e06a4794435b80c60d6a0c8d1b3032146be8d78190a1fb0f3c2c444e989d243f23cdc0630f3543f601b90fca52b00dc2749148a2c700748b150fd867a43f48a4479b8a161e6a949c4db06794a3e1c2928ea523442c338528f879e447a946c043251949c6275864f24e11eb602592848e531eb430646b58d6a1ca2946c4f303ee0602945c08500494a261cc8088a377082c8dd8aaea50f177c275858ca50b07c4912474f89de1d3a362c6c90d89437686e9148a50706a4040528188960db293fc18324fb098c218527b8936053293cc4d7036214a293bc5250f961eda227c077089d1c3638687368347068c22540efa19a436a005c00b01dd49d6275853ca4e718a4224526389e200fc1c99262a4e3176c29d526f8d2e19da936c2ab04d549ae28685b286bb015c1ae52698a92456a933c32906560e72932c4fb0a55498e1e7835296af09e45ab5151a2a20cf203fc05300fd498624a9248a4bf0bec18b525d890a496e17686768aef15ac2bb84d2a4b311f48ff52578d3a19ca92ac69d248712349214735862e1c8e39187348a9719a42a58474a4a7074411352518aea15a426946d78dae1dda927c07d01b949360588146a49711bc235844aa49305340f3d1130949078e0f382b503c5491e249849515f1428e20481949ecb42647b2837521454916034822aa4870bcc33b5241891a19ca91fc0fb04d9485e16f9216a47b148432b42298c521274348422584520b3c112523b8b5a48da916c63b245948e607e842ea46f0c3c3495235863a1a02919c713041948c628e819e8f8b070c3b940e5882e0392213c4270f8948be2cd922aa45b049414a522b8612126c341522981f6099a913c09f03bd1e861f687a0a44b13cc0c05223890219c2910c5fb01c1446e05b911aa43f4034839921d89e605fa90dc62b0d214866279867aa42f070c0f2475989021d6290ac6070e39484e34d85ad22fd1d8e0738424884f1d8c2135175832e45d2908c5790ada134a907c2fd0d01483617286070cdd482e1528314a413166c3415207847a09aa902c4f106a9480e876866ea40318440858296a3ff0c548fed0e10ce147ee08184308e3b0b9438e866ea3f314640cf51f7a1921a0a8fac24323e7104c07251f1835240ca8f7c4f3030547b607d826aa3d7062414351e980de00928f3c59b0f41479639784a08f431e8434151e386121a04865814c86cb146c1b24e078c3a381a38ec71d04bd478630e8680a3bf0ec423a47c78f8e1d5c1e351dd808e05f28edc10b0c220a528ecc4ef02fd451e05080bd029a))) (q (q (ReplayFast.packedGroup 6 0xc645d2cba50e6119f634d917e81b74ba406d867d1a29348e133848b19ff058c91381468cfb4bdc170867d06311d1e87786e68cfb1d1c97b8731219a19f455a814d091e380233ec731219a378434d868d1632127433e47478e8e3784634862904eb0b8432f8b19027e19f437386e90e2e09d46004ba9813e4c2a5d2d0cd0cfa2c623a3d2f70e6243346f086290e8e2ad49778c7e8e8f378431487310c224bdc5d2467da566375213ec27d023517c68cc813c81b7036c335824b0cfa07043a3869b0d1e1a34166846105d203ec0a38267016607dc0f784030be11d1e97482e101b61d1c97b83188e8f4bdc39890cd254e0b3434a849d1c05036e97480da8da70c4c867814a81b72ea431486110cd6092c33e81c125ee0b8407d92d905d24bdc5d286d30e621d1c67f8adf1a462d9403e849901b6035c1f5809f2616341a3a3c2e10e8e0c4a5d2d0cd174a0b0456f92b31a450b0638f871303120a8c16052d998762ad463f92db022a4b641894ba5950a4acc5d24ba99752321a694c40f23092ea697b82e10632184410a8ba91a51114e23b84530902051c0a680b316152ea6398871f254e08dc8f58ba8a66308dc08d532d860a0532995c23f21c542160ba80ff04d93fd68228ff504ee4212926c10524994c4634d8658a56702f418292b2858347ac160820ca60701ac09e4eada0aa3ab4816820702354bee10085e303f148ce17c9123038648cc39840f781ee04140124095845a4ac404a41c18382378296cd0cf029146ae0a68e0ba19a474263ac74d08651e8e17591708d5f08f4187866521c51a1e867814c838307044ce92fb0d0b1a6c2e3c5370cb507060e08de0868b0be417d8ab4842b34a41518ba88383085497d8cc9133a070470585c70c52189c31586850d0e08c417092f706321ccc86992230e16067c5c5928b25b20d142ad867108ee11fc63a82eb01f6051c04f9216868b2f041a28bde8d0f171c34486870466171c31582e125ee0c6439990d30c52189c3429223033e2e2c31582e905c24bdc18c873321a6199487a86af0cca153c2c285730f451a1617092f706321cc486686848b8f0b842e38e019c021a52705c2e10b8e1a4c700c2cd254d1a166428b351a4e380405e92ee8b8f123c97490d1163107064ce8cc925f60854705868b0d0a165417081c1046246ac97b83190e6e1af46ef86570a42171c8fc855b17822f7c1a28b4c83831a2c342859505c219940e091ab25ee0c64399873721a61af491186570a42171c11991f90a9e2e2c357c6af1c212e2e6838c5b068a2e2a96dcb53054630ea8d5c23d052a0a4c321c519034301cc0d0420f839e0b620e0c2e90b2a321417c91230e621c4c0e0823323f2190a0e0c23d0526061c10781c105b1382e11986550c56416c60dcd150e8f0a8c5ca4643990a349c5d3834583120a8c8164215a5f633244ce8215068a1a9c3a384b9061e1a3c91b849d097a4b0c321499185d609a23a3c6a7246e12744ab830f0d1e0b84981930106321cc486687470c861474357822b016e380a3a3c241254d0d1610a899d19924bec988874706891e8e33882c308ee43a23a3d3110c56189c18787468d9f0b4c16486ce873f0e7496d839e8e8f08d498286af85a64a9a1a2c30f0cca44d42348957068a264499786570a6a08d432b853109a6074c9824345847a0a4c0cc932f265a0bac3674215933a332497d931106de1abc1d987a30d4e085426a83451c161d1c11a8c1a842b1a9c2d785b126220c3c332858b265609047058c1b042a46aa60dcc1b20e51d1e27984eb0e8d4cbe12085fe8e8f08d43a3532d8a6a195a35ac6b5067d1e8e4ce8cc925f64cb434286af0b2a4c446ef92c30f46195a3d4c26904d6011c0c047a385c214849458c010ab6171c3d187a921a61afc96c8671253e11fc68e4747a01a416c82e906f234200dc0da8746a65b0c3c98b85af0b624cac29a865a93230bac87a498f931e2644269532b92ae254c26946af8b2a4c4417084bb080e4c648b986af17e6156c11a9064a64f156c5f953199b724b3c60c5317848244ea988d311264e4cac35393190b0a15cc98b85310c4e195a995c1cb05d20c3c1708665246e1a3c24e90e521ea255c98093190ae6161416193130a3a08ac18c80b70e62433470153298ce24b1e96387c8a64f1994872930105c2377c18c873321a64c969118d9e82130ba40848487028e07dc13651b18c5246c2991d22321c24a7a990cb3524462c2a04ac1cb05d21504113902303f6057404a806f02ea3f4487184c7263f08fc012531d891643a298dc8eb054621ea98cc30f0cca072c174848b0166438c1008261028d4c5e187866512ae4c4a98ac5af0b620c3c332931385d2438c87a824109a54c464ab85af0b620ba4187866521c643d412084d302ee48fa987c95709a54b2e2418343259610b2986c20d04fa0522985c48b028d4c2604f8146a60f4a3413752d38c724b4a982c22325f2089a981c2eb047a0c3c33286390c6a1b3e87a86cf05b14c0617d82f715bd4bfe0218fe4a5fb032c9748fbc9f5f032c9748faea5ef0be497b52fba5d6332297cc06f22394bde17b8c3a8193458c26980230191443e187910ea5eb090416c52f386520cac1cc52f1817a0532701cb371a52380c977c11502914bb60f791cf090e051a975c2af1bc14ba663480bd16314b9e098839ea5cb) (ReplayFast.packedGroup 6 0x4bb6244857b0cf54bae17e8318a5af070c0ef51eb8c560a5231fc51b0c7d384e70991eb16713cfe0da90329e7b0c141838b3a9e633cf479881b51e7d15ae2d2856aa3e311c4233842ea00f4b5c80391f11e914b5e96b81b1036e3fe2971c06500d208828bac12122e94b6e0678f42a5b33d3481c81a920194b5e79981ab1e754afe26384cd0b654aee183911b15094ade28c85b4a0ab40b4105905480fb01f46aa52b581520272958c0cb0139432e20a8623265d1e7e174879e9ebf0dcc7af4f7b8612432a794cf291ef603547db4f279e523c9c0688f44a48b4ba40658fb4a47b121c95f4c3b98763e4a8aac53b22aa143c34746af89320c248f081150d5d48ce182911aa44f098416c5001a07a3d040d99000a3f308f43158292a197072c1108541016e1654865927aa3d7446c70651dba3f248c434751ab844e088428c919380d244727c5cf8b1e8e033c7dc511b8b360854865d0cb2455438e24b92088af315e49585085890e4b5a83dd231034a0674039844c9a5b08f439d90e50cce34b2306c6ef0c1940be170866e9faf18ec34a407da5d601f407d82ed091a051c91f928d0cf53ab630891e29c1f070c95a4e038c224a5a6cbc57d0d3a474a6cacf8d019e3ef2696c23d21ca0c2c33492c08ad715ac3934d238e9a09b2645c10304d9145628a86469877033c7ac4c1b8d2e490a5d2c55d1b7501f603e8de29717153c0f24ab5a42e0b7c3858e0280db01b4032813c8cf345cc6ef445d837a11740a640db8a2641ba04ac57b0cf101f697592c3012a01f407d82eb05c24c0418c87330e16434c60087591b3e122c0a38ddf013e156c5d2407da586036c03e82fd05c20c6439890cd219234548f092a7059a0b4c58c849b24f64a5c915814b016e37543088595021608ac4ced1a908991d9e0918361089901f6961807c83830ccc1e2407d81b60254335824b038201f46f24713a35208aa358c163247d01f698082e106321cdc36a82eb061e199487a85ad01f630049678d9f0916051c953809f015602c4169823f172a255c6c3807d004a035c05b86b1183649147ac46b18d363782357d0cb0295114e94b91db02950fc60b0931e842308b40e5830f0b5a4674982851d0a810256108809505fa0b8418c82e901f609d439990d305c2367c9118dde84fb0bf43584149a456446c93d409581b6084417082fd06321ccc86980fb0e6243248668c7f254e0b3416a82e921c643d412080950b2a169c9158848812b0ba411681cb044e025405b854f0291084617482e10cd6092c0e0821104fa365c70780fb04ea36f41f88523175909f633280db21ca0b8413e9301063109f633580db04220ba407d82750cca439412581c105c21ccc39b90d30daa31fc992840b05c236545d38d271b720a8c03e848107d6421406e867106a60efc83d42118cd6092c0e080db039608b41088d9705d203ec13a8dbd07d6120417092bb05d21ccc39b90d30daa19c42a78bad03fe01f497142118cca0c3c2d686af012a153c980822d0b5a443c05b80fb05d20b8418c87310e664334869814988a619c206dc2e10cd6036c0a486a3133a08c482d821119160bf418c8731156a4a8c9618c3a8423036c33581490d4626741188ec105f2448c3988733219a1c4c38590d305d603ec3b38215153e2cd40e1859b04fa08423b3c2f905c2197c60f876703864cc24cec14905c20ba44ce82fd06321ccc8698b8b190a488c3cf8c5a97170524170899d05fa0c6439990d30e624334174821501f609d4990499d85d2052406d82e11916383c891873321a6488c6de879f81f609d23b3c2e11916307c89192cf03861ccc6de870b05d603ec6914149a5860522107c669041d1cee174817704d106f609f90cd0e264c3408d4149a5ee036c17083190e6243340a48c8b156a4ba493d4149837a036c97492f705c20c6439890cd029249ec58c414985c20c6439890cd0cbe34b460f81491675085624d92f0837b4bdc06d82e1037a322c61d8ab5042a1ac63df87c905834a8c39d4215893603ec10a814d01720ba413a8c5b090204fc0ea85bd05c2197c3388553254e0c6411b873102364324358922b252e1e7c8c9421585c2382a0dec2e925ee036c170866b22461cc439987370e3e434c37f80fb04ea0b0405e8adf16162a1424082a3031219c433792a7247e08dc0b1821523d606f4308923c85830b84891873321a603ec17482750e6e1bfc39890cd25ee036c335824b08a619c433792a7247e08dc1698163133a08548d5854f22461cdc36a873121924bdc170865f23c20b043088ba9223e195432b85e90b9e14b40ff819f013e3ab45c580d901ae1d9c1dc902e975314dc32b42c1a3c60b0210ac2750d4208547eb905b03de4bb40a38f9320fe121c21083bf1b5126764ce8ba8a35749ec56f42c185822a12877c06501112ea66968d97175a0a8c0c4807d03752e9695b923e84fb0b8405e8a9f2642156c5d49216829304fc0a481c304fa48ca06dd2c301b509d6059930a81b7036c06592e91a2a08cc5ca82a31f69036e63480db047a48b45d2912281b731a406d8de10d36345432a92e90c522e9413a4e038e660c6206dc0db01f60ba42d485a51bc231fc70182cd04d5380e34d82e90cca43d498b930e9c0314cc32d4c7f82ee09b206dc0db25d208f4916834505c2380455a8c7f093246aa700c34505c2)) (q (ReplayFast.packedGroup 6 0x3782047c08f1ae634546aa8cc905ba0acc98087310e664334869931726423812047cd151da6355466482dd05664c043988733219a1c6c86993171c0a023c990417f9ae64b7a0becde1055a4d2c05340db873e0bcc16d8ddf046a029c31386530cda0ac411482f3046a0b6c313866d174a050c09d80db0e9a05fc90e91d902fa428c25c839d001a0db206dc23525b23d348068d95036e036c97c466d993608d482d46539bc20ab46f080a7046a377c1cf82db05e6194c313cb6f150a2d745a68bab05f6197c18c866d0e6518860908197052d0e7e11a8d6f172a326c3bc82351ade029c578866521ea377c1148d710c4e0e7c3488461046a2e5409b81470b264d74600816520090e7e05382350c222414310864d0e6a2e947e4848b073d189e6b880a7045208d46b78af10cca1a3c91b86110c4e188432684610e6a4c14367839f846a2e5409b813b028e164c60e8d2b23520e7a6b8c2351ade33cc5ca4af1972a326c06592e923b6491409d8fa923b22bc26b7cde1172a08d415680a70ca718ac3298d551992300468ec2a50f81194e8ec8652930b13ac3294905891a19da44fc487255903269b580c88e6b212444f890511d6261446882fb022a0b8c39a4c8585ba43425b2cc9b16ca2d7414f8b6e988f121c2174ba589762e94203867920c930ee61d8fc2983b04ec8034c19801e003406344bd8306006425e824895e3476c7d749338b0619d23e0c16520051de6158905a8bf717ec1244275890a10b212fc77923c1076e170829f241a43843e040a7814e37920bdc2ef04e9029e03e8cc92486076c330817b1bbe355417e82dd06321cc4399871b21a6097c6dc808f85ba072c17780b304ea35cc073813501fa347411c829f183a096c7688f931eb2058c08d808f019e029c7e181a90432400212fc25f1bc60bf416e83190e66434c39890cd05de483491193211b52126c0a5935b01fa121c083810b032e051c05491f51265097e17e82dd06321ccc86982ef04ea03f48a48de282f708cc12f82e5190a306457882fd06320a94399817b21a635cc9118d7126412bc65789233188d32166428d6e820f121c17780af020d35c69198c5a98334aec5a94215860e08520edc07d199235c411a807d03b60bcc9b2900d172a05946004ba786164d1a0edc2dd05fa0c6439990d3046a198403e8ba718023b043368bab02ca403490f934d23ba076c83a8fd5049e1c12336d0d31d82156c90f866d04b207847ea81d702823e325d3c23500fa2e9c60c8e0d02ca4c64906900d1bea4ce690e859322d2477499c4d7180fa329403e8b6f046a35bc5f28165243e153c2ad92411ae14d9690e8674a64b101c80f4db9a64a378a60ec2ef016609d40fc80e702c6096a5d2cdb9174a30728a4d20d1b95336e16e82df17a1321617e807d19b6321459a82dd26c9384e16e83188d970b84338425f9c263222053c03105de07541d98275014e039c365825f0de2139c8a4537d8c461054224537b8c4618b490845f98a3617e29bcc1490f7d4dde0e182e30e0938462bf8e10a6eb04d40a341e18e161c1412681e0a6e7116433853279b7236ec60e855d1c1936e66dc8559264d36e66dc8c18a5330bc494c472384720bdc9988723050d03be14f80eea6e3433c998536f85e20b629b3d13908de4d9a39ac29f0e694d9e24183e126ce0f7a9b6c4f30b114dae010801b01894636314918ca6d318ac34a53678686102299bc5fd082e092212ec23904b9381659c90d51c094c2e17e930a883310642ff40d59e9a3e3406a90689a57102499b90688293433486481489a3b34ac9068d1ca6cb382c10a50eb84720a7c8755363890a19da9b0cde518d2166c6ef535f84860a529a4d3490e614d6686690c924f648ac05b9358a6bb01f4664535789124d5a9adc2fd0936434418c80b70e624334864814b252e48ac08586110b2a1f0a9acc59504552e2e3858b8aa6af16043394fd7861a3f5a9aac4890ced4d4e28884d2a6a30b1c14a516ba19e4352181c3030c3a45ac8f0534f89de060a9a6cf8d0b2640329a5c62b0ca94d26866927aa68f4334864845305a605229a2c631024a10dc227844c8e6b1cd439e41498612052286ac30121a93eae0258faaa1d70c4c875825c99e7416c64dd34519360a94679534585420a8c652476ba466336a307c76b22c5182e197832908590106021804104cd12c630784b10c154b6e7c78f53019e3efa96acf8725b63ed27e4c5af25a93e668b3807100ca0e6a7c1cfc91f32033c7b14f7f9f0609dc7bf5343828209aa00bc017001a02d29a0c49b0612052a99fc2ed21ad4cf618492a2a67700e4899527b861249ea99cc48307c211bc21a53379bbe0fdc6c3533580e608aa7a0c1af1e8136e62b18db8a667074405590dea6630bdc18941d983b219b28aad155263f13bc1365317a1aa3752987c595016e0892986c40f221b0d0c886417b8d46416a082c10502f609b2985c7790d054bde0af815d044501be113822300de459a97ac4f30b1546563349194a5e34484039822085030c0c24d92970502052a977c66725e949be020804304d9448611382210a3244727c4c2ed24dd3ca624191209e4f3c9c79480cf01a63e22926c48b05d6493279ec31d126f0b7c18c4933926624dc0124e139e7a384a229c49b061243348648452a4370c3490d51d787d6361a06bd1d701ad) (ReplayFast.packedGroup 6 0x143c276909f049a1bac2dc906d205600dc119820523aa018c1399106849b192432684ef09da00ec84f824d205600dc82d918f20d5093632484ef0a6613b401d909f046a075494a902a831713b4324909f0c923ddc324864d0a6a062c844803b09de00b41ba902b218647541398b5e807713bc326864925ca192427584ed0076427c19092f70e7613bc26a850f2056430c85f8153034e00dc12985590aa2156c836904702e645f48c986eb0de2430431886f306d60d0485486010a061aaa01dc6490c9a14d4277824d25ca422481581a7007613b4324909f218610847f1424d8c92193412684ed09de13542cc43e38a6a0f8a2ccd02b213e430c844803704a612c4377817289d31924836424d8a6619248e2906c831713ac29a8649031609349208d3e849b062c39d84eb0a6a19242748b8312664d5c5a4824d16e913a6324864d0a6a13bc275873b031634bc91f8cb312664d5c5e58cad049b157485f418b8e7613b427584ef0a6a13543268649247e34e4126818b16b234041518c9483170934324864d0a6a13bc27584ed0e7634e417084d50c2213a4152818b20fe4244846901505fa0c8430185590aa2054c90591a10e621cfc86486ab0b3219fa274cb61053e41fc84690150ab2156c274418b849a1cec324850f0c9a14d427784eb09da34e426a82a520b641fc848908d202a0c8430185590aa2054c8d0873f0e921aac491903d0316248421c8cfc92474be48d492311f86420c10d9187211d24860d4850b1eb20dac841424d8c5618c4326853509de48fc69c8611049a32d491a8cb0849b14d4315863104e6192432684ef09d613b439d8d3905c2197c3088d91170a33f4491892116060a9409f82fb09320acc83f9091211a405439887330ab2059c12690cd23421c140a5814d0e7e0244089919e9b230bf48a884331b21454617e80fd1b2348d46c88d9388fe181c5d24d01a0fe423480a85590ab600dc8a84cfd99fa18c43158d9299fb33f43148d00a46b0bf424b92351f81441e8c9904696bf42a48cc91a91fee09dc823473b8c9a13bc91f84ed220e14cc39d8b5f0c92193429a84ef09da4ba48448cd3213e40ac96f8421034e3ddc7f1803ba08e00ec89952e98c92430a8ecc49323b2483a39dc73b09da441a39dc6490a6613ac920873b25d24bac5cf52f78c92193484452e98c9214cc27592410e764ba46af92eb8c0e430a974c6490c9a34be15290888e77192432685331aee2ec42779089054a0a8c6718d2f04da08f439d8135176208d48025137892a129c89b9296947b4ba451e83e714914ba61fa83ef1b01468e24991a2946f0fcc1fc8a36a5cb422481581b31eed4b7e81581b321114b1e9a482b2a57708f41549170a3fb0b842ad91fd126d4ae6187868ea55b15bc3934427a41a181c213414f8612053a954c3071e914a7635f82b2a3f30aac8fc51d787de475a91cc487247124ce178893288330bac9364247848e106294dc02b203d1c560d88714a3d34bdc8f4529188fa4a42924d2a90eb1444e249911309494916276838706a924b623d84791259469e09291a698eb040c63a8c8a8c8f191c32b503195a6478457c4ed382ea3b4a645c2af19153cee0798f3a9e8b3d140d49030a43f124c24a849116651de605e8778a43b124c24a89c4a3ef1254184929ca3eb1d644ec49f593ea26b28f2cc31189e1abc6225081817a4cb2702ce05094d3d4628f84d29e630f5c7984f4f9e9e0dcc7a8507da0fa0dd48404d959b2a0d428eed0192065476e249913ea0673d748198f6ca3b347943e851a3a536129a889d1f70ed9439e249920ea1c3124c17e913ea14f12a4851c3c9056541960ad9064a13b0bf43d8508585d64212026c175009941d62be933e83ef07dc91f5019a03242741ba90a6a0cb057c0fd503ba0323d74819c3731ec140661bd83812129404e23d84791a8940168278f47036640127ffc47d08f225f27e0c2e125d53cee20b8f3a9f5f11ec23c8a449f5329fc1594f93891a19ea39ac73513553e4627782689f0f11f423c8d629ad318746b44f7f85fa2e926cac04b1b293d56176867a9e93124c94e43f189120f6207bc2eb07e209ac134815b01ed3cee11f90189e6f0bec18c49f593d643544fa4f3588fa11ec52640c5801e00340624d6b99ee43546b5434f89e20d3a798c4f125c929fe57a8a7f15113b4e07f804c9da304540f34ec180d6383601e80889c0b444c0a541e7892a079c0a5468785f61a1a6dcc665047a439a6d4cda91bea36e40d581b71e6137d66d481b9035e3cc26dccf3503623fea6d4cda91b72069c0d98f309b7340ec0d48f569b53404c7ff81ad1e6d365617480450092468a6b8cd6f205a40cc0dc8f3a9adf35bc7a481af1e8535be0d881ad20a134ae279826c99e73dfc7c34c9b88fa11ec58848a185be0b844504c5188fa11ec6a64baba1c20aca5d2c2e1258e40ba5aed0d30eb12d3624a82fb15e3129c889814c94ff0a8c571490594fe0a8c5544779860a498239ac75913851b3e17c9123126e2a92336c3f507de3142329c47d08f611e46d74627892a0bec924443f8e5e12a21cfc2df05c2279a16dc491087d05fe7e08f55019e3e420bec4850ce5036e17e92b8814f0694226408f80fa029c047830f04664bf2047c08f01b6377c0bf808f172a05f4679408f972a05f464d80db014e08cc921808f0452)))) (q (q (q (ReplayFast.packedGroup 6 0xe642778b9f89a614c45c74b638a6e4bca43ec87d257a2e7a3e7c5d90bf11ebe3a486690cce21b4269851d22c23a6a2f5c74b0e8217aa3d6cb8316f2181c5ac4139827239ca3ccc7291d6e17b4789478f8c2a1ed2394cf130deb198c33286a28cff0a4c0d6914a8117398c770805d09b6022a2fcc6690cca086c95b45278a4e38ea2f5cf251dd21ebc73b45d1808e47022b3cf150bca3ae2293c5e51c55114629884d2852314342e8418b853611cc23385e503160f82033c0670a4e0dbc14891cb0cfd0a6e239846707b64a341ec429185360a440238103269d0dce7768e3706f23bea14dc46708e210c2148c29100ce149c35a8eee8523019c2938e3706f63bb20b9d1571c620dec77540678a4e00f4033934f1f5605cc3078eee82e7149c0338fab007a4d3c0b983731e0905ce3078ede80cf149c1b780671d6e159c126911e80cf149c0b980671dde114475940678bf2019c2938e7d00d23a7416882d50bd60a740d7827705222d8a0b9c5f90496019c034829b0bd63a8473f8277035e05ca2f5c52706de119c238860f1d8e49f48e5429b85363c14228c36f0bd6102214dc5f905a20194236806700d2149c16b82d508e2088437a8eb90a1e143414d84511d7a396c74b91bb1cf51bd62fc801d0cd2199c0ad84d309de3c122fcc03d06de02222ccceed1e0a0ddc2cc45679dba3bb41b88efa8a4f0dbc2938c94849b11cc23387ad049a0f7a293c5270f222f2c76f846d0656056c233866908e613d42fc8f1b10d23a8c1b791cb223e3eac12584712272098c2568ec88a4f2f2c1b783830f32149c29181b10ace446474d456786560d64334847308da119c0ad874d09ea3eac2cf911f2396075443485f90496145c1d9841b0dea3aac75391a51d521e3c2fb87288a4f3b742cf85171e12167c27b84f50ace149c37785bd0f9e1eb47834567a23e0ecc3a681d50f0a1e2c65885430b7e159a658ccb11dfe1eb475a4cb1a51e3c1a3cccbcb06b21e6476e4cad84f22d9a5e5cbcb07020dbc64acec11c6d2f2e782879182b613bc3c84b5f8bb216ca5adc5f707c5248e01686f8924313cc75d48698cd2199c1958f508acb1e2c95e85648f9f19a43318ebb21fa3ad231fc6670cca18fa3d7c373067d1e6626b84d91e3e3c0c9478ef48e7713fc02a873b1d611e4e34f8f1c8f2319a4333832b26a51e261d986f3808607bc8b645e58bca1bca3afc4db09ae3ba477085e30de51d4e33292be8e771cec26d852a8e771e1c14c842a8dfb0efc19e46f59d3e3a6c74e928f1d491bce334866303e24bd2215c38108551bbe26b85bf0a4d1ad6782837b1c6d19fe71b8eed06ea3b72317cedd06fa3bea307ceed06e63b72300c6690cca145c2dd45f18a2e3af22cfc6690cce056c19484f509a5166678392631df515460348e0c8a170fb42ac929089d313a45398563149113a62ae855b1499101626d837322f1098613080e087fb13fc29543e384aa1ad21eec2630b25064627f819087970f2499843ab8b361ec21a9c3f9017a0d4a1b5c2fb092a44fa1b2c2e70ab64a421a9c49508fa2bc20b6c16d21510a9e1b7840482e71bd48bb400b8c92002c0b98049007e193428782a7221241b2153c36f0be207767bb90a906f242ca0dfd001035a069c79c417380160034287836f0c9206fc1b48173215106fe01d850f06de14f42f584e8801700ec287836f0a7a192400581bf03ba17ac83641dd9eee427c1bf90b2837f1924287803b25ee002c0df836f0a7a0d541a984831eee430c85487af2332411c7fb81ad04ee0a9c0ee83e506d641b4126902b00564752153c5df20d907760ee803b06aa0d4c241864920d20f2c82f803b0a1e0d9435c86230886111430741dd80760d541a984830a1e14f497b864d0c9244242ef90a521760dac8cc87af049a3fd4822929b203e06b48ea41bf82da3ddc1bc850a82db3ddc1ba909e801700ec2878649001605b42cc8173a13e0dc4859416d8c9242a4287836f236d002e1b7817302da00ec1a983550a1e14f497b864907ba44cc1c490ef20823f1c8568f97009e019c7f8827700160e3c0ee8031034e4752005d2f704ee05543248f97090600ec287857f0016069c0ee905f269e44241f1400ba15a002c0c181dd00624752005c41b04960ba408192bb1fb621a406f800a82db05cc324816d03ba09341d5416d86de05cc0df803b06a60f5c97b864907fa07541ee91330712410485690ab00ce137c1298ff102da09dc15343fd86de05cc0df803b06aa4bdc32483dd215a31d41298b5a87573eec82f41bfa5ee19240df4217834e40e20eecfbb203906fe1ee91332082069c80e824d20bd05ce1b7817300760d5497b8649218606fc81582532676411c0d38c8b16b506fe126906c82e70dbc01d835307660d54241832900f6143c29e85bd25ee1924308852121863e842a88599216613a43cc85df21820f7c85f85030a860eac26f89cb03ba159c3c487910f261e543af82170b46167c1fe830709261a043e786fd02e640ac0df815b031218bc50b41738062094c0b941dd83aa07741c7902a8b331d4c8364551a1de3f3c068850ba0da442485943e387be11bc8fd436b8076143c1ef83650d720eac3119162868300ac941424d83de1d320c5c1ef25fd018e285915e8077062c1f1803b0c9242a201dc6490c9a422432490c30c9213bc299803b0316) (ReplayFast.packedGroup 6 0xa3602e8eec84c706c402a81908407080c77d8eb71e1219a4332851716bd080e75b8efb04060a3427c808b0b7e38dc1318741071a022c26b80671d9e06e4294878705323b9426b8067080a019c0169293076606e421580511ca21bcc732438d9df6022c10185bf09f20a3471b82630a863b1c26b85210cc606e41c68bb1176617b432d438d88e2119c2168f130bda21fc43e426389f216fc26b80671f01080e131828d09f2022c2df84d700ce0e343c287830e8216e41dd8203086a38b471f8405067e387c1ee8e22886b1d0404584d700ce10d48e38e9b1d52101419f8e431cd60f760f783dc886b022c2ca87410a4e13e426b80670a0615440aa81b100aa0a2488182730869154674d8e59080a01c48b78e428a4f135c03382d705a2081411582891d3610140168e430f124a4a281c4d71d52140c10282888a073b94732840500e245bc7284435840a13e42df8543086a18fc3258f12886b1d0426b8521086a17dc3da888310fe17b432844359dce399c202807122de394a1ddc0671c56080c74b81b10e750e3604584d700ce14921acd2791d2d098e14684f9011616fc26b805d00ce3b547598e2f06b23ff403384051c9207bc2c98ef504c60cfc738435989f216fc26b806705960b5476281b90f721e143a084051c9207bc9a18592851b01740668eec843700f42ca806705ae0b442a890ef1d3a397c115820b18a5080e23684710a3e46a403b828b051a4a02045c05d01163bc42f28eb2823349ac779408b8f22159c19586690cce19940ad808b0a2e134c2d984f30baa3c82045c08b0bca3c1a045c15b01160464490886882333a5c0d88527019b0e34760408b9d62022c26d80671d7a13e4295408b80ce1e143a08ebb251a391401992930766140c2f08ec280bb1bf433486650116017428685b30ba6173c761405d811610d410183b90776033402e928d0b9a395202ec05d086a080c1dc8eba80bb022c21a820307720eec06681190f320a6c03386690cca07c42eb821b1e2a393c75281ef0de606bc2c98e631d96098c2f5805c819b1e6414d86650a063c5472780cd0f4a1c82066c0cd06b1114610e85b686b319a416b82d10cca16cc2db8519044105de8c8805c819b03347228e97008604643cc8359036205dc715421b843614642dd408b9e121e6421a829b08a2022c30b85031e2a170c6d08799053610d404586170a060eec7278ebb03de08d2281c6690cc64db2045c799053610d4228808b086a4a343cc829b03e2080c1cdc3bb1c89080e3cc829b06b2019c101408b8b7a1e6414d843508a2140c03385ef011612e4390839b1e2a393c26d9276873710d43cc829b06b2019c1cd408b886a1e6414d835900ce022c1cdc3b904070e646bf408b886a1e6414d835900ce3c540458e4f07761edc6bf873f07361d2402e91611cc6080c752408b8f320a6c033804303de16f4281916d01151146334866702b613bc22884d312520ee41dd874b0b223c842f48eba8e9719a433185890ee9114627780670cd2198c28984510b12185c75291610e963aec3a087211c9e00cc1dd833d09ca3c7a30bc3b90b823682228c4ef00ce19a4333815b0b7a11441dc83bb0eea16469468cb2886b1e6414d86690cc610d476f84ef0b223b842c485db1dd1164621a8edf0f323b5c33486650b2216f42e0926b1dc5164621a8edf09de1e6476b829b00ce19a4333815b0f9611466d08d7f125214bc26944358f323b5c14d806709fa10d472e805d0ea21e1c75881f1237a3b821fdc3bd01a20fea0f8c6690cc613cc0f88590886b3ac427e852102321e641ac80670cca10d4716839b00ae06c43dd8e9b0ea2033410c87871dc6314c6c7859b0ebe149221ac03d02ef01949444119823205dc73784350282391a02ec05d0f7510d608c81771cde011c3cc8ed705363ac49428ee1077a2e1a0bbc79902320a6c334866302ee3b84279859103e23ac20bbc0e70f32046476b829b00ce19a433386630cca056c2a784511dbe13f426b85c50a521e0c3a9886d17062dd45bf8563077a2d2472381ef0bde05dc3d7915b1dce185c74d417780ce119c331847102ee10d43d68ee48ea7114464a46178e9216e4191815522ee018c30b861d0d562ed42a98b9088a3019c5bb84ef0f32046476b86690cce056c3de84510b823b8c286875309a51f2e1de8e470e423ac23dec6690cce1ef2228c7bd110211445d747bd8a6e14bc44284d282331e6414d80670cd2199c0ad8b79023213bc37e83b9173e2dd208ccb79023200d407387990536019c233866308e210d465884fd0f963c0c2108ba3171215643de47cb8df21f2c65a4cb19dfa3c641dc842117112f2e783928d1c952de608c80e723e21e641ac8067179614841cc8b7908423c2a5e5c11901ce47c43cc829b06b2019c67e8bcb08422de443a8399196219a4333866302b64a342798e4d09a614bc2c44cfd81ce0b2c23393088233119c238842d023132d627e85c50f712f2e78f928d1ca12e7e4388b9e8233046437ec7991df5101601986fc823339cc5e583b90776101408c4cb38bb63952658c4ef0eeb1dd47274405808e13bc202928d0eeb1c8475d44059c9e4a14722411987760ee40338c9516f20cd419b81350eea393470f8057023210123bad28d1e2a1dd471d4c958f320d641cc4bcb8f320a6c438806716ea0d64334866702b6)) (q (ReplayFast.packedGroup 6 0x19ac00e832b055e0a2c9988731219a43249078611089a195432b810b0d46431429b882c851711f417b82a3055e124c25f801501f648fc0c0881702f64a8c43887e30eda09d61f784a682334324866832b234e062c4788493241e1844413844d02164312033c0891b51007600a801d06de02241b784c7097e0cac194828b00ce406429e85e702d9019e145806704ea179c08c427586520cac0b6414f893a11d208cc32b065240ca033c067029e04644a5414f86de1004145409386520cbc13a406786520cac0b68f73051a1084796836f097e131c194832b20763db429c80670c923dd41958f61087a04b47974067929e0a44263832b05160f947b98f611c6638d414684cd065e0a9c1d980671eea1124226848f093a042c2d98f7112ae252c2fb850709ca107420f895d12de0c7c2cb913d0faa20dc395876d219a117c0a780930751019e194832b20763db41b784bf098e019a148c4bf098e0dbc194832b20763db429c84cd065e04642168461090a16247b7829100161122148c931131215644c5418b893a062a146c3291eb90a2e195832905163d747b083711ec50a2e195832905160de41bf909485170cac194909706ea4282131c49506023812126c3cb0951086e1c08f5e84071dbc25441f382ae056438241f1860a0d4a0d1c22d2045062e195832f24e504e6195832f108649cc42f41198906182a068d29f11d103363ff807d11a1022e3ef83ef1061020625c84c30b19019e005853880a301440698383010100f626e8528805b0b9c2ad847d0ce10016002802d1df50016002874d007a13d42e8846708e210c40bd91ce807b00142cf84f70e9a019c16b82cb007a472c8e7839307220f441e783ff03fe022c7648e391c9a00a40668ea3232e1df2066c6630cca147432b87928117001401e91cb072638dc002803d23960e448e783ff1d8e06e4331866501162e6201ec03d000900b60168eb6814702f458d408b8d46196a02ec3ef1b7d00b61f28005049a473c016803d9f560b2c16a9170805b001427a804b08ce11c493f4005851a00b43c8800500f6022c1f283a1223100b60168eb1011600f40338005051a1e440168eb90b8a248c3a0878506b100b601e828d0f22001403d808b07ca0a6c033815b00ba3b7c751802d09c20ee40aa833d0e7e3c640688f17019a141405140d1865619a433386650a2e134c3d285d71e3903367308ea305ae0b4478b822b04163152051cedf09c20c841f2807101463c5c2a186ab0bee3c6c28d911681470874300405d807a001404583e50536019c33486650b8a135c02e8e9b036249e41318783040a16e405183bd1c8e1c8437984b91cba471c2dd8ee281470a343c8800500f6022c1f2829b00ce062a02ec08b007a1714002806712461d043c292791d4100f6783803d01160f9414d928d03e20e6c04583e5053607ca01ec00500f60a343c8808b07ca0e841468791000a022c1f2829b00ce2dd401e81f11e2a06c488c8ea4807b0a343c8800502b63ae475d81b109e621a474b40338b824692002c05d000a1e44759800500ba1e44717838f03aa3b54277808b07ca0a6c03386690cca056c0f887211de2392427083b9080a1d0c3c680330b7a170408c40338cd2199c8d28ef30a1a174c49e84d2800b022c1f2805d000a38bc777803d0346028c724928900ba04e4778803d00ca00cc72f40a3834600f404583e5053607bc00b92888067022c02e8ed50772019c33280330f6e034404687430d921cb405180cd03aa3bcc0c087a50bae3be20d1c05d1d6504e602e808b07ca0a6c0f88eb2800b001409c81a31e0e0cac04583e5053619a4333815b09e607c42f884d28347022c1f2829b03463b840f9c1f11d61068e27c808b0b86019c26d85250f0a1d043db847308da119c2388bca8273001404583e505363c540f88eb8800b001471b8f051dba01ac09c81a30db63c220d1cebf027211c4233842d01160ee41f2829b00d6068c21081351ce5068e8d4851f06da068c8dc8dac834711b4238828b034504e675b806702723a9c098813b1d0207cc766413981160ee42e284d71d42022c1f2829b09fe04e414e81af171a175c32d8b8e8273022c03381391ffa1c9209cc03502723b1a0c5c3a116e903362e083fa800b3c1427c84d7011617042a183e50536019c0c580050dee1e143c1878b0f2a033472e86f31c8e0ef48d281d50dc2168a066c5a3040a082c2278e9a800b3c1404583b909f2135c0338f0b000a0cec3a080cc800b0ee419084f909ae17042a180670dee1e143a08565000a1be20c5c5c10b2a153c1f28eb10bde0ee46d040cd8f0a46f2045c05d1df6080c045818b1dde033471c418b89de1e4471783970522086c779408b84063bec045805d00ce0e3476a8eef06421384277818b238639c477a833f0e7e0efc77c85e7086b193c29d43bf89ee143428785131de63bdc74e85430bee0554355418b80ba0b4416a8ec5086a062c28785130a623bdc74e8293035a32b20c5c05d1d8a13bc04586690cce056c26985031d6613bc02e8ed503161c8443883bf1c91140e0ad86670cd213bc269805d1daa06b47598e9d031644ac3908e5f1c920efc06787ee886b019c21a874f1d6510d676282d105aa143c2898ef70cfe3a721eec5ed0de90e361c682030f223bec33186651e3a0eee2f686a2871b1e4475c82038406) (ReplayFast.packedGroup 6 0x38bc37685b90f2a016c71080710062027c0c8800100be05c43ae8e25233239040c6831f031d0636171800702aa0634141823908a21e3c2d044518a8e150c3844191800a389c0d584ff007a1e14376803100e213740c8831f840a45ba105c64b0c7d00c60028e270cd211cc23386631c3e00c40b7875d1c7607542f1831f0b15016e105805b03210de625f8379097e05cc0028e8d1d4606a45bb8177897e05da1a0ceb70cc619942eb869f0c9604ec22883408707001426e84d91d250d06002866509f60dcc2db820506820e0c7178e271c5206ac3cd44fb800a19a433285170b6a08140bb8341070639047138e211c5213ec26e805b035646ba1c1c38309ba00ac0db85930f0614a42dc82891d3d164e1fe852b09f63aaa294c7830f0e16e414c828900a239621c1c0051d063a4c74a81b1051245649324341800a3a3477e8ea31e363984284805b1c7206a4069834082ef05dc7824379827638e20bbc13b1c6e0e0c77d41739e2605cc75b85d70bf105ce0b984bf1df63c242e18f0482e712fc0b9829d1d6e05dc77e85291c720de48e4859f1cc105de25f8eb702e60a740028177203e2ddc0db85291c6105de25f8eb7223205cc14e80050a52164c27e837923922ddc2d58e271c4213740bb45ab800a06dc72b859f81a628e22c9c00508e611b423384711c5e1f340db8b768a534cec1bccf13000a0b5c23982cb08ce198c3328d8f1b1a362469c85e325f62fb417e83df17d60c546bf8b5d0e6505ce88c813b02e63bf471c83791ddd149e233847122850d063618340897f3c4c327853f0bd23ada24fc25316b10cbe89190cf04290cae1fc913e863f12ec27883da831705940f1401d9e6219ea00ac957003a00544b140d185ba0daa045c2a9205100764b1808b0e62255c195801d08f20cbc7ff831f01a2469c24f40d191fa034443a401d803a022c3b68957097e129c1f28b6303150076045876d003a255c25f832f123a024e23c84a481170cac47e895712de43248738611219a024c862810b089a022c24f831f12d5107616e91448127432400e88fd12de0bf44ab84bf105a022c42c8663012620f423c8529094a210c3bb91e10d7e209c20e884f126e149c40d90e506320b74411452991fa255c4b790c9219a12fc294459185ba482a2b3c3f9214d159617e849308fa0ed22a8d25d20ea1a9229ec3f9095114e6170858e8a530cac9078611089a042c86288368a4f217c904881e8a4b124c904451b87f2143e18383aa8a0f124c13a44e18efe13840d38f3e8a0b001474545038d7619c2266c2d7099913be7a2901e89c340b40d5905089b70c747e044d785f624da266c00503f512fe249849510bd0f3e3a3814c877b0b8491143b585c24512194c29f05ba4dc486a418b92ba0fe43fa411988fa0f3a066c407216500560458665065e062c98e848f002a046434b897d019a244a08cc32f0232252a00ac01512b9062e00a895d065e022c0c5866506521a5c4c5897d122612440664329865e022c0c58015099a12fc1948c1b0b120ef44c5897d128212442068f0f1e22427c85f83b5201d131e16e847b06d510b651e83ed146d107e1bd8f5a87271a5c94c433f855a0cfa00ac9630d360074045839312d60bcc04a801487270e4c48d441d86560ca4045853707320ffc1ce801510b1101625184018eae1dc21fdc3ef06d50dd61878374879f0b841b543cb87920c5a1dfc2f906310ef623e847b12810ee60028fd0865f03f4197439ba486178c33d43978afa495a011c57b24ad005600a8023091a0bcc92b857d016a4dd21c9c53724cd0cf619e907d1ead0e3e39992a4871b433c159438181fa05ea1bac5ad044d0dc62be85aa865f0ca41978c4686db0bcc0a3435989123e221a9c2ed04d50cfe11e830d23d50cf67a7837b070241e219dc2e124050cb617290ed24190c7e331848d21d10a9e1839112823323f4247846d0116490c066c997101a2164444847907f22d34253836b017a1ddc16e82df11721afc46c88a321ca4a7c477408b91fa0334170832d06520464468847d0116233424884a50ede434c338854f054e234c285855b118e224424580b307c10a9e08c801d1186234423e82e106560ca429b839907ca0dac41141398ede434c906411985c2033408c813908fa022c194832f24720a4443b887509220a6e35d920c85230a94159413991a221ec152925f109104660668329065e1ccc869811911a248e4906897482331ce4397873321a60334045832f08fa4614252849112e6483446640cd855e0334953823d08fa0b8409c8119104e0bdc8a2411985c2022c07d82af019a11f491f829105f611f40f3811502310a4609c84bf002a1fec42182fb030205ec498828d87de44fa09cc48f092612542488138819b092c0664119855e4b0c08c428b861a47e208cc2e111d611f42c7882681170b84195818b234e022c47882fd06320cac8d388eb02321cc2045c32b234e062c17084bf002a0ca4197828b08fa022c91c888d13060a8c99887330e72434c397920d11ba0abc07d923f0302217c0bd8495128e09d4409428b85c20ca41979239263625d4998873321a64834066408b8516022c14f82a310c9022e249847d05ee0b84195832d06520cbc99892590e621ce42a790cd21921cbc90784a70c220f94224844d08c2042c1ec90c501150a2e249818b05c2))) (q (q (ReplayFast.packedGroup 6 0x1924921435b82ba056c803835b10f22054431886f014216fa300c2f3248619ec2f086a48bf341547da445185ba11422f8c2fd05f222ea2f7cc1d09c117ae803888a8bcb22a43f489071052446c48a45d585ba0b0a2e8c3f912b5170e2e188070b8b0fbc1fc893a8b87201c45a85bf850602f43a345bb88fa09fa2dcc2ad2689088e18782228b6b05840ad82e904cd16ae15183168b4f0ab423645a182c2056c8d6459f853e166617092c90cdd164e35f8fc08b1711f48174577a4f64c3c915454d85f60bdc41242238b5a088a29fc47d094914ae16e82df111d14a624986828a4f0fe48a0450588fa2e92281c1d7023513fe246836c89fb09647e944fb85ce142a105c4fb04a2082c7f44251850a094481644fba0b209447f5421782ba056c806821720b513ae1ff92dc89d31a0c2e084a686b705740ad835a898b131479944dd82b6401226cd00b206a06a47a544d38c920a4a262c1ad1ff112fe8018f43035240b2259c29f0565127e17d82fd10b511ce04a80b485430a8415288e088db049421b446b893a46321b8c22d06e1119e33182f321e90fee33182f307f643d2228c49b063d109e24a849b1bc90ff634382b287f70c2c11843f38ad20fcc349846108d64414164854c87e70b14167910508ca15321eec18d225d0eee31b8054870716b434a437f94720de61fa83f314ad0dde1fc8c02844313a44ed89e30ab2279a0b7c22702de08821b9c3f916350d6e2708860868f37dc88f8c8a868308f4154826a863f0bec705908083a7074c95642d7891a03c40a3410982124cfa16ac3f509510b0e23d83fa853711ec17d856304fd00662488092802b007c00c8014851318dc319805685071254840427f85c24ca213cc49308f20a6a13bc54f21ad015624e868c805700ac0d4805521ba440a128c27b04ee40da105cfeb04f23f9a103c08f0ff9073604380850049071e33b84610d2243d40b9415389860aac11e84c50972054a0dac62b226106ce1708f36835f0d1c05883da81ef12547024015802a03da0d5c01526f5069e00a8fc88327005498a4191802a4c4a0c7c0151a59063600a92d282ef00548f44173802a0b0a0b7c01524d1055600a921082a70054960412f802a169a041c01524a1018e00a857680bf0054888405b802a073202bc01509a5009600a802480a71274314868c807f11f424985028063103423f8426800300c40298001000a0b2c16a8e8b1d8e06d4134805f16b100c60188053007e000402980311d8e001474581b52232148477684fd0d6a0ddc2cc8efb00ae1bb43c286ef1e121f3c75b40579dda148435a80051d1611cc236846708e205bc99d8e4a807f4464307403180a6000401f80311d423b1c7858e37000a0b54165826900b60dec7458eed0056017c8c780570dd646642dc84b31cfd00c6029800100b62e040298001000a016c3318b8305960b545be8b6b08fa00c41348b588063014c000866500b62e143318b8305a20b540188b61052618c4308923516f500c612580530002016c3318b830062039c11c829f0e3a03f43d640318002014c02d800505aa0b2c018403f8e523c4c75b85d70bda178c02982d708e60b4423380630c5e00fc87781350456149c11780b307bd018e000805300b6001416582d5026a00c6133803116b1016e002806300b63a1a031c005036a06bc741405b836a06ac74c40538002014c02d81350061017e76382531e15016e7828f131d6e17a4029853f0c92000402d82d5000a0b2c134850500af0b5416882931d8e3a8402b8f0c80b70b54239846d05a2119c23885132676464c14a812f21fd014e0298e3680af069c5ab40539e0a3adc78980010bd2014c1f2850500ae0dcc1bf919b1db9015e00282d5059609a47638f0b0366127a029c6630cca0eec77d403d800a3abc74282531d7d00c600280311d0e3a4c12a8e688063094412982591cd9001e27585db0b15000675b8f1307ba0de41c180011e2605cc25f834102ee0de40298031000e01541398005007a0ff43c187870e920a6402b80831d29015e02a80050cca192c10586410872018c0418e88807b0de47898173097e0d040bb800100a600c4003803d0f0a0ff201ec05b00ae0de47898173097e0d040bb800100a600c400384ff02aa1bb401e87b480b705dc48c40579e2605cc25f834102ee0de400080530062001c13f828309fe0a7432e86630cca17dc30a852b1b321e0c2dc8e1d1e463504144820705c2454c18a403d9e2605cc25f834102ee0de400080530062001c332803d170901460e2855526e6046a01ec4ff000a197429587830f0e16e414c82890b3a071c7808e911c3600ac0b8875d00a20b8c38a400784e6014c00286630cca3a0c74f8ea71d2e054c26e85c300be13e401e800700ae1e1474e820b1d56016c3da85431d4a178c351405b8bee3aa2029c005036206dc741403180020de40bb8f13097e05cc1a0800500623a4475384dd00aa064a018c00106f205dc78980050cc6199427c805300aa016c88180310b723a1480f8e950f06170c32592790d3e178c747405386f200040bb81731d3e017c02981331cf1017e0028e83005613e42e186c70079016e27c800500aa440c2dc878324ca3a4c018c4dd0325000609d837902ee3c4c25f81730682001432e8e2b1c6238a471e8e271c3213fc2e184dd035600f41ad87850f06) (ReplayFast.packedGroup 6 0x326064823283b7076c18984d1023217443f841db8fb6215440e8829109620941fc9141107e11cc694882103b620e2268c9070fd207c44544313892a202c48888b711ae085605e8c848313199418690f481931b84189886b11521fa410a8665099e132426084d1019220a405e85a10312238418685f185de43d22d0c7e902ba3ecc2f68fb112060fbc37588f286271fc403386e1042a0bbc33290f5061a0c4c33282ef21ea0bd417083190e62433437589530b4222b4161881c8b430a0c4194313901622dc443885511da02f415183fd092a265210ac6e100ce085448a88bb101e269c2f891230e66434c3758943090209fc2a78313028205142d088db241a25fc86c898d13320dc61f79140842b019c370837112221bac47984810dd623cc45487e910520854866876d0a0e240a1b8c0670dc21fc41b889950dd624fc23d85070eda4334364437185c20dc43f846eb816615fc18946e191f2019c45089530fe220cc24a831f115d0dc61b8849f06321cc4866896d24f620ca36dc495063d06f62a688a106321cc41b88967115e238c41988970cbe070c0de46c9901622dc10a88548d8f0fe41b245df88fa442c906447382c2056c4c8436d85f61f6a189c15f02b60bbc1004095a19a43249a09201252d019e03381d70ffa1f6c24a87e905f604dc24682f3028e201c179829d03ae1fa40098021055e1f9c16e83130e721cbc1b6869d072e11ca033c1d70fc21ff43ed84950fd20bec0ae80130036056c363923f0fce0a9416e83130e721cbc1b69257012a177c033436d83ae08d440190f125561fb204ac2f302ba004c0ad80210d3a0e5c29b80951b5202d41b646c783ae201a25fc15d02b612fa361c6570bd2195235dc4890cf51ad612180e48d57189412282948d3f00ec32d43cd893a103c1e6889e80171954005865a8d2308b4879468785e63e4a33fc2e7175619c2334c4952146129232ec69b055a4d2a30bc3c9126d183e16e861689d70b74307437d890613aa0d7c48b035d086e1be821a87e71a641f9463f890a43621c1c30f070500560088014899b0bb495d42cb85961332317c57325a1078617181e0837b0bfc0de4617853e1c8a307c2f721d5182e17593428bd70be455a434f869e36520c7c2ab031d179614e8df48b9f0abc8b841d3893a44d40e982888b8703f427f45b38b66170a2e2c69726c5170e23d8b868b6711e42d98b928b6b1a6404a45b38a060f5617980fd21ae4b1421983d509fd140e23e8b9a88cf072c70843cb8796129222bc3ef04c51146331936e886b0c3c16c43ab8992130421a40ef85f603bc86a422382ba057c1114371915e02f441941d783ae119a1adc49323cd075e17a83ab0616254c47c81d706b6056c17883710b8a115c228884b10b620bc249847b227e4aac16e87770b662082228c1d706b6056c17883710b8a115c24a8503094e11443bb85b381f616d435f92cc8a0711ec0eb835b1249114624a84a70eee1afc3b6913f05660b7446d92a311790eae0eb835b05ea115c178815f02b60c441d5857d0402027c0a0850308a222c4454881d115a1754452445188a216cc479882907de16fa2d9c5b310b620bc410849308f611b61f7846c8b6712542df831f05ba182a228c8cf1206266422888468757115c26784c9098213442f283ab11622664423911b131d0eae0eb835b08ae17142e184ff01fa03ec49685b3075602f45a643ab90960eac42d45c38b8a027c0a085030b6616fc425885b105e11ec1d545b3903a22b445988a5092a11ec295c2dd0655140e15485b488af115c921446d85ba44fa22bc1d705e20d6c0af866302c20b6418786990d2e115c04f89930b86214222bc1d702be0bc40ad83fb846607e21adc2f102be056c2c380b30401075e26484c102ba056c1ad81d710e617bc10b86990d2e14ea10bc15d02b64b6409d821683af0fec1ad80130042075c05a8143099e13240ae801b02b6031c43982250bde16cc2e7809487f7254c47c896d092620cc457831f05be225a1adc235002600840eb80b50286025434e895e84170b7c18f41d786b60bcc97689530c1e13fc07d80fd025a04dc09a80e708ce0bd40ae815b07f6082c0eb8893105223fc45f8907248e245409f847905c608e41fc8661226e098c253828504f61db47c285031ff5082e18786890462082a0ebc2f50a560c64399873103ae115c24a849310b5115e17a832b12b5075e38d90c9219a14ac0ae845708b211e441c889912fe232495190c505024a5c12d8705050a075c7c243fb88ce0bd430b852b06321cc439c90c90e5e11b418683fb0d4911b668b882511ca0fe424a913c87f705740ad83fb052e11b43088649243e483c2f5461785ea2384185830d0bc9183e27f80fb026a0bcc1ad815d02b6025404782350c1e4b64435460f82ba056c2958f8d25b23d3440a80cf092a4342300c2df08f243821cdc2f3091a0e6a1adc35b045e185c1b6815d02b6119c27f82f5061e04dc3078da910de0fbc300461786da0d6c0ae815b09fe04dc3078da910f1183e179848d099e4a1c33d460b919e0fbc46244dd892a451a150c2a1117e0a8c45e435b86b60db609a84fe86b712341b6835b09b9180643c886b10c221bc44582df08f6476a26ec15d026e04b426e886710c221bc0508cf286b70574233830b061a4dac7938137025a0f9414b860106b6)) (q (ReplayFast.packedGroup 6 0x722202c41500350ffe176834087e718ac90d846907ba46048bf85a9007a19ca1eec2450bfd0f3686591d3055e00f43168654838f198c7c491d305da118c23085750ad2071c03182cd0bfe1a342d4803c87870abc6fb8c8b09ea19542e38063068e1694317874c878318b4311801a8777105499743278b4a0fca192c5830cf50b5e17984ff05ae03e400942bd824602c415cc12d09fd02c605580b100250ade2ad867e804b0ffc01242038406255415b856511f50ade47d89550406198415e82fd056e0ae419280fd12910ae642087f912e20ae423d892f0702226c16f83190e721cbc254853d07ca0fd44c38025123d0c964b4863f12910ade17e84930cc20c9c192847907ba403c42b87dd056e0cac426925510a5080e1018960875716a41dd43218cc60f342e142bf891a4082101c20312d2255415f883485730c9c192813f092a403a101c20324861a5c34e8321128a268c42e82b907aa260215cc99b05f6125423c83dd05720cac40843218d2e245a101d25524861a5c4cd89a307da11ec1908325040605c41e042038eaa080a1bec5a900a50afe24a837c857b255415e8927057a1fcc24882bf07de11ec1d580fd00920c84193832509463b6c76c86dc875711ec1908325075613fa15fc969080a255424883c3057e1f721e1c491080a197c1e188f507de0c9c19284a310561db409f845e8787124432f8327064a0f0a202c47d090224d215fc65f07b90af615f895509220af41be8968857b215c4aa849110560b8423e865f064e0c9415e43c385c20af680782bd22890df609f8325064e197c23e87070ede14fa15fc2bf12a90c8e15682db846a2e9a15fc2bf0fd60b6c1ea890085b711e416d8917121a0c8c0118908864712441fc84a10eda0df409f882a85b7490c34b890c857f0afc1ea832305b60bcc4d18c1b07850c8e248866105b625e423c83dd10990b6e17992ec857f0f5424882db064e0c9415e82bf05f6403c23c883a85b7101416d88111836202216dc491064e0c8c19283f90ace12a43b687770eca1afc16d84410632042c13d82b9056e0b7422f847912f6239c4c0833f119510162488327064a198417e87f307aa252423c832b056e403a1eec327064a04fc80743c3934a16d44cf43578d46023a024c2f3091a007427f804906ae13c434343ab813e10141e1438982164d421bec327064a198424b845e86db0a1436f40218042004c1a6842e868708f4154922c862719c42a792ca85631afc26b42a185c2497a144c55904fd06ce35f81b28147028c6354253a1a6162a111c1ed0169085e03e8a6c840f4c1c99f41dba1163de40d6904883af072c163824303f61a44021801283a708f41a941bf8afa1a6492040258686120c07e9239037e46242098411004a02ac0ad852f074107362538493092a2d120dec2f9227d06ae23d850683530b7c87041a79e9a06b481c418f808e4d3a0c6c2392429062616690f682e71ce4397873121920bf4249847d09d216ea0b8c54f0d0d058687d868680a31564028415f84b218340b84007800e074a0aec00707b9056e00381cc82ab001c1444153800e054a0a1c007035504be00381a68113001c0c74083800e0632031c00702e5017e003815480af001c097403d800e020a012c00700c50086003805e8037001c02b4013804a001e0108143040e413c00982c5000e00840ae887302b6050c27081a902c20a9415084d311a9004e003802110e6056c0a182170026075c3f382a5007a400c82b813509f9004e010815d10e6056c0a184e1042e001c00d801306da1f9c40582a5007a0cb41c4813508661fda009c0070352004c35186650042050c439821702ba062487a82a10a9a0c3c345936b03b617e4458401380420574439815b028613840d4815f042e004c00d85e70a6e0224277803d119e0fd4460415f900e075c010815b02be0574439814309c206a426484c10a76176c0fd864521ea1a84186802109920574439815b02861384260853b0446075c0de8006842f056c0a18161245100f6439802102ba056c25f84d904a61312003c02102ba21cc0ad814309c206a40b08007058a0bbc1758893117e059480182a109a6242a003c14302c247b4010815d10e6056c0a184e103521fa40eb8911042e224c26780070562179c45f803d02ca43d48018ff9054206b448585a706163ccc9b58002856300840ad8161120e156c1349053201241c412988be842f1fa40eb802102ba21cc0ad814309c206a426784c102be41940fc85db016616220a1c143040f058407d815b05d609ba0dfc37d08de44320a1c1a910e6056c0ae80210276401c1d585e70c9e13249388687056200840d486a104460624403936b02863c9a0d4c8730042085a0a8c2dd21c1032623d826280cf06fc81e901503523d62028c48104fd008603388f905c2008432f80c9040e08b42de820502ba05440af849f06321cc439990cd2192434c4b688330fae21cc44b9359252e48ac185850111c60a8c140861512a6496402885610ef500860af815d0192081c2d6830f0456006c01080c680cf019c4b3420780ce259c47c8207019208142398665062511ce170847d093e11cc40789a110b61254195447385c20c6439890c908fa09fc5d284df02a2124c870868321ce150c2e085010bee1f643bd4207840e019c351866501920c4e18785f10469) (ReplayFast.packedGroup 6 0x1c260968667828e0a0605482808b8315f434340e99a522bac384866715d6328c6a887090612079c0858f492226498405e80b9017602dc13c86112496140436d8d4311ee356c62083970092072c2038d57212e165c19b8335066634e43b38703028202a47ee84d301d233bc2b486150b811c2623e8479202643c46b146679946124c6a886671aae0fe4253876f21e2434c382d20d1ab5199e23380231882356c33390808e07027416b46c188f21b0237ec24308a11bee0d58da28df348cc18f82dd19951bde63780891a351bd667790e518811bce184850502e6181c49546ef892a42742538b4d0eda1dbc3bb80bb21a61afc150d0c9252e4334862858b0d960a842fb84df267a0022376cd4d1a8a4834650424d853e0b7412646eba4861a1c2be86a48b27164c3bb46e385c2438236fc1cb045a07e236dc3ef1a851b4623c847b160d1b0623d8db08d6f0fbc6d14685a1c20b745658397159d19065a38397168118263038b068c0333941cb8ce88bf30a7c30385988bab103c24191fa8ba308b40e5849d061e16b41c186330c6e1ada297c5ad2361148608f801289fb0a7c4e444eb8106467206bc283017a035a101c2031ba91006499806284ef10041e24203840609dc26880231bb1080e6a98277040613ac2688a530ba213f40d49255182913ae13b84d1072e3762101cd5304ee080c52986d124aa134226cc0632571080e26881bf1bb905ae16e82fd06321cc48649297219a4d04399871b040618240b584ea84ef09dc6ea44d386160ab431084d8850302bc00942779bae294c26886db04ee354c1fc852105020f54269852f08f23722269cc171be60b7c269428187f20a0429785d188f63672297c49505f60bcc0d490e1226e129c16e876d0eee2f3c86686bf01f6052c159834104f62f72290ca5309a21b6c13b8d5307f214841ea8b33153a1804591452194a609dc6a98a9d0dc22c22140cc170dc236da101d0c92456140430a810d050212dc075820285030b8c864922b0a02433430a933d0502043412d84e982d205ac346427784ee1b6c268866314a643c42908e09165e36cc0d5876d21924a5c29790e503ee13a2297c5d51acd148626890f10db6354c297852108f636d2290ca5309a21b6c13b90f11aa61bec29786a5166249042fc921f0cc6129c290876d0eee03ec87290cd0d7e13fc320814b056607d483b827b1a2514be52984d103ee148423d8cbb05ba1b02290ca530bf2487c19582dd198d136616b8295015e090c00944c9826e195a0b0c52102c107de24680fb055e3d540fb84fe84ef1b6c2688a530dbe1a1426c86df07f214bc13b84c886a71a949214277a43e0fe4179835304ee0f5423c82df0ba231ca342cdd714a6134437d86db0dbe14bc264879f0d0a319a297c6df08f60d4a264cdb7161248cc62c4353a43e14bc19584a705ba1db43bb90cd0d7e0acc14e84c90506320c615933d01f60d4c11e8c388993132459946db89a2306c6ec44d998262cbc64082df0db509de60b84d9177e11e41ad827718151b4660a82df0da11b8616f83f908f602842ae86e32556116c1e3875b0d7e1c4437046e385be1dbc3bb870b0d7e1b8636e82bb126d1b7e6b38d6d07f231140b8835a8dbb02842ae81e48bab2cbc6d985d519b11b4659882c31b691b262c1857100351a166ee8cc7092614ee16e84a089d338247038d2484eb0a0c866876d092a11ec13a44d388f20daa268cddb1baa11f429d820514a6354c17084d3243e17e419584e90d0a2c5c5ff8ddd129a1342342c4670d8113a62fc82e108fa487c37d913e89a7354c29d8a5309d216b434282fb09a619f4598468585c216ec282854f162e1b0408c83e507ea36149658dc90c0e331c6ec82af0d091ade02f806f0d2113a66a98a5309d21adc23e86c9165e47f454e44e99aa613a435bc2fb162d13a66a98a530a0a13a43cf83810d6e1b2637d81188a7714ec6ea452f85fa14ba29dcd5314a60b8429d83190e62433458b828318cd1b0658b82c31b391ade5638607164513a623e82e109d20dac597805116111ace8bd87688d5b125458b46a987521702346c5690b81068e2d6830f045a072c03781a28cff11f425391010eb1199e371920c8c8b3eac1f045c38e06170a2afc1b91e81154e24a86c10505126e24d82fb00a21204170827f174a0c642af85530e624324907922b0a0217dc30fc5a30c3e170a306c667224d098617780b302f60b6413082008bf30bf417d8b3289a70bec26945f18f1a170a2e8c31f1645080e10186b68b8f080c3544009840600222e1c2030e311706101872a8b43080c3da44b7840612da2b4c2030d65153610186ac8a770bec17c8ab283c3434c32f86cb229a11640f04467845a119a297c2f9190513f61f78d9c89d30fe41f78db289c30b9428544d9982e2efc2878c1289a70bdc56e44d1840611f417d8fc104fe2e9439884df0aaa4324873922b0bee14043bd44cf85c21b6a264cab30a362cba262d333002513068648e0283af017c0eb44bf855e31fa250c2fd218e482224fc6070a0911ce1848661027e43348648281023511060e5830b21ca3dec97782cb0332017a0b9c20309360c2416e83190e62432434186810a0214142dd81730c0618148b2442f82e63f02088c49b0cc20bec09f82dd04724c2c92f86d30b2e1cc408890cd023649ec04880c30da2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf43b682c10eed082617082fd09264a841e58209143209e4500427b892607a404880e900023cd45128a2707ce129c3b790d304c334a404c41e981d2000479a81e9146a29ec170858f1389082699e876c83d303a40008091255e0d3c201820914ca293451f833303d108262b28091000202340748f3513662894513830907ce03dc7a4810b0c2203ec157844d005204f4035807e83d30f9c84b40919a5202440748a5c81230234074800103aa098452d8a29088a024415680a4812328a42228f350886136c17082fd092607a450b827d04f6185430d858b0d960c5c98584df0e62150c866847324f6055c10480910b85136e4dd89b10bf226ba222c6110c62439c3e986bf0886283c2598a208887136c8734261811a03a410982610ece01fc014810b14b607a60f489b884c3184487387d30d7e3f0452d421381d228a20f4c2fd09260b84369829d014b195c32a85370d4502665158a33241a280a046c0e914b101fe17780fb1e76199a014c463204d0006878809902f602cc24583b301d207546b980f9026a04b40788645042601dc1b080010052169c03f86a308ce15fc188808d24960f7c2f384c8811b1a8c2bf86230c9209844e58da903d235c203fc1d501d20ecc0598d7302f604d40968213013203e4078864500ee00a41b1848b0caa111422186230a961a7c00d40298d421d047bb90891fee3e848238029035a01fc04686c50149084e059809902f603e40788645025a04d43cf844d00f2147437991a70c4648842b98585000241ec177821321e516160bd812d089a14743118573234e04d407c80b305de41ec0e5873b040115ce2c2857300351bce0bd812d089a1844074838102da4874252876d219229e494b89c08c8b1bcc009416d88fa11e45324099a1e21e7c0bd80e902da01c43a18d7301f204d407886a300260eb403880990166122c177872323de1912391c0cb03f2086403389ca82db05ec09680b701d21cfc1c08135089a18443a186a30e46472c0b68a4123c626d23a1c46701951c8e39180ca8e8328c453b89c108fa189a39fc17b0f3e03e409a80cb08ce1a8c39d8723839605ec09a812d016e02cc177872303f11cee9a78fab07391c8e10c80e91ae6019c22689a91d5a27422afc55f03b510a61ed842907bd1c161fc83ef1b411bee038844c883f001491343af813a492c1d783c084373d9410d841f21251be6298853500351bde31185fe8deb0fbc6d346d789521b5c06e462f9ed63f340678f9e8a97152c31746f380b6437a31fc3f507de35fa2c1c6870b0615c41e082a1003517fe36486868b271c146a842a1882a17fa00fc01f082e477a074c2a101d23572168c3f90b7d03a6074879f05422c8416881f71b4e37c4236c3ef02310b466f782a181d21e7c150847d08f60b4415f8da485a303a43cf86f3054303a43cf82a115d60b442c990cd05063102168c0e908da07dc1508aeb0f3e0b442c9c76d0356350a168c0890396081415790cd21924d0494b810b0c2211348d4857726b208b416886a3080e1bd436d8ff488db3564150c0e90f3e10e4236859303ee18fc15081ab0e460b846d242a188721db43b78777219a432486986bf050649ec91580bb054231ba31fc1f72542081421c876d0ede1ddc86690c921a61afc93d922b01760a84159933d0ded18061418c6c8b2711b4074879f0dd61bec21c876d0ede1ddc86690c921a61afc93d922b01760a846f6446d81d21e7c58e81f70df2164c58f41b383562c3a074c0e9036611f423d846d070203f431f8dc688db11e423e86c121e237fa0d9c0e903660e045908d5d092a0bec6d3846d19a106ce0748d5d01d237bc39d84950e7e06cc61780bd063e2d3417083f90c0106ce17d849505ba0c7c1958c7d191e0e5c0d98c908e7f1cec17d849501d21cfc23390f10e821c96672872519d11d0617d849505ba0cac6fe8e17036706cc906473f8e7603a46f78cd105f6125416e832b0e7d06ce0d987c88e7f374c6d38deb07de0e5c25381391be11cee0748b208e5b1ddc35f82b30a0f0a9454640e98a0e03a423d872d0702368a396c0e908f2141c6e7472b88f611e46d646f983562c12074c50701d210e43958b1d0df2124c666821518d91cae58e86fb0eda1dbc3bb90cd2192434c35f927b245602ec15086eb1bd91ca623d8da48a43048c29045079a52141c23e84790de643c46e846f388f61a1623c8d9a8a0f03a434285070de61be6102846721e20bf424986f9199e14ac6f446f985fa124c170832b199625640b946f385fa124c379872905ba1be2394c31f065631bc1cb8c6a8de70cbc614871918c9141e39486f30a0d1bbe1fc8cbe8a0f072c21c8cb707de141c5a686ef0eda1ddc05b8ccf219a432435f90c5252e042c308924b05664cf464c92b509a51bce21c82dd0de60bf4249832b0e560e5c1618da08e570bf4249832b039636946f48507045a1db43bb8149219a432435f830b218a4a5c18b827b1a351ca621c87288de7124c16e831f0dde0fbc379472989261c8c16e82e10df330a466783970df11c8e17e8493063e0cac62a8c6b07de0e5c3778c6e8d0b03a439186848e4b0b841954723962a2b1417e849305ba1c641958b1b00462c7a38cc6071efd1a1607482fd09262b1458a8b0505ba0fbc283832b0ede434c90686848e2b11ec6a1471188f23542074c0e91ab1) (ReplayFast.packedGroup 6 0x53a1a8c3f516ed0d3e31e829680f30d8403c41db8502050409386b48363076c2af8f59036240f20ffc64d0be507e60ff84f303f104a60cb8129086d0d26238933705b10c5e05e8316813b004c140809c864b11f423d8c60862f166c59042cf87f20fbc62e420f878217ec10742b987da143a14cc3f51a710a161fc8d5683fb07f4575427b893a48ea02ac6290d36194429b8054843b0bf417b8ae684271444226420987f20d6a100c0e10cad07ae2448f54800f04bc0034055881e1274314846b0d3607ac02a41fd817a31020f6c44b03d7112409191b4839f0de41fc8d8883270fbc2a9417986920e720a2c2f10649038617885310d9219ea056c645015a004a000cd290001033e52b83ed148501fe16e81bc803f12ac25340018002007c52c404d8cca072c21a403785de004c14080f9028d00060008037234e04942d380cf032e113a01bc001006e013434d86290ece14dc06781330cb1013600080370d3608a416780530b4a0df417785d1019618a424e804d0896033c20a91630a661942026c2ef0246047c14091b523164df404e805f003614840bc8200806f0004314804d006e1024203876702f604b4067404d8c52127417790cb01f63cec3cf84bf03d6048c098807f0502118c232844901c20d7c00d81cf009a064c89a404d8196051404e804d0a4103860f5834f01c107ae15780fb0c52113498180ce81c33cec091813100fe0a0476980e0806f000431480370ece033c00f802b021628a40b681eb05661cc452d90cd218a136a0f5c1eb09fa271a0f5c2a5054628020a2d1cf07f500de00082ef006e03840a28123023e1c220a2c01f06fe0004314844d223242c47f99043050a285a070c629093a118c232814500521124091811f0a4246d402d91b1256100de314849d05de003407c80af019e051c099846308921ae432b401f80020bbc00f8037090e041c23580fd0a4202a40a34091892a2bc201bc001003e18a424e82ef012200dc091811f025a0a040bd81470806118c0998131089246fc8da865923621a6c06580c784663c9a01bc091003e0004314849d05de10e422680290896033c88c8415082e0034027806b00e2169c063817b028e04f431f840306a20abc12480370c9e42ca01bc0370d36194201bc66503aa038401b901b03da194416c830f0d16082201bd01f09de00dc7f7903f1fb242641b6909a806f00dc94a82b90de20a642158f6281c319940f5830f0465031e000801f0c521134067807106c601ac24e8091249600a406380fb0cca0bbc0a084290c7e18bc34d84c924ea07f2063c629080610246b9869b0ca9024600f80010c5212741778767019e047c140812d028e04cc231844901220e1c32b40918002007c3148767019e047c14082ef025a051c099849d08c611240708465026205ec1b783a10a6e14d43828213001e031c7938233226a02440974213823e1274290805b013a46cc0658695032608749a781f881c344941c59310819f18a424e866505de00a4225924b00fe105420b8281028e03e4009805b013a46cc065869505b2087c2d380e0812317d4048821304f6033c7cd8f9d1f2a2d6c7be41fd831e07f215cd0b7216a3f7c84c842109ca17dc0af427b9ece3d6c7b48b5b1e55084e7a980cf1f1d02467d28fcb1f7e0f8c7e2401f812200ac00f4209a0c6028c7db402b8246047c14082b8803f024413d8209000206fc246849d0cca075418b80a90166101c382801f07620a0423a84151fe642cc221844d216201ac1b180771ec6006c821906109aa1424142802b0425110e332849d091a11d420a863b0d1209240f59060862f06fc27f8135062e43c420387051f050c5e27f81bf093a46cc06581cb21e21144203870520c244b47eb92210d2909ee048848d00fe048c000849d062e112c226841506c609ea18bc48d0c6618dc13dc6c91ea9084e0f7901e841315c434340919a520242074c4cf1651033618d84a680bb0fe402e409180020bbc06685d1012203a432982090eda1ddc86686bf0c022ae48918b4281d3194c104876d219a2bd41418c4a81230bbc00080cd0ba2024424e80b302f615fc3cf874301d204d47c585d70bda17a47eb819520f63eac2f28b98819b000435380e90e0a0332074c49d016605ec09a8fa11eee033c7e7906d225a48dc065409184f60bbc000809101d217440658213016605ec09a817e84f702446b982138ca6428c10440e98d4e03a46b990888123084c048831704f61b6c861906b0bda42ba18bcd73210d09ee35380e91ae64242109c79f0ca608243bb86bf05663562104c4a9094a0fbc24a8b0481d31c1420386a7216502466548d790c0e3582046c3f907de3522000c0e900020234527847b146a024453c81f7072e284453a89c505ba07a61f6836a822311ec525408d812202341cb80e90002124c52181e901d2084c048808d072e09e40fb82fd09260bbc0ea876d21921a0c10482050396044409282ad234e169c18584d32496147c35580a9013a1b2410c81fe84f318b437b41e9a556295a088c1e91372281c50b829f022107a668b89bf03d2282a104ca570b3627c20f4c2dd04f1024600080e9012207a41048a4f14820f9c6948a1114f6299c90e85de841307a4048808d01d2000413d8d291e6a08245268a0f147e0f9c0a8420984120b068d391190b4d082610484da84f3)) (q (ReplayFast.packedGroup 6 0x12545dc822318860f0c62486c713d9088e5dc849513da1b1c624869b01ee080c00c876d219a0bac07d90d5068230c20f1ca8f1556078c34d80f704061244170847d228a0bdc17580fb06822aa20f1c47d0b362adc1b291fd09220bdc1a18ab2833b0bec22a40f7855e4812053c01903ce1ddc08a82228103020405382e918da173c11f8103068212fc6fb8c8b08360abc0fb817b210a31344fe8b55187a31841a380a90e420a8c1f7815b033a41341c88d6e814f020426d82e918da03ec0fb817b157631344fe857518c20bec1f780f7022a0d0461e408198da029c0f18419255e080c0409255078630f43578c90810310640258c3d21aa433439885b080970abc3d18241255e10641758c8b1bee012c2e2933f07aa02047f2864683c72aac55d8a8f05da171415f84cd157a11d45598aa91e7a4782053cc6d0a3e029c92a8c6e814f08c407d82eb055e029c63d8c43086227cc63b85e709fe306c1ff873107f21aec1e98c7d186e4cf482640a7846203ec157847903c62f145dc89d31786306c1ff83f9178e2edc8ec86af04c6184412882030216029a0f1c47901f612542f984e509fe1a1c0b1809f0a9e078c387872f094917ce24a8c4d13fa323417d82df0655147e5558abb151e2ac423c92551836166c0d48abc86870d0c554443189ae2ef21e4c4df0861099e5db855d186d088e35f851e812f0f2426b4041855208f417680fb09fe36e41338041012e088a2f3cc4313e6315c3708bbc8bcb12742ef45b1989a135c5e2459b935a0fe455b451f8a3e30c22ccc11504c5161e4ff8bc7191e1b1c648457588fa11e463d455d85be11e42c7451f89ae2eda288c47d0a7109262fe82488a1b0fbc37744f787f2332a26fc69924b912c65148d571ab61b1c5f144a387ea128a244c4930b3615743d0443185da10c222ec4890b0e3d5221ec2df25ad10c692e92ed0d490eee1fc8c6a8757124c23e8ba50b763f041fd84df0e620fd4864868321ce150c30885010bee168c5d48797115616821bdc2e10a3d0d7616f84a0864f1a74244925a85ff124c17b82e108fa496499885992616137c39885432192439c2fb861b0c3d09c611c82ff26ee09c20ecc23905c61ccc0ec871b04b90086241802083b3197c39887330236434c0ec42c7861a18ac15682c5823a4d7a121c2ad02790046008800d025506961628a9e833f1a4c23484610861067682b902d096206940cf92310a26067497080730f56412c27b905920a23d0c7f48749087a0dec1ae417d8af61a640be4225844a0da207ac24301ea47ca01ec699064e057401e42c582ca2a12031c69726ae17140be82c7058a44ec2b7806300361a3c286865083d7070c22e4007875607ac2c083bb000d0eae31980070b0207aa0c2c2f3091a48640c24083a476118433b403d864e1a640be8575010600f20aac69907560552275c6990a22460431c84ea8abf0b8414f81e12399097e17e825e898313042af43dd8d2e0f720e0c30d26d103fe1f481c081e703cc07f801288bb433422e44018d2e474c1578571080219521eed21b0c5645fc156846908c216c42d783dd003626143394159a2d6135a041c08309c5055e0ab8159023505d60ba80128bbf1a6c90d444185d211022e8c2f90b550e3e0c582a50e160e3a28bc1cb06161bf2112c51722320892026c2ef009916a650a83f91a11139e62e8c61005a2eea0afc4e702bd0b3e16789ee8a6b11f436545118d32496a0aec4b902b913ae31a803d23a505762d4815c83a3074400943b7a2fe0a2c321833e85570c9c34c84eb0aea4412108c69b0b5a19f4108429588c20e0a149c1d10a9509a616f82dd17a9068616982c904d5054e04f83b70a6904a66b48cf4824f196414a82930a5a0682082c63106160bac1558153047a432c2888129232a006c093826b020a004c13481d104c9173616f82dd13a9170e2e68f548b0b0b84285457d82ca4c922bbc2df058515ce1f7867e8ad347d4519455fa19243349a08577021626722a5c30b22b914d63b184fe8a63058432b42d9800a0b6228fc2df184d144615590288a1f1a6413d450987da0fbc4fc43e787ce0fbc51c44fd87de296a215c47b085513ce5a38759154d13be2498b20883f2cfc3ac8aa086ff0b7c1708bf8813b1b6c514405b80b60272103c2ed040d09463088250839f073c1bf40cf8e0a033a132c265083d100634b8400879b1a741e643c38d360f0a15ec11f05791396157923e843b0bec10e44db8002080a0e3c697038d0df634d837c87bb18941ee43f38d320fca0a9c30b02a5135617d86d289a70bc42be867a897b0be417d8ab888eb0be417e82fb157911c617c82fb156d055634c832705da496c23186750aea00f40aa932e889f1bd452e43379aae0fb46a1420f8c62083a19ac337066a1a32222c2f90851110e35f840e886f042c19f4435892a2baa215c67f0eb2158c22d87c68853158c2dd440f85f224da1d8c3b114510fee23e86e287c7295c4f8859b14b90ec66ad8d430f8a2f8a0c2c185008f011c02184fe85b3072c16c4349897a44820a7c349029d0916122801a834f069c82d439d8b7241ea0dbc1b720190ae623d82b88717166c153438785020504072437994e6270c9178a7a86df29d41f68a4e86db3ee40698f4686b702ec05c856885b3065c0eb82d8869f06641a741d7848a06640eb414f8cca) (ReplayFast.packedGroup 6 0x4b9c0ee8b8081e708f48ba829301e506561ec8195061e03ec27f848d027a182c1698241047e0f441e0823507c6055409541a1825609ac03680730e8906560ca83d9061e1a9c07d813d22aa042c0d081b1051e01cc88e8519257106861ac8503056e29fc1318b66832b16b418783d901f6068409e829505a608fc1f1812b093a09ec1c185e90bda178c223828f25ce0d448b38d2303290f8e036933487b308f48ba82eb0cca0a4c079826a81ab493406a43d3847a0a521e8c06f078304bc6958f5487331ddc35f8399253e34f21cccad517ae135c675437587323e64389433d8b8601ba0dcc2b3037229fa14ac2eb04d509b614a814683730a8c1364195832a086c3bb86bf03720cf41598d388373086c3bb86bf037229fc6ac929f04db144469941a185d616b4187834104da06841ba9305183240921dbc23522410ade5d98b71175e0adc5a74351a5e208ac2d68234843712a431f83e7148506e61a8821b1701035625d80cf080e08d485c80d5044106b67bb81ad0372447428990bc876311e400c840d08450eae7e082ff267a1cc21c8c3f914b50e2e10e893686ff124435642198432065c26241ff8c9607fa1b6c36d20c106de83781b71e990b2616982c906fd06b682381ad1eed0dfe7c887a886b339d45cb41d183a24482033c1b11fca019a1a8c351139500b6570802d15250c9e6af90e31ac9028e5798aed01462be20e6c47b039a0fbc4e042318e4e006a076cb3f1386146c5a340df83861acc0164035840603b401a81e304620d6419380df08f6064c1e684db14b649244ee40df81be0f3400086cf0e661ce4869872f0e6a06ac2794359879a00041d843279a862c141e6849509b60dfc18f8a42846308c4193835903c50c9e07681e30462352c0008a3109ba2f9a118c1e3006a03b457a823100022c3c2228aa284632d0c15f815500021b4417c84ef13822a8c16f86b7227d03b610180350462136c957838b064e03b40f180df009e125425287770d7e103c6048565180d0e2e01a823101da078c19392af1f0e03da118cd5901da078c26d823086b30004118c49514b2082c602421385be163a07bc779145103b610185d5006a2c740f1924d09160bac575832706ca000436787310e7243243978f3b055e03ec0a380ab0162148409e806b010a1134308862921ce13bc4e284a31605037e34d80f6806b00d410140a388f20e2a01ac03503c6037c6ab80ed0146084c1ac40a383ee08c420380cf0196028c7db4359961a11ec00089bf15420fbc3e282df21c22cfc60d8b4081db078c01a80df1aae2c6c0768212867f11f423c8dfa8427125417c8001014605348668731081e448c61140a38146295a076c2eb0d7616042b783c12196006c15782bd0426195a06fc03503c6037c19f8001255e0d6417c80ed019e013c2a983aa86e713cc589435da5562c121acc0ed193600041b9431787da2c12076c2af01da16dc0fb82310196101c06790671f6e0c5c1f1433f867e0be42ea8359009e0d0c26d804f07550d6624a90f106b20d7423c8390875727748fe8a5a86bb374c1ae8bfc87230e2c2c782df18110cfe2ea833f06ca136c1b9433fa1e20d64277833f16410dce17c8b1f23fa2a621b2c47d08f22caa19fc4a105be2a6206fc03503c6037c19f849500020d94628834313b2289c27d8a3286cb00041578305057e03b4809834313b2289c2448a34867f078c01a833f01bd0d0e1fc8552867f000416782ed0d7613949269224859f125425840ed8d2e481206fc00113662a549578aed08f2146c57c8c1b15ee031621a86c6809f11f423c8dd0806b078c101800104622c7401a804f09761a9c8398221017a3ef4062916d210a194c1a18552809f03ec15f84ff013e033c1828495000216fc7d782cf145100d607d82eb04063cec245924d028e02ac0588521067e1a9c01a889f261a0f440e79068806b1a9c7f68fd5009e080c0008035068628a40b6839f0b1d00d606f809f060a16fc834816d07a2024482e80bf006a03b436c88050b8d0cfe00082bf067e0d0c5148a51060a11e424a8001228a0b7c4ee4343892a42041fc90cd0e6235d426b8c20867f0afc17580fb0916051c04f8305092a00042df8a29059e11e453142cfa27e0b7c4f2427f86e626e2133cb2707f226ea0f1c0811851029e28482ce8103020405381e304ce0ba407d834108fa136c07d817b186a1abc08a89ff08ae318a133c1e318da0204053826708ea2af424982e108fa0abc4d6832b07562ada133caab055e000496191e483c731b404080a703c6144462041e395560b840f183c30d3603dc5588ab300321ddc35f83b71552241499841e3956e2aac170800115661244285879f1559029e6368081014e078c1338c4118e20abc2de82fb075627c2133cc410cd612542b28586844711f424a8573061204fc32f840d007e3d24930900f0ac21554309861901721aa20f1cc6d0102029c1578aab157a11d423e8aab151e47f455b83ab1359029e0f18223014e0f0c17d847d023209fc1f285090a9e0b3c96581ce84a31a6c11e862b061a049a053c1e3044611f4053869b01ee080c17d81e70216045419f8266814f078c11182fb05c2125423e8119063209fc1f285090e62153c16790cd218a042c19f8251040627d4053832b18ed09461578629089a195c925802907be0f6493792448447))) (q (q (ReplayFast.packedGroup 6 0x1c0408035092212943bc877714621afc20789e4820b056408282070496001c0ac80350922020425287770d7e103c575420795320566176824b000e00d404081590552073c23c820701f613fc257809f02c6358410dc40f0e1a10f2103c1cf08f22ff20e7c24b000e020401a8491094a1de43bb86bf13ba103c51441598922073c23c8c0f02b228641058cf082b305646b041cf860a12440f384a50ef2073c08a87770886284a0efc30503ce045450b41cf860a1de40f3811513ad005e5878b3d07ea00945804007802e31d400341b9a1aa346a0d8c0cf035b4b140e74155a1aa33d2095c005095d031661083f913c901ce92a804a80cf0bdc572401780ce001c0d6836500e603140d880170406124425282df03920abc07d82eb0ede1ddc38586bf037202ac2308147013e24dc15d86b103bd005e03981b105be03140338007035a0d940e480fb02aa04ac00b82070e6626dc8698734840f0e2c39990d303ba06a41b941dd87de2c120dcc21d0c2d06c6062807300ce001c0d6836503922a9454982e105ee06c41018491228906c60e48a93103216f407d820502aa2a9c17f82a314f903160398067000e06b41b281c901f603140d88203092200b400c8267094d00b63b7877721a61afc49b82f7005a2b920d8c0fb00ce001c0e481ad00e603141b282af02aa06c4067838b0e661ce4869872f094e124c1b940c5954a26ac5498aa107f20bdc2179141154e055454e407380ce001c0d6836503920abc07d82eb018a2a545768ad315ee26cc17381b915de124400c85730eda1dbc57490c921a64784338826b15f2153c120869b00e6196a0dcc067000e06b457b8a95086a04ac2b98ae8818b019c00381ad152a2bdc4d980c515e5041623c8b2881571a6c91d406780ce02ac0828203000e49540e481b908fa11e40ee8f86837306e410980aa8373019c00381c924aa0abc0828203015603ec17581b90d3648ec23081470c160b4c67785ad0d360abc08a8263013a38042b584d88373069c67b8cf111be284c67c82e70445069e1808ed0820b019c00383cd020a194c095d0cb03920abc79d80fb05d6122c1358147059a0b4c058812300da04f410391aa820b02ac1098067000e0f347c380fb02aa432c0e483cd055e3cec24a82eb094a1db43b790d3020a284c51a856906024cf47a48a27211218440958656820b1254252876d219a35741848f4926821844085844d005204f40a3807b00d6027c058809d0dad02ae082816f0156080c0e48be305f6069a055c1c917b603ec03381051e76001c157815517c6432c17581b9249a122c1358147059a0b4c05580b10a4201b409e92e3040f01a411585d71c02015a0dcc5bd040a081c0dc821b17f22d2c44a82a305fd06e63b6877703724a7210dc1ab13b9081e1bd89e905862fea0dcc2a3267a2d42082c06724aa001a033c007039204140dc81ad0406019c109847d08f207760ac8d2083a30b7c8fe832b14c9019e00381ad03720724082820302de0bec0f3811500cd072607d82eb068104160dc8007035a0abc08281b10ca607220d8cf3b01f60bac926848b04d6051c11a81b083930b7c0dbc0cf06d504160dc8007035a03ec0aa81051e760bec157849505d605bc11a81c909821db425381b7019d07261bd89e9065630920dcc007035a0b3a0dbd24d091609ac0a381b1859a0b4c05580b10a424b8c09e41ad81f6123427f84e5251a3d520d3c1e7022a2f6a0d0d0d519dd06563958212830311f423c8dfe82df11f423c8c1081071a640414155855e432c31491b1025e4c7c32b412b8bb601ce299852d0592015c1184017843a0c62003c00700e6198c176812b01f613fc09d826b06ce0b341698017235504ae11e82a9025501ce0398d58825703cc13540d586b60722049c1591a6501ce58e85111bd9019e2888be080874b3c4e04007800e3562008c5ed0469001e00882a9026e0bac03380731e76001c58e8495057e0a7415987310e721cbc0498dd30982005e1cd8234800f13fc0038155002e459c11a830f076e0744169804304dd01ce0088067091a04dc27f82a9053a080c095816f01aa06040398cf119f211e409491f68303065415987390e5e006468f416fa4ba4cfc10386a50bc60b34169833c825713fc154829d02de04ac6ac829d040606040cac38d21a9060615987390e5e0064688416f861e137c99f8207046a10cc1698241008a0f5c278916d02dd04ae10180d581aa1ddc35f82b315e9035600c8b1480e71abc6bd4067802204dc0398067090e4362033c01117320a74033804f0cd23562033c2a90636019a039c01105520a742688b1d00e6356203ac11509a901ce159916b1a31019e1b284a50eee1afc0dc8af4802301d407d80112486004427f860b05a60b3409e8067057e0af402483d3091a01cc19e90f90bd217b42eb8375045644648ee8399043501ce0398075832a0d4c008407381f60044921813d00ce0afc1e982eb09fe1234305801d21f20b3416992f10bd217b42eb83a1045644648ee8b8080cf0f4c175839b00cd004696182eb032a1a8407d813d002208d403381231732069c88e84b90a2606dc0c0804301a9019e13582cd047e0682008d2c3032a1a8407d813d0022048c5cc81ad2111004607d813d032a1a8496182eb002209ac16682d3047e0684095807300ea0f8c03385d30bb2) (ReplayFast.packedGroup 6 0x493c2d981a8803b00b40d784d70e624334862810b000e01640d890c91bde439c308924b005a125417d84d70e6243340a680b70e721cbc16f831f00b2122c6e78ded18da11e425180cd05e64ccc1958d8b07ca379c3b3857b05ae00741f841b189ae1ce43978203036214f425482cf87ea0afe6f380251b1506c626b87390e5e006439890cd21aa125417d814d016e431408587370dfe432416f831f0362439c29484a919aa31e468f86110b2a034c3e18ba10377061c0b282a5037506c600c8dd2835f296402cc02d05f6125416f800700b20afc26b831f0e621ccc39c90cd21a61cbc862810b035e008423e86c7023216ec1f283f50a9e0b3c07e846b0626080c86a81b10cba33ea167d0c50216122c1678203093a18a4225924b082e0f7c0588767195e48346c142cfa1aa00646328dcd24263442010c49505f6053405b90c502160c7c167846b040643546378d1b2666197415680f50c56008400942cf892a0c7c17d82cf0406013c637832b0a5e37a2167c0191ba106be01682fb057e001c1678203035e141469482d100130bec2dd8561027e0b7c26b87310cbe055c28284950d8e43340a680bb218a432418f90e70a520eac2fb800885a3374c3038cd0835f0b3c1018d29059e080c01682bf00b2001c24a82fb09ae1cc4866814d017602e405b90c502161ce439790c905be0c7c6f88ccf009e37444b28c6f21ce06a425193330c220f946c6924b035e004c1688d1a859f00b424a82bf09ae1cc439c872f05be0c7c02c82cf0a22433486a853d09520fd417580251b190bae70b8c8d0646345a167c02d09ae1ce4397801900b214446e842c9a19a1cc425942bf805a01642888a5a856f06c408c41a780ea288209cc139003101660168007057e0adc26b87390e5e0f5401182cf04060b2424a82fb09ae1cc4866814d017202dc862805902161ce439790c905be0c7c23c84a306d60cac6c483e5077613dc4ac8deb2666439c308924b035e004c0d382d188e607140b542cf80320b2629e8dcc857f0bcc34b9354856f0f54528855d005909be1378018851f11e4101921f003245143b782fd21a648345a3426f8ede434c566920d168500b60168b1c849b0bf41e5405583522d12016c02d004626e4133805507ea2c540128afc80ab001c0168023158a099c137824d00aa2c52126c02306fe0a3c23e865d049a2b92147c2df094e44fc3bb82f905ee1afc148828f052b1974554428fa4262a02137c007005a2b14277802305be09bc23e8b4705fa09ee0e7831884df06a439684a684cf001c23c8ac5163e181c2cf85051efe2b6417c8b2124262aba016c02d163908fe07e889f07ae13fa111c7770d7e088c15940cd88f20332111c2a5151100b64dc827f044608fc0168b1f07f6099c332849d162a227c2358f29069a0eb4290426789de1b1c5a0402d9372088c11f827f06fe080c133847d07f61b1c8a084a7168211c4593876f005a03f486980f5055a18ac29a86210a9e02c49b34267963e08fe1ea8b148447001c1118ac5163e4834118c7c90d7e0a44541422b854a2a2a111c27f05be11e48708c1b164104761848305189d03d608e80f4843b12f418c421b95962b4429281e282030bdc080847082430ab4090813c841718ac009420785ba067203ac29f00e9040659e8b3f07ba2b82043c3dd15ad004e156862106160b140094039820a342a010c483001e0034080834d004204f42378039010e10241ed41cf887e1ce20d3c4a707f2345a0c9c4f7140d05be5de8c570ae631ea0b1c3ef1b35056617e8616820b478418e84b2820735f40188d6c802f0fe44ee4007820a11e423e84770206005c125800701022c7c92d869d02b203ec27f84e50096027c0b1821b15d905660258a9a820b0414081824b002e0abc0038035092202040ac8c1b038612943b787770e16434c35f840f15ee0b9c3ac8ae9247e122c17580fb19fd056612580070206041401a849101020bac07d84a50eda1ddc86486bf081e2be48f0834115a5041608180170496001c01a849101022a5417c8105154e306c1da8aa4820b092c003808102062a544d580170a362a842b292551549040e00b824b000e00d4248808100e60bac07d81cf08ee11f423d814702de027c64584190326058c10d80df14660f0c2df83f91aed037e6be86af19ed01ce00b824b000e00d404080fb09fe495434383ff013e01cc2a7820708f2037c2f58a2b05a2357a06fc9df05a23032062cdab241236c2049c1a719e1005e1258007006a1244040810501260314842809f15462d0c4e08af5038611f4173877301be0be400b913e818b041499f854f0496024c0038081210a027c55185eb15e9024e062824b020a040c0038035092202040ac847d08f60bac842809f0326024c15484af02c6086c5198c510b7e0fd41fc8d3f004a35da049c0931af1064e4f38be917f20c7c2df83f507f22fb40128c22818b041499f854f0496001c0409085013e031423d8193146217ac4f240c5820a421404f933f0a9e092c0038081018a17ac5188d4b0b7e4a2c1fa8d3c818b0414842809f0496001c04089e517ee16fc1e480c4840f0c142488779094a079c3b781150e16284c90b89d6820b092c003803509220204082820706ca12943bb86bf0d9e2bd2103c1050496001c01a8491010205640b7c16f1f0e082c0b641598496)) (q (ReplayFast.packedGroup 6 0x26bc02ac9bb0272270a022c4a70cfe1dbc4e18b2b21a61b84133841e804b2cfc59381391595008616f84a7227e1dbc15d82f90e16079405089ac80232b0c5848b07004200643bb86bf081e12cc0438aac80070b7c00b8007243e0094101805505f6135c18f82c30e621cdc39c90cd21921bfc39790c5029a435408580b70006004491590e7095216543088cc118be342c06987c303762e3a008c01700aa0b7c1618da68007009400b921f0406015426b8731219a435439c872f05be0b0c18f80030a7a14fc00892551b49004668b832318b9000e0128007002e487c101804500aa0bec26b8731219a053405b90c502160b7c16180fd198a03341568243096a2e1c0b282a50f82000c008901480ab025c02a82fd126e1ce439781b280ab2c4c23d8054812f025c17e89370e621cdc39c90c90d7a1cbc8f090e703560b543088ad715f60ab40529255161a195c1fc8160812f2c4c96786e1168e49545a04045804a080c16f8017000e011426b82c30e721cbc031c0191b35011690f86d100c62c4c022805587de0152031c6d105be057a022c6d10406487c16f8b1315a22cb405086e107de00641478b41227e1dbc92b82bb1715009690f8017040600940ac8045012e292c23d84a4808b056402280171e6a084a022c0fd05be005c179925521ae13fc219854f013e13c402285eb0b1a02d48b6854900c61abc0d7847b03d227e450e830b046a494a0d7c9ef142a135c191873080c70b7c527806314e9056600b89b7138a0bf44e0815924aa10a44e14159937e05649554025a43e00920bec5111499009616f817d002e3ebc012417d802e3ebc4e2815f85fa4512066cd0f00ea3312031c47b03d1009604b84a480432b0c5838139162100763ac858b0c122b0a00bc01717c6008400b806303620094694801d093a001c6a88d5b1ab22bac65182e70d36177c055920d045233bc62081fd0f7e0bd40f540258042018c0d8815f002e080c066802502d20b5469c4169892214fc51940cd82fa080a031c017035e005c0af806300420c8460d8a31050a03346b04063802e080c24880630961057e0108017000e1db43b790cd21a608fc0d8815f02d209846948495210212740038d590156328c621920d189905a65608af7241a34a4576415f84061db4866815f000e005c010823f0362096c2489081091605a46ac9213188105a686a8491210233dc6518c31027233c467a80fd0f4e02aa0afc021047e06c43b790d3002e001c5608af705c604e423e866f15da2bd430180fd0d3610cc8b4902b1fc605940b4815e84b726cc86a8a130cba28c211fc01700c606be21a84b0835b3e1c33786071abd043609c8d7680c7005c010802d98363562010c01717c6005c9238007004228a40168063035a009414c810d094d06b60038017248e008401680631f0e12920bec0191aa1018e51485bd248e0ecc3b6876f219a43246ae8aeb210249ec94b922b0172140402c80631a5243248669341252e04fc330820308761c1c086c47d1ab5018e8698593194501662a285a307521e72016c021004600b2010c021005b005c6ac40218042005c92380170961008600e8017248e00846ab83d507f21c442534021802e355c3b690cd0042007400b800707f200b41018d5d24f602e405d81fd057a1db486492970c22113491585970a0243349a0876f0e360f540c283231aa2328c47b8cef05c608e4086933d0c2a13a412d825d203e10842048385202d00b600e8021002e1db486690d51aba1db4866927b002e33bc19181fc8043005c575401d9452005e00e8c0502fa00b400b801d000e018c8c1823f00b206b4012865d035e00845e982c917c106b602c8007002e05f40319183005a08fc24a82fb003a06b439890cd004211f41958c0280b308fc17d801d000e1ddc35f8058847f007454c41af892a11f425383f517d505f600e8017005a05f41ea81af092a14fc00e801707aa301a0d7c00723062a9c552849305fa11f4253832b07ea2a840128a9682fb005c00e83d5035e1ddc35f8aa71f822a92016c01d13b9005e00e8017005a301454c826902fa008c11f4269800e1ddc35f826905f60162134c76f21a6001c5488a9b241a2a9460d8aa2805b0074602801d153200b411fc00723060bec18c873321a608fc603402d8046007400b802d153205f624a8377227a2ff2016c017003a1db43bb86bf005a05f40d7423f979a48345fe417d803a3014011817c835f0bec3bb86bf035b001c8c1831882fb0074003817d09662f5499e82b282fb4334141801d000e3cdc16e826917920c8c0f140599c262f32016c76f21a6001c5488a9b154e2a8c16e8479241a124c17e832b154a008c5504017803a001c4d589d513be125417d847900b227a40168019094e080c4f2801713c6008c2f289e70bf2275a02cc9df08f2125400389d500b2129c4f2817d0e32279a0bec023002e278a02cc2fb005b001c2e68454803b00b417d8059003a06bc26b87390e5e08fc0be847d23fa0b3c08c417d8a7a12a41fa817d1b1a00946f4417d81fa05f40d6423f805a135c39990d300b2001c11f8ccd241a373a11fc02d003a06bc26b87390e5e01646f682f30b6a373c6f383f9019906c617985b4803b00b42888059005a122c00381af0362007407e8ded05e608fc27f9105013e1a946f785bd09ae1cdc36a82bf07ea) (ReplayFast.packedGroup 6 0x3e40788135025a07942338285094e1db43b790cd21a6063c6b18aed05ca19c486a854f19e243cc3158219052d063e00b824b0272075c31582970cae2dcc0c782192009079610181e1002e032c0fe81e5010e1a6c7e741e59f0e074409c8aed0686310a0f0ca33027228aa0d6c00304963e1c033809703c21dbc86980990dda080c00b809d1ab60b9409c84e1035a2bb410885531885078603382030032129c51583ef1a89075e6b58af683a32bdc1a18c4c83870e4c0014017838603a400b8d59000606fc0e8847b1b450746255806704060b7400f836b0445070e0e18017039b43c400141c39ab20b74395858f163906f60b883c481d30e0400140678002000a02ec2fb00cd004617d8010802f000c00082031bda0b9409c80e9037a070c00b805d1b5a0b0c594405d802e000c6f682e50002080c09c80e9037a070c177847d01fa44540db86a7003e01743b78777080e434c35f8fe10cde095415941b783960c3c0db4017800637b41728001040604e407481bd03860bbc026830f0922292c53189c109c2445403a8a710152287c2d680168387124423e838108ce298c5948df905f60caa0dec2ef03960c3c0008203027212446b08381222a352c2708d75036f16b4116806e81d306dc6f680030002080c09c84bd01d20e0452c8c6d0377133c1b88b0e81d331e40748a62836f37b40018001040604e46b08a3118960e040dacd4b04ea2bd200bc017031906ce62883811f0d007e248801e8363136c00141af85061de4866847d0eda14f467141a9817a281a0d3c54f05be383a0cfc47b08f232e20cec3f907de2c320cac3ef1a050636116854082bb18a432c405380a616941be849d0a6e14cc202815c824f13f46d241018cfa169408082ad0c560c3490981b5024e14cc122418ba1a614d20b7cab70a162ab20b1cb070a162c9a0b0c3170379057e6ba84e11af1057631481ed00a5034623e80d082b3156414f91fe81e70aa4079404b83ee012a0a6c47f031904760b18a50802f065c00b410d85f60472080c4c302b9038e31182a081ab078c61640cd83aa000a01ac24b006902d607182488103092c040404585a60d2200bc22d03ad0026866813f061249ec06a811a8007000c6ac800317c6000c00b8009008a027433f842b092a02844d94045808a000c6ad40978922354a043c10d1abd020e09b84fe808b0bcc24680450a9e19ea022c0031836491c004847b008a001c51483ef094e1dbc3858ca303162db2022c0a1145100861f682772555002600b8d43000701140048495000611ec0108207010501160228003002e2fda022c009092a000c00b8bef08f60114041c4a707de2772022c007008a460c0414045808a11ec00484950006495404392ab094e0fbc4f1408780420b74041c19d0011011602282031a52005c00189db00420b7400482fb092a2fc492a847906562fd2022c003002e002424a802105ba276c18f8bbb18362fec17d807517b2474492a83228043000c0038bcc80132a64001c003001215dc52c8009000615dc01080450e66434c3ac8a5a808b135c0014021a4aa15dc23d82df03d2295a001c009008a008400380030012011456682f3091a11ec4dc80a107de06a404180870e661ce43aa872f094e116c1e3854f220a1a640e6408785be0a4410e850f1519020e00489b907de001c0228acd030a005c2be8082808b00240228087012e0a444d492cf1515025e39990d30eb22c7a043cc1b0012011404382b30e721cbc4dc81ab1641021e1529255010726a43708a86808b001c5624043854a0a7c5b4403d89260932004c0031a52001c00b803d160a002466084d71b5a1ccc02182531b89002601e80170ca6000c58282fb092a10e416f80451b5e29140e8831f001236ac0b7852f1b6101160038017000600f45828045002e00f458282fb093e3692022c2fb092a10e416f8cc3140a47f418f8009197e078c2978cc48087181c6e2403d816a000c6948017010e495416f8685036d000e00180cd012e00f42bb829b14ed00f600180cd012e00860218b4280230be455d4003819a11ec04b801100060b7c0038203004207a42bb8a0d09220b7c03a8a1f007a29c2010c0110406124407e84ff013e0bcc066847b012e121c0018007159a01140a680830d3249042a785eb00420fbc4d640458cd609cc01e81010eee1afc022408385e6020c0a6c2df02021dbc3bb870b0d7e24dc25982bb13621b74570410189224aac59e40cd812e02d600b8da2812f080c04b80b50aee0bec24a80030022007416f80070202033432e80d30ac6111492c81e3053e27aa080c097016a000c008801d01fa0c3c066869b0b5a067a069c1a7141d03362bb847b05be07a414d8a72816b080c04b82fb092a000c008801d05be005c05a83190e62433486a80cd0cba30cc18f8a14819b0b7c17d83190e66434c24a800709ce0c7c0e18a05149a08840f040b5812e000c008801d01fa005c05a80ab08d2461205ac2b71b49025e0018011010e007458f92cf1371021e00b8b04803b0bcc2e24011803a004400b8194803b004400180171836194c10940118406001c00b800300222c3c3688491094a1dbc3bb90d30d7e0074043826f1655021e003848d05e62b342598045881e270455c8ae3126e1b8415581008023005c00180070022080c00b86d1000e124460d804507de)))) (q (q (q (ReplayFast.packedGroup 6 0x1060088a1106de01fa016c01114f229c415c8a4a803b004451a8a2f144e0ae44f640118082001c174801d0cca004418785ad034615e40e5822d031a15b403781910dbe1474132826c80230104003879f0022078c01682f90082001c26d805d012e133c00b9140812f00b402e82e108fa00440f182f90082001c26d8491012e005c89f4097812e017423e801103c6010400381df09b5025e00e80410552094452c405d8022078c0168041000e007402e8097016a03446cb8b1e81a306fc5a140b58082001c26d801d04ea0a0c86687310eda006405a8d9701a102d66e284df1b59025e02e801103c6010400e84eb0552025c1288b42812f010400e84eb024e09d42a98dc50786194a02ec01103c600b417c8041000e136c00e805d012e365c79a89c31da2288204bca771382010400384db003a071c0888ed1143d0176020801d09d6296a021c1b51461010602080430006007411685ad221e02dc02e84db0922004423382ef036e1a4488a854f0ca61294313876f03162b3a039c2ef050243ca021c00300ba00440f180410086004456284cf199d01760df801d81a60174332801d00e6001c187932b016a136c2488d17012e1e7c06784a708f611f46e040d380e6001c200805d0cca0074187932b016a136c68b80970f3e007c23d8dbe812f1ddc35f876d219a4354579929f150d0176069805d003a01cc04b8665000e0c3c99580b509b612440e582e90f3e03ec97780cf097e04bc07984a708ee194c0a38c8b03de01ba079c76d0ede1ddc86690d30d7e03cc17b90d5253e450454540f381e62b5c1de8ae481e7046468d405d81a6025c332801d00e6001c187932b016a136c3cf8491019e03cc955805d003d03ce3b68777219a1afc1598a7f023206e2069c073000e100404b8665003a0c3c99580b5000e136c248879f01a64aac6d140d3800e136c3b68777219a1afc68c90d51f5102d617482a9052603cc11e84af22ea05d204bc073000e136c248801d0cca1e7c872809703660cdc253876d219a0684575409780e6001c00e866521ca1e7c26d8401012e11ec6a54097803e1db4866815515e901ce0398011158901ce03980410022064c08c8cce80e7306c0088ccc80830044651401d802200b4039800309b60074020879f002200b403981e30006136c00e809705f206748a08b1e812f124417c89c308fa0b8413f913e803b00440398003003a10045624073803a00440f1802d05f212540018073012e02d4267831f050602f413a82b50dce433438b8731041a061c145879f01a3343494f8b86816b000c04b879f012e01cc26d801d0022078c01680b50a2229ca05acf3505f202d41f6817c816b125408c84a70eda433486a814b086e288204bc0730022078c0d78a0680e7007400881e30d2e0e4c06580cf080e3f3420081a88083078c17c89af159e149c565401d963a00440f1802d00060074020879f141a133c67340418006136c020801f08f6017623e8dc48083078c00184db0eda1ddc86686bf2566448c53b401d8082004400e8ccc808300b4008804108f636fc0f1800305e2125417c805d022202f41fe829d02121caa02ec47b092a28140cf80bd07f20f3c027c09f2229010600184db003e00440f1876d219a000c26d92b300861db486684db21aa4acc0208a1e80870044503402d805a000c0d98aeb002203dc0f1401d8f3e01ca00bc1dd13710046001801108fa013c021809705ba005c1c0821109b6124400e805d03ba129c3bb86bf09660efc14a405d9372007626d8491002e013c008809705ba01d400e84cf0422197461a401d802e013c04b865d09b6124416e8075142d0046001804f002e010c00e809705ba0e0410884db0022124402e8c9b13860a34588405d8922005c16e824b00ba0c7c637405d8cba034a027c003002e010c04b82dd049600041778381020e080c24880cf009e11f425387770d7e01741df911502de02a405a405d819e0462027c04305de000410184910702041c00b801d012e0b740278b3f1936270c0b0832b222a2aec02e80a90415013e6f48729031d010e0338003002e025c027869b040612441cb8211019603440bd80b3026e04d40808043027204744dd8adb053e30ea08ec13909220b7403a8c65099e2862021c2dd049602740218c3a81a3005c108839709220b7432981630272047425387770d7e03441df8ab082c7005c1cb865304220b740938011227d013e101804f02722c5409c8dcd012e0bec09c847d09220b741958a50809f005c10181630386124404b804f167e270c1158566809f37a4027818f872207420b1c491012e0b740d6865303ae04e40b182fb031e37320ebc0cf1bd212443298b1f03a3129c3bb86bf05ba0bec1958591139d06b660d8016831f0b7419584e11489027606989c2812f019c0d680970406063c2438017003a000c07e838105de06cc0838147013a129c054876d219a0744108820b15e6435468b41d1812e027400181b3094e1dbc869876d219a005c12580cb03ca28a432e869b03fa075c7d382e50cde09642198fab1f5906b604b818f090e005c00e824b000603f41c082ef0366041c0a381ad0152074405ac04d041602d48c241e5945e2bcc624808d0aa507460e884e115d20d0c61f41ad94661384513418f80ce005c60d820303c210d40d68f8700060bbc0bd80b31ae6) (ReplayFast.packedGroup 6 0x78c24384950022000c07480fd09b60bbc192810d028e00d4054804f00c21abc034803f0356129c61980f5050204840ad866c807f0b943308495027e1db43b790c902ae434c3418681007e19bc30c86130a86181430f406981d20c940f18c61189a019e1f7815080c3004407481e31922313c63182e50585013e00182ef006a121c07e814709b6125400889ff0d5e27ac15680f505020484034809500c100ce0d88003005a00bc1c0804f05de0c1424a9115013e00cc1418275017a019c37390cd23c61abc38b876d05aa020418f92c701ae0ad416e84ad041902061779115015203f467680811a6d00ce0278f3500661abc04b858f05ba0b84051ca210832283a04cc1210501025e35782ef222a03f450982ad01ea0a04090806902d202543b6408181ea0a040ad8120809f013c13a80671a960cbc6e2406784ea00446e384cf1a9d013e79a8a310a7229da017c02d000e4954017803583c603a44fd8c4b05ba0b0c62f402f805a001c017827524aa125400180e920ea010c10a8cc0805f001c92a8a58805b0074003802d009e00d42de800309b600bc632404f803a00b414190cd0eda000c26d80191ba2133c6a84035802200d40f18c9118fa04e40d84035850643343b687310022000c26d80191aca448c6e8402f83c6016409c80b5189900b600e802d02da00bc515853914c900be00182ef00ce134435780190ede434c01780fb006a14441a08a20806b0d04509402f82da0264288858f05ba283a016c06709a205b40088a6713fe29ec0018139060a0bbc50881e701f604541a08a22803b123400384d30005001e00e80071635009600184db0f3e0092003c00701d200ba003c1b1005e00b400e8035000e020402790f106ca146a027c08100222cb400c87770d7e010403f8b46806b00b400e8035009e0d9428d81e3157604e4558404f839a00ba01ac49100222af45968ad108f200d4051402f805e0044033921f005a00740538b13157a013c23d92ab0eee1afc04b8011099a2b9c546929f15f1029e05f851b014e326a05fc1e3155a11ec01a8aaa814f08242a782f321ad013e0088ad1162611ec01a8af8805f0044033921f005a0074368835d0eda1ddc86486bf005e020428d804f012f03b403fd12315f1013e00e8011005a1b44033921f06ba1db486487770d7e00bc040851b0083001c00881f7168900be008821b0da200d40179209155500d600884750a5500be0088abd15f20b741df402d83620074008921d137e26b44e292090fa21cbc00c89bb057203a44db401d892a00bc0038081006a010400e828304ea4334374876d0fa2006401686af009e48f424a827505061ba43e890cd0eda006401686af009e001c00890f11bf6133c193404f800e0ba40088d09018a49b46df402d800e00446e1923d1bf90076020802f010200d4003801d005a48f4530402d8022001c00c876d0eee432435f90f106f2448c517401d806a004453a86af143a08f4154880101020c1400382e9149211ec01685cf14c20064206876f0eee4aa4153926103ce1d8435f86130c32167406080bf021e0cd400e84252246039c0e98a72808300bc040804f24660d0c0f88479012e0102027c081006a001c24a804f00fe1abc15c92090fa21cbc91e8007014e0ba479a8a1524da007a053c4cd21e2285203fc04f006a001c24a801100fe29ec91e8011149e142c170801c80ff001c00884cd21e2288c527836f022a0322027c0350102125402782b924121f443978019148a01fc532842f1455013e008804f14cd01fe22e8006809f004401a847901020c140f381150392288a017c02f00fe029c02780c303620ecc02c80e918ed01661848661092a04fc23c840d1e924984889900f0c3202e402c40c3805e03a4027807f014e030c23c8c6481870c240f184950a563102027c0a7002200bc03f8c8f009e03a463e404f88f2013a053c07f014e00bc0748283246643343b6800309b600646e640a7814e00446f540a780fe00bc1a18479012f03a40088dd280ff27c40d88033005e295c24a92090fa21cbc00c800307022942019c01114b900be017803300fe3154033820303561db48669341014e0c2423d80910f62468c28086110c2610ec05c80bb03c6025c05ac47b0612125420e4097819a1abc0d5876d219a4d040858c4b1862025c15680fd0cae10cc1ca8242812f04fc23d849503561db4330900f074a43349a0810f0ede1d840f188a718860cd421283b101d6093c12b800880ff00446318c8f08f6013e0f18495002204342958c4e8067019c008828304ea02f437286e921a61f44027866b08fa07c426885531b8632fc49c91e324560b9406686130c32167433786710c0a17c4019404f85061ba43e890cd0eda02f413a84950022010491991e31b8236cc308861d00320b540018d091b7e03146c082ad090a138c100404185061b9c36a80bd04ea00446e38dc306860fe400186c101b20bc4027402f892a00bc02081e313f213844f7405d8022293c50884e114e900be0338a53092a04fc008804113fe1f944fe89f913de029c330830900060bc4955847b0122468c3d8876d0ede184c30c8597219a1d849a08113021e10ec80783a701861b342a685a10aae0ce4010809f005e109488a89f28083007424a80110082293c502853b1491010624a847b00820ae450582dd0b1d)) (q (ReplayFast.packedGroup 6 0x5ca00dc1b10d5e000c00881b30036006464980930272037a00dc087194d00661848003000e0fe489b80910c2202dc31080ac8003000c00081b10022006417d8181092200443928491002214ac70b81391bf900660088d65020632aa009c1b100060054009847b08f211f400c86af003634146868ced003e495483a8039192d007e0d880190d5e004c23d8ced08fa343418480030b52073c685831903ee0b7464b401b802a0064184801308fa11ec003800303960bbc185860d0b66006c00f822d006205247bd87310332164402f8cc321ae067a00fc013003216cc184847b0392033c0e78591196d006e00a871500250066009847b0022369a009c13f03621244003800303960bbc06682050036198418486af003e16f4116801300320084013803f213a47645a684a7005e16542808613016e02e43b68227219a0b349a0810f0876117c2a285a30f2e08ec380811b05c2327407d82af04d500fe00981b100361abc0ca402f83621abc1848491000e0814253803f016a3432013c0210032004c0d8801b0d5e342c2368d328043013c00f40198026000c003801f045a16f40d8801b06121abc0e58205002200640108ced01be06ac3b6803f0292324c16682af254d00860d886af19e900661cb8cf48027000c003801f045a006c0d8830903960c2c0a4876d035600640098da2803f06c400d86af0022008400f8d1707f210bc89b86110ace0a7401386a30caa34ca013c1b10922129c3b886bd0a62000c00886ea803f008400d8003000e007c01384ab01121432013c027000e06c424891d9094e18443b690cd26821444085808b199d007e00d8021004e001c18481b109220814295801f002605441f780591b55007e1848007040a007c01f8e14804f001c00181cb06160bbc3068451019e42745a68595016e06240cc85fe804306c400d802f0ec21d5435783090cc204fc2488003000200440138d1707f244dc25380910f62184409486190c26237c676876d017602e42cb90cd2682043c21d845f00421a8c06f84e119260abc32a40218362124400182ef00aa024c07e911521ae027c219854f0662008202ac33502a606f2013c01b03620c242488007011a129c8d1876d0c2243349a0810b0116328c003800300360c240468091016e072c18581b10922129c3b69359032e04fc33091a3219a4d0421d845f074601543d885450c22042c045810f0c26186405c80bb005e434c3b080cd040a015c00982ad010e1bb422982c509c208dc02d890f1ac6009c19a80090762095c212405782be352a02ac48d0a2e00f601b800f00b5006e00d803d0022113c08c8df0807b00f4027c5c10005010e0e5830b0c1a015c01a403d80360bec0d88491007a010c76880111a6a343c2c28d30808700f400d82fb000e000c17780110086013c07d90e5055204aa027cce5198a0144674404380220bec0d8849105ba14ac1618dc2807b006c17d81b10922000c008803d0086013c0fb8dee809f00442868599193d010e17d849100220b7429580751a6100f600881c919a214ac6f54035845a072c185860d031a066416c805f03f5006e0088d5c802b296400380030362006c01a803d00860bf400a89af13861e7c044847d1362187400b91a2802b00f400380030362006c02182fd006a072c177800100221abc02780e9222a041c0518f35085e004c68b8a01045a0abc1a385cf002a2ea416682410a2a05da027c1b1007a1abc00380030036010c01a816d009e022429c8a20809f05b429c8a0e8087280c4d980890d5e284a01ec035000e000c00d81b10022284453d89c50f3e022423e8a23022a113c13140358006006c0fb8a06803700d400d81b100860bf4082803d01d23cd400989b1000e06c402182dd0922006c125803505fa00f40748f35002602743308205027e00bc0f981728027000c17791150152041c07e80e9090e001c0e5830b01ea004c01b86110242468c9718085045a10b201ec1b100aa05b417e82dd0cc2001c102813f005e07cc0b9816d05ba273c152803c808700d400d80030362078404b89b2806b006c12581b10922001c00181cb05de004453d89c505ca04e4533848701d203f488a8a3500ba02a403a822d14460c2c07a803700674b8c090401b8496001c00182ef03620e5c246814521e200cc5148105006a03f488a810721ae10cc05491850ae2406c0fa87b30826104400d86f902b600dc0cd81210bde272201ac00321e23ebc01982dd019e4382019c011146a27141b784c7149d00c61168440805b0a7c0a6401d89260bf429540198356018a003c02d000e007455d81e30006136c09c8ab1135a004455e80e915562ab41f783fa800f00d41838033005a001c00184db009e11f400c80e90062010c00b83fa8087000c1779115013e03f4074830715d20fbc0d591a30ee2187436a8ad301ba03d403d8098806306ec0214019809e000c26d801902f61e7c0738b1500622b1200cc06100d200643bb86bf224600643b690c90272000c177801120622b0415680fb240d01a658381ab0eee1afc8918aec80c30c1c0dd8af4809f000c58f8397163900d6019802d0022000c26d804f165a03a45898af907de11d48a08034809f000c26d802d002200643bb86bf00fe00d6001802d000e16f40088641168900ce01689b8805f12548a7402d805e00b400385bd0066) (ReplayFast.packedGroup 6 0x400580110006002417280070032004c0129301003a2b7c14f832d04be2c9459d80fd227211a4055401d80020024001800b00390096012800f00020b9424c80751a0e4b3c5ef402580020844012803f16750096000801d85ca0072009c0010cd6001c102835700264c040168025108a2cd456f8a9f04720a7c259855b065a00d439887370abe2c9430286030e3e1af40e280fd08664614962834b08d2104457f812f07ee44d42e485cb0c2213e4291873d050e12dc08b8780805b0004009838102f6039c0128adf005a2c92009c00105ca4c040198b3515be004c585403380020b9424c80751a4e014468340198016000c004800114360b9407789bc8017000400882ad000e000c004800b2426036c00c846700722a140d282a5065a00cc59240398002119c156803909ae2e5402082a502ca00ca01cc00108ce3002019d3392021006600380110006002c00480050032003c000921300664b3c6cf4033800208145f9889d0936307a00cc0012426036c18582e5039608b400c803316162a145928481054a181c901401983960bbc1858018806700040208591173a2eb49bc920c8017000400882ad000e0c2c00180090cd600cc0058357058e18ac31080b10086013c118920d164a03f421991690071013e24c82fb008e135c39890cd0082052c1c49114808f00046004043800219ac1ab838102f601340218b2501ce08dc303847f0e3a0a94542400b80020ab4003866b14d2011c4f0804f0c0e297c07e92c5086644e451d834b08d2104400586a3025e0702027c0010ab626f48a682b10f91011e00089bd05f60e046c98a5e8067000400882ad000e000c004866b00660d5c163862b0c42011c993800f00961b2c2408d9e809700043e486bf09ae3002023c00105de0a0488a8b1900870b9417d83190083000439990d3229100ce0008a69148e26f41de82fb00661f2201ac2e5062a0cec22c81d8804f47bc36f4009806200040048003004e00d401fc10515bd00d600180250013009c00182dd0022001c156800924aa00d4007403980022a7c11a8d1d150900d617e82db23a100260008007091a009c0018011028a0e5c8788407000a2c6400081cb0616114411b81d5040a00d46ef8001027e0bf416e84970cc243448b983190172407c4a88b950e620a940b3811b09aa4c2c2a3810f001100d6023818280671afc2c889cc804f004401380318002378a013cc1b00023792012c00105ba007624c80751a2900460008de0800f000400380250002001c013807d0002001c00e8011004e00bc50d8001137a28b400082e121aa433439885d1139900be000801b0042306c4de8a1b0d5e29ba013c0011991004600e80070392004200dc001042d00460008a091592329495990cd0e62448c0008ac91412329495986e50e16337c0088ce10036008c1cb9257197a069c5e8401b80021daa008c00119be329434b801b0021009606a807d13ed0086000807c802300045e88a0915920b7c008401d800e007400fc00100fa29aa00ec00119b9006e0008a0919be06fc0474017a41a297a00ac00105f20b945348a471436004e2408158800f00040038b18801f000458c4007800231a4001800700020b9424c831f14a9001e0008013001e001c0018c89068a321c0119257072e316c2a78bc101420e3c5a94013800227dc007c00100060b740098003001e000458c82dd0021003e00080070006092c4de813f001e29bc3308a6b072e06144f080151436045430e829f04e1005600089e1055a08bc68e89cc801f000400a83f3001d00560008a6a800f00040038c890006001c16e8001002729b459c801189320c7a003c007000231a2003c00100060b7400384970022128459a40118002125c16e831f094229a2003c0010006001c59d89bd011e1a5c59b400f8652286a003c2dd09320c7c002c00114a9000e6aa8001802a001c001800100262bac00280e90f3e119c8788365004a0fe400e83fb159d001657581b10022326c002800f07de1594588400f85fa468c30e856515c900160078aeb000e000c00881cb05de00142b28ace801f2bac0d880030022326c082800f00ce2b5a007c2fd000e072c177830b003608b400b87b10b2a063401a806f032e066400786df03f20ee200dc19d02a10046001801b0022007c23d86d120ea2b0a00fc00300220e5c00f801b15d60bf401083ef161d004600f801b15d60bf40018011033a008423d86d11586012c2a84021800606c48d1861d15c607dc55f401f8036198c003800321ca2b1200dc48d0006134c575819d02a211ec582400581f60aa425780050a95006607e911501ea00cc14040138002000c0d8801100262c4c074879f21e22cb45688139168d004e00081b10922001c00181cb05de0054008847b07de129c3b7877721a61afc57c8013168e14d41de854f16821a4411680a9059607ec00c8ad121ca2b9c94f8a8c8033001c00182ef03620044259813915ce2cb402180fd09ea10ca009c011000206c423d8491002a0fbc2538af90eee1afc02082b30a0e2b42000c007000600540098d7301d21e7c0bd846721e2039c07c80f100020c2400d801908f211f419f8cd707f20b7413d4019836203a400380030f3e119c878817b01ce000435780f101f235cc00c8d17085e007464e4019876606c40038205003201646698dfb12ee))) (q (q (ReplayFast.packedGroup 5 0xb0400b83570036100c00a822d06d9006e6b980b3070215fc1f0835509da195a00ac0010016004c0088019000e080c1608017080600540a0813716ca4b6c8eb8c5b1b76351c585832f1b79005609e829d003d004e00c800b000e080c00882ef093a18a400d8025002604c4096811f02f60a040a38463089200bc00a81ed2361005620580c7000228244fb8a2d002a29b2017c37d06d100960038203002218a4012869b00a61942012c0070406004400d8629093a048c226844b266e0134002806b00321024119836c803718a424e81250b4e469c03b801280330004005801105de001c10180190396006c0128631005e005c1ab822d02861a4403981fb015e0504018811f01c900c611682cd008900be00086310c22072c006812306c2021439d8079030e00bc1ab822d028607ea017c001141228b43078a1a804b000400d80190016001c101801105de1d9c0128125026604c408f8281002e0d5c11685370d223c9c2f08658804b000400382030ece006c00c81cb00160bbc9258029003a051c0ed8387059a005c1ab822d2241005e0008007040628245168a6f137a286c16e827d1a52005a00dc0010032002c003820300220bbc108849d0c521d9c0098125026604c4096811f02f60a040a3847716ca05fc0008a2d14da29a4523930105110066003820300220bbc00c801b004a0494098812d023e0c44140814708ca016c0178447041e00ec0bc402f804a0044099800b00320292012c001000e080c0088019004a18c40028b65003f007c001402d884e002401890cd05c2436a00fc00f084e007a012c001000e080c17780110036004c9258029091e00740a381db16ca0014001801f8566003c39890cd0011005e0008a09002e29b200ec0f901e2016a00dc123010a0e7403c40198002001c1018011093a18a43b385b9002604cc098811f05022d9400c85370d36057200cc23325aa0012009c44b249600a420b803c8017001c1018011005609e460d844d2496002c00981cb003246d488c8189070e1c0a00cc36300ee00640c4858280330e5c26585fe802700041cb9361000a000c0078345084e002437487d10d063792005c007040600440158279089a0d7c3b3848d028a17fc071824705a60a041d78036801300048408c68800f0004004807d000200244de81c91436045424c8a2d2602001c009839f0296433439885ab1399001e000800900fa0004004800b055e072451689bd143604540038a6f254e273411b82a30605001e0008009000e28b400581c91436006407d817b148e0b841088a692646273200cc01300360022009c00900160724335802e8017007c004c0011992) (ReplayFast.packedGroup 4 0x4e0008cda801b00045f28a2d194a2dbc6a3816507d6407a005c001000e080c00882ef0016004c0e5800d0c5209e4318801706ae050c3a1822d0d2207ec057814122ce01c4032806d0e76006a006c013001600541168007040600341778c192252459c0138072802b0004008800b0026001c101800d002a006405b8357141228b453789bd01b649ec86689cd0e62164200cc1cb05de001c101830f042246c48949167013616bc896821f00e607e42d385890916053a00ac00704060044005800d002602dc177848d00560e5c69490f1089a101c0249167028e020c09a8003002a006435c84c8803300041d080e116ca1054225848f07fa2c6200ac02b06160d3c35585fe8027032c005400d82461bea005c0010022001c101800d0016004c318801706ae050c00c801508ce08b45b2904f0037100c0ff40158002002c0098007040600440068631002e000c1a28b65005a2c62006c0010026006400580070406004400682c1002e0d5c00a822d003604cc098811f050201cc79385dd0bc2196a00dc22508990056000800b0026001c101801100320034160801706ae00540998131023e0a045b286c325a900560038203001a004400c844d2496007435c817b002a04ec32b400d8002004c00c800b000e080c008800d02461134925802900d6)) (q (ReplayFast.packedGroup 3 0x8c694800b1aaa000406d8b190002004c18c8731219243342138009002a011c4a88ddf1bca33246e580b9017648ac2cb816b06463452006c007040634a4006800b00060004007c00f0096378c8a48cc8801b00040088049002e003452f9255000228ec5238333081629a41f49096801b004492a80010092005c0058185081600640068d3a8033002c0088049002e004c0008c1b01b60c640b880010e661d540238d871bbe372c6cf80a101fd005e000800b030a004492a8c1b000a000c00980db002e01ec09a84ff013e0c6439b86d50cf2037200bc0010006023c20383a10c9e08d40238cc91a3a2e5200ac4271f45) (ReplayFast.packedGroup 1 0x2008400240018006001c1018d2900020024005800e8013000452a80010022001c101800d1836))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28216 : (runProg 6 (evenMask 217) (s28216,get4 s28216 0) p28216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h76 h78 h80 h84 h103 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4033 u72 72),(R Z7500 u64 64),(R u1 Z3 1)⟩,⟨Z1146,(R Z4826 u72 72),Z1146,Z1146⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R (R Z5483 u39 39) u103 103) u112 112),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2952,(R Z5853 u112 112),Z2952,Z2952⟩⟩,⟨⟨Z164,(R Z4300 u84 84),Z7699,Z164⟩,⟨Z1376,(R (R Z5196 u79 79) u84 84),Z1376,Z1376⟩,⟨(R u45 Z2337 45),Z5573,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),Z6280,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4527 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1565 29),(R (R Z5274 u60 60) u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),Z5671,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3519,Z6616,Z3519,Z3519⟩⟩,⟨⟨(R Z932 u84 84),Z4671,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1834,(R (R Z5379 u60 60) u84 84),Z1834,Z1834⟩,⟨Z2777,Z5757,Z2777,Z2777⟩,⟨Z3774,(R (R Z6952 u44 44) u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4202 u79 79),(R (R Z7546 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1195,(R Z4847 u72 72),Z1195,Z1195⟩,⟨Z2156,(R Z5503 u60 60),Z2156,Z2156⟩,⟨Z3026,Z5960,Z3026,Z3026⟩⟩,⟨⟨Z263,Z4362,(R (R Z7769 u44 44) u108 108),Z263⟩,⟨Z1415,(R Z5218 u79 79),Z1415,Z1415⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5599 u96 96),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z6424 u44 44) u108 108),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u76 Z546 76),Z4585,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5291 u39 39) u79 79) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,Z5691,Z2628,Z2628⟩,⟨Z3574,(R Z6688 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R Z985 u84 84),Z4718,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1870 u108 108),(R (R Z5400 u60 60) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2809,(R (R Z5792 u39 39) u103 103),Z2809,Z2809⟩,⟨Z3826,(R (R (R Z7021 u44 44) u64 64) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4231 u79 79),(R Z7604 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),(R Z4867 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),(R (R (R Z5534 u39 39) u96 96) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3048,Z6024,Z3048,Z3048⟩⟩,⟨⟨Z317,Z4430,(R (R (R Z7829 u44 44) u64 64) u108 108),Z317⟩,⟨(R u29 Z1477 29),(R (R Z5236 u79 79) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2510 113),(R Z5622 u60 60),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,(R (R Z6489 u24 24) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4616,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1737,(R Z5309 u79 79),Z1737,Z1737⟩,⟨(R Z2680 u84 84),(R Z5716 u96 96),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3633,(R Z6817 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z1042,(R (R (R Z4781 u60 60) u72 72) u79 79),Z1042,Z1042⟩,⟨Z1945,(R Z5426 u112 112),Z1945,Z1945⟩,⟨Z2843,Z5812,Z2843,Z2843⟩,⟨Z3874,(R (R Z7121 u44 44) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4254 u84 84),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1341,(R Z4885 u72 72),Z1341,Z1341⟩,⟨(R u109 Z2313 109),Z5557,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6148,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4470 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),(R Z5254 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2528 49),(R Z5646 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3430,Z6552,Z3430,Z3430⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4639 u39 39) u60 60) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,(R Z5353 u84 84),Z1800,Z1800⟩,⟨Z2752,(R (R Z5735 u60 60) u96 96),Z2752,Z2752⟩,⟨Z3708,(R (R Z6849 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4808 u72 72) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1975,Z5452,Z1975,Z1975⟩,⟨Z2880,(R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112),Z2880,Z2880⟩,⟨(R (R Z3986 u72 72) u84 84),(R Z7271 u64 64),(R (R Z3986 u72 72) u84 84),(R (R Z3986 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4039 u60 60) u72 72),(R Z7507 u24 24),(R u1 Z15 1)⟩,⟨Z1164,(R (R Z4833 u72 72) u112 112),Z1164,Z1164⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z5487 u39 39) u103 103),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2966,Z5859,Z2966,Z2966⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4308 u84 84),(R (R (R Z7717 u44 44) u64 64) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z1383,(R (R (R Z5205 u60 60) u79 79) u84 84),Z1383,Z1383⟩,⟨(R u109 Z2363 109),(R Z5579 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3244,Z6368,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z504 78),(R Z4539 u96 96),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1569 29),(R Z5279 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),Z5676,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3527,(R (R Z6640 u44 44) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z941,Z4680,Z941,Z941⟩,⟨Z1848,(R Z5383 u84 84),Z1848,Z1848⟩,⟨Z2781,(R (R Z5764 u39 39) u103 103),Z2781,Z2781⟩,⟨Z3810,(R Z6974 u24 24),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4210 u79 79) u96 96),(R (R Z7550 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1199,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),Z1199,Z1199⟩,⟨Z2171,(R (R Z5513 u39 39) u103 103),Z2171,Z2171⟩,⟨Z3031,Z5980,Z3031,Z3031⟩⟩,⟨⟨(R u78 Z281 78),(R Z4378 u96 96),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u78 Z281 78)⟩,⟨(R u76 Z1442 76),(R Z5223 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5605 u60 60) u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3317,(R Z6440 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z558,(R (R Z4592 u39 39) u103 103),Z558,Z558⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5295 u60 60) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2651,(R (R Z5699 u60 60) u112 112),Z2651,Z2651⟩,⟨Z3589,(R Z6736 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z992,(R (R (R Z4768 u72 72) u79 79) u84 84),Z992,Z992⟩,⟨(R Z1894 u39 39),(R (R (R Z5409 u60 60) u84 84) u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2818,(R Z5797 u112 112),Z2818,Z2818⟩,⟨Z3832,(R Z7083 u24 24),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4236 u79 79) u112 112),(R Z7622 u64 64),(R u65 Z70 65)⟩,⟨Z1304,(R Z4872 u72 72),Z1304,Z1304⟩,⟨(R Z2236 u108 108),(R Z5538 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3083,Z6068,Z3083,Z3083⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4442,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,Z6512,Z3375,Z3375⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4623 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1754,(R Z5317 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2708 113),(R Z5721 u96 96),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3642,(R Z6823 u24 24),Z3642,Z3642⟩⟩,⟨⟨Z1065,(R (R Z4787 u72 72) u84 84),Z1065,Z1065⟩,⟨Z1950,Z5431,Z1950,Z1950⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z5817 u39 39) u103 103),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3879,(R (R Z7145 u44 44) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4267 u84 84),(R (R Z7666 u24 24) u64 64),(R u65 Z117 65)⟩,⟨(R Z1355 u122 122),(R (R Z4894 u72 72) u112 112),(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u109 Z2318 109),(R (R (R Z5561 u39 39) u103 103) u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6180,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z469,Z4488,Z469,Z469⟩,⟨(R u93 Z1531 93),(R (R Z5259 u79 79) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),Z5652,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,(R Z6568 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z900,(R (R Z4643 u39 39) u103 103),Z900,Z900⟩,⟨(R Z1814 u103 103),(R Z5361 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2762,(R (R Z5740 u60 60) u96 96),Z2762,Z2762⟩,⟨Z3735,Z6861,Z3735,Z3735⟩⟩,⟨⟨Z1122,(R Z4812 u72 72),Z1122,Z1122⟩,⟨Z2042,(R Z5462 u96 96),Z2042,Z2042⟩,⟨Z2884,(R (R Z5833 u39 39) u103 103),Z2884,Z2884⟩,⟨(R (R Z4006 u72 72) u96 96),(R Z7332 u24 24),(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4047 u72 72),(R (R Z7515 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),(R Z4837 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2115 109),Z5492,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R (R Z5867 u60 60) u112 112),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z206 1),Z4320,(R (R Z7731 u64 64) u122 122),(R u1 Z206 1)⟩,⟨Z1407,(R Z5209 u79 79),Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z5586,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3260,Z6388,Z3260,Z3260⟩⟩,⟨⟨Z529,(R Z4546 u96 96),Z529,Z529⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5283 u79 79),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2604 113),(R (R Z5680 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3534,(R (R (R Z6651 u44 44) u64 64) u108 108),Z3534,Z3534⟩⟩,⟨⟨Z959,(R Z4696 u112 112),Z959,Z959⟩,⟨Z1856,(R Z5389 u84 84),Z1856,Z1856⟩,⟨Z2785,Z5768,Z2785,Z2785⟩,⟨Z3816,(R (R Z6985 u44 44) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u79 79),(R Z7570 u24 24),(R u1 Z41 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R (R Z4856 u60 60) u72 72) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5521 u96 96),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3035,Z6000,Z3035,Z3035⟩⟩,⟨⟨(R u78 Z291 78),(R Z4402 u112 112),(R (R Z7801 u44 44) u108 108),(R u78 Z291 78)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5228 u79 79),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u49 Z2492 49),Z5611,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3323,(R Z6456 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4600,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1712,(R (R Z5300 u60 60) u79 79),Z1712,Z1712⟩,⟨Z2662,Z5704,Z2662,Z2662⟩,⟨Z3614,Z6793,Z3614,Z3614⟩⟩,⟨⟨Z999,(R (R Z4772 u72 72) u79 79),Z999,Z999⟩,⟨(R Z1920 u103 103),(R Z5413 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,Z5801,Z2831,Z2831⟩,⟨Z3852,Z7099,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4242 u60 60) u79 79),(R Z7637 u24 24),(R u1 Z89 1)⟩,⟨Z1321,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1321,Z1321⟩,⟨Z2241,Z5542,Z2241,Z2241⟩,⟨(R (R Z3099 u108 108) u122 122),(R Z6092 u122 122),(R (R Z3099 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨Z357,(R Z4452 u112 112),Z357,Z357⟩,⟨(R u93 Z1492 93),(R Z5246 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R (R Z5631 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3388,(R Z6529 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z830,(R (R (R Z4629 u39 39) u103 103) u112 112),Z830,Z830⟩,⟨Z1760,(R Z5326 u84 84),Z1760,Z1760⟩,⟨Z2736,(R (R (R Z5725 u39 39) u96 96) u103 103),Z2736,Z2736⟩,⟨Z3649,Z6830,Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4798 u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,(R Z5438 u112 112),Z1963,Z1963⟩,⟨Z2872,(R (R Z5821 u39 39) u103 103),Z2872,Z2872⟩,⟨Z3885,(R (R Z7208 u44 44) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4280 u84 84),(R (R Z7679 u24 24) u122 122),(R u65 Z127 65)⟩,⟨(R Z1359 u122 122),(R (R Z4898 u60 60) u72 72),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u109 Z2323 109),(R (R Z5565 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),Z6200,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4512,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1535 93),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R Z5656 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,Z6584,Z3495,Z3495⟩⟩,⟨⟨Z907,Z4651,Z907,Z907⟩,⟨Z1819,(R (R (R Z5370 u60 60) u84 84) u96 96),Z1819,Z1819⟩,⟨Z2769,(R (R Z5745 u96 96) u112 112),Z2769,Z2769⟩,⟨Z3761,(R (R Z6865 u44 44) u108 108),Z3761,Z3761⟩⟩,⟨⟨Z1134,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1134,Z1134⟩,⟨Z2046,Z5474,Z2046,Z2046⟩,⟨Z2890,(R (R Z5837 u39 39) u103 103),Z2890,Z2890⟩,⟨(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z7369 u64 64),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4193 u79 79),(R (R Z7532 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1180,(R Z4842 u72 72),Z1180,Z1180⟩,⟨(R u109 Z2128 109),(R Z5499 u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3016,Z5874,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z232 65),Z4342,Z7742,(R u65 Z232 65)⟩,⟨Z1411,(R (R (R Z5214 u39 39) u79 79) u103 103),Z1411,Z1411⟩,⟨(R u45 Z2395 45),(R (R Z5590 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3292,Z6408,Z3292,Z3292⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4559 u39 39) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3555,(R Z6664 u122 122),Z3555,Z3555⟩⟩,⟨⟨Z980,(R Z4706 u112 112),Z980,Z980⟩,⟨(R Z1865 u108 108),(R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2792,Z5788,Z2792,Z2792⟩,⟨Z3821,(R (R Z7009 u44 44) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4226 u79 79),(R (R Z7577 u24 24) u64 64),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z5526,Z2189,Z2189⟩,⟨Z3043,Z6008,Z3043,Z3043⟩⟩,⟨⟨Z302,Z4416,(R Z7811 u64 64),Z302⟩,⟨(R u29 Z1472 29),(R (R Z5232 u60 60) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2506 113),Z5618,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,(R Z6472 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z605 76),Z4605,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1731,(R (R Z5305 u79 79) u112 112),Z1731,Z1731⟩,⟨Z2675,(R (R (R Z5709 u39 39) u96 96) u103 103),Z2675,Z2675⟩,⟨Z3618,(R Z6805 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z1009,(R (R (R (R Z4776 u39 39) u72 72) u79 79) u103 103),Z1009,Z1009⟩,⟨Z1936,(R Z5420 u96 96),Z1936,Z1936⟩,⟨(R Z2838 u103 103),(R Z5807 u112 112),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3861,(R (R (R Z7111 u24 24) u44 44) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4248 u79 79),(R Z7641 u24 24),(R u1 Z99 1)⟩,⟨Z1327,(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),Z1327,Z1327⟩,⟨(R u45 Z2301 45),Z5553,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3103 u108 108),Z6120,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4464,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5250 u39 39) u79 79) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2524 49),Z5639,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R (R Z6541 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4633 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R Z5342 u84 84),Z1765,Z1765⟩,⟨Z2748,(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),Z2748,Z2748⟩,⟨Z3675,(R Z6838 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z1102,(R (R Z4802 u72 72) u96 96),Z1102,Z1102⟩,⟨Z1971,Z5445,Z1971,Z1971⟩,⟨Z2876,(R (R (R Z5825 u39 39) u60 60) u103 103),Z2876,Z2876⟩,⟨Z3959,Z7249,Z3959,Z3959⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4294 u84 84) u112 112),Z7688,Z139⟩,⟨Z1369,(R (R Z4902 u60 60) u72 72),Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R Z5569 u60 60),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3208,Z6244,Z3208,Z3208⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1555 29),(R (R Z5267 u79 79) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R Z5662 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,(R Z6600 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z928,Z4659,Z928,Z928⟩,⟨Z1825,(R Z5375 u84 84),Z1825,Z1825⟩,⟨Z2773,(R (R Z5750 u60 60) u96 96),Z2773,Z2773⟩,⟨Z3765,(R Z6873 u64 64),Z3765,Z3765⟩⟩,⟨⟨Z1142,(R Z4822 u72 72),Z1142,Z1142⟩,⟨Z2050,Z5479,Z2050,Z2050⟩,⟨(R u113 Z2933 113),(R Z5847 u60 60),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4027 u72 72),(R Z7489 u24 24),(R Z4027 u72 72),(R Z4027 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4034 u72 72),(R Z7501 u24 24),(R u1 Z4 1)⟩,⟨Z1147,(R (R Z4827 u72 72) u96 96),Z1147,Z1147⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5484 u39 39) u103 103),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2953,(R (R Z5854 u60 60) u112 112),Z2953,Z2953⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4303 u60 60) u84 84),(R Z7704 u64 64),(R Z165 u12 12)⟩,⟨Z1378,(R (R (R (R Z5200 u39 39) u79 79) u84 84) u103 103),Z1378,Z1378⟩,⟨(R u109 Z2360 109),Z5576,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),Z6352,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4534 u96 96) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1566 29),(R Z5276 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),(R (R Z5672 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3521,(R Z6620 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R Z933 u84 84),Z4672,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1837,(R Z5380 u84 84),Z1837,Z1837⟩,⟨Z2778,(R (R Z5761 u39 39) u103 103),Z2778,Z2778⟩,⟨Z3793,(R Z6959 u24 24),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4204 u79 79),(R (R Z7547 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1196,(R Z4848 u72 72),Z1196,Z1196⟩,⟨(R Z2157 u44 44),Z5504,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3028,Z5964,Z3028,Z3028⟩⟩,⟨⟨Z270,Z4364,Z7770,Z270⟩,⟨Z1418,(R (R Z5219 u60 60) u79 79),Z1418,Z1418⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z5600 u39 39) u96 96) u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3314 u96 96) u112 112),Z6428,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u76 Z547 76),Z4587,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5292 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z5693 u112 112),Z2647,Z2647⟩,⟨Z3575,(R Z6692 u122 122),Z3575,Z3575⟩⟩,⟨⟨(R Z986 u84 84),Z4719,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1871,(R Z5401 u84 84),Z1871,Z1871⟩,⟨(R Z2810 u39 39),(R (R (R Z5793 u39 39) u60 60) u103 103),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3827,(R Z7030 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4232 u79 79),(R (R Z7605 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2229,(R Z5535 u96 96),Z2229,Z2229⟩,⟨Z3049,Z6052,Z3049,Z3049⟩⟩,⟨⟨(R Z323 u39 39),Z4432,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u122 122),(R Z323 u39 39)⟩,⟨(R u29 Z1483 29),(R Z5238 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2511 113),Z5623,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R (R Z6492 u24 24) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4618,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1749,(R (R Z5310 u60 60) u79 79),Z1749,Z1749⟩,⟨(R u49 Z2682 49),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3635,(R Z6818 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4782 u72 72) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,Z5427,Z1946,Z1946⟩,⟨Z2846,Z5813,Z2846,Z2846⟩,⟨Z3875,(R Z7127 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4258 u84 84),(R Z7661 u24 24),(R u1 Z104 1)⟩,⟨Z1347,(R (R Z4886 u60 60) u72 72),Z1347,Z1347⟩,⟨(R u109 Z2314 109),Z5558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6152,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4482 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1505 29),(R (R Z5255 u60 60) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),Z5648,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z6556,Z3460,Z3460⟩⟩,⟨⟨Z883,(R (R (R Z4640 u39 39) u60 60) u103 103),Z883,Z883⟩,⟨Z1811,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1811,Z1811⟩,⟨Z2754,(R Z5736 u96 96),Z2754,Z2754⟩,⟨Z3710,(R (R Z6856 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4809 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1976,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1976,Z1976⟩,⟨Z2881,(R (R (R Z5830 u39 39) u103 103) u112 112),Z2881,Z2881⟩,⟨(R (R Z3988 u72 72) u84 84),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z3988 u72 72) u84 84),(R (R Z3988 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u72 72),(R (R Z7509 u24 24) u122 122),(R u1 Z18 1)⟩,⟨Z1167,(R Z4834 u72 72),Z1167,Z1167⟩,⟨(R (R Z2082 u72 72) u112 112),Z5488,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R Z2969 u60 60),(R (R Z5863 u60 60) u112 112),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z194,(R Z4310 u84 84),(R Z7722 u64 64),Z194⟩,⟨Z1394,(R (R Z5206 u79 79) u84 84),Z1394,Z1394⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5580 u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3246,(R (R Z6376 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z512,(R (R Z4542 u60 60) u96 96),Z512,Z512⟩,⟨(R u93 Z1590 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R Z5677 u60 60),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3528,(R (R (R Z6644 u44 44) u108 108) u122 122),Z3528,Z3528⟩⟩,⟨⟨Z945,Z4688,Z945,Z945⟩,⟨Z1850,(R (R Z5385 u84 84) u112 112),Z1850,Z1850⟩,⟨Z2782,(R (R (R Z5765 u39 39) u60 60) u103 103),Z2782,Z2782⟩,⟨Z3811,(R (R (R Z6975 u24 24) u44 44) u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4211 u79 79) u96 96),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u1 Z38 1)⟩,⟨Z1200,(R (R Z4852 u72 72) u96 96),Z1200,Z1200⟩,⟨Z2180,Z5515,Z2180,Z2180⟩,⟨Z3032,(R Z5984 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R u78 Z282 78),Z4381,(R Z7790 u64 64),(R u78 Z282 78)⟩,⟨Z1443,(R (R Z5224 u79 79) u96 96),Z1443,Z1443⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5607 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3318,Z6444,Z3318,Z3318⟩⟩,⟨⟨(R Z564 u79 79),Z4593,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5296 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2652 u60 60),(R Z5700 u112 112),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3591,Z6756,Z3591,Z3591⟩⟩,⟨⟨Z993,(R (R Z4769 u72 72) u79 79),Z993,Z993⟩,⟨(R u109 Z1905 109),(R (R Z5410 u84 84) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2820,Z5798,Z2820,Z2820⟩,⟨Z3842,(R (R Z7088 u44 44) u108 108),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4238 u79 79),(R Z7634 u24 24),(R u65 Z71 65)⟩,⟨Z1307,(R (R Z4873 u60 60) u72 72),Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R (R Z5539 u60 60) u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3085,(R (R Z6076 u44 44) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4443,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1488 93),(R Z5243 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R (R Z5628 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3378,Z6516,Z3378,Z3378⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4624 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R Z5318 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2719 113),(R (R Z5722 u60 60) u96 96),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3644,(R (R Z6826 u24 24) u122 122),Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,Z5433,Z1951,Z1951⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z5818 u39 39) u103 103) u112 112),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3880,(R Z7149 u122 122),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4270 u84 84) u96 96),(R (R (R (R Z7670 u24 24) u44 44) u108 108) u122 122),(R u65 Z118 65)⟩,⟨(R Z1356 u122 122),(R (R (R Z4895 u60 60) u72 72) u112 112),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R u109 Z2319 109),(R (R Z5562 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z6184,Z3158,Z3158⟩⟩,⟨⟨Z479,(R Z4496 u112 112),Z479,Z479⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2549 113),(R Z5653 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,Z6572,Z3488,Z3488⟩⟩,⟨⟨Z901,(R (R Z4644 u39 39) u103 103),Z901,Z901⟩,⟨Z1815,(R (R Z5363 u84 84) u96 96),Z1815,Z1815⟩,⟨Z2763,(R Z5741 u96 96),Z2763,Z2763⟩,⟨Z3756,(R Z6862 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z1124,(R Z4814 u72 72),Z1124,Z1124⟩,⟨Z2043,(R (R Z5465 u39 39) u103 103),Z2043,Z2043⟩,⟨Z2885,(R (R Z5834 u39 39) u103 103),Z2885,Z2885⟩,⟨(R (R Z4007 u72 72) u96 96),(R Z7341 u24 24),(R (R Z4007 u72 72) u96 96),(R (R Z4007 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u72 72),Z7516,(R u65 Z22 65)⟩,⟨Z1175,(R (R Z4838 u72 72) u96 96),Z1175,Z1175⟩,⟨(R u109 Z2116 109),Z5495,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3011,(R Z5868 u112 112),Z3011,Z3011⟩⟩,⟨⟨(R u1 Z207 1),(R Z4326 u96 96),Z7733,(R u1 Z207 1)⟩,⟨Z1408,(R Z5210 u79 79),Z1408,Z1408⟩,⟨(R u45 Z2385 45),(R Z5587 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3261,(R Z6392 u122 122),Z3261,Z3261⟩⟩,⟨⟨Z530,(R Z4548 u96 96),Z530,Z530⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5284 u79 79),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2605 113),(R (R Z5681 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3536,(R (R (R Z6652 u44 44) u64 64) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z960,(R (R Z4698 u60 60) u112 112),Z960,Z960⟩,⟨Z1857,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1857,Z1857⟩,⟨Z2786,Z5778,Z2786,Z2786⟩,⟨Z3817,(R Z6991 u64 64),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4222 u39 39) u79 79) u103 103),(R Z7572 u24 24),(R u1 Z42 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z4857 u72 72) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5523,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3037,(R (R Z6001 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u78 Z293 78),Z4406,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u78 Z293 78)⟩,⟨(R u29 Z1468 29),(R Z5229 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2493 49),Z5615,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3325,(R Z6460 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4602 u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1723,(R Z5302 u79 79),Z1723,Z1723⟩,⟨Z2665,(R Z5705 u60 60),Z2665,Z2665⟩,⟨Z3615,(R Z6794 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z1003,(R (R (R Z4773 u72 72) u79 79) u96 96),Z1003,Z1003⟩,⟨Z1924,(R (R Z5415 u60 60) u84 84),Z1924,Z1924⟩,⟨(R Z2834 u103 103),Z5803,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3854,(R Z7106 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4243 u60 60) u79 79),(R Z7638 u24 24),(R u1 Z90 1)⟩,⟨Z1322,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1322,Z1322⟩,⟨(R u45 Z2297 45),(R (R Z5543 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3100 u122 122),Z6096,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z360,Z4456,Z360,Z360⟩,⟨(R u93 Z1493 93),(R (R Z5247 u79 79) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),Z5634,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,(R Z6531 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4630 u39 39) u103 103) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R (R Z5335 u84 84) u112 112),Z1761,Z1761⟩,⟨Z2742,(R (R (R Z5726 u39 39) u96 96) u103 103),Z2742,Z2742⟩,⟨Z3651,Z6831,Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4799 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,Z5441,Z1966,Z1966⟩,⟨Z2873,(R (R Z5822 u39 39) u103 103),Z2873,Z2873⟩,⟨Z3886,(R Z7227 u24 24),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R Z7681 u24 24) u64 64),(R u65 Z128 65)⟩,⟨Z1360,(R Z4899 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z5566,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3205 u122 122),(R (R Z6208 u44 44) u108 108),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4518 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5264 u79 79) u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2555 113),(R (R Z5658 u96 96) u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3496,Z6588,Z3496,Z3496⟩⟩,⟨⟨Z908,Z4652,Z908,Z908⟩,⟨Z1821,(R (R Z5371 u84 84) u96 96),Z1821,Z1821⟩,⟨Z2770,(R (R Z5746 u96 96) u112 112),Z2770,Z2770⟩,⟨Z3762,(R (R (R Z6866 u44 44) u108 108) u122 122),Z3762,Z3762⟩⟩,⟨⟨Z1135,(R Z4819 u72 72),Z1135,Z1135⟩,⟨Z2047,(R Z5476 u112 112),Z2047,Z2047⟩,⟨Z2892,Z5842,Z2892,Z2892⟩,⟨(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7370 u44 44) u108 108),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R (R Z4019 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4196 u79 79),Z7533,(R u65 Z26 65)⟩,⟨Z1181,(R (R Z4844 u72 72) u112 112),Z1181,Z1181⟩,⟨Z2136,(R (R Z5500 u60 60) u112 112),Z2136,Z2136⟩,⟨Z3017,Z5938,Z3017,Z3017⟩⟩,⟨⟨(R u65 Z233 65),Z4347,Z7746,(R u65 Z233 65)⟩,⟨Z1412,(R Z5215 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2398 45),(R Z5593 u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3295,Z6412,Z3295,Z3295⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4560 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5288 u39 39) u79 79) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z5685 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3564,Z6668,Z3564,Z3564⟩⟩,⟨⟨Z981,(R Z4707 u112 112),Z981,Z981⟩,⟨Z1867,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1867,Z1867⟩,⟨Z2796,(R (R Z5789 u39 39) u103 103),Z2796,Z2796⟩,⟨Z3823,(R Z7013 u122 122),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4227 u79 79),Z7582,(R u65 Z63 65)⟩,⟨Z1278,(R (R Z4863 u72 72) u112 112),Z1278,Z1278⟩,⟨Z2205,(R Z5527 u112 112),Z2205,Z2205⟩,⟨Z3044,Z6012,Z3044,Z3044⟩⟩,⟨⟨Z305,Z4418,(R (R Z7816 u64 64) u122 122),Z305⟩,⟨(R u29 Z1474 29),(R Z5233 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),Z5619,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3331,(R Z6476 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4606,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1733,(R (R Z5306 u79 79) u112 112),Z1733,Z1733⟩,⟨(R Z2676 u84 84),(R (R Z5712 u96 96) u112 112),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3619,(R Z6806 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4777 u72 72) u79 79),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1937,Z5422,Z1937,Z1937⟩,⟨(R Z2839 u103 103),(R Z5809 u112 112),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3866,(R Z7112 u24 24),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4250 u79 79),(R (R Z7642 u24 24) u64 64),(R u1 Z100 1)⟩,⟨Z1328,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1328,Z1328⟩,⟨(R u45 Z2303 45),(R Z5554 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3104 u108 108) u122 122),(R Z6124 u24 24),(R (R Z3104 u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4466,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1500,(R Z5251 u79 79),Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z5643 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,(R (R Z6543 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4634 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R (R (R Z5344 u39 39) u84 84) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2749,(R (R (R Z5730 u39 39) u96 96) u103 103),Z2749,Z2749⟩,⟨Z3679,Z6840,Z3679,Z3679⟩⟩,⟨⟨Z1105,(R Z4804 u72 72),Z1105,Z1105⟩,⟨Z1972,(R (R Z5446 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2877,(R (R Z5826 u39 39) u103 103),Z2877,Z2877⟩,⟨(R (R Z3982 u72 72) u79 79),(R Z7264 u64 64),(R (R Z3982 u72 72) u79 79),(R (R Z3982 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4296 u84 84) u112 112),Z7689,Z141⟩,⟨Z1370,(R Z4903 u72 72),Z1370,Z1370⟩,⟨(R u45 Z2331 45),Z5570,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3209 u122 122),(R Z6248 u24 24),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1556 29),(R Z5268 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R (R Z5664 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3506,(R (R Z6604 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z929,(R Z4663 u60 60),Z929,Z929⟩,⟨Z1828,(R Z5376 u84 84),Z1828,Z1828⟩,⟨Z2774,(R (R Z5751 u60 60) u96 96),Z2774,Z2774⟩,⟨Z3767,(R Z6889 u24 24),Z3767,Z3767⟩⟩,⟨⟨Z1143,(R (R Z4823 u60 60) u72 72),Z1143,Z1143⟩,⟨(R Z2053 u39 39),Z5480,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2934 113),Z5848,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4028 u72 72),Z7490,(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4037 u60 60) u72 72),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z1148,(R Z4829 u72 72),Z1148,Z1148⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z5485 u39 39) u60 60) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2964,(R Z5855 u112 112),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4304 u60 60) u84 84),(R Z7711 u64 64),(R u76 Z176 76)⟩,⟨Z1380,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1380,Z1380⟩,⟨(R u109 Z2361 109),(R Z5577 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3242,(R Z6356 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4536 u96 96) u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1567 29),(R (R (R Z5277 u39 39) u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),Z5673,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3524,(R (R Z6632 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z934,(R Z4676 u112 112),Z934,Z934⟩,⟨Z1845,(R Z5381 u84 84),Z1845,Z1845⟩,⟨Z2779,(R (R Z5762 u39 39) u103 103),Z2779,Z2779⟩,⟨Z3794,Z6960,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4206 u79 79),(R (R Z7548 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1197,(R (R Z4849 u72 72) u96 96),Z1197,Z1197⟩,⟨(R Z2158 u44 44),Z5505,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3029,Z5968,Z3029,Z3029⟩⟩,⟨⟨(R Z271 u14 14),Z4370,(R Z7775 u64 64),(R Z271 u14 14)⟩,⟨Z1424,(R Z5220 u79 79),Z1424,Z1424⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5603 u96 96) u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3315 u96 96) u112 112),Z6432,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4590 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5293 u79 79) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2649 u60 60),Z5694,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3581,(R (R Z6708 u64 64) u122 122),Z3581,Z3581⟩⟩,⟨⟨Z988,(R Z4727 u60 60),Z988,Z988⟩,⟨(R u45 Z1879 45),(R (R Z5403 u84 84) u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2815,(R (R Z5794 u39 39) u103 103),Z2815,Z2815⟩,⟨Z3829,Z7045,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4233 u79 79) u112 112),(R Z7611 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),(R Z4869 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2232,(R Z5536 u96 96),Z2232,Z2232⟩,⟨Z3050,(R Z6056 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4434,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1484 93),(R (R (R Z5239 u39 39) u79 79) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),Z5624,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,Z6500,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4619,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1750,(R (R Z5311 u60 60) u79 79),Z1750,Z1750⟩,⟨(R u49 Z2693 49),(R Z5718 u96 96),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3639,(R Z6821 u24 24),Z3639,Z3639⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4783 u72 72) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1947,Z5429,Z1947,Z1947⟩,⟨Z2852,(R Z5814 u60 60),Z2852,Z2852⟩,⟨Z3876,Z7129,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4264 u84 84),(R Z7662 u24 24),(R u65 Z115 65)⟩,⟨Z1350,(R Z4887 u72 72),Z1350,Z1350⟩,⟨(R u109 Z2315 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6160 u122 122),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z455 u77 77),Z4486,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1507 29),(R Z5256 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z5649,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,(R Z6560 u122 122),Z3462,Z3462⟩⟩,⟨⟨Z894,(R (R Z4641 u39 39) u103 103),Z894,Z894⟩,⟨(R Z1812 u103 103),(R (R Z5358 u84 84) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2755,(R Z5737 u96 96),Z2755,Z2755⟩,⟨Z3716,Z6857,Z3716,Z3716⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4810 u60 60) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2030,(R (R Z5459 u96 96) u112 112),Z2030,Z2030⟩,⟨Z2882,(R (R (R Z5831 u39 39) u103 103) u112 112),Z2882,Z2882⟩,⟨(R Z3993 u72 72),(R (R Z7313 u44 44) u108 108),(R Z3993 u72 72),(R Z3993 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4044 u72 72),(R (R Z7511 u24 24) u64 64),(R u65 Z19 65)⟩,⟨(R Z1169 u24 24),(R (R Z4835 u60 60) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2084 45),Z5490,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R Z5864 u112 112),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4312 u84 84),(R Z7726 u64 64),(R u1 Z195 1)⟩,⟨Z1395,(R (R Z5207 u79 79) u84 84),Z1395,Z1395⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5582,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3258,Z6380,Z3258,Z3258⟩⟩,⟨⟨Z524,(R (R Z4543 u60 60) u96 96),Z524,Z524⟩,⟨(R u93 Z1592 93),(R Z5281 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),Z5678,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3531,(R (R Z6648 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z953,Z4690,Z953,Z953⟩,⟨Z1851,(R Z5386 u84 84),Z1851,Z1851⟩,⟨Z2783,(R (R Z5766 u39 39) u103 103),Z2783,Z2783⟩,⟨Z3813,(R (R Z6981 u24 24) u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4216 u79 79),(R Z7567 u24 24),(R u1 Z39 1)⟩,⟨Z1231,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1231,Z1231⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5516 u112 112),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3033,Z5992,Z3033,Z3033⟩⟩,⟨⟨Z283,Z4386,(R (R Z7795 u64 64) u122 122),Z283⟩,⟨(R u76 Z1449 76),(R Z5226 u79 79),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2490 49),Z5608,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,(R Z6449 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4594,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5297 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2659,(R Z5701 u112 112),Z2659,Z2659⟩,⟨Z3595,(R (R Z6757 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z997,(R (R Z4770 u72 72) u79 79),Z997,Z997⟩,⟨(R u109 Z1906 109),(R (R Z5411 u84 84) u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2822,(R Z5799 u60 60),Z2822,Z2822⟩,⟨Z3847,(R Z7094 u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z87,(R Z4239 u79 79),(R Z7635 u24 24),Z87⟩,⟨Z1316,(R Z4874 u72 72),Z1316,Z1316⟩,⟨(R Z2239 u108 108),(R Z5540 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3087,Z6080,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4448,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1489 93),(R (R Z5244 u60 60) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z5629 u39 39) u60 60) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,Z6520,Z3384,Z3384⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4625 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R (R Z5322 u84 84) u112 112),Z1756,Z1756⟩,⟨Z2731,(R Z5723 u96 96),Z2731,Z2731⟩,⟨Z3645,(R (R Z6828 u24 24) u64 64),Z3645,Z3645⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4794 u72 72) u84 84) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R (R Z5435 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2868,(R (R Z5819 u39 39) u103 103),Z2868,Z2868⟩,⟨Z3881,(R Z7151 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4276 u84 84),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u65 Z125 65)⟩,⟨(R Z1357 u122 122),(R (R Z4896 u72 72) u112 112),(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u109 Z2320 109),(R (R (R Z5563 u39 39) u60 60) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),Z6192,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4506,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1533 93),(R (R Z5261 u79 79) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),(R Z5654 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R (R Z6576 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z905,(R (R Z4646 u39 39) u103 103),Z905,Z905⟩,⟨(R Z1817 u103 103),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2764,(R Z5742 u96 96),Z2764,Z2764⟩,⟨Z3758,(R (R Z6863 u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨Z1127,(R (R Z4815 u72 72) u96 96),Z1127,Z1127⟩,⟨Z2044,Z5471,Z2044,Z2044⟩,⟨Z2886,(R (R (R Z5835 u39 39) u60 60) u103 103),Z2886,Z2886⟩,⟨(R Z4014 u72 72),(R (R Z7342 u24 24) u64 64),(R Z4014 u72 72),(R Z4014 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4190 u79 79) u84 84),(R Z7521 u64 64),(R u65 Z23 65)⟩,⟨Z1178,(R Z4840 u72 72),Z1178,Z1178⟩,⟨(R u109 Z2121 109),(R Z5496 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3012,(R Z5869 u60 60),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z221 65),Z4333,(R (R Z7734 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1409,(R (R Z5211 u79 79) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2386 45),Z5588,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z6396,Z3263,Z3263⟩⟩,⟨⟨Z531,(R Z4550 u96 96),Z531,Z531⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5285 u39 39) u79 79) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2612 113),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3538,Z6656,Z3538,Z3538⟩⟩,⟨⟨Z962,(R Z4702 u112 112),Z962,Z962⟩,⟨Z1860,(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),Z1860,Z1860⟩,⟨Z2787,(R Z5779 u112 112),Z2787,Z2787⟩,⟨Z3818,Z6993,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4223 u39 39) u79 79) u103 103),(R (R Z7575 u24 24) u122 122),(R u1 Z44 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z4858 u72 72) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R Z2187 u122 122),(R (R Z5524 u39 39) u103 103),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3038,(R (R Z6003 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R Z296 u72 72),(R Z4410 u60 60),(R Z7805 u122 122),(R Z296 u72 72)⟩,⟨(R u29 Z1470 29),(R (R Z5230 u79 79) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2501 49),Z5616,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3326,(R Z6464 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4603 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1729,(R (R Z5303 u79 79) u112 112),Z1729,Z1729⟩,⟨Z2668,Z5707,Z2668,Z2668⟩,⟨Z3616,Z6795,Z3616,Z3616⟩⟩,⟨⟨Z1004,(R (R Z4774 u72 72) u79 79),Z1004,Z1004⟩,⟨Z1930,(R Z5417 u84 84),Z1930,Z1930⟩,⟨Z2835,(R Z5804 u60 60),Z2835,Z2835⟩,⟨Z3856,(R Z7107 u24 24),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4246 u79 79),(R Z7639 u24 24),(R u1 Z91 1)⟩,⟨Z1323,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R (R Z5551 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3101 u108 108) u122 122),(R Z6100 u64 64),(R (R Z3101 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨Z366,(R Z4458 u60 60),Z366,Z366⟩,⟨(R u93 Z1495 93),(R Z5248 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,(R Z5635 u60 60),Z2522,Z2522⟩,⟨Z3395,Z6536,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4631 u39 39) u103 103) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R Z5338 u84 84),Z1762,Z1762⟩,⟨Z2743,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),Z2743,Z2743⟩,⟨Z3668,(R (R Z6832 u44 44) u108 108),Z3668,Z3668⟩⟩,⟨⟨Z1095,(R Z4800 u72 72),Z1095,Z1095⟩,⟨Z1968,Z5442,Z1968,Z1968⟩,⟨Z2874,(R (R (R Z5823 u39 39) u103 103) u112 112),Z2874,Z2874⟩,⟨(R (R Z3942 u39 39) u103 103),(R (R Z7237 u24 24) u64 64),(R (R Z3942 u39 39) u103 103),(R (R Z3942 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4288 u84 84),(R (R (R Z7686 u24 24) u64 64) u122 122),(R u65 Z129 65)⟩,⟨Z1362,(R Z4900 u72 72),Z1362,Z1362⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5567 u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3206 u122 122),(R Z6224 u122 122),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4519 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1553,(R (R (R Z5265 u60 60) u79 79) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2558 113),(R (R Z5660 u60 60) u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z6592 u122 122),Z3498,Z3498⟩⟩,⟨⟨Z926,(R Z4656 u112 112),Z926,Z926⟩,⟨Z1822,(R Z5373 u84 84),Z1822,Z1822⟩,⟨Z2771,(R (R Z5747 u60 60) u96 96),Z2771,Z2771⟩,⟨Z3763,(R (R Z6867 u44 44) u108 108),Z3763,Z3763⟩⟩,⟨⟨Z1137,(R Z4820 u72 72),Z1137,Z1137⟩,⟨Z2048,Z5477,Z2048,Z2048⟩,⟨Z2893,(R Z5843 u112 112),Z2893,Z2893⟩,⟨(R (R (R Z4020 u39 39) u72 72) u103 103),(R Z7376 u64 64),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R (R Z4020 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4198 u79 79),(R Z7538 u64 64),(R u65 Z27 65)⟩,⟨Z1184,(R Z4845 u72 72),Z1184,Z1184⟩,⟨Z2144,(R Z5501 u112 112),Z2144,Z2144⟩,⟨Z3018,(R Z5942 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R Z244 u77 77),(R Z4349 u112 112),(R (R Z7748 u44 44) u108 108),(R Z244 u77 77)⟩,⟨Z1413,(R Z5216 u79 79),Z1413,Z1413⟩,⟨(R u109 Z2420 109),Z5596,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3301,Z6416,Z3301,Z3301⟩⟩,⟨⟨(R u76 Z541 76),Z4564,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R (R Z5289 u39 39) u60 60) u79 79) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R Z5688 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3566,(R Z6672 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z983 u84 84),(R Z4708 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1868 u108 108),(R (R Z5398 u84 84) u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2802,(R (R Z5790 u39 39) u103 103),Z2802,Z2802⟩,⟨Z3824,Z7014,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4228 u79 79),(R Z7587 u64 64),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R Z4864 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z5530,Z2209,Z2209⟩,⟨Z3045,Z6016,Z3045,Z3045⟩⟩,⟨⟨Z308,Z4422,(R (R (R Z7822 u44 44) u64 64) u108 108),Z308⟩,⟨(R u29 Z1475 29),(R Z5234 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2508 113),(R Z5620 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,(R Z6480 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4608,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1735,(R (R Z5307 u60 60) u79 79),Z1735,Z1735⟩,⟨(R Z2677 u84 84),(R (R Z5714 u60 60) u96 96),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3620,Z6807,Z3620,Z3620⟩⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z4779 u72 72) u79 79) u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1940,Z5424,Z1940,Z1940⟩,⟨Z2840,(R Z5810 u112 112),Z2840,Z2840⟩,⟨Z3868,(R (R Z7117 u24 24) u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4251 u79 79),(R (R Z7651 u24 24) u64 64),(R u1 Z101 1)⟩,⟨Z1329,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1329,Z1329⟩,⟨(R u45 Z2304 45),Z5555,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3105,Z6132,Z3105,Z3105⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4468,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),(R Z5252 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R (R Z5644 u60 60) u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3422,(R (R Z6544 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4636 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z5347 u84 84) u112 112),Z1789,Z1789⟩,⟨Z2750,(R (R (R Z5731 u39 39) u96 96) u103 103),Z2750,Z2750⟩,⟨Z3691,(R (R Z6841 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z1114,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1114,Z1114⟩,⟨Z1973,Z5448,Z1973,Z1973⟩,⟨Z2878,(R (R Z5827 u39 39) u103 103),Z2878,Z2878⟩,⟨(R (R Z3983 u72 72) u79 79),(R (R Z7265 u44 44) u108 108),(R (R Z3983 u72 72) u79 79),(R (R Z3983 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨Z160,(R Z4297 u84 84),Z7691,Z160⟩,⟨Z1374,(R (R Z5193 u79 79) u84 84),Z1374,Z1374⟩,⟨(R u45 Z2332 45),Z5571,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,Z6260,Z3211,Z3211⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 Z1557 29),(R (R (R Z5269 u39 39) u79 79) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z5666,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3510,Z6608,Z3510,Z3510⟩⟩,⟨⟨(R Z930 u84 84),Z4668,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1830,(R (R Z5377 u84 84) u112 112),Z1830,Z1830⟩,⟨Z2775,(R Z5752 u96 96),Z2775,Z2775⟩,⟨Z3769,Z6909,Z3769,Z3769⟩⟩,⟨⟨Z1144,(R Z4824 u72 72),Z1144,Z1144⟩,⟨(R Z2054 u39 39),(R (R Z5481 u39 39) u103 103),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u113 Z2939 113),Z5849,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R (R Z4030 u72 72) u112 112),(R (R Z7494 u44 44) u108 108),(R (R Z4030 u72 72) u112 112),(R (R Z4030 u72 72) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4038 u60 60) u72 72),(R Z7506 u24 24),(R u1 Z11 1)⟩,⟨Z1161,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1161,Z1161⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5486 u39 39) u103 103),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2965,(R Z5857 u60 60),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z182 76),(R Z4306 u84 84),(R (R (R Z7715 u44 44) u108 108) u122 122),(R u76 Z182 76)⟩,⟨Z1382,(R (R Z5204 u79 79) u84 84),Z1382,Z1382⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5578 u60 60) u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3243,Z6360,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z503 78),(R Z4538 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1568 29),(R Z5278 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),(R Z5675 u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3525,(R (R Z6636 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z936,Z4679,Z936,Z936⟩,⟨Z1847,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1847,Z1847⟩,⟨Z2780,(R (R (R Z5763 u39 39) u103 103) u112 112),Z2780,Z2780⟩,⟨Z3799,(R Z6971 u24 24),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z35,(R Z4208 u79 79),(R (R (R Z7549 u44 44) u108 108) u122 122),Z35⟩,⟨Z1198,(R (R Z4850 u72 72) u96 96),Z1198,Z1198⟩,⟨(R Z2159 u44 44),Z5508,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3030,Z5976,Z3030,Z3030⟩⟩,⟨⟨(R Z272 u14 14),(R Z4377 u96 96),(R (R Z7776 u44 44) u108 108),(R Z272 u14 14)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5221 u79 79),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5604 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3316 u96 96) u112 112),Z6436,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z554,(R (R Z4591 u39 39) u103 103),Z554,Z554⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5294 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2650 u60 60),(R Z5698 u112 112),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3582,(R Z6719 u24 24),Z3582,Z3582⟩⟩,⟨⟨Z991,Z4730,Z991,Z991⟩,⟨(R u45 Z1880 45),(R (R Z5408 u84 84) u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2817,(R (R Z5795 u39 39) u103 103),Z2817,Z2817⟩,⟨Z3830,(R Z7052 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4234 u79 79) u112 112),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),(R (R Z4871 u72 72) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,(R (R Z5537 u96 96) u112 112),Z2235,Z2235⟩,⟨Z3051,Z6064,Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4436,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1485 93),(R Z5241 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2513 113),(R (R Z5626 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R (R Z6508 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4620,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1751,(R Z5312 u79 79),Z1751,Z1751⟩,⟨(R u49 Z2694 49),(R (R Z5720 u96 96) u112 112),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3641,(R (R (R Z6822 u24 24) u44 44) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4786 u72 72) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1948,Z5430,Z1948,Z1948⟩,⟨(R (R Z2862 u24 24) u64 64),Z5816,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3877,(R Z7144 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4266 u84 84),(R Z7663 u24 24),(R u65 Z116 65)⟩,⟨Z1354,(R Z4888 u72 72),Z1354,Z1354⟩,⟨(R u109 Z2316 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6164,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z459,Z4487,Z459,Z459⟩,⟨(R u29 Z1509 29),(R Z5257 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R Z5650 u60 60),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,Z6564,Z3464,Z3464⟩⟩,⟨⟨Z897,(R (R Z4642 u39 39) u103 103),Z897,Z897⟩,⟨(R Z1813 u103 103),(R (R Z5360 u60 60) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2757,(R Z5739 u96 96),Z2757,Z2757⟩,⟨Z3733,(R Z6860 u122 122),Z3733,Z3733⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4811 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2041,(R (R Z5461 u60 60) u96 96),Z2041,Z2041⟩,⟨Z2883,(R (R (R Z5832 u39 39) u60 60) u103 103),Z2883,Z2883⟩,⟨(R Z3998 u72 72),(R Z7320 u24 24),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4046 u72 72),Z7513,(R u65 Z20 65)⟩,⟨(R Z1170 u24 24),(R Z4836 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2110 109),(R Z5491 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2972 u60 60),(R Z5865 u112 112),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4318,(R Z7729 u64 64),(R u1 Z200 1)⟩,⟨Z1406,(R Z5208 u79 79),Z1406,Z1406⟩,⟨Z2382,Z5583,Z2382,Z2382⟩,⟨Z3259,Z6384,Z3259,Z3259⟩⟩,⟨⟨Z525,(R Z4545 u96 96),Z525,Z525⟩,⟨(R u93 Z1594 93),(R (R Z5282 u60 60) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),Z5679,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3533,(R (R (R Z6649 u44 44) u64 64) u108 108),Z3533,Z3533⟩⟩,⟨⟨Z958,(R Z4694 u112 112),Z958,Z958⟩,⟨Z1854,(R (R Z5387 u60 60) u84 84),Z1854,Z1854⟩,⟨Z2784,(R (R Z5767 u39 39) u103 103),Z2784,Z2784⟩,⟨Z3814,Z6984,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4218 u79 79),(R Z7568 u24 24),(R u1 Z40 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z4855 u72 72) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2184 u108 108),Z5520,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3034,Z5996,Z3034,Z3034⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4390 u39 39) u103 103),(R (R (R Z7800 u44 44) u108 108) u122 122),(R u78 Z290 78)⟩,⟨(R u76 Z1455 76),(R (R (R Z5227 u39 39) u79 79) u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2491 49),(R (R Z5609 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,(R Z6452 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z593 76),Z4599,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5299 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,Z5703,Z2660,Z2660⟩,⟨Z3613,(R (R Z6772 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z998,(R (R Z4771 u72 72) u79 79),Z998,Z998⟩,⟨(R u109 Z1917 109),(R (R Z5412 u60 60) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,Z5800,Z2828,Z2828⟩,⟨Z3848,(R Z7095 u24 24),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z88,(R Z4240 u79 79),(R (R (R Z7636 u24 24) u44 44) u108 108),Z88⟩,⟨Z1317,(R Z4875 u72 72),Z1317,Z1317⟩,⟨(R Z2240 u108 108),(R Z5541 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3096,Z6084,Z3096,Z3096⟩⟩,⟨⟨Z354,(R Z4450 u112 112),Z354,Z354⟩,⟨(R u93 Z1490 93),(R Z5245 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R (R Z5630 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,(R Z6524 u122 122),Z3385,Z3385⟩⟩,⟨⟨Z750,(R (R Z4628 u39 39) u103 103),Z750,Z750⟩,⟨Z1759,(R (R Z5324 u60 60) u84 84),Z1759,Z1759⟩,⟨Z2734,(R Z5724 u96 96),Z2734,Z2734⟩,⟨Z3647,Z6829,Z3647,Z3647⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4797 u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,Z5437,Z1962,Z1962⟩,⟨Z2871,(R (R (R Z5820 u39 39) u60 60) u103 103),Z2871,Z2871⟩,⟨Z3883,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4278 u84 84),(R (R Z7677 u24 24) u64 64),(R u65 Z126 65)⟩,⟨(R Z1358 u122 122),(R (R Z4897 u72 72) u112 112),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2322 109),(R (R Z5564 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),Z6196,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4508,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5262 u79 79) u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3493,Z6580,Z3493,Z3493⟩⟩,⟨⟨Z906,(R (R Z4648 u39 39) u103 103),Z906,Z906⟩,⟨Z1818,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1818,Z1818⟩,⟨Z2768,(R (R Z5743 u96 96) u112 112),Z2768,Z2768⟩,⟨Z3759,(R (R Z6864 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z1133,(R Z4817 u72 72),Z1133,Z1133⟩,⟨Z2045,(R (R Z5473 u39 39) u103 103),Z2045,Z2045⟩,⟨Z2889,(R (R (R Z5836 u39 39) u60 60) u103 103),Z2889,Z2889⟩,⟨(R Z4016 u72 72),Z7354,(R Z4016 u72 72),(R Z4016 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4192 u79 79) u84 84),(R (R Z7524 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1179,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1179,Z1179⟩,⟨(R u109 Z2122 109),Z5498,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3015,Z5871,Z3015,Z3015⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4338 u39 39) u103 103),(R (R Z7741 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1410,(R Z5212 u79 79),Z1410,Z1410⟩,⟨(R u45 Z2394 45),Z5589,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3291,(R Z6404 u24 24),Z3291,Z3291⟩⟩,⟨⟨Z532,(R Z4551 u96 96),Z532,Z532⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5286 u39 39) u79 79) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z5683 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3540,Z6660,Z3540,Z3540⟩⟩,⟨⟨Z979,(R Z4704 u112 112),Z979,Z979⟩,⟨Z1863,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1863,Z1863⟩,⟨Z2789,(R Z5782 u112 112),Z2789,Z2789⟩,⟨Z3820,(R Z7008 u64 64),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4224 u39 39) u79 79) u103 103),(R Z7576 u24 24),(R u1 Z45 1)⟩,⟨Z1254,(R Z4859 u72 72),Z1254,Z1254⟩,⟨(R (R Z2188 u108 108) u122 122),Z5525,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3042,(R (R Z6004 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z300,Z4414,Z7806,Z300⟩,⟨(R u29 Z1471 29),(R Z5231 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2505 49),(R (R Z5617 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,(R (R (R Z6468 u24 24) u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4604 u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1730,(R (R (R Z5304 u60 60) u79 79) u112 112),Z1730,Z1730⟩,⟨Z2671,(R Z5708 u96 96),Z2671,Z2671⟩,⟨Z3617,Z6800,Z3617,Z3617⟩⟩,⟨⟨Z1005,(R (R Z4775 u72 72) u79 79),Z1005,Z1005⟩,⟨Z1931,Z5419,Z1931,Z1931⟩,⟨(R Z2837 u103 103),Z5806,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3857,(R Z7110 u24 24),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4247 u79 79),(R (R Z7640 u24 24) u122 122),(R u1 Z92 1)⟩,⟨Z1326,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1326,Z1326⟩,⟨(R u45 Z2300 45),Z5552,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3102 u108 108) u122 122),Z6116,(R (R Z3102 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4462,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R Z5249 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),Z5636,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,Z6540,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4632 u39 39) u103 103) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,(R Z5340 u84 84),Z1763,Z1763⟩,⟨Z2746,(R (R (R Z5728 u39 39) u96 96) u103 103),Z2746,Z2746⟩,⟨Z3672,Z6833,Z3672,Z3672⟩⟩,⟨⟨Z1101,(R Z4801 u72 72),Z1101,Z1101⟩,⟨Z1969,Z5444,Z1969,Z1969⟩,⟨Z2875,(R (R Z5824 u39 39) u103 103),Z2875,Z2875⟩,⟨(R (R Z3943 u39 39) u103 103),(R Z7247 u64 64),(R (R Z3943 u39 39) u103 103),(R (R Z3943 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4292 u84 84),(R (R Z7687 u24 24) u64 64),(R u65 Z130 65)⟩,⟨Z1368,(R (R Z4901 u60 60) u72 72),Z1368,Z1368⟩,⟨Z2329,Z5568,Z2329,Z2329⟩,⟨(R Z3207 u122 122),(R Z6232 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u78 Z491 78),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1554 29),(R (R Z5266 u79 79) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R Z5661 u96 96),Z2575,Z2575⟩,⟨Z3503,Z6596,Z3503,Z3503⟩⟩,⟨⟨Z927,Z4657,Z927,Z927⟩,⟨Z1824,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1824,Z1824⟩,⟨Z2772,(R Z5748 u96 96),Z2772,Z2772⟩,⟨Z3764,(R (R (R Z6868 u44 44) u64 64) u108 108),Z3764,Z3764⟩⟩,⟨⟨Z1140,(R (R Z4821 u72 72) u112 112),Z1140,Z1140⟩,⟨Z2049,(R Z5478 u60 60),Z2049,Z2049⟩,⟨(R u49 Z2895 49),(R Z5846 u112 112),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4022 u72 72),(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z4022 u72 72),(R Z4022 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4200 u79 79),(R (R Z7539 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1193,(R (R Z4846 u60 60) u72 72),Z1193,Z1193⟩,⟨Z2153,(R Z5502 u112 112),Z2153,Z2153⟩,⟨(R Z3023 u60 60),Z5956,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z247,(R Z4352 u112 112),(R (R (R Z7753 u44 44) u64 64) u108 108),Z247⟩,⟨Z1414,(R (R Z5217 u79 79) u112 112),Z1414,Z1414⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5597,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R Z3312 u96 96),Z6420,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u76 Z542 76),Z4567,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1659,(R (R (R Z5290 u39 39) u79 79) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2617 113),(R Z5690 u60 60),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,(R Z6680 u122 122),Z3572,Z3572⟩⟩,⟨⟨(R Z984 u84 84),(R Z4711 u60 60),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1869 u108 108),(R Z5399 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2808 u39 39),(R (R (R Z5791 u39 39) u103 103) u112 112),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3825,(R Z7015 u64 64),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4230 u79 79),Z7589,(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),(R Z4866 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),(R Z5533 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3047,(R Z6020 u122 122),Z3047,Z3047⟩⟩,⟨⟨Z314,(R Z4426 u96 96),(R (R (R Z7826 u44 44) u64 64) u108 108),Z314⟩,⟨(R u29 Z1476 29),(R Z5235 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2509 113),Z5621,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R (R Z6484 u24 24) u122 122),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4614,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R Z5308 u79 79),Z1736,Z1736⟩,⟨(R Z2679 u84 84),(R Z5715 u96 96),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3632,Z6812,Z3632,Z3632⟩⟩,⟨⟨(R Z1012 u24 24),(R (R Z4780 u72 72) u79 79),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1943,Z5425,Z1943,Z1943⟩,⟨Z2841,(R Z5811 u60 60),Z2841,Z2841⟩,⟨Z3873,Z7120,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4252 u79 79),(R (R Z7659 u24 24) u64 64),(R u1 Z102 1)⟩,⟨Z1330,(R (R Z4884 u72 72) u112 112),Z1330,Z1330⟩,⟨(R u45 Z2312 45),(R Z5556 u60 60),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6136,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4469 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),(R (R Z5253 u79 79) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),(R Z5645 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3427,Z6548,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4638 u39 39) u60 60) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,(R Z5348 u84 84),Z1799,Z1799⟩,⟨Z2751,(R Z5734 u96 96),Z2751,Z2751⟩,⟨Z3694,Z6848,Z3694,Z3694⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4806 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1974,(R Z5449 u112 112),Z1974,Z1974⟩,⟨Z2879,(R (R (R Z5828 u39 39) u103 103) u112 112),Z2879,Z2879⟩,⟨(R (R Z3984 u72 72) u79 79),Z7266,(R (R Z3984 u72 72) u79 79),(R (R Z3984 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4299 u84 84),(R Z7696 u64 64),(R Z162 u12 12)⟩,⟨Z1375,(R (R Z5194 u79 79) u84 84),Z1375,Z1375⟩,⟨(R u45 Z2335 45),(R Z5572 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3233 u64 64),(R (R Z6268 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4526 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1564 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R Z5667 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3512,Z6612,Z3512,Z3512⟩⟩,⟨⟨(R Z931 u84 84),Z4670,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1831,(R Z5378 u84 84),Z1831,Z1831⟩,⟨Z2776,(R (R Z5753 u39 39) u103 103),Z2776,Z2776⟩,⟨Z3773,(R Z6920 u24 24),Z3773,Z3773⟩⟩,⟨⟨Z1145,(R Z4825 u72 72),Z1145,Z1145⟩,⟨Z2068,(R (R Z5482 u39 39) u103 103),Z2068,Z2068⟩,⟨(R Z2942 u122 122),Z5852,(R Z2942 u122 122),(R Z2942 u122 122)⟩,⟨(R (R Z4032 u72 72) u112 112),Z7495,(R (R Z4032 u72 72) u112 112),(R (R Z4032 u72 72) u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28216 ok28216)
