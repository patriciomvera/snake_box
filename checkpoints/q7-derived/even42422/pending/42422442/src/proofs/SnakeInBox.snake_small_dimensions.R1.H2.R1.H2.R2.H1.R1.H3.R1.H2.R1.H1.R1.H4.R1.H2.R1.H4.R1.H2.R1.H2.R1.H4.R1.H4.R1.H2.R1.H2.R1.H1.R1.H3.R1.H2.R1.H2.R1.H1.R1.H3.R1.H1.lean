import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33031 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 6125057697579801018376) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 1062957271447273528) (lf 88859811120685952352403462)) (node (lf 8657575993) (lf 8855220868584682405918) (lf 8657575993) (lf 8657575993)) (node (lf 15638241477) (lf 9372026963314640552008) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3309935) (lf 7674593209172499939340) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 7526974227183351070744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 7379508371979579588652) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497500845) (lf 1130534357481406472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321931657363) (lf 864776894858919964) (lf 675621311724306452) (lf 86321931657363)) (node (lf 16308936883) (lf 7822338305145354944536) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 8265042160611307880494) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1071946881670430756) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268885128) (lf 1080971124496269356) (lf 8781713118765142343716) (lf 10268885128)) (node (lf 417819) (lf 7379517370382741323804) (lf 417819) (lf 417819)) (node (lf 8389369941) (lf 109963377180726) (lf 8389369941) (lf 8389369941)) (node (lf 70927023792239) (lf 138001863671876) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8560081958509419560968) (lf 4630585349)) (node (lf 7046897703) (lf 1135019269370642508) (lf 127551939608632) (lf 7046897703)) (node (lf 1728707) (lf 8855256897381701435422) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 9372026965513663807564) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707914) (lf 3506557) (lf 108861046964236) (lf 918828892453707914)) (node (lf 131403519221927) (lf 8264852997332330070040) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162573) (lf 9371810775139363586092) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735727) (lf 10403020812) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822122132367603810436) (lf 1080949679992627228) (lf 127553281785876) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 9372080980121890029592) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 9371954891426951331886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549813) (lf 1071947981182058534) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282651873420) (lf 864790095440904244) (lf 1062940778772758566) (lf 990895282651873420)) (node (lf 2056347) (lf 7896107269240841109532) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 8855446061760190873654) (lf 6510338135) (lf 6510338135)) (node (lf 70926889525345) (lf 15838961772) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 8560226073697495678984) (lf 4764852231)) (node (lf 11745468587) (lf 17047249022) (lf 8560226107782356140102) (lf 11745468587)) (node (lf 1630279) (lf 7822338308443889827870) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 9371909876321398472788) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288457229) (lf 783715955561054232) (lf 6493992582353198022670) (lf 3288457229)) (node (lf 35737416622125) (lf 95667712540696) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 123156845821996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913457) (lf 1130500273023090702) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171548823) (lf 864777994370547742) (lf 747687701855387684) (lf 118208171548823)) (node (lf 65424633159703) (lf 6715389547731715719196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 7896107282434980642868) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783927) (lf 1071953478740197424) (lf 17114783927) (lf 17114783927))) (node (node (lf 532511) (lf 12214362166) (lf 11141120038) (lf 532511)) (node (lf 16980123837) (lf 138548935098396) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450695248) (lf 9298077853035035983936) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490065) (lf 7231754255613330292744) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4899151881) (lf 3375457) (lf 639588116658765836) (lf 4899151881)) (node (lf 90673421238059478307651596) (lf 1080987068958376032) (lf 15570305128) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 9371900839435329765406) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 1130494775062216712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436219401) (lf 1008913529116033048) (lf 936826793187803150) (lf 5436219401)) (node (lf 925745) (lf 8264961083723387158552) (lf 925745) (lf 925745)) (node (lf 7584096337) (lf 8264952088618760306734) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 1130494776001740822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 1080971123556745246) (lf 1071946878650089508) (lf 1253401)) (node (lf 9076653868811560468630) (lf 7822203199355556839452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 8265096207105371308084) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1130512371275055172) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 12885450816) (lf 8707800048277673082928) (lf 1400995)) (node (lf 4228243487) (lf 7084324430306089467934) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 112163608428616) (lf 1990887) (lf 1990887)) (node (lf 3375401) (lf 639585922467348488) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 8707601867903835865096) (lf 1335429)) (node (lf 1035927981531652258) (lf 1135017068199903304) (lf 1044943972181000248) (lf 1035927981531652258)) (node (lf 106115624304816) (lf 7527082316872943042590) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676901) (lf 123158993305676) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167751181) (lf 3482023) (lf 7674638245168773726220) (lf 5167751181)) (node (lf 61026184060967) (lf 8855139800492854706200) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 9297969755648862617644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855504637150434525356) (lf 738667312957390860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670547) (lf 918820090991370268) (lf 9002749779680795328532) (lf 117108525670547)) (node (lf 1482805) (lf 123155503644696) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 112161863598126) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 91269867438118) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286299) (lf 864786796906020910) (lf 792724797640802342) (lf 1286299)) (node (lf 1548459) (lf 9297978754052024352796) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 9298059833138968330294) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 1130531063107223622) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9127264264) (lf 9463472261)) (node (lf 7046832165) (lf 14362001475) (lf 7674737355146901635140) (lf 7046832165)) (node (lf 46734412128261) (lf 7527136360068471586846) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 139652204838996) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154239499) (lf 3408255) (lf 936825696897597452) (lf 3154239499)) (node (lf 96218744414351) (lf 6420241640352802766872) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 8265042159511796252716) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9372026984762366017710) (lf 1062934733606715404) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309060) (lf 1135014318951071772) (lf 90170020102166) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 6715326497336932417564) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 8264961099116549947444) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 96767425577008) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86441664369572064459407374) (lf 12080144436) (lf 9002893904764476096550) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 9371846795140289593372) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 9372026953419035902006) (lf 6376054815) (lf 6376054815)) (node (lf 14167680482238421270592) (lf 16846340214) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 127552476479496) (lf 10134560903)) (node (lf 15772016811) (lf 1080980466318344259) (lf 13288603718) (lf 15772016811)) (node (lf 127007083520135) (lf 9298077834343338311710) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960235) (lf 9372026971011221946454) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940873) (lf 819738699561877528) (lf 738668412804562958) (lf 5435940873)) (node (lf 401455) (lf 9371729699350954491928) (lf 401455) (lf 401455)) (node (lf 8707854107422429315212) (lf 8265096202707324796972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084186217) (lf 1130512367651176462) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 100615985488019) (lf 918821190502998046) (lf 8560036937906308562980) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 94568469331996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761883) (lf 9371846808334429126708) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 138001863180344) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6509797401) (lf 1008906383028650038) (lf 1062940780115361830) (lf 6509797401)) (node (lf 12684992669) (lf 8855392004271011168284) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095056) (lf 123158187999296) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473693) (lf 8559919828922833928200) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900803497552822404) (lf 3490145) (lf 8781289767206029213708) (lf 900803497552822404)) (node (lf 95119232770189) (lf 1144037463741677664) (lf 15838740588) (lf 95119232770189)) (node (lf 57729259970569) (lf 8855446048566051340318) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 137997836550152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 1143997876692082712) (lf 107761669537806) (lf 10134659219)) (node (lf 132504104607919) (lf 7379562404179991855128) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 7822239238048180518958) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 1130512368188047382) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910025) (lf 1144003926154002462) (lf 9002893903664964468772) (lf 1677910025)) (node (lf 4362543159) (lf 9297942725255005323292) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 9371909858729212428340) (lf 1728715) (lf 1728715)) (node (lf 70926889558125) (lf 1130517868833275972) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88255274414894044026257412) (lf 963875879145463872) (lf 130853695766576) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 8264916051025648255006) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 9371864833728054919240) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 666607515399782408) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 7674593206973476683784) (lf 1335431)) (node (lf 3288653861) (lf 13690830915) (lf 114357799878712) (lf 3288653861)) (node (lf 12953551024) (lf 8855247890182446678046) (lf 12953551024) (lf 12953551024)) (node (lf 9003074085041038983332) (lf 7896161338824648720460) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835723) (lf 3449251) (lf 792710508821479436) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 6420178589958019465240) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 8264961094718503436332) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 792718755963994124) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 13087506460) (lf 96766955749396) (lf 99516071190661)) (node (lf 64324987412501) (lf 8855392002071987912728) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 117659421818926) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724936101522781667380) (lf 1130512369261789222) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1286173) (lf 13087653934) (lf 8707655927592038826022) (lf 1286173)) (node (lf 1564843) (lf 105563585773596) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 8855355989767643299894) (lf 15101304989) (lf 15101304989)) (node (lf 1148555359906676926) (lf 138001997889606) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 74775381082120) (lf 10000375941)) (node (lf 3825606665) (lf 16107462768) (lf 8707800059272789360708) (lf 3825606665)) (node (lf 125907571875973) (lf 8855301933377975222302) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 139652339056726) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206178758790) (lf 3539327) (lf 9396289548) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 94568200896536) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323595) (lf 112161729380396) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 1107970729880502284) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832447000599) (lf 878296495940796446) (lf 1071939182068695062) (lf 47832447000599)) (node (lf 1098981675319574676) (lf 7822131141761518780444) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104419007622332438) (lf 105565196386356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 69826975031351) (lf 1130512369932877872) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999903581552459918) (lf 963877534721294388) (lf 114360350015526) (lf 999903581552459918)) (node (lf 4094074909) (lf 8265060165114212745244) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 7822320312737077985344) (lf 15101321375) (lf 15101321375)) (node (lf 3293443) (lf 1130533264412213352) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 135249057988616) (lf 11208351879)) (node (lf 59926403964965) (lf 1144030862041055299) (lf 130855843250256) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 123155906297886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444023324234301610) (lf 9372081028500401651824) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 106505) (lf 918823944382414872) (lf 8560036925811680657422) (lf 106505)) (node (lf 4362477613) (lf 98966247473176) (lf 4362477613) (lf 4362477613)) (node (lf 62127843418185) (lf 9371909854331165917228) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084186161) (lf 1044920335231418382) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118209782210711) (lf 13087522846) (lf 96768029491236) (lf 118209782210711)) (node (lf 135801968418967) (lf 8855211860285916020764) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 8265060178308352278580) (lf 680011) (lf 680011)) (node (lf 16510779624) (lf 2056248) (lf 16510779624) (lf 16510779624))) (node (node (lf 532505) (lf 1144014371850010678) (lf 11811618864) (lf 532505)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 8265096213702441074752) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 6124958618387998687240) (lf 3408159) (lf 3408159)))) (node (node (node (lf 109961364447364) (lf 3342691) (lf 738667308461096972) (lf 109961364447364)) (node (lf 130304007577765) (lf 1144052856904466556) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 9372026940224896368670) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091621) (lf 936833943771676680) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 127552879132686) (lf 14161207443)) (node (lf 1080969475564880044) (lf 9298023787849274884120) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430988) (lf 105564793733166) (lf 131956429430988) (lf 131956429430988)) (node (lf 132506789224625) (lf 792723704772952100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410069) (lf 878297596391964716) (lf 127554355527716) (lf 3825410069)) (node (lf 4362543129) (lf 7527082315773431414812) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 9372026952319524274228) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672121417788) (lf 1044942876092203076) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 810742502000967812) (lf 1080969474624847936) (lf 1044931879163985968) (lf 810742502000967812)) (node (lf 12819292319) (lf 6715398556030482104350) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 139651399532616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506477) (lf 81372987424776) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597579) (lf 3473723) (lf 747672313524437000) (lf 1597579)) (node (lf 3825606695) (lf 1008918473160097859) (lf 16375513144) (lf 3825606695)) (node (lf 680003) (lf 7527091324072197799966) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 9371909871923351961676) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3391869) (lf 7674728317161321299980) (lf 112711552966797)) (node (lf 91277957943850287122137102) (lf 7526983234382605828120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 7822284272944942678060) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 882790748511567884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 7674728321559367811092) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 9298167903037351002136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 139649654702126) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 1044926383417786406) (lf 16443662517) (lf 16443662517))) (node (node (lf 121506572181645) (lf 1135002774548742190) (lf 891803990382542886) (lf 121506572181645)) (node (lf 1466523) (lf 9298023790048298139676) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 138550679928886) (lf 16980353229) (lf 16980353229)) (node (lf 70927023841345) (lf 1062963871671484496) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 7674737322161552801800) (lf 13221666949)) (node (lf 10920724719606016802824) (lf 16912449603) (lf 130855037943876) (lf 10920724719606016802824)) (node (lf 7822338331541218279556) (lf 8265042151815214858270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145191) (lf 138554572243056) (lf 16175145191) (lf 16175145191))) (node (node (lf 95668115988614) (lf 878287699444989976) (lf 81373390077966) (lf 95668115988614)) (node (lf 8781505959783715618958) (lf 9297933715856727310360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 8855355984270085161004) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 738675560569667598) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834835) (lf 878300893987373086) (lf 130851950936086) (lf 100615582834835)) (node (lf 31339772698647) (lf 9297870667660967264284) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 9298023803242437673012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 1044931880975925296) (lf 16577880279) (lf 16577880279))) (node (node (lf 4362330141) (lf 1144013272338382900) (lf 129753513033766) (lf 4362330141)) (node (lf 8389107741) (lf 116558702215196) (lf 8389107741) (lf 8389107741)) (node (lf 1144037465621446814) (lf 112163071557696) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3514795) (lf 6051162634893771505672) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 9003074032256896827400) (lf 13356032135)) (node (lf 59926403915789) (lf 1135024762163740739) (lf 1062963869859545168) (lf 59926403915789)) (node (lf 44535120453701) (lf 7896161313535881281566) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930637) (lf 738675560167014408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 663565) (lf 13087473688) (lf 792711603501269006) (lf 663565)) (node (lf 62126769446957) (lf 7084369463003828371480) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965261) (lf 9298239971626505338924) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991998988336) (lf 1071941932995690510) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7896026205551489900690) (lf 1008895937332641822) (lf 891802890870915108) (lf 7896026205551489900690)) (node (lf 1107989974220161190) (lf 7084333436405832597532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 123157382692916) (lf 1810643) (lf 1810643)) (node (lf 1999080) (lf 130852286480440) (lf 1999080) (lf 1999080))) (node (node (lf 303139) (lf 918839888039215168) (lf 107763951239216) (lf 303139)) (node (lf 8523358271) (lf 9298239962830412316700) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 9371954901322555981888) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 8559928836122088685576) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476770955) (lf 3178861) (lf 9076536751577721241612) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 6641530511643681980440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 95669054717996) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 1044920334828765192) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 8707908115977032499214) (lf 29139004497941)) (node (lf 3557187603) (lf 8855337958876459368472) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 9298023799943902789678) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 882795697320525860) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84122707067016) (lf 11544059948) (lf 135250937036836) (lf 84122707067016)) (node (lf 499739) (lf 8855247889082935050268) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 8265006136212335362102) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054572732) (lf 1130534361507938372) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 1107982273947287600) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 95668115193886) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 8855446071655795523656) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 6124994647185017716744) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 1106053) (lf 3473717) (lf 6493992579054663139336) (lf 1106053)) (node (lf 100617059360903) (lf 13423370312) (lf 1098986069003108408) (lf 100617059360903)) (node (lf 8657575985) (lf 9297942726354516951070) (lf 8657575985) (lf 8657575985)) (node (lf 15638241445) (lf 9372081006510169096264) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3375473) (lf 8560036924712169029644) (lf 1155085)) (node (lf 8707709976289488437388) (lf 85772107743256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747652) (lf 7527082324569524437036) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127393965) (lf 698136016963354636) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190675) (lf 878307490923020316) (lf 738671706507608084) (lf 99516071190675)) (node (lf 12282388627) (lf 8265060162915189489688) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 8855337970971087274030) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 792724804284579878) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268868744) (lf 1135001672419401772) (lf 9003074047650059616292) (lf 10268868744)) (node (lf 94905178124558540946620442) (lf 7527091322972686172188) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 7822320307239519846454) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747966) (lf 13288128539) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 8707655911099364409352) (lf 4630618117)) (node (lf 7046750217) (lf 1144026466477916236) (lf 1071986461069115448) (lf 7046750217)) (node (lf 1613893) (lf 9297978755151535980574) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 9372081008709192351820) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 114358605185036) (lf 7527046286980775231620)) (node (lf 105015240155279) (lf 8855148807692109463576) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 7527172396562072010796) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 16845471756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957885309074) (lf 1080971123422527516) (lf 130851816718356) (lf 7822230220957885309074)) (node (lf 134702322573477) (lf 6346391615862070296604) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 9298239972726016966702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 1130534359494672422) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414155484147122316) (lf 864790088998453300) (lf 1098969576328593446) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 8265042150715703230492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 9298167919530025418806) (lf 8523620447) (lf 8523620447)) (node (lf 70926889525313) (lf 16846258284) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 8707800026287440527368) (lf 4764917767)) (node (lf 11611234443) (lf 963886874261880899) (lf 8707800060372300988486) (lf 11611234443)) (node (lf 56630687899719) (lf 7896125284738862252062) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175145161) (lf 9372026969911710318676) (lf 16175145161) (lf 16175145161))) (node (node (lf 5435940877) (lf 810737553325326360) (lf 738668407972724750) (lf 5435940877)) (node (lf 3288719405) (lf 8264925054926368129048) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 131952938975276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 70926084202577) (lf 85221681070094) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 100615582834823) (lf 878307491057238046) (lf 7231871364596804927524) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 7084324429206577840156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 8265042163909842763828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1130534360165761072) (lf 16577781975) (lf 16577781975))) (node (node (lf 794655) (lf 954870335600754742) (lf 8707908129171172032550) (lf 794655)) (node (lf 12685058221) (lf 139648446742556) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 9371864829330008408128) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375389) (lf 7305541231908302716936) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370119) (lf 3408225) (lf 78074720927756) (lf 110511187370119)) (node (lf 90673421238059478307602444) (lf 1135030262339436640) (lf 130857722298476) (lf 90673421238059478307602444)) (node (lf 57729259986953) (lf 8855401012569777553438) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016382146554406048989228) (lf 792718755695558664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 663601) (lf 1080953530968047640) (lf 9529917454) (lf 663601)) (node (lf 7583834161) (lf 8855256894083166552088) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556937) (lf 7084369475098456277038) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 1130500273559961622) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1677910037) (lf 1134996726899245086) (lf 1107975676205924388) (lf 1677910037)) (node (lf 35737953558581) (lf 7895990175650529263644) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 8855392017465150701620) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 936856480001851419) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 13087801408) (lf 936845488106897456) (lf 1466531)) (node (lf 8523341871) (lf 7527046288075924013086) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 8265060189303468556360) (lf 1892547) (lf 1892547)) (node (lf 3408169) (lf 6051198663690790535176) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 738665114269679624) (lf 1597573)) (node (lf 1035923583015338118) (lf 1135017070347386952) (lf 13959299128) (lf 1035923583015338118)) (node (lf 12953567420) (lf 98966650126366) (lf 12953567420) (lf 12953567420)) (node (lf 16443547845) (lf 131955086458956) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3277173) (lf 96766418878476) (lf 42334217805837)) (node (lf 61026184060943) (lf 9297861658262689251352) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747592) (lf 7084369473998944649260) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298240007368015970476) (lf 747674506507804684) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86321931657349) (lf 918841536836894748) (lf 91269397528596) (lf 86321931657349)) (node (lf 31339638579237) (lf 131951596797976) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879364) (lf 7896125293534955274286) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 137999849816102) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 918841538044854318) (lf 7305703377987562766374) (lf 1302683)) (node (lf 1548443) (lf 9371765730346996776988) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 112162400469046) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678942) (lf 1130533262130511942) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1044909887320424456) (lf 10000343173)) (node (lf 3825508361) (lf 15033720928) (lf 108864805060676) (lf 3825508361)) (node (lf 97926681079912863791333380) (lf 105563719991326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 123159664394326) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154370575) (lf 3441023) (lf 127552744914956) (lf 3154370575)) (node (lf 131403384971407) (lf 6715389545532692463640) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 8855337969871575646252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080995317913796782) (lf 1130533258238197772) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 1144003926019784732) (lf 747680010105831446) (lf 1237015)) (node (lf 134702322458773) (lf 7084261378811794538524) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672326) (lf 8855256909476329340980) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664330421) (lf 138000520904752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 855771350710796430) (lf 13087703092) (lf 108862791794726) (lf 855771350710796430)) (node (lf 4362575901) (lf 112160655638556) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 9372080996614564446262) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 1269888) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 129751499767816) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 1135023665269669972) (lf 1071965571556163654) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 9371864810638310735902) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 9298240000213807661152) (lf 15906726059) (lf 15906726059))) (node (node (lf 401423) (lf 864780748853870616) (lf 6494001589552452780046) (lf 401423)) (node (lf 4362477615) (lf 6715425574329711493144) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898083468) (lf 8855392013067104190508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722695761) (lf 936833944174329870) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 918841536971112478) (lf 8707610890496253411364) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 7822194192156302082076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778323) (lf 112162266251316) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 138001997414456) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 532509) (lf 1008913531129298998) (lf 1071947979370119206) (lf 532509)) (node (lf 16980091053) (lf 9298113862040845713436) (lf 16980091053) (lf 16980091053)) (node (lf 15101313232) (lf 131954281152576) (lf 15101313232) (lf 15101313232)) (node (lf 3490077) (lf 8707493781512778776584) (lf 3490077) (lf 3490077)))) (node (node (node (lf 109960357789828) (lf 3514795) (lf 82472767504396) (lf 109960357789828)) (node (lf 130303739125901) (lf 1135039060579942512) (lf 15972958318) (lf 130303739125901)) (node (lf 57729796874249) (lf 9298167906335885885470) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 882790748243132424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 734173611149213724) (lf 108861181181966) (lf 12013707411)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653896) (lf 7896026214343152943150) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 747687700647411739) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410071) (lf 1144001175226966046) (lf 108862657576996) (lf 3825410071)) (node (lf 3825655833) (lf 9371729701549977747484) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 8855446060660679245876) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658419804) (lf 13153894427) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99517413499013) (lf 1008911876090232867) (lf 134152230699056) (lf 99517413499013)) (node (lf 12953575583) (lf 8855211861385427648542) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 123158724870216) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 7231790284410349322248) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 91268592222216) (lf 1597575)) (node (lf 3825524773) (lf 13691805772) (lf 15570108472) (lf 3825524773)) (node (lf 565315) (lf 9297969747952281223198) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8265096220299510841420) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3187075) (lf 882782497342423052) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 6641539518842936737816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 7379562415175108132908) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574767) (lf 1130500272888872972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235077) (lf 954852741669879836) (lf 8707655917696434176020) (lf 117108257235077)) (node (lf 31339638464533) (lf 9298113859841822457880) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 123156980039726) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101521842143284) (lf 936839992360697894) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1946329101) (lf 1008901984982138926) (lf 9002803832771928522790) (lf 1946329101)) (node (lf 1564827) (lf 7822284264148849655836) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 9371864823832450269238) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 13959299099) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 7674728314962298044424) (lf 11074117765)) (node (lf 7046897713) (lf 16107044931) (lf 936856483223175236) (lf 7046897713)) (node (lf 125908377247941) (lf 9298023791147809767454) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 131956428636256) (lf 1908841) (lf 1908841))) (node (node (lf 86871016292486) (lf 3244417) (lf 8707908114877520871436) (lf 86871016292486)) (node (lf 8781505959783715651750) (lf 7822194189957278826520) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 7822338316140471222316) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1130538755796418572) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371463) (lf 783715955963707422) (lf 108861718052886) (lf 47830836371463)) (node (lf 1098977826827436180) (lf 7895918118056491204636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164807) (lf 7822284277342989189172) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386258998) (lf 936845489918836784) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 8191210140077751713934) (lf 1008905279020490804) (lf 8560226090190170095654) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 8855355975473992138780) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 8265042170506912530496) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 138004548026476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 9127854088) (lf 13355835527)) (node (lf 26941055082509) (lf 1144030866671910996) (lf 135253889826896) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 131951999451166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 698134917183275016) (lf 1941613) (lf 1941613))) (node (node (lf 3288440841) (lf 918817891968114712) (lf 8707610878401625505806) (lf 3288440841)) (node (lf 401453) (lf 8264952076524132401176) (lf 401453) (lf 401453)) (node (lf 5436448841) (lf 8855446056262632734764) (lf 5436448841) (lf 5436448841)) (node (lf 62129722499121) (lf 1130531059349127182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782145159) (lf 954849988058832926) (lf 8560081973902582349860) (lf 118209782145159)) (node (lf 105015642742935) (lf 9297933718055750565916) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 8855355988668131672116) (lf 614427) (lf 614427)) (node (lf 2015476) (lf 127553751547960) (lf 2015476) (lf 2015476))) (node (node (lf 794649) (lf 1144014369366499382) (lf 1044931877552980016) (lf 794649)) (node (lf 4362592311) (lf 8855446047466539712540) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 8855392024062220468288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 6493893499862860808200) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138699) (lf 3178857) (lf 8560027917512914272268) (lf 1138699)) (node (lf 103915728511117) (lf 5829873772398985314328) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 9372080983420424912926) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 1130517864806744072) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7748434236364146507923) (lf 774704902311346204) (lf 130851414065166) (lf 7748434236364146507923)) (node (lf 131954281685166) (lf 109961363914776) (lf 131954281685166) (lf 131954281685166)) (node (lf 131956429430984) (lf 7822284274044454305838) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919587536) (lf 90163711868955) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 900827139401121836) (lf 129753378816036) (lf 31337759285257)) (node (lf 516157) (lf 98966515908636) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 9372080995515052818484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 1130531062973005892) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026919682631049378) (lf 1080969471201927232) (lf 9003074054247129382960) (lf 1026919682631049378)) (node (lf 17114325175) (lf 7084333437505344225310) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 8855392028460266979400) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 8707529810309797806088) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 792708304966385672) (lf 1335443)) (node (lf 3288653833) (lf 1008918479804039244) (lf 16509747256) (lf 3288653833)) (node (lf 1614019) (lf 100066161770526) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 8855446073854818779212) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3416479) (lf 107761535320076) (lf 774704907278172292)) (node (lf 97318524510375) (lf 86871619387416) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 8265006130714777223212) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 1130511268005314572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136348821) (lf 1008895937198424092) (lf 7674737328758622568468) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 9371954879332323426328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 8265096203806836424750) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 1130531060959739942) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 846763051944411276) (lf 1135014320159031342) (lf 936839987327336486) (lf 846763051944411276)) (node (lf 2056371) (lf 9371810766343270563868) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 139650191573046) (lf 14832738461) (lf 14832738461)) (node (lf 70927023743073) (lf 138002668978256) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 108860778528776) (lf 13221798021)) (node (lf 10920940896786848202788) (lf 16913031292) (lf 134153572876356) (lf 10920940896786848202788)) (node (lf 8412634141899923931268) (lf 9298059819944828796958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 139654083887216) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206178758790) (lf 734173610880778264) (lf 82472901722126) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 9371720692151699734552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960662733) (lf 9298077842039919706156) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856946225) (lf 747682759824424974) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118207768879251) (lf 819744752982736926) (lf 10067378198) (lf 118207768879251)) (node (lf 65424767508503) (lf 9371657643955939688476) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917328870719638) (lf 9371810779537410097204) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 1130531061630828592) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509813789) (lf 1144021519816441908) (lf 130853024677926) (lf 6509813789)) (node (lf 12953559221) (lf 117658213859356) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 7822338327135587500096) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 6124949611188743929864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3473755) (lf 1062924287440945160) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 1135024766928781398) (lf 1071971069114302544) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 8265096195010743402526) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930605) (lf 1130493675550572552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5436219405) (lf 954852741401444376) (lf 7674638246268285353998) (lf 5436219405)) (node (lf 7583703085) (lf 7379517368183718068248) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192777) (lf 9372026947921477763116) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991730552880) (lf 1130534357884059662) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7896026202252887867526) (lf 1008913529518686238) (lf 11006312484) (lf 7896026202252887867526)) (node (lf 1107989974220161174) (lf 7379481341585722294300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810635) (lf 131953475846196) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 138004682096696) (lf 1024123) (lf 1024123))) (node (node (lf 319523) (lf 918839882200670272) (lf 8707746005082144538672) (lf 319523)) (node (lf 4228309039) (lf 9372080982320913285148) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 9298239982621621616704) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 8707502788712033533960) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624254603) (lf 3244397) (lf 738667313292935180) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 6715317487938654404632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 8264925065921484406828) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057627309) (lf 1130531058946473992) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801155093) (lf 810737553593761820) (lf 8781695092272004923406) (lf 46732801155093)) (node (lf 7717953587) (lf 9298059816646293913624) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 9371810776238875213870) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 11007123492) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84122707067016) (lf 13087637548) (lf 11006902308) (lf 84122707067016)) (node (lf 516147) (lf 9297969746852769595420) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 8855301946572114755638) (lf 8389402717) (lf 8389402717)) (node (lf 1139548160517701820) (lf 1130537660042870852) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3691372583) (lf 1144019869408149568) (lf 891820483057057848) (lf 3691372583)) (node (lf 9371810785588483047582) (lf 7822203200455068467230) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693637) (lf 9298167929425630068808) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 675614714654539784) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 1138821) (lf 3522869) (lf 738665109437841416) (lf 1138821)) (node (lf 127005875364007) (lf 954873083104755784) (lf 107760730013752) (lf 127005875364007)) (node (lf 96718788228421268288241712) (lf 9371729702649489375262) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443613413) (lf 116561923440716) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020136461) (lf 3408241) (lf 8707610877302113878028) (lf 3020136461)) (node (lf 1433647) (lf 7822122132363240767512) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 8264952087519248678956) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298240007368016167116) (lf 1130481581190922252) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108257235091) (lf 900809546141335580) (lf 90169885884436) (lf 117108257235091)) (node (lf 16308953267) (lf 116558433779736) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 9298059828740921819182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1130500274633703462) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 1135014320024813612) (lf 1062939680603734052) (lf 237595)) (node (lf 1564861) (lf 100066027552796) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 8265042165009354391606) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 13288824902) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 792708309798223880) (lf 4630683653)) (node (lf 3825606693) (lf 1144026468625399884) (lf 129750962896952) (lf 3825606693)) (node (lf 46734412161093) (lf 9371765731446508404766) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 123159530176596) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707908) (lf 3359103) (lf 8560226075896518934540) (lf 918828892453707908)) (node (lf 131404458762415) (lf 9297870665461944008728) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 109962706092076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 1044920335097200652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 1134996726765027356) (lf 134150351650836) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 6420178592157042720796) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 7084369478396991160372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547829) (lf 1130538757541249062) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 918833285130903604) (lf 91268055498790) (lf 1302559)) (node (lf 1548349) (lf 8855337961075482624028) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 9371954895824997842998) (lf 6510338079) (lf 6510338079)) (node (lf 70926889394241) (lf 16846274670) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 9002947931467330224136) (lf 4765048839)) (node (lf 15772000427) (lf 963886881576763476) (lf 127556637229126) (lf 15772000427)) (node (lf 47833655336967) (lf 8265060166213724373022) (lf 47833655336967) (lf 47833655336967)) (node (lf 1080992019110461640) (lf 9372081013107238862932) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 122889) (lf 810731500307120152) (lf 90169483231246) (lf 122889)) (node (lf 62125695688749) (lf 8855220865286147522584) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 138550008840236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084202545) (lf 137998239203342) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118207768879239) (lf 900806791725080606) (lf 7305658340891777351716) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 7379472334386467536924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 8855337974269622157364) (lf 778333) (lf 778333)) (node (lf 16577781943) (lf 1130538758212337712) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092319) (lf 963870381587324982) (lf 1044926381605847078) (lf 6510092319)) (node (lf 12685058205) (lf 7896161312436369653788) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 116561118134336) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391773) (lf 7674476113383164837896) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 8559928838321111941132) (lf 110511187370117)) (node (lf 97318390292645) (lf 1135030259721961539) (lf 134156257230956) (lf 97318390292645)) (node (lf 57729796874309) (lf 9298122870339612098590) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091627) (lf 1130500272620437512) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035389090457404407816) (lf 1134996726496591896) (lf 1044913185855307790) (lf 10035389090457404407816)) (node (lf 106114751783085) (lf 9297978751853001097240) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579145) (lf 7379517380278345973806) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 137998776074262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13745439023113) (lf 1134993975838007326) (lf 90168543871012) (lf 13745439023113)) (node (lf 3825655861) (lf 8264925057125391384604) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 8265105214304626065460) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 936856485035114564) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 954868685058244672) (lf 127555160834096) (lf 1351717)) (node (lf 8523341855) (lf 94568603549726) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 8855355999663247949896) (lf 1892515) (lf 1892515)) (node (lf 3424553) (lf 6124985639985762959368) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 6494001586253917896712) (lf 1138823)) (node (lf 1035927981061849222) (lf 1144024269602144328) (lf 1044949469739221048) (lf 1035927981061849222)) (node (lf 106115624304816) (lf 7896017198347805163550) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443547813) (lf 138552156323916) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 3228023) (lf 8560081960708442816524) (lf 95118293049483)) (node (lf 61026049810471) (lf 9371648634557661675544) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249731208) (lf 7379517379178834346028) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9298226494919463764140) (lf 747682759690207244) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339658901) (lf 10940022812) (lf 9002758786880050085908) (lf 99516339658901)) (node (lf 31339638579221) (lf 138548666662936) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200348022960848916) (lf 8265060175009817395246) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329415253) (lf 882796796832153638) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 11678277678) (lf 96768163708966) (lf 1269907)) (node (lf 2056381) (lf 7379562406379015110684) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 7896125297933001785398) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678910) (lf 1130534361642156102) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1062924286098341896) (lf 11074084997)) (node (lf 7046897701) (lf 15033172035) (lf 114362363281476) (lf 7046897701)) (node (lf 97926681115943859833552900) (lf 7822284265248361283614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 131955757547606) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 3473791) (lf 129751768203276) (lf 96217938911371)) (node (lf 131403384938639) (lf 7084324427007554584600) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 9298059827641410191404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144046262788374702) (lf 1071941932861472780) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 30238650343447) (lf 1144000075715338268) (lf 96767089967126) (lf 30238650343447)) (node (lf 846776247694688404) (lf 7526983236581629083676) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12617996332616565440534) (lf 7379562419573154644020) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298262528114529304756) (lf 882802294390292528) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999886538786652302) (lf 954862087988478004) (lf 8560181054193896308774) (lf 999886538786652302)) (node (lf 8389140541) (lf 7822338307344378200092) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 7527172407557188288576) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 2056320) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 130851011411976) (lf 13355786375)) (node (lf 1417261) (lf 1135023662652096579) (lf 127557308317776) (lf 1417261)) (node (lf 1035945575462789314) (lf 116558836432926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943819) (lf 9372026976508780085344) (lf 16040943819) (lf 16040943819))) (node (node (lf 663567) (lf 864774695835664408) (lf 747675607227482126) (lf 663567)) (node (lf 62126769446959) (lf 7084360455804573614104) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 8265105209906579554348) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 10403037198) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488007) (lf 10940039198) (lf 747687706687225892) (lf 100615985488007)) (node (lf 93696104730988573316399126) (lf 7895981168451274506268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 7822338320538517733428) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 114359611818040) (lf 16577896681) (lf 16577896681))) (node (node (lf 794653) (lf 1080971125167358006) (lf 1107976776389148710) (lf 794653)) (node (lf 16980091037) (lf 8855401011470265925660) (lf 16980091037) (lf 16980091037)) (node (lf 15101296848) (lf 138551351017536) (lf 15101296848) (lf 15101296848)) (node (lf 3522845) (lf 8781280757807751200776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900803497552822404) (lf 3162467) (lf 6125057699778824273932) (lf 900803497552822404)) (node (lf 103915728511141) (lf 1144046259834699888) (lf 16375611508) (lf 103915728511141)) (node (lf 12101424440460528091144) (lf 9371954882630858309662) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 139104127639725) (lf 1130511267736879112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 711654507528044572) (lf 114358739402766) (lf 14161191059)) (node (lf 105564995961004) (lf 8265006119719660945432) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329734856) (lf 8264961095818015064110) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057856689) (lf 747687708499165220) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31337759301641) (lf 1144021518340046878) (lf 8560181053094384680996) (lf 31337759301641)) (node (lf 4362543157) (lf 6715425576528734748700) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 9371954894725486215220) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658419772) (lf 13154607172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125906229502117) (lf 1008911880586788928) (lf 135251742343216) (lf 125906229502117)) (node (lf 17114341567) (lf 9297933719155262193694) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 131954818023496) (lf 1990851) (lf 1990851)) (node (lf 3440941) (lf 7305577260705321746440) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 8560036922513145774088) (lf 1204363)) (node (lf 2617548809) (lf 954875276826345539) (lf 15838576696) (lf 2617548809)) (node (lf 581699) (lf 9371756724247253647390) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 9298113888429124780108) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 3219847) (lf 936825693676175372) (lf 112710479093893)) (node (lf 91277957880799342247591950) (lf 6715326495137909162008) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772246155) (lf 7527136367765052981292) (lf 15772246155) (lf 15772246155)) (node (lf 69826438291503) (lf 85221546852364) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136316053) (lf 954848888547205148) (lf 9932570644) (lf 117110136316053)) (node (lf 64325255864357) (lf 9371900836136794882072) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 131953073193006) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 11141341222) (lf 16980549875) (lf 16980549875))) (node (node (lf 85837127663780156267462668) (lf 1080959579020197934) (lf 792724802472640550) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 8265006121918684200988) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 123157516910646) (lf 16980353237) (lf 16980353237)) (node (lf 70927023841393) (lf 16846028880) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 107761266884616) (lf 13221601413)) (node (lf 7046832137) (lf 16107724912) (lf 127556503011396) (lf 7046832137)) (node (lf 117111747289221) (lf 9371810767442782191646) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161865) (lf 138553498501216) (lf 7584161865) (lf 7584161865))) (node (node (lf 95667109314694) (lf 734172511369134104) (lf 1062926486464200716) (lf 95667109314694)) (node (lf 8781442908838841073806) (lf 8264916047727113371672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301381) (lf 7896125292435443646508) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856946281) (lf 85221547442188) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 878297595452440606) (lf 114359276273686) (lf 47832447049751)) (node (lf 1098981675319459988) (lf 8264852999531353325596) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804653068487) (lf 8265006135112823734324) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086115580952630) (lf 11812429872) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 2080612377) (lf 1080971125033140276) (lf 936839990548758566) (lf 2080612377)) (node (lf 4094009373) (lf 9298077833243826683932) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 8855337980866691924032) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 130850474541083) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 8707908112678497615880) (lf 11208417415)) (node (lf 59926672416805) (lf 1080981565829988419) (lf 13959692368) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 138549069316126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 1130480481410842632) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5435924489) (lf 10939990040) (lf 9002758783581515202574) (lf 5435924489)) (node (lf 7583703085) (lf 8855247886883911794712) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 9298167914032467279916) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084153393) (lf 1062934733740933134) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6715326495144419672198) (lf 954870333990141982) (lf 8707655926492527198244) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 9371720694350722990108) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 9298077846437966217268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16510779624) (lf 138004279394360) (lf 16510779624) (lf 16510779624))) (node (node (lf 6510092313) (lf 900825489529700416) (lf 1062946276330897456) (lf 6510092313)) (node (lf 4362592303) (lf 9298167905236374257692) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 8855446067257749012544) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 639585917635510280) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006739467) (lf 3211625) (lf 8707601870102859120652) (lf 1006739467)) (node (lf 130304007577741) (lf 6346382606463792283672) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 7084333445201925619756) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057823917) (lf 10402988040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 878296495806578716) (lf 135249460641806) (lf 1220629)) (node (lf 131954281685164) (lf 7822320290746845429784) (lf 131954281685164) (lf 131954281685164)) (node (lf 1080987069898653896) (lf 8265006131814288850990) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587504) (lf 90170355810340) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410057) (lf 918828892922937388) (lf 130852890460196) (lf 3825410057)) (node (lf 499763) (lf 7896017197248293535772) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 7527136373262611120182) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 1062957274601717828) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1026915284114751620) (lf 1135012670153392192) (lf 1062946277673500720) (lf 1026915284114751620)) (node (lf 12819226783) (lf 7379481342685233922078) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 9298113886230101524552) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 9002677715489687502856) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 7674638242969750470664) (lf 1597587)) (node (lf 7046832167) (lf 1080976073842098252) (lf 1048632) (lf 7046832167)) (node (lf 1630403) (lf 7822239229252087496734) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 9298167931624653324364) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095354028164) (lf 3441021) (lf 8560172032700990390284) (lf 918820095354028164)) (node (lf 105015240155303) (lf 7822131139562495524888) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162629) (lf 8855301941074556616748) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735783) (lf 1130512367516958732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283269) (lf 1008913529384468508) (lf 114359142055956) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 9298239960631389061144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 8855446057362144362542) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549861) (lf 1062940781927301158) (lf 16980549861) (lf 16980549861))) (node (node (lf 990878240020267148) (lf 1144009973803499566) (lf 11140530214) (lf 990878240020267148)) (node (lf 1400987) (lf 7527172387765978988572) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 8265096208204882935862) (lf 16980353181) (lf 16980353181)) (node (lf 70927023743041) (lf 15570526312) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1105927) (lf 3457357) (lf 891787501600555016) (lf 1105927)) (node (lf 10920940896786848202760) (lf 17046986878) (lf 13154385988) (lf 10920940896786848202760)) (node (lf 8412670170696942895236) (lf 9371846796239801221150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 139654889193596) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739465) (lf 711652308504789016) (lf 8781325797102559870990) (lf 1006739465)) (node (lf 1450033) (lf 6641611576436974796824) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 9371864818334892130348) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926084202601) (lf 1130494775464869902) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 87421443301511) (lf 819741998096760862) (lf 1062931984022339606) (lf 87421443301511)) (node (lf 65424633258023) (lf 6420241642551826022428) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 7527172400960118521908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783975) (lf 1062946279485440048) (lf 17114783975) (lf 17114783975))) (node (node (lf 253977) (lf 864791194952532022) (lf 134151559610406) (lf 253977)) (node (lf 12953559213) (lf 123155772080156) (lf 12953559213) (lf 12953559213)) (node (lf 8657838173) (lf 8265060184905422045248) (lf 8657838173) (lf 8657838173)) (node (lf 3408145) (lf 6493884492663606050824) (lf 3408145) (lf 3408145)))) (node (node (node (lf 204809) (lf 3490139) (lf 6051171644292049518604) (lf 204809)) (node (lf 90673421238059478307651620) (lf 1144031966183538774) (lf 129757942218856) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 8855392005370522796062) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 747672307484549128) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 401417) (lf 954846689523949592) (lf 96766553096206) (lf 401417)) (node (lf 532529) (lf 100065759117336) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 9372080991117006307372) (lf 6510223433) (lf 6510223433)) (node (lf 111225898279994892218925104) (lf 792714901499109396) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7896026205551489900678) (lf 1080953531370700830) (lf 1044925280483213348) (lf 7896026205551489900678)) (node (lf 1107986125593821334) (lf 7527055294175667142684) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056413) (lf 138550545711156) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 135250333057080) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 918841539252813888) (lf 108863462883376) (lf 1351843)) (node (lf 4228309023) (lf 6420241643651337650206) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 9372026958916594040896) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 8781289765007005958152) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11476787339) (lf 3162479) (lf 6494001588452941152268) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 7084252369413516525592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 8855220876281263800364) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590605) (lf 1062934733338279944) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004465157) (lf 878301993364799516) (lf 1062927585975828494) (lf 29139004465157)) (node (lf 12282405043) (lf 9371846792941266337816) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 109962840309806) (lf 16309199059) (lf 16309199059)) (node (lf 1085497268139327664) (lf 1044925283906158628) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268885140) (lf 963864884029186092) (lf 8707908128071660404772) (lf 10268885140)) (node (lf 516139) (lf 9371756723147742019612) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 9298023804341949300790) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 1130538759554515012) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3154436103) (lf 1144019866924638272) (lf 936856480001851448) (lf 3154436103)) (node (lf 1581121) (lf 7895990176750040891422) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 9371954905720602493000) (lf 15906709733) (lf 15906709733)) (node (lf 3375413) (lf 82472499068936) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 1204357) (lf 3359031) (lf 90169080578056) (lf 1204357)) (node (lf 819750800901554310) (lf 1080973874818842696) (lf 13288128568) (lf 819750800901554310)) (node (lf 106115624304816) (lf 7084360459103108497438) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 117661435084876) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167620109) (lf 3457393) (lf 792710503989641228) (lf 5167620109)) (node (lf 26941189316623) (lf 8264843990133075312664) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 8855247897879028072492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007368016167084) (lf 738675560435449868) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339626131) (lf 900827138327379996) (lf 8707601874500905631764) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 117657945423896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 9371846805035894243374) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 91263223513115) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 1144021519279570988) (lf 1098968477622763556) (lf 253979)) (node (lf 1548467) (lf 8264961085922410414108) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 8855337975369133785142) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186097745982) (lf 16845946950) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 936823494652919816) (lf 4630814725)) (node (lf 3288637449) (lf 14227767363) (lf 130850474541112) (lf 3288637449)) (node (lf 55531042086981) (lf 7379562407478526738462) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 131955623329876) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3383707) (lf 8707800028486463782924) (lf 1171471)) (node (lf 131403519221903) (lf 9371657641756916432920) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 7896107278036934131756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788374758) (lf 1130531059214909452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822230220957683957892) (lf 1134992876326379548) (lf 9933160468) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 6641539521041959993372) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 7379517383576880857140) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 137999850405926) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080563215) (lf 12080930868) (lf 107763280150566) (lf 2080563215)) (node (lf 4362575925) (lf 9298059818845317169180) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 9298239977124063477814) (lf 8523604055) (lf 8523604055)) (node (lf 70926084087873) (lf 16375513115) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 936823497874341896) (lf 9597689991)) (node (lf 11745452171) (lf 1008922871206674499) (lf 130855172161606) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 8855355976573503766558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 9298167937122211463254) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288457225) (lf 819744752580083736) (lf 8560027918612425900046) (lf 3288457225)) (node (lf 4362477615) (lf 9297942723055982067736) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 139649520484396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 1130511268139532302) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 918823944785068062) (lf 91270471270436) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 7527046286976412385308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 9298059832039456702516) (lf 761931) (lf 761931)) (node (lf 16577650871) (lf 138000521494576) (lf 16577650871) (lf 16577650871))) (node (node (lf 237593) (lf 1008906378532012067) (lf 9003074048749571244070) (lf 237593)) (node (lf 16980091061) (lf 8265096193911231774748) (lf 16980091061) (lf 16980091061)) (node (lf 15101313244) (lf 117660629778496) (lf 15101313244) (lf 15101313244)) (node (lf 3440925) (lf 76974940848136) (lf 3440925) (lf 3440925)))) (node (node (node (lf 83572078723204) (lf 3473761) (lf 8707502790911056789516) (lf 83572078723204)) (node (lf 97318390292621) (lf 1135030264486920288) (lf 135255768875116) (lf 97318390292621)) (node (lf 44535120437257) (lf 9371909846634584522782) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873101) (lf 85221278416904) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 1144003925751349272) (lf 1071934784022183950) (lf 1543675923)) (node (lf 132503030849709) (lf 9371765728147973521432) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 100067235512366) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 1130511268676403222) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759301653) (lf 1135014319085289502) (lf 107763145932836) (lf 31337759301653)) (node (lf 31339772813337) (lf 8855220867485170778140) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826971) (lf 8855401024664405458996) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 936856482887630916) (lf 2072701) (lf 2072701))) (node (node (lf 3557138469) (lf 954868679756505152) (lf 129754184122416) (lf 3557138469)) (node (lf 12953575607) (lf 7895981169550786134046) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 9298077857433082495048) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 6493920521460625080328) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 747672308692598792) (lf 1204359)) (node (lf 8486322024707295297670) (lf 13691543628) (lf 1071971067906097208) (lf 8486322024707295297670)) (node (lf 12953567408) (lf 8264952079822667284510) (lf 12953567408) (lf 12953567408)) (node (lf 15369543845) (lf 139651667968076) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 3252619) (lf 8707655913298387664908) (lf 112710479093899)) (node (lf 61026049777679) (lf 6346391613663047041048) (lf 61026049777679) (lf 61026049777679)) (node (lf 7181279307) (lf 7527091331768779194412) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007367613317292) (lf 1130494775330652172) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525703317) (lf 10469531676) (lf 792714902036152340) (lf 117108525703317)) (node (lf 64325255864371) (lf 139648178307096) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879316) (lf 116559910174766) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329169461) (lf 1130511269750145062) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 11677491246) (lf 8560081975002093977638) (lf 1269899)) (node (lf 1564851) (lf 7527136358968959959068) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 8265060179407863906358) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443547838) (lf 1130538759688732742) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 1071931485487300616) (lf 13221568645)) (node (lf 7046733833) (lf 15033983072) (lf 8560226106682844512324) (lf 7046733833)) (node (lf 117111747322053) (lf 8265006123018195828766) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 138552827412566) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 3506559) (lf 135249326424076) (lf 96217938911367)) (node (lf 131404458745999) (lf 7379472332187444281368) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 9371846803936382615596) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788341934) (lf 1098963530625744908) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 47830836387863) (lf 1144021518205829148) (lf 10066788374) (lf 47830836387863)) (node (lf 1098981675319574692) (lf 86871887822876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104422856248672278) (lf 7527136372163099492404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 1130511270421233712) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459926) (lf 963869282075697204) (lf 891803994274971686) (lf 999903581552459926)) (node (lf 4094074925) (lf 7896125283639350624284) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 109964048269376) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 1062977065811017832) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 134149546344456) (lf 10134610055)) (node (lf 24741897609229) (lf 1135023667417153620) (lf 129756331606096) (lf 24741897609229)) (node (lf 963880284776317062) (lf 117658348077086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943787) (lf 9372081019704308629600) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436219407) (lf 900809545872900120) (lf 91268994875406) (lf 5436219407)) (node (lf 7583703087) (lf 7379508360984463310872) (lf 7583703087) (lf 7583703087)) (node (lf 53331750395977) (lf 8855401020266358947884) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084186193) (lf 16845488142) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 118208171532423) (lf 10603749406) (lf 792723698129174564) (lf 118208171532423)) (node (lf 100617327796375) (lf 8264916049926136627228) (lf 100617327796375) (lf 100617327796375)) (node (lf 778267) (lf 7896125296833490157620) (lf 778267) (lf 778267)) (node (lf 16510779624) (lf 138002668585016) (lf 16510779624) (lf 16510779624))) (node (node (lf 6510092317) (lf 1135014320695902262) (lf 936845484885475376) (lf 6510092317)) (node (lf 9298023808193998979228) (lf 9298122869240100470812) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 942181) (lf 139650862661696) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 6051171642093026263048) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109961364447366) (lf 3309923) (lf 6493992581253686394892) (lf 109961364447366)) (node (lf 97318390243469) (lf 1144052852273938499) (lf 1071986462277091436) (lf 97318390243469)) (node (lf 114912455614661) (lf 9298239963929923944478) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 1130512367248523272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 878288799225069596) (lf 9002947934765865107470) (lf 12013723795)) (node (lf 131953275027628) (lf 8855301930079440338968) (lf 131953275027628) (lf 131953275027628)) (node (lf 131955422757064) (lf 9371765740242601426990) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057660081) (lf 747687706351681572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677893641) (lf 783720904101576748) (lf 114360215797796) (lf 1677893641)) (node (lf 3825639449) (lf 7084360458003596869660) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 9298239976024551850036) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658288700) (lf 16845930564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905692565637) (lf 1008913531800387648) (lf 11812208688) (lf 125905692565637)) (node (lf 12819292335) (lf 9371720695450234617886) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 138551887888456) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 7674512142180183867400) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3440955) (lf 8707610875103090622472) (lf 1335435)) (node (lf 7046750245) (lf 963882483530252364) (lf 15972810808) (lf 7046750245)) (node (lf 614467) (lf 7084369466302363254814) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 8855401037858544992332) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 3375485) (lf 1071933684510556172) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 7084261376612771282968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 105564659515436) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13503521126143666995246) (lf 137998104985612) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 7305793440084505690132) (lf 99516339626117)) (node (lf 64325255864341) (lf 8855446045267516456984) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 138550143057966) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 16845684774) (lf 16443662549) (lf 16443662549))) (node (node (lf 103914386137229) (lf 1080971124630487086) (lf 882796790993584166) (lf 103914386137229)) (node (lf 1466539) (lf 8855301932278463594524) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 131953610063926) (lf 14832803997) (lf 14832803997)) (node (lf 70927023841377) (lf 1044949473161969744) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 9002893888271801679880) (lf 11074183301)) (node (lf 7046897673) (lf 16912769148) (lf 129755526299716) (lf 7046897673)) (node (lf 8412670172896167502018) (lf 109961766567966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 139653010145376) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95668115988618) (lf 702645109250031640) (lf 1071933685718958092) (lf 95668115988618)) (node (lf 8781505959783715651726) (lf 8855211858086892765208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 8265060173910305767468) (lf 130306155323589) (lf 130306155323589)) (node (lf 70926084202605) (lf 698139315632504846) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 87421443301523) (lf 810734798842003486) (lf 127553416003606) (lf 87421443301523)) (node (lf 1499191) (lf 8855148809891132719132) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 8855301945472603127860) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783987) (lf 16845766704) (lf 17114783987) (lf 17114783987))) (node (node (lf 253981) (lf 1135006070465912884) (lf 127554489745446) (lf 253981)) (node (lf 8389107757) (lf 9371864809538799108124) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 9298059838636526469184) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 5239505895649074839560) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 1044909888931430408) (lf 13355901063)) (node (lf 59926672416781) (lf 1080981571400237142) (lf 8707908152260916215888) (lf 59926672416781)) (node (lf 1646665) (lf 139648580960286) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 698136016694919176) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 401421) (lf 10201096216) (lf 747675612059320334) (lf 401421)) (node (lf 4362477613) (lf 9371756720948718764056) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 9371954890327439704108) (lf 6510223437) (lf 6510223437)) (node (lf 62129454063665) (lf 1130533258372415502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7895918115861830975622) (lf 963857187447791646) (lf 792723702961012772) (lf 7895918115861830975622)) (node (lf 855784546461073558) (lf 6715398554930970476572) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827037) (lf 117659824472116) (lf 1827037) (lf 1827037)) (node (lf 2015464) (lf 138004547862584) (lf 2015464) (lf 2015464))) (node (node (lf 794689) (lf 900827140743299136) (lf 96765613637680) (lf 794689)) (node (lf 4362592287) (lf 9371954881531346681884) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 9298167925027583557696) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 78074452492296) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3309929) (lf 8781388846397831544844) (lf 9597722763)) (node (lf 130303739076749) (lf 6420169582758764707864) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 7379481350381815316524) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091597) (lf 16845438984) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004465171) (lf 783715955829489692) (lf 9530507278) (lf 29139004465171)) (node (lf 3691421747) (lf 7896107267041817853976) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8855301942174068244526) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 90168208326692) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84122774184073) (lf 918841537910636588) (lf 134151425392676) (lf 84122774184073)) (node (lf 499755) (lf 8264952078723155656732) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 105565330604086) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703804) (lf 1130533261996294212) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026919682161262724) (lf 1135012667535679552) (lf 1071953476928258096) (lf 1026919682161262724)) (node (lf 17114325167) (lf 7527055295275178770462) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 9298122893429356281928) (lf 7852597349) (lf 7852597349)) (node (lf 3440943) (lf 666607520231620616) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 96766150443016) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 1135019264605519939) (lf 1062977062656868408) (lf 3825524745)) (node (lf 1663171) (lf 8264961087021922041886) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 9371954907919625748556) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3473789) (lf 8707745985290935238668) (lf 918828891447050372)) (node (lf 97318524477583) (lf 7895918115857467949080) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 9298023798844391161900) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 936833944040112140) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6641530511650192507012) (lf 1080953531236483100) (lf 936830094944108564) (lf 6641530511650192507012)) (node (lf 93091568025196665124454420) (lf 9372026936926361485336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364884) (lf 9298167915131978907694) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 1130533259983028262) (lf 16980549845) (lf 16980549845))) (node (node (lf 990895282651873428) (lf 878301994975412276) (lf 1044926379994841126) (lf 990895282651873428)) (node (lf 2056363) (lf 109961632350236) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 8855392018564662329398) (lf 1826911) (lf 1826911)) (node (lf 70927023611969) (lf 16846225512) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 114358336749576) (lf 4764803079)) (node (lf 3154485291) (lf 17046683715) (lf 114362497499206) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 112160789856286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145189) (lf 8855401042256591503444) (lf 16175145189) (lf 16175145189))) (node (node (lf 122893) (lf 878288798956634136) (lf 6125057700878335901710) (lf 122893)) (node (lf 3288719405) (lf 7084333434206809341976) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 117659287601196) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 792718756098211854) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985504407) (lf 864780749256523806) (lf 6494001601647080685604) (lf 100615985504407)) (node (lf 65424633258007) (lf 6641602571436743295004) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108003719927611542) (lf 109963242962996) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783959) (lf 1130533260654116912) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509813785) (lf 918834384642531382) (lf 135251071254566) (lf 6509813785)) (node (lf 12953559197) (lf 131951865233436) (lf 12953559197) (lf 12953559197)) (node (lf 8657838161) (lf 8855355995265201438784) (lf 8657838161) (lf 8657838161)) (node (lf 3457297) (lf 630578718380752904) (lf 3457297) (lf 3457297)))) (node (node (node (lf 598025) (lf 3318163) (lf 6124958620587021942796) (lf 598025)) (node (lf 90673421184014633310388236) (lf 1080987066810892384) (lf 130857453863016) (lf 90673421184014633310388236)) (node (lf 57729796874311) (lf 9298113863140357341214) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429613) (lf 747682759421771784) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 663561) (lf 1008895936929988632) (lf 8781442890692871716878) (lf 663561)) (node (lf 7583834161) (lf 7822239225953552613400) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 98967723868206) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 10403086356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 1080950779504255006) (lf 1062939679261130788) (lf 7896026205551422750854)) (node (lf 1107989974220062870) (lf 95667980976156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810587) (lf 139650057355316) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 10402922552) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 12886237248) (lf 114361021104176) (lf 1368227)) (node (lf 8523341879) (lf 6715389548831227346974) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 9372081002112122585152) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 9002650693891923230728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624270987) (lf 3285391) (lf 747674507715854348) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 7379400274593406222360) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 7084360466799689891884) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 1130533257969762312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 864780749122306076) (lf 1071934785230585870) (lf 46732801187861)) (node (lf 12148170899) (lf 112160387203096) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 7896107279136445759534) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1062939682415673380) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122707067016) (lf 1008900880973979692) (lf 1044925282094219300) (lf 84122707067016)) (node (lf 417835) (lf 7084369465202851627036) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 9371810780636921724982) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 107762542444612) (lf 2089087) (lf 2089087))) (node (node (lf 6912598055) (lf 1144021520621748288) (lf 13153894456) (lf 6912598055)) (node (lf 4362543153) (lf 8264925058224903012382) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 9298239987019668127816) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 8781325793804024987656) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p33031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bfa9e2c23f052d4e360e9938ca787183c0fc45138a2615ca9e0c1c703a62ef29dfc077013506c61c583850b6206c29dec089214d22ee9de88cb038222ea9dec1bd03a224fa9ddd3b5037a074461853b9837a4ede0e88c2aa76b2bac9d9c1c115354ec61f78356a75f03a40ab53ad83862a429d5d3a32753074c9d3c1c315354e8e9d18b08a74b138426c8e08a74706f462853a181122ec29cfc0e902494e760e88b08a73701dc05a539980ee02c29cbc077013d4e569c89393a71a2c229c8c1d7271f074c575538d83a237229c5d2c307461c1c18353898aca0e8a9c3cab5037a2fa295ac18b256a15ca9b8c18b0aae4dc29b9c10926e54e169c28b1703862a8a9c2c1bd03a631a2107c62d041d4cf699e81c7151206dc55144ad87d212b29c1c1cb15054e0605a824300ee0a029bfc41b0b16163421f537783a6232a2e6ce4f26ed172e2e685570b95206e1c1882710354df61a3937b9156202e448880aa6f3106c305843f0b2e146493a5377a6ea2a1c0db8aa0a6eb06f40e38b34a6e7165c93a4a97a6e64dd40eb81c3152d4dd69b98aa103822bb29b9c1bd03a607446175371816a06c20d0c189034129f61f486a8882310440eb81d3039a29f29b7c5b10b894db69b681d10382072c539536da6da29f40db8a96a6db06f40e38b2aa6d701dc04e5369831e062404e536789fa1c229b2c07701654d8e0f08243003d222e1f4840690ff00442f8461b8c36111e20a84468fb71f6c43f888aa6c30bf41d1535f83be18a42f8535d801e0054059535b8a164d6644e8845912221129abc02f08791c162f887630e0a15ca9aacbd3036e31a2970c1d925c207a29a9c3d50809224e2bd876a8857104c2154831912620c23b6c75b0ed94d4606880df01ba4222880c16f02d205d4880476b8eb61daa9a7c75b07661db29a5c76326954d3620985f908ca10aa9a5c7010ae54d260748120a68f06bc1fc83f5017102962db83f90f210286050800501491abe1f886aea68b164c21784c2a6870fb43b087370f1d4d061db86610ee106be0c581ae8a8f16bc99f44ad84820b9415b44a98952151c25652898b0a1964944533f8ec20fb43c8533d951206f459b4e4f83a639360e681c314e537667268dd91baa1e546eb4e4d9c9e39343cc8e4a9c9f1e743d18e4e8ef72c5c58c87a315d910462088a8703962bb2208c1c703a22e52207c5990ef504a63af87790ef61bfc30285f08247048c003812880e310441c2840e80df01c4001806ea67700e421c47af8a060074007853d0a7618ac22847ad80021ebc3d644978c9a125a99ac05726694ce63b087370f1e15843845337a5022182964c2e525914cd620e85370c561152999c3f70f254cc63008436a65f180c322532d83be082a995c1df0c5e082a994c3f30f194c9e37480b8a64b077c311820aa647164c26353218e4e1d5298fc2fd06b14c7601c81248f271d843c9420783be081a98dc41b03ba00ec00f531989f615ca76dc471262521f6449887c9db33b6c76c8572a62f183c01d843a905f217c417531588ea4c4e310930e8103063c040429d853a0a6c1d1531180fe02ca227c41d089d4c3e20e8450a60b1074982432386461834381872ca61b1824344530b87822e9a984c6490d4d4c1e3b0820f0c5218b43c953058c5e1142981c62d04194c060ef820ea5ff03a40aa52fd89c6171293bc59124ed4bee1e4819e82330464084801ea5f30414089801ea5ef090415b419f8b2e067a97ac5930a394bce20e8454a5e310743178454a5cb062497252ef83be18bc10752ed8b1a138c26152eb877a102a971c3c10819223e0c492e290f7223c43d52e98b1e16445da48058b1a130a3ddc7bb100922ce44788b2912b1d7c3bd482b912a20aa973c62f04192146430884b914e212a3f5c89b0fd5213e44c88628f6b1ed4427480f90a221ac40752db83124b6a972c59b25c70efc0d052e1905e217c3ee52798b3649e296dc59d25b51e363b0878ca5bf20ac44a8874a5bb062c0c780b2a5b70f340d052d98c921a1a443c8870db14b5e400889111394b5612082b2a5a717842f386a6a5a317542eb86a6914b1f2c4504887914a229c44147b78f6e221a956c3b525594b3e0db8c36a59b4a0444b52cb836e30f2964c3bd080d4b1e1cb82baa58b02540d052c383c2078c1d152c1848209fa95fc38905754a663ad9298a57b011c035800501654aee02780b2a5370f4c94d47c591361f123e0d2a708091ee63dc87c0a5730eb41d48caca56f02bc0d852b581e206ba3ffc89b0ffd4ace20f84210ae54ac627c852ea50f4a1c36e52af8cb60982956c5890cb61dc2955c2fd255309041e183a2a54f226441052a5878a4a8e0869274a5430f0c179827ea53f07440e58a7ea53b06840ce83c502494a6e17b8346a53316243b75297822a060a357c18b027e06ba356c60b087902e635685df0d5d02de05b800d017121b64588405104b1eec41247ab8f5621b42e9529582860602949c8ad0ff322243fc5291852e220c3f9c8a70fe54a3e074801ea51b062c0d8528b89f6147a944c6d90ee24a1e442889991362262942c04701651f3e45387cea50722bc3ebc86b0fad4a0645388a4a4ff0e1c1ac527d8776101a93dc8a5114e207a93cc189013249de1e481a08f971ee43e5419f8312043c0cf52758312067a939c491098149c6328839d0ae5) (ReplayFast.packedGroup 6 0x45494554c1827603caa5fc02d009652daa5ec60303e952ee2b085c4a9731c9c29054b78c46180ca5ac20d265a07dc95581f4a967183c0fb54b1872209faa57c4810de21912a56c02f08fa01aaa55c60f03e952a613781f4a94f00b40f854a5809a11e40355415809a5052a51c10d078a166c93a44cb854e02d2262c4c50ab6132aa3ac67b0ded4c06156862926014b1615692c4a25351d489446378bf218dca2b52df8e2a17c2135c26b0c964b7aa50c7ef1029527e17e832ca93b18b4996549b849217c2a4cc3bb065d525e3938725087d52569ab8446a927146421f52df80f2092a31bd2df0c6d52461f5840ca91f1c9c28d548d8ac214729a6c49d2699522e969874aa913163c3ba46cb8bea1b2c31b54878c4e4bcaa42c58b0a39520e2c58572a9030fe4a3fc5b72519515e0119456a8fb0fc40d9547b805e180421d5479877e49d2a3bc3eb035551d62949178a8e7344409a8ce6a8e3012c035546f860603ca8aec02900d545268a4915d228208748a7546d8b360672a35c59328d314742b484c2a8cf158c2e2546580964c1aa31c5b1035951861109144a8bf14641af545d809a113aa2dc04d255951662db81b28967124c040449780f612cc24b527fa4fe1022a2bc49f26991bfe3ac86ff0ead5156303843aa8a706ec5cf5451809201aaa26c3f1283f16c494653cb8b2206729bac0cd01b241729a0c5610a3d45269a09153043245229a0c221046644fa983c2a1258b18a499652b7836e2e8a957c62f08a54ab6310845281e34acc07852898eb64a2294dc3b7279549c60ef9306914f1d94938489b876e4aba448c41b28992226014806690e3011c033486f8c3a507a435c1d326e921a63ad934090bf166c96247738eb61dca0f4c1d903d106560c28194885b104c216485d86c64a6a0d4c187035108060ed820090b70fd495b47838eba1e0a3c4c75d0f111e163ae8784904f1d6c956476f8eb61dba3b8c75b0ee11e1e3ae87869023209c40847cd904e1f3240cc86b103120fe4358868903b21ac41f47b3903a1eca000c85f000120ce42f8832907b222441e47e791121f9a3dfc8890f7d200644888008fcb22443f248179136205a3d8c89b0f6120e644d883890ab229c42a4807914e201a2e9c8710ba5216643785d28aab21642aa485790b6155242ac8550aa9206642e8554902f215c2aa4383902e0e0a40ac81907051ec640a838280031ec400047b38f660002a27c5e70d0d502e0c4940aa7f7189c22653c380824fea19ac41d06694d9e0ee93c28c371d8c9b34045808a186a24bc41f092d103e3af840ea677106c99d52c987d24b22998c41b26614cbe311932ea4ef062493b52e98b1a4ba2079c18d01e51c263b1870884970784125478b8ec21e2a3c7c7610f1d1e463b087908413077c104419b8312066a0cec1890339068e0c481a283f307740fc41f783ba07da0f9c1dd03e507d60ee81f48873106c21c443f883610fa328c7650ca11de63af87788eef1d7c3bb47758ebe1dd2229c41d08a50c1e0f183068a0b108428241f183ba07c20d6c18b035906ce0c581b28357062c0d5477d8ebe1df294cc3b9253110ee20d843a886f106c21b530380aa4c0aa11c62b284550060289400814b1d8405252ef80b24bba98bc41b262d513625c843a8417007c2f1820aa89713ec29c5449826e007aa23c049005605dc03354458dfe1d2aa21c04900cd0a0e02581df053e082a13ec27d07120a0aa20c7470ea950fe02692f2a87b1ad431b4455883a1152a1dc015013550e602694378c4e4c3aa1ac6490d094ff630393fca8670bcc95482f4a5570fbc95554318926131aa17c15b002a02d2a16c6250c9217c2a15c0672853001405a530383be0d54981468f8b361a3a9a5c8631087226c42140f1a69615cc0788504a5e30164978451781da15ca289c5170a25509e30b8446841f01540ef8355041d509602992f2a847107402b853708a550862c9851e88a310740268450a83f1b9c322541d8b5e1722409c8a710260e0aa0dc3ed081950662fe86490dbe1a22a0bc5e70d55505620e862108f21142973c1df25cd504e3a3835c8a4b05dc03645218a42156429254118056019aa07c02b00d550363a3853e887b106c21e540b8b2e0672a04c5d70d55501e1cb82b0a80b0e2415853fd883600d49fe54038c8e198aa00c29f26494ffe2f185e5003d4ff625f843aa7f7186422353f9828e06029fbc7370be14fd6238864488ab1d1c22a53f3802a028a9f8c6490d114fbe1448696a7db192435553eb8dbe1874355473584920e8a399c197024d174639a85d10e654fa6311820d83be08329f3c3f90b6e06ba9abc83326ae18da9f2c56309814d5e42f88768a83107423993568a7f14fc2b08540a7c7016498246ad89f614f21afc41b0d590d761ae838f06bd4f86014939682ab001c0018154a7bf000c0ab444d883a113219ac05308a10cce19a838706654f762c593db8b5a1712973c05925cd4f660a085b50a794f5e08785970a3d4f569ea8d39076e31fa9eac3ad074e0ea464453d38aba155c1f9878e82bb00a4033800d013d05660ae800f02b14ca63a09328a7a3077401981f095b30dbc1b2836d15b14f3e074811ea79b13a42e5529d8b161712347c015011e4a72345c68f0bae1a2a9e5c75b0b0a02249a0866104c24f2644f87ef91121fba9e3cb0b09b2)) (q (ReplayFast.packedGroup 6 0xebc0f38d012a1208fc6c282f703f60d9477b8814a59f18b4104529b847e0b0c94d4d838e1e0c7219fcc37067e360a6f7c3e905dd360e0e18dea867f1acc19f8d41aafa172c672c58d09dd32be1e08ba8867f37c419f83e72b7a2e8263bc3c12a110cfe61b83e51746554c63b833f036e0b6c5c083bf033e1644a8792751b06020c0868d27075e32bc6c48cff0ca6102c1f48ce5047e1a4c05595b7052e1fcc3f44caf875e196c3ca85810ee2227c3f781e704c50cfe61b833f0d2606dc67e8ca7173d2e869678b9e867f2e8c61b8c77067e2e846578795036e56146f78d4119fd56162c89584a6170fa4974c3c10815350635995590b9612f496d8b9e99ff0f0444a4caf98ee32342d583e5036e033444386530cb619749748caf077e4c2a657c8951bdd323615e8070974306dc94185ab07ca32bc45487d10f1206a4397812b174216b46464caf913232bc2d685c70aea16442c6858f174e2e743ca8868995f4a0c5d0ccff1742329e1df95d2867f30dc2d583e50eba2e8caa98c77030e0b1411f8ca7195e4a0c14b87f50ff61fe40db87d7115a2e840d48789077e164493a833f021a1ec41d78d40995f02ac61b4ca7847e0b1405585ad0b560f9414b87fb0ff21f5c45681a90f1204ac3978c8d8b8e156429e4c77836e2d141df85912bde32bca84840b191a0fa463b80ab0d264a0ca968ca6a50716ac1f28731250557be2c8957cabdb0144103559fab3e2272af5c3e50b561e1aaf4c8010635579e3489288abcb04340cd55e38cb2578626a8886abbf18240fa55dd8e961d5a873c36521cd54a61da95290e1e1f3445195b4abb716143b855d9847e53f2aebc3bb08154a0e09a8789250606a2aeac8130fd20972ae9c3e90815574602a8206ab9f0ebc17b836503ce0c64ad58262ab9b18240f955cb8e821e3a6fec1fb102b0f740c38383102a202c3fc8dfcab93202c1c15553aaa630daae3c1fb052157161df9508ab8756d44528194ab83162ca9655bf895615342e055bd877e102aad4c65b076e209c04295a8ab771834304877cab730fa4174840cab6f08fc1628260ab6b19842c28772ab670f3444a55b18b0a21a2ad7c3cd033d56861d495a1104210141be837b2b5b098418e95ab90021fb2ad0c7eb0ffe5682ad4d3c904c5569e275916eab4b1c3c96b55a38d424ca2ad0c26106fe0c729f8c60527e1567e422850eab3b080c9d846698cea19a42f8559b87b21e12accc36d26a5565e32486050d0955261d9870f0edd2e8e5d18c36910b221c36c854d2a922212acac3bd2ae601c2ac9c6932511506e175941a97472e8cac8c1c11b5d55de1e59576ab1f0db416f8404ab1b1a4c3c3558b85fa0cc2ac4c563098d561e3e0876eab0b163c5d35583880a4a9c3b8551daa3a1292ac0d37b0f0955fe08a851eaaf71644abd557d8b5e171aabdd27724ea00c40468101003d4b5e1d992d70edd55e640587d2aaef163caa855758c1610eaab5c6290411559e27f80f2aab708548c752cb91321dba6fec343034e0a425d1c3bd17462ea61f6840a97472e8c6fe92cb2ab62ea26fecdfd28a70fb49754dfd838637f25d1c3bd2ace55ac9648071174655cc95bd453256d55ce96d859d04ea22525d1c1c31bf61e545d155718c1207daab7c10d06612e8e2d583e5036e070c5d18d011bf649e434982cf1bc6552e26c954aaadb13ec29d556baace55aa1a2c1fb068955ae0e195691bf1559eaad9567036e2e94ab4c2eb00e1559eaad83bd2a1216ac1f281b7170201c496482bd16b61a4c0fd80ab05321fec3fc87d7115a06a43c381350f2a2e845d395658b1e54b2ab1d467098d558608a8330aabf014400f555d8d26221aa8cc5d92a31556e038927905d6556627785caaaaf136494455558ff22032aa9c1bd15e5554633c8894aa9f2284aa6c83f0b814bfe02b92feaa971964443c8870f0d552641c84aaa9171894a45554787ce101aaa2c5b10d5d550e17b81fb102a1fe414955418c56113296bd2d7063954fe1c8827aaa7b046c93a553b8cc22f62a9cc7210ef154de422850aaa6b1c7c3bc55338b2251e2a98c7310f0954be17b8812aa5b16b42e3552ba9be1292a94c3af0afe022ca93c0ff032954962c585c6aa474b44a7a55218c460822a8fc62b08a1547640e88a0aa3743c40d39136a8ab00e4a2a55198bce1a12a8bc3e724f9545601b81f0aa270f940d4878502561cbc1ad55118c0607caa87c591111d54362c881a0aa17015c227550987ce102aa83c60328b700b40fa447988f2516a0ccc031024e06240cc8572a51f013c947550581d60c1a980c0512601540e14b87f9102954062d7878ea9ff014ca1b52c580a24b12a7ec8130fd20982a0bc5e1282d53ee3728644a9f300cc0fa54f78c1a07caa7ac61d0c894fd630093f4a9c7183ca7154f38b6a4a32a78c00303ed53be38183068e6700c439954ed8c1e00eca5a432b806e183419581f6a9d7213429554e9806a10e2a73c60f007610fa125c64f0495539614f82eea9c700ec21e54e18c0211ec448545f8072517a448c0351121537e41e88569db7016476d54dd80ae4c4aa68c62129a1536e378847b0c8953662488650a9af188432254d585fa0d6aa69c6f105e9534623a8334a99f0154a5b5429a85201a2a66c3c50335532e4228554a99318340fb54c78aae14f2a62c5d503e9530e1e192c0a517) (ReplayFast.packedGroup 6 0x1b7c76a4e999e6a3a3412992c5019e3a0a129c2531d3e3cd40c7818b018202cc76542539d623a340ef8193031a063c1298609005a07dc651801f041a545c4b8c189031624444a881b913c5094e79a8eb11d1a25c412981df1efe0e741c582790ae2157c2618cb11df2127c74c4ef99ee208a477c4253849a3dd412980db1d333a6474349719d1a0e741c9818f0316188c4b8932c84a73a7c129916ea5c31d1c29c4faf805605f27ccc64927d53dfe0c6818f083600bc00f4e8d9f323cd47468f7f01b63cd2746ce8d04223a1a7cccf7f1d623cd41ce818d0726063c0ee802d003e4b7415880db1d1a3a0c14389909eff3c4c79a82191e993dd60168f7e9ecb1c543bc4f2d8e2a1c22758ce7525ba3ac479a4f1d844e08c477a4f0d87160e64a888f7f0e4200dc1984eff9cb208947334edf9f0a11747b64ed5ab961a9a75bc61d0d4d3ad610c8e669d63031c0698e829d5f1e3c3534ea980724f3a6f4cef1042e3c0a651c18d031e4ffa4bdc7811bd125d62ef868c92df188c32248f58dd619120c9c1931e691b46970842a8327064c75480c125ba3b5212bcb45010e328a0c9c6d107160e7413f85710abe23d44ba8ea112f600bc01584c91d5e064c4b78eb1090208a47b8419384ae128c0c980c125ba3ada757c55f005e00ac2b884c91d42095c75784a303263b7a757c02f12de3abc758c0db1ec93abe1148f711cd71b94277497b92ea3a8496e80c11cad064e0c4819292eb034c1188e9491eb063c0c5839d072623d44b8c0b3056d25be4b7803b005e39624b7ce6b005a3be247ac8f512de25c472c8f1d046a4cb43118efc92e325bc47a8f1d044e08a499686231cf125be47a896f1d0e08a41088ea5264a3a324b7c55f0ae21b4401784c907160e7413f88f51dfe00bc4b8896f1df125c60178229042232c42518f71264a3c320c9c193168d23d62af8571031e063498d84c90da200b41c5839d04fe23d4729821b1d1a4cb431182351d4923d612b88f512df128c65848f59cd6086c786932d0c4608d47b846d187160e7413f8f7f0da20e2c1ce827f031a159c1c9855f031e3cb47ba8eff12ea25bc15981df003e25ec47a8ead12e23a9475a8791112a261c4c287810ed23ac43a68eae91eb062404388f492f73bfc0c488f5010e3aa24b7ceff12de063c0c580bb031a063c7a081df12f53bfe77f96171d513dd679686d107160e7413f8571031a0e4c2af818f0992106c00f81df05663cf47a0896f1dfe3e647544eff84a6095c77f4f419e820a2c1438f209e8315c42b3855f0ada3aec1448ed89e7b063c0c580ba9e5b1b441c5839d04fe15c40c683930abe063c0c58f3d1d223d047788f2d04b2132420d801f03be0acc781896f051e02ec75f46d187160e7413f8571031a157c0c786d11e7a3a447d78ef104b23cb47ba84c89e5b3bc412c818d031e25d425084a31e663cb420d801f03be1774781843b08fa08547314faf87160e7413f8f7e9f333a347418e87050e09544b74f7f831a063c7cc46d18da20e2c1ce827f031a063c7bf825504ae3a1c7ccc1f503ba176c00f4f7f87160e7413f8f7e92eb06340c7897512ee007a7bfc18d031e25e44bdc97b003d3dd620d8979003d3c7678e8211044e397a78eceed0436396273ece7d045208747764e7d9dfa084478c46d187160e7413f818d031e3aa4368801f03ba3bfc12989788da30e2c1ce827f0da23c74b0a82111dfd1b462b8818d0abe063c0ef801f0836176c26486d11d5239f40fa8efe9cfb106c7ba85db0c52094c4bb849f1f3208a47d786e5044e19142408e7c8da3157c2b8841b0992586412a89771efe1b4474cc2291d491b462af85710836132412a89771efe3a6424e8e9f0dca26043688eb49eff095420d84a309423d941148f710dca26043688f7eac33176c20d961904ae25dc25181f51df125c61c5839d04fe3a440c6818f12e2077c00f82290bb658660fa8e8692e33a4410e8e8c92df06340c7897112de007ab0bc2551d0d58562ed81f4a45f075c91746678cce19cc2f855ff879a1674aff88950e2a1ca2b09c1e103be0ac2a5cc11d2971584696d8031186d053e0a5814f003d583e12382b68e5319c433285f08e371c6c39485f082a30fc42da8151035d58361f8813f0355582e2da8141035958262da8141035d581e33b84c884c715a42b1853c84bf098c1bb825ea45f07340e18b2aa08348bc820845d248158162cb871f2bfd30de2ce8c36ac07043419956018b3a57fe1e68778abfb181434395fb8bce1cb2ad9c59d2b6557e630681f89def167477b55f787ee0ae639f85b30f1d0ad615c83910569502e087940aabcb0f14af248698af2553c43455f58d424adaaf9c10f0a3957c6412836d0809574e10f9194ab2305140c055538b5e4ade1fb8790a4f716449524ef7821a30da6f1c58f283930de1e6927497470f3496d84bd081d2e86202927b0f090cfe19f9591186d0cfe19f83bf1741201e1f695d68ffb201c3fe48158b1e225219fcba1174630dcaa9833f102a164493a81010216543c038840b2a5a172ca8483e905de139c04f800d00d634060af8180902b4adc1df8071102a070c65448159a02020c40a819a9a030af440a92750b3a166c0e18df91bf6378c17483b70cc23404a8483e1047e02ac6c2826103f61fa43f98290902b042c08681f103860af46fc8d4305d2))) (q (q (ReplayFast.packedGroup 6 0x17c495892dd840a0d62958c73b0e8a17c2957c08904c143061e292749fa70f0c17381ed048209ea34dc69b0d3e17c276cc79d1db11a3e002868e9dff1c9c77f4fa187c656327bfc5a125613a1e30a8e869eeb1664b034f5f878a55ba7aec3cb2ae53d6630094da9dfb16ac77e4efb87be3bea761c3c71d853d4e2c095489e9b18849fa4f3d876e56d279ac5972a793cce2c7957c9e530faca0f485f8312217a42dc18b10b50c961df819e81d70c940754e8d8c163a32790c03b295520561e088149e3b11fca3d405980b24aba78cc03b26cd3c561f6933f285a1e3a789c3eb2c113c362d885c69e134c5c9fe82789e070684b08809e9e0349d40d0807702313bfe17e811b06613bf61f287849df7169ca984ef98b5e0fcc3c74ef58b1a3bc627385c29ddb1c9c28f4ea3879255ea750c6a10149153e7518ea10ae50cf694087870f06153c19e88129d630cfc1fc8eb09db30f6434982cd110d3b562db83f90f1d3b462ab85610e4e55fa766c13f07e20d5a761c7210eed3aee1e08eb987d6102a758d28d067d3abe15982b700ee557a341c683081d3ab61fb86a10f193a9638c85f09d331cf49fb437b87f216dc052878f0d3a4fda1a5c3f928b10d261a5837b06913a56018819727e61cca075c0eb29dd3a3601c94929d0f17d4a1e4e79809203a40bb815a9cb3012c31694ec9ca73f441088fce91eb430486582151fa521fe001930e8acf1cfcaa04471896e1a121a0c34119cd115631084078bfa23d20c9c01310fd02ee7d080bb032606ec746425384a63ac478142538436087c79441bb806606ea0c9c19304a63bfc731425384a63c7477842538456089c79440bb9f42064c12980bb1cb211542038691017609c47b880030dda0e741c992dd1e79115605d81931cb21d347b880371ca5101e37685670726101c324861d1d5d101e05d8e791e42087c7ac40bb9cf215c42af8ebb08aa3a5405d841d00b211c423a8ed51eb208ac780803309863bd205dc4551d2a064c75d84070ae202ec2af85670ada3b647438e789d2b188c98382a10026015474c82089d0f02f47564455817639e422a8f7100663a8405e8ecc88ab188c75d80bb1cf23a54743805908aa4b9a743c193080e3a1a74acefb0726159c34887930dda3aec73c822b1d2a11d47ae8f4d1dda3d7a74ac1931d76101c73c822b01763a52203c18904ea101c0508035097a1212743ce9504563ae405e8e869d2b3a547614e79832639d2733c03b1ee1394e0c9838b0732396419882712a21094e1298fa09bd309d425e80a084a7064c7298de904a63c4a6f4ce671bd239e2729c1931cfa3dc413880331ca61bbca728e751da23be405e8ea49df308dc74ac0bd1d29394e73e80bb1ca539f673e8e791cbe08847334ed19da208dc7614ef584e21bb4786868a9ddb1e043618e3a9cb33bb472c8e5f0426399a203c189031e101a75fcefd1d7e39e273ece7d1df13bb677a822b043e3bb277acf09042a3bd2789cf53045e3bd2129c23704a53bf67898f19042a3bf2789c223045e3bb277ccf5304463c2275fce5f042e396273ec237043e3c626f4c22d046e3962129ce7904563bf20c9c18b032639f419f8de91d76077c0258f7f260a094a75dc6ed0c463a426f4cf15032637a415e82131e6939f66f481931f2e159c2af8ebf27fe51cc24085c51d76084c8b78e7d00c64b7477c4ebb8abe159c2e28f131cfa018c96e80cd1d753afe75f804b03be06340c4818f03164db44b88065003d3afe1c9838b081537a60c7818b1bd24a147614de9832606240c780bf1d2a00a4203c2750135064e0c98047080e3ca40658ec2880f064c02580470006101c74680cd01964cac79944079d76086475f41bb8c1209dc0fa4193832600a47ba83930716101c0c6818f0376007c0ef8de9263645720ddc3930716101c4b841b9837606e40e2891c8377240c0dd89eea6d3250c47781cf12b54c6e0c681890ace157c0c7818b090217149b4931b003e4fac4ad4f359e6a3e5c77d54739dfa084c78c53ffa7fe08b41108eeca7ff3bd410b8f08a7d706dc0e08902a6d306240c5922ea65712f49b4531b8312062c4acc91b036e25627cec28f28e62fe27bac2771ee93e5e0168f709e731bb42fe86889cfb06240c585cc9bd339f46f48f389f0b18943554f7184e2577a7b6c6f109dd3d061ce838b0312063c04e80a1006609ea79ec2bb05dd3b560c6818f03be016400f4ecb8052027205dc29f031e062c02880ba9d3f16241dc87709d0725344ef81c5145539c602c932a9caf1fbc4114e539cae394c05e80c31ce1394e72980c91d3d395e72b8e8301aa3b2a758c2311e113a663248393073217f49af873b06b53a462fe86449d1b064c7468e9101a202fc73180471d7d3a3606e80d70196394c0238e8284a73db47ce845b1f09064e0c98f351d1a3ac474c802d04a63cd41148e8701ae3cd274cc1931e6a06340c4818f0316007c2ed82dd1d32240c0db89429d33328c1c5839324fa551c0fb820d1cf93a360ee81df1cf9094e0c98ea51e6a4b740608ed08327094c7588f3503260e741c583930bfa1bac24086450c3a188c65182b3005a3cf413c8f41073a0e4c1598c7907160e4c16a82d1081a33da129c1931d1a094c3148e991ee23e5c76a820c9ee33a6479a82331e993be60668eb89d333cd406d8e989dab18a432485670726) (ReplayFast.packedGroup 6 0x5aceb5980af009206aab92c5572e474a34b90d3e1030521f608694f92bc91a5e43e8696ad0b5a146bc836b15d950b6a168e1aa74b4e94719571f84424062b8ec89725315c6e3308e1aae33091c04784b284a309443b65459a8b2326c16d8dd4ade3196cb7852f5885e4bd2b8bcdd923ad5c563028686ae2718e4aad41e183c2077c1595711876e0b6c32d889b2af34f243b64343aaf20d0ab09c0b32c255c3e0239364ae1b1824343570b8e621e22b84c2fd0e4a1c6498247358eca1cd29d8c2a927615c1e217851a829b177c3434149829a052400f5705ae020154158553d8ec654f2b81c03100660ccab80c2b7056218a410656ff8b325a0298cc59326315bf61fc9638adf7000c05a424b80fa092ab7cc005278559ce2ce81892b6659cc32480a4adef1664207866b2ce54e8604293a0adeb022432e857f1109286e0c492b30b36286aa7cd6f329f20cb2b79c32d0c1a0cc2b78c3b704c25b969e48772a7ef0bf49fb558dab1a5b9467a56ef81ea30dab76c70b0ee616043938d1aadd7161432c8772add30cbc3049622adcf3d7c1c795d68aa708fcb6b44ab84c253f43f88553103a12aab72c2cb0586326ab71c587010e221219ec3e30fe60cf2b70c23f04b55b7e3218758adbb0f8c3498296adb70fac94656d98b261302b6bc3b71e7a4f2495756d587b60f8c6d256d3826a14bab68c3eb24f95b3e116918eacb7596c1ad568b8ad6157428e555b8c5a1d42442c4d9059e0f8c3498884a2a70b741708dd4a27f2224014968aa007400c8a9955b2041400e8018223045e44fab66c26f06595b2e023804b056156760a1959cace71d7c76a80a50b6e1894b3956c985ba0b2467a553faa7e1022b63d025232a08548ab5003a006085c80656c5871e102ab61c3c30e423b0c138832ead83158c0468080ad7f08c411a821b233d5af631c8756ad77140439c871906015ae63118756a073116c81c56b785fa0d5a7f0c42524793f7e7ef8fe0ad6b06bc027928c822f0f0c08b809303355ace03388890056066ab58c89725023bea9cdd39b03555abe2da9638ad5b3cac73482331cf53cae7328f2b046e3ceab55cf2b1e0a087c73256a9806209f2b53c02900d15a1eb4390189fb33f3c7ea822d1fb1596e316965aad47011cb518066ad4b011c03596a3800a02c2b50c0472735510e0aa944286430c841d14fdf9fbe1da47ed542b808e50aab4fd1a5203208ac8a6569da43a44ec0b69052ad3701240ad5699805209e2b4bd56b259e1e32b4ac00702b55a4e025949cac6b16dcb1a569180960832b1dc08d2c755a3e845901f017a4372b46d1e923ca1ad48f3568b801a0272b0ac3f72c295a263a08ed49fa7169c7d046758cea3f4a08dc59702354bbe96792ef040e015429f5687a016085c82b568586e20da45705669acd2368ab41c7212c015a061e39538acab1fc42699654acff0f1cb35567d8cf23b0ab3dc38f2c7159e60a0817cacef1c9c08a83329d4b592c7528332ac2b1a943519614aceb197470e437b814a1a641bd5673a56604a2b38c67d0ef949c61fc85b724e159be8c4952123a559b61c88280acd719dc207566983f6347ab33c3f90b6e58f2b32c047009e05eab31c72f0ea512a621284a8acc315642b484c8ac33078cb0c565f87860fd4af292a3011a024c2ab855d10b6590c00f55898aae5622b2ec38f065958b6173962cacb7014499656598eca09141d15657878607b4392832eacab109440e84a8ac8b0f14a5195e52546155c2ba876f0e163d7cb01838f2c890cf619e8292aca71e6471b5449827a5122b28c04700d5593e32d823f04b959360fd90ccac9707b43928332ac9304dcab3564783065146a28817cac8b4a340199396ac87063417f92a8ac830a441bf834cac4b02bcb12563f83d60444199563dac725792a3ac4e528e94dae0f5936aa7334e640019396ac77024c00f5639a51a01dc9e156378b6e1abab1ac3a3251a58ce03e93c2820f041c08b801eac6310bc262562f9e421482b16cead0e7a1a8499483f70482572aaedc3d507ae2ffaa3fc493278549c6938805128fd50262ea9408a85b4d9c65b942d2bb558ae02a932cac5307ec1b49188a85f3b543a0942eac4f0e5c1c4839d29355896056801e86030c043845623865e0cc401b81f4ac43297c53085f0ac3f196c65b561d8e161c9c3b792990b022f1ab0dcc6926ce3112b0cc2ff003d272e1b489caac2f1c943a8561587864aa496183010be1581e0fd90caabb7384cad88cc8ab970accab982b6aadf49d4ab781a0a9374b0ca4d83a2ab6b0f5c1e98c1eab1b0b2c16b8c7aaaff00cca5e554987aa5522abdc053091155ce028820caadf00c404f555f834249d40189396a32746443b49192aa930f4c676553d86020e8aa98c41b083a120aa76c3a3258609142f854db9a2602ac62853c3835e4a3402780b490e721cc41893c2a95700d421f542f8b6e0fe476a81af251a1cfc027942ea95300540ad5493897a13c2a1fc48d287e120aa3dc04b040d478e27893a523c551ce21784c0a8b30b8c16b8cd2a87b3b547c280a48f2716dc1fc8792a85b160432d87708237046c0d153ff8d4a17c2780c5971e014abe33092aea7fb0914a6c40998792026413f53f787e20e8a9fac2450ca14fce01994a89e6b0f1479a52878cb2136494393678cb2576a995c1150a414c6e2178520a60b)) (q (ReplayFast.packedGroup 6 0xcec29f8757219a53448cd4299877a102c1f383eb07a20e3c03882bd2592209c14c878324f24e8c96b8ce1269f0434b6695e4a5af1e5434981fb25ae303c9a78c44a7471e546948ced1b1e4d3eaf285850cb2020c44247838f2a3594ad4869303f65d7c3c192d7815657ac94982948f071a4c3ca8b350772162496b961d066203d49a796630f054d3e45488ad0f8a1fe40ca80bf05294b5e3498897113e4a043f987b70f060a5439780cd0db618cc3ab4b038e4e558214cd2c900e20af41de840b07a20fac1f388270f2a0ecc5819279064a4d3c17b83650532346c68685810e1e196496b922501ea09d40cd534f8f2a33b4b9f8d8e96073594ad48365053307ec14c48278f2a2b0c2e697f30d2607ec93c829906d62a8458185ab2a950a663ca82992ad6469219ec82700e20cf463581b717aa1db61df8dee867b01c415e8827274638cc3ca833d17d206dc1f285ab169e0efc192840b19920fa463d869301563e8445488ad11321fe47a98297190a0ddca51955728590cf641393a31c664d3c3b6833d07d2575c2058c0f077e544a19ec65b076e1e5403882bd2eda0efc192840b071e5bd419e8ce1021a5794b73832d01065bb40f297eeadeb34a46768d9d29465bd46c7576d876e1e546b2833d2b532e1c0db8c1e8edb4d3c719865b0f2a01c415e830905de0fa420583bf03ce1db4ad48365170d4d3e41383e72a12575c1df934f2ebf303ca89c1b716ed4d3ea8483bf070e0f9c719879500e20af441381e72b522cd42d587950cb65db412f80d9017e4d3c77e975f2a254d3e45488ad11321edc9a786dd0e1618cc3ac57efa792097a6b2cbff036e2d92413ce3507d6102c1df97ef2746575c7898e330f2a5fd46948d65190a209c5bb57f59c660facbf795d719821e5432d8d9503ce0d943b64827ad62209abf7d3a32a1201c41c397db05dd4e8ebf793a295a7303c0de8ad295872ffc0de8ac2afe7307c0de8ae0afdf5fbcbf8c3bf1d715fbe5de81c71611220e56981c716ed0cf6349875d0cb608fc19e87e9110656dc06c86d8afdb2ad40e38b4eafd72c640e38bd4afd32d940e38ac2afcf2e1c0e38ae0afcb0514bf1c04703011f0e0148178861b06143e1830d03295f86b4291d6afbf4d94b80576f877a5422291d4f72b9a4f4478c95150a454e860f391572ede07ccbba93a09bdf37bc205476da44a57348b2424f875e093c18a830b0ed95f76a7b95cd0eed5f6e766829f2c195f661e09546afaf0f04a9a57d5874e0c72b3ac0b92f0e47dab0fd79d1ab13356b0f967519a95f4e04a819cafa30e9c1d48c84af9f5844b1257cd827e05f2be5c27505e15f261d69556af8f0eb43b8560fa5b6584478193972c1d140639c85010a715f1639c87430cd11c163158704a8ff158ca3f57c38fa25f0611f83af0f615efe1df9490813319ec04c57bd8e1e316abddc3b30ee55ee61b3831c8b7316e42b957b7986e584409257b58cb60edc44c964f0a921dc2bd9c2f70955593e11f83b70eb61fac3d8830b2c9d5ec63a38752ae37587c70e8cd50cba392ab0fd71b0cb2587ab8dd71b19a51a0e1e586829ecb0f2c7b25613802e0044b09579194ce5e441e583a2af5f07dc13e57a58b261324bd284c69037206c6d157ad8c121a12bd5c017002202c2bd4c015001e02d2bd3c73f0d595e9621784f2af470d9c1a3552f87b654babd0c031023d5e7e33c973d0eed5e761b18d94af370c141ac431b85ee0c6abccc7991c695e5e1f792d4a88b1d5ca228758af2b1cb43a857938bca17ac35357918bda0074183578f802a001c04e576b802a0272b85c5a72e154a66bb59298af1b0ecc9b3578b8e8e1d5abc4c3eb25d554d62ca9534af0f344c3498e328a2b1454091578586060d6abc1c6770ee95e06bba8e98abd357a41c157758b325dd2bbfc3892e695df638f8752aef702941539480aef3194c67f5777840a0aeabbac67d25bf1c743ba440f8b32103c3bc866b0cfa4b7aa50c6210be150ee38f8774861b0c4c18694a104b51cce018943b0e651f0e1d787c2a6fb5b5467683df1a41206e6bc87a31b410aae67a87a31a39092e155824a8f871f0c3e488130fde1ece1bf830b04b503f61ef873126fa3bea07bc0f701fa1eca3b6c81b11461db2b2dd60d027e596c766577384f600ccbb8c60303ed186e18287170c355dbe84893d122ad5d7e3e8872f11325d7c9a7576d8fd21fbc940889f1dfa4d3cbb5c72f2ebd5da601681f685331e543499226852b0a641be8294aecf1d1c0a394131ce214fabaec7412eba4ca2bb2c60304f958c62729630a18f08ac8635763a5ea15a49a25761a9b602dc86c575f8e161d4abaec35906b618a40a1932caeb703fc6c157598e461c5c9ff5757a3aa1b248e957558e461d62ba9c7a323ad5d4609b8306ae9f00eca59574d8bfa1d62ba5c04701695d26ba48d2906da35e2ba4c36506d234d2ba3c0eb07455d16003800f00cd5d0e39185f0ae830d948d2573f89b2564ab9ec27f04f600cca64573b88ee14ea971c01700120272389c3e905d24b8a388c3c70815173e38985cf0e214ffe35193fead2b5cccb4a809eae730ea4130573780060482b9ac2b7056601449b25733801a000c04f5731add21ddab97c0190016026ab96c3c70e5616543be572b805251c2b59c3f52d65148e2c984c90ad2148ab94ce3309be37aab93c3c510f9) (q (ReplayFast.packedGroup 6 0x400e6e48d5919820db49d14e1ba9ee54443a84b17a7a254540cd4a638b2e068252fc19903de286e1df8ba893df5eac86385f092b7013c0ab47f789e65ca486d43498ef637240e083488ef737540e08c688c9f03bc1d143498f4631aa155c95b038227ba11ec1990ec207bc2db80a50d224a8411e97bf22a6286c1fc81af290206243bd82ab078a0434af292c300ee5124014818285570664b4481ef047a5efc8a982ab2e92475a155c1ef03321d8476a80a507f252042db8691254208f4bdf915314361dec0d7813701de193c1e496890256029c39782ab0d460d246d18f85162e298c3d18a5e869333543458e1b274a13c47258cd30cc24782155c81b22a6400c15582950fee202cba4834885570aac68f5003903659a40fd82aa8c9f062496183a30c9e400c125477b83320fe415c968903de16dc950823d2f7e454c0d796b512364e1c07496852fc2406c887816f0ef550662cb851ca5430fe40c48761079a4b0cb394cd58d16335427893a523c108f60cc823d17a5400e7c28a618126042c0cd4a1b9436299c53089ef2f92299c53087a313dd246e1fc96890572056a077c35101dd08f6bf881ef833208f4a0c84110ff6516448d950322a616dc35780a529024c0476a862507f206bcb5a8737200600149e181ef27fd400e09b8625289258947c2936300ee4fb42eb92a12f5d07be0f795132006190474896a90305544e0f7802904fa1814ba6501da6a23f1406b901caa0750643fd8bd30331447e189911e9237246c0e589eca8b324740e589eea83308f4a298198a7431c3c07f8ff48e070014b7d467fac2609043b3876104f609e4329867f0cda5cd405d86a507465e442f887070e061e3c2ab8778a727001400180b2a70f5d14b4d537b805a019a986c015001e02c2863c193003202c27eccfd9046e431a872d0c321ca08bc7ec4bd3aef60bca441d0cd2186085c87242998cfe1c743bb423d853206643fd9387082216dc35783f9014a220ca2c823d28322f4c1e38ec326f619249864bd397a64e4cba495cd2a225d5c9d054198ff6520405284110b6e1abc98083f9035e2f4ca8183c70e423b0c199937b02ee50648015503a7265d249d1c1e7229d4e7624484f29f0b58947c2539396ee072c69a5387aef60bc29bed4f72b9a1dd29bdc18b0ec24b0cb7b52d78cd65e02077c0ef10d908f614c87fb0532375c0cc823d053216dc357888305ea516496b8b9527265d4a96bc1cb1b91375e5ea81cb1bad2f4e64d81cb169d2c5e4f789ed2c49220e6ea81cb17a521b6383830685330a644368bbc8533066414c807090db06dc6284299aef60bba11ec4110b9a0664bf5823d052f5dec038423d847a5fb40cc83ed0b6e06bc0959481014e5fa41778297081a0eec441429785b60edc3ad80a50d223b54397823f2d125f9c17b83db2a060a5c0c287f7150e202cbd1423d97a6071c58b41999c6e0a6411e937b03321a0c7ae8e3305c61e748f1419985324dec96d808325ae30dc07a95b30ca658043858ef7047a07040cc94591c661e749be886d17d2303c1b695a090db3bdc1e681890ebe0fd49619609145e33044e583a910d94df6178879d2ce94dee9d1823ca5af4e7411e509787be1cc4b85937b06893686a9a97b68f130ec43c449cb986e0404be7960c8f13160ca93423d9b92066614c83c10f12272ca8492d725924df46d0959525923594167869307825424ad492e900e20e3cb61975f03f60d9417b8199270e09d484b80d1017e0a543fb87e5101608f41a28633285b1cbc3ab5097a0fe55ac84b5387a44655ac8d04199a5d20e3c03896c307220f04a9a92c90d0654243af865319fe1ddc2ac85570ab60664a1691a50d9e1b249c3542d840e51ec02a8178a70f466c8cf84f50902060a0ccc32b05020664018976aa5af0a6492dd30b1f370bbc0384dd9830a061c59a4da19d760a624e5c78913960a62569c2ef08192b0e17797be93970f043ae807108160af41e883eb07ce0fa456185cd2fe65804ad98f5d186e4b6c3858653270e03d404189cb0e422b4a4e5c23f05ee0ebca7e95b7030e1fb455088012f711e2614c83c10eba1e24a848da107be0f04a848da100e2102c15e83eb07d24d546348d1d2b663d7496d8ef7030e194c66980831ad608fc1d782f729f91e261e08eb927090cf6ad5825e853338d414c8e1d25ad0a6619e87891c660a646ec818b24b609041fa960925ae0eb417193a3079249e49d284f11f36484496183a3285a272cb2f886ca85b062c1fa8f9b2586583435783030aae49d40858a2f2c494e8e0e58bbca7270da45c3525b867a0a646ec80b92f0e4b5c0e58bbd24f24e94278925aa5af0a646e4433d85320cf4723cdc91c3b07046284da38b36042cbe947fb8ff6072c0e08b348ff72e540db8c2e867b0a64a2c87891bb21fec1fa9609067a37240e583ad177a3654715886d1df64b34b22486d87b23654715961f104f21b477d433d8ff60a64a2c87892c1a1abc05685571b92072c5de92a5145e209c1c3833d2add209ebed971706da356219ec1e306791fee14c94591bb20bc4b3a478985324e4a3c1c3ad06c63d4c9539352867b0e1c181885f2c490a6619e92c9077a38cc038840b057a0f441f583e7053231ac6d18d1f2cd206dc2d580ab0d262f54941829524f2391c3fd87f91c3a1f5c45684d925de06a43c4812b0e5e) (ReplayFast.packedGroup 6 0x180c31f85fd0c02479c6a2805f0bb2187c8dc97cf2f5e55628dcc74d0c82180c31f85fd23ce351402f80711ad613748b99215249e413c10984f500de5fb48dc57ff99961c3c93257fdadda4572bfdc3bb2ce61022bfcd2152fef084c8dc57f583024c0c80bd7f5201240b41099016afeb5fd4115821f22955fd68af821523415fce1de8eb9067d5fbe2c9851aafd700aca3851c9a44a461410991c8afa701643a392e6a3cf17f430186410e9a479cbe9806f2fc34864bf597e8a3cf17f4301874d2fc25fbc8b992152f72084c112904f23725fb48f357ef8bfa180c3a692192fd208941158213209e46f4bf691ef0ed247aabf6c61f0096527430085fd0c7e180c32085d90e9a5cac17284c52f5e13cabf0c74d0bfa180cbf092192fd2084c8de97e72fd708ac82757e9a2ee1da48bd5219a43a1da490c51bda3821da48de57e78c824c0c7d7cfaf28e15f862fe863f0c0619043a6926922e64854bdc8213044a413c8dc91e728ca498c36184ef249d5f4ebdc97cf80de413abe4d17b04564872bdcd17304564852b9bc00f2e6d5ebe2c6807105de5d84bc0952d0b8e0fa4bd785632b7a1324b76873322ba060abb6c58d077a5ee4bb6840aaa7f0ef4a9f576d87ce5db2bdcc3bd07da151c20482e50d555ebeabe95090e955eae3a59791aa8a0cfabc3d23b247a1da491b504fa096414c3b4904eaf0359ccaeb57618b165d82bb6d52d0e955d8628d85610b8d5d7e1e08776aebb001400180650691558617e9560aeaf0fd42db9481035e04dcb1252d79c364b5c76a57538cee386aba6c3c12cd55d0e1b18404ae7f0fdc3c657298c421132335c66b29b1567e7a9870f2b3d43961f281a89fb33f6487254f18412081c2ea94f0abe7165caf9468f83121a3a14cc3cb0531400e1ee9002ac930414b244eff878a3bfa1cec58b1e1902ee1ce80bb0ca60e2c13f554387b6550a757c1e11d5d338e1ef8ce299df0f641ea83d319dd478eb0f9503237740d42329048a19f46ec86790f3051243728ddd1bb23c64632b8bc3b70edd5c2e2bd857d125150360a3940cac5f0454393962f2ced5c0e60b8efb1869082e0ef820a85ff040c17f56fb8b4616942d08c66adef182c21f53af80aa4ebab7ac3fb0745114e02b8452addb0034001809aad9b18bc2f856a9806a10eab47d68f2d523f5c0699062a95712fca5556c3a60614e2439c8731d0d5afeb0f963ba06a58ec82456ad80ae06b2b54c0c1018e3f1ab3ac5690ab6147ab39c38f070a0cbab34c015000e027a076c0ed02414dae1e1827b26d609fab31c59d0ef9597e1118f049e57597c795488b8776222a08dc3c502354fde0c593f6acbf5ab411882351ea9041e0839274a02b40548c7561fac3e48d422e9244ac8b587c81a963b88b640eab0fc46308d248aab0ec5790aee36ea8b1c2dd22c5586e8e8901f04564542527c57b0aee293ab09d703272d0bfe28182feab574c5c21b933b0c160ccaad4c59d25b601dc78155a18bfe180c19755818c0210f21a6d5810699213e427876ea6a315f42bc8577175940ae7df901b01b6409a38dc3c70e361df280ed01d26a203640718fbca02b5afc80a821d0466403a80ad6bf202a0864815556b878a5864198832f03ba041aaabc59b0981552e0438b22a98310ec00485f098cb2f9c632866118850bfe17f94c092eb17544ba55278af615f42bc8bb48163001400180b0aa270ccc19883c303e953b61e194ec979715ec2be85771795540e91f924d08c640faa6dc607086d52ae30394aa87570eac1d483ad16a552a60269459805a01aaa1dc089010a2cb29f8c02d2ca14f4e0e68b7ea7474e8c9e98217045e404a9e9d0070446451a9d1d171209208548db518fa74646248c7823720194e8e9d190210442406a9d1c223043e474a9a7c4d7171d4a8e02780512d6d47a60438b4298eb0b7416482d318e946ee14582872375478e14791e8a3c30b5c1658bdca2c70b4c5f0434587b60d1270ac57b0af215dc70a51618b762a5a8abc5a10a55454e00694a8895708fc255510f801e000c09350038b5204d40d44ea58e2e5d0a70dc595287533568b0878122c51dee0c5864f03651a96b0093f12b650fce79095cd27a213121a4d2f903050aae0f382d522ad08f67d092cd26cd07be966877083330fcc11e8a5f152e07bca518ef70ef6454c0cc834923c506661f9823d14be2a5c0f783c52546155c08695e50556066417982f5269e09bc95b81e30d461a9475243f394be454c11e81990cfe0fcc1fb82f32e925d823fbc6052bf61a1233fca5f22a608f40f7819919aa0f243bd92790fee5d2470d91e306920a64b0881f70cfe443a70dca5f047a1fdcba48cd503de49e48f08f5d0692297c8a9823d1b9207041d395b518d61f04b0d47f7a00608f452f82ab152e06643b081ef031233541e492c30e824f4c3fb92750202386a801ccd503de0f2411e8a5f152e0aac0cc876103124b0c179824107460c0c70dc3c90e824f4c863963b03411fde0cc93290e8207bc66a83c914be454c11e80b729b65d743fb8757072e18f43a993ed2e79335652f9153047a07bc0cc82f51c66400c1e68a9723c24e8c0f38e1b2e9233546d181f1229d386e3a08e1aa74b079c69a53a3993607045f451e19a6a0704607510f94be454c11e9760a00707bc58b8a5f05ea454c80150c78286080c1ae4e1b9c36))))) (q (q (q (ReplayFast.packedGroup 6 0x380c56dc79d24392b566fd836d0e7e55f46fd858b2b0a37d407f91151bf6456c6fb85af066e2b8c09581351876297e1fc81ae8d53175c2ee85db15aa1e743d38adb0e82297c3548d472912350a354c3690e7e1d0476183332ce637ec6fb85af0f222bdc57d81030222456c57181350d5230ea57bc13122b62b8e89793031cf2467410a902895b7380c7618d4895ab2b6c90e82df06d2297c761872f0e8e1d0417e8df715aa380cb2b85a706e20f6495c8ba095b7351c14c9775190234f432e926895ab3b0c57d9603174e073cbc88dfa94bf36247618d268cff01b430f874d0c82180c31f85fd0c020aac33f8daf1a8a34fa368c8252b1d19fe33f8dae8d533e14a40467f861217cc39787a30cfe1aa41b4837115b61d1c3a082fd15ee2bf4b2b832f07b2169c55783c50f0a196c53f88a911323a7a354ccb9244a459432c865b004e1b4233fc3332ce6175c2ee85db0bb2040cb0181110cfe0cdc19f96090e9652047c280a48cff1e8c33f86a924d2196c0e78b451702206e17e96568d53361417e92692cae196c654467f8cfe1d1c6c0467f8bae17742ed867f0b5e1e4419f8f851d6119fe2ec97aa80db0aac31f86030c821d3456a8df300da36d41b8836915f2361cb018ba5039e5e446fc406d8e9a1904301863f0bfa18041558a5f0cfe01b4bc3438b8b1a54b2036cad50e9a180c155861f0c8218fc2fe860114be19fc6f9806d1b961aa43a082fd07161e6471d438b865e0e341c5967322f6089469546a986d2141c354881b24d245ecbf082132d2246f240dc7a50f32206c6d487c58b1a55f2036c74d0c82180c31f85fd0c020aac52f867f15aa37cc03683ad066603d43978ae32c0659dc5e4858906d2367c3a3874105fa38fc72196570f32169c6658dff24d2566c12c88a90f8a0652571c74d0c82180c31f85fd0c020aac52f867f15aa37cc036967306d22b8c3a082fd2cae0cbc1c5838d06e22c7c55b879905a234aea1991ee95c70dc4571406dace6374cb3b94b915de01841b58d7b209e01b4024804b2d6d2b563a6863f0c020aac6c88d371a5637cc290837115aa043c5bc81cf2ec235aa6b1c593099134ae31f8d91055634dc3a686410c0617f43008a5f0cfe35c46558d6306d234ac3a097f90f325e1c8bd97c924d21424109904f224e5fac8de4d718c7e19046c882ab1a6e1d3430185fd0c02297c33f8df306d234ac3a08de51ae136463a686410c0618fc2fe86010556297c33f8da71b2237547258cab062a45ca725c6030bfa18043a686410c7e0aac52f867f0ed232ac18a8dfe9bab32ac1b28d7b0e82377493687972ec237526ffc60322f537ce3a685fd0c82180c31f86010556297c655867e9bcb1e649364da78e9a1904301863f0bfa18041558a5f0cfe36446e9870f195645dc932821306265f848de97eb224936463a6863f0bfa180415586410c06297c33f8d4586da32aa65cd203240a1da49004caba432485252fd5b31d86386c14c87772eea1dd42c78a5f1b7e34dc64e8db51ba610940f3916694bf297c5d28d451be632ac6f2836d01fe079c04591031d2a41c252fccb906da0da46b58d2b14be1d0491e879f1ae132e68ff915b14be079c66584251971297e6b184251aa51aa66cf84251b2119fe31f8e38855717f431f86030c821d34baf8a5f055637fc02f867f00de2c74c0190288cff0aac52f874d0bfa5d7c31f86030cfe1aa41f395bd17b207347259545036e31ba354cda706ca5fa233fca5f0c7e1d342fe975f0c820aac301915b2f0235bc0f38cd9077a54fc172867f2a12348c8ce81fb1b4d19fe9818faf03010aae30f874d0bb2175c32086030c7e17f43008a5f05560b8402f84df0d5240448d8806f0cfe401cb0d85470e82084c80982a1259d4046814920b202201ba8d8c5cb20235db4bd784ee9bcf084c8084cad99ca55f2354c61f0e9a176432086030c7e17f43008a5f0556137c35482e1195a13cc8b7924f24aa477c10986b7236251949284cad89e66012354c63f0c8213cc905467fa00e414c825961b04261adc809904d05421aa2155d75f05c219fca9f97fb195a351c0f382ab22aa453c32e836f06ca379c57d8d892f5e1d046fd879b1c0519febaf867f15f60cfc0e397f1174d19febaf867f2fe632b233fd75f2f02351c12681e705de0fa4ade8ba7010a5fd4bfe9071039a0cfc1b2867f2a8a3622bfad75f049a5fd432e8de72f5e07346fd5805a2de40fc115920ab0070dbcbf4d7811add5f9e22e9166af9f5fa410991bc94bf1d3430186410bfa297cbf0806f24325fa410997e72379298e1df8a62adb3070c8f3c1cd166d46e675c8071077a0bba52fd1e70c7e19042eb85d90c3e5b641de97cf1d726014bb68a5f2372600abb6d76d2ab16016320806f0c0217643a6861f0a42044c0bb94a52ffe55b427d85570a35600e0e18c5ca3731d342fe91b924c95ffe205950907da1d2a8dcc74d0c065e0438791b8aff335c43878e42af9f180c2fe80712db20b941de90172a124b3ab6cd6d90e9a180cbc056d98e9a180c31f85fd23ce5f3cb6c98012ffd5fb6887940eadb318043a697610c021d3431f85fd0c061904bf68a5f2ff2164c28d856909e65b62bfcc4f52ff260060f39172aff332e465584d700be410abf6c6010e9a14842fe86030c825fb2bfbd7f722e55fb601594712ff245cabe7c74d0c82) (ReplayFast.packedGroup 6 0x34cc69e861f0c3a0d842a1828b1e863b047828f9d1dc50a2e1ca839b06c215940d9828b1dc20864772428b85163af410c8ec4851734fc7858f251e4614a419d828b19d534fe7ce82191eb534f679d8f1b04323d52699c395073e34b4023804b0562004c3b2876303ba17c430181ed1e7649f463a4d2d805a115c0354cb99ede3e1c22c8f948d6b115c35a94a9197134ae5d381dd0c1e3204693cf1b04363cea655c56f0aba399c15584c68d6b1ad45d38cab1ee607743078ccb99023c6c10f8f548d6b32ac22b823704461ad49f18f0e8d6b07743078c811e15198e32386b50cc532e60ee8cab1cda183c6408e61174e39ec1108e68995732ac2348457295239da656ce61043a3992655cf9f174f07743018ba6994b1ba4353402180424d32640c7650ec61074b664c7f8dae1afc7a144718eca1d7c35986d70d9a39cc2388e7e97931d943af92671d6609dcb864ba78eca1d8c20e94a0974b00cc137939697431bbc5d0442b894610aa5d0c7650ebe09c4b864b4b9f3e118c73b4afd9cee3e1c22e8f6e8ff748bc3fd4adb9f0e116c7b7482f8eca1d8c0ee841b0c1e17c22fbc5f90bee3dea156d4e309c6539a12ac3c10ef1031e27386e90dca028412a908d018e032c83240c78dca095427380a109d2031c7e486e9055a13a49f89083211a08448394255818e20bc27380a115b61b84274943915fa2d2c0508ba1043a09549f8906c9743011ca5690a108b6426a5a5cafd09ce028456d84e701422d2a12ac25521092d2e065821d20bd2bf627484e701422b6c1568af70452032c82e4af98082509a12ac25519492bde025945895b71ba484542ad80964c0415680b72a8a50a2063c4e701421b9437480c701ba4234111907c818f139c05086e50dd24b1456d9065018e423256dc235046e421a56ad153278520be27380a10dd23ef40658fb70dca3f24962821d1f75206eaeb81268fbb1e7cacd47db877e066a3ecc3bd05d610323d5c7612c2919fe33f861f0c891aa61e3858f2a7119561f6878e8acf16c41f581ae8a4b0124015852489d713ac92445358a6a5502060c457004e1d3430f86450182002c00180090ace00e401786a92fa64cb4106865525621bac372824929b21944b3a93308d5348740608567005e00ec2e74655a0a6492423092548be7414c0b991268b9f5a7c10f85f28acf0304001861f08ae159c98785cf2491159e06080270c3e115c322921d0de2159c016917b044a47ba2b3c61f08ae030400184eb261e4922060c0270c3e115c32280c10caa1aa4378921d0ace1eac92497d32382086c8f747ab804e187c32286f1243a40f481293e30e1b086480c46a9a0a648f423392548cab187c90e80c10ace414c9248edb043e47022f9c2132015159e275905308c249547ac823123dd13ae829845d24790306013861f243a03042b385cf295e13aa2e7d23d08b249522b3d2490c3e115c22844db8922131a060c4570182487426d917b28e2084c8e044db9f563eb472c82ab09b5030622b861f018242c2275d1ef1f563eb410c8225238252fc8bd44dba3de08648e040c1aca243dc06080c323de3d6492a442d808e01a2155c26f1e4101b6137957e804f17f4301874d09b6009cbf097b9209d009e27584db00da0aac2fe86030e9a187c013842d2d221d040f4442daf9e5fda0f4c7a303b31e546e740278e9a17f430084db2f0e104c275806d0c0617cc30f917b24da49a40ec82250426009c18a86590caa196c8f791bd03d25194b4887d90fba49ac3a3882f08f210b4924870d0c321eaa275c4db0bfa1d3465544db89d6136c1558dcc89b718fc036867f0ace136c2e581988acf1904301860100da19fc27586a9198a173c2b387db243a45ec109881b005651c48e0481b8c021d3491e926d0a12449a3edc64100da13ac31f879d0f4e06643ed881b24f2556240dc1cb17b51f6e320863f1959159e36787db0f3a159ca11881b205201840c08b2090370db41b48d73103636aa3edc401240e47fc22e90288b9f1d34320863f0c0201b427586a90fb60664bb085cf0f3a32b472245cf8c02180c2f9917b247a49b490e8027062a173a3edc5bb09e5173e2e787db03d11b3ebe4905289b7136c3d392548d5301b416f82ab0c7e1aa436791ee8d5317f4155806d05be1004354921c8d9f093417a46a9849a48548e886cf29a6482a275c67f00da0aac30085fd0c7e180c320874d2b663b0c70d82992eea1dd42c786a905be13ac56a8adb15ee0db45714af79aa21344212865d2462534c8ed4adb89b61e9c27a925495ab0b7c56a8d4d1ac2134432e87a724b2534c8fa4ad586da079c8af91650cba1e9c70944eb89d62d2c0e78cc889d713ac65b8af7190513ae21284eb06da32143d3923c89d7109426884eb23f91aa63548c7f19323254212923b23fe0c548b346a98d5234cc6dd81e70cba45ca354c6a90cba34bc6de81e709b6569a354d237084a6004697467f80da0aac2fe86030c821d3433f86a91b6e56cc7618e1b05321ddcbba8b8d1a5a36c46498dad01fe079c045865d220e3a5483a46a98e9a1904301863f0bfa01b433f86a906da2b5457b915b03ce2b6c14c87750b1e32a256dcadb1b121d047014af786da2bda56ac74d0c82180c31f85fd00da19fc354836d15aa2bde3d3921c95ab0db456a82990eea163c6548ae383ce456a56ac36d15aa)) (q (ReplayFast.packedGroup 6 0x10ae01e8f8908563cc2223cd3d1e3d087673b8f9f1a6601340ee8c810c1a4b9c317944125e5030e78b821d1e6d00fe01e8f95007e186422380c31f11111e3018ba71cde120467584471f19186601f803d0c323e24314c03d1e96180c01e8231043e3cc4788940127e63b2405e8e9c8c3300fc5d386191eaa087c78d8ba71ce20a7c0628ed28c332e9c30bc05b1e55184e11a965e8bef1d943b08627194900fe7ca803f1cee08dc7a8403f807a00fc7c34447805a1a44143839f072a2bdcb288f111d920aec1478cfc885708cc7a5428b846a3cc2067ceb71f19030e73d803f88ee52a201ec03d05163e5201ec2870eca1d8c3b081dd007e00f4301861d174217c2020c7650ebe1b7c342403d807a030c24e849f00823ec40dd8ea6808317dc01f803d0186127c215804103763a4c0678e84808300fc2fb803d0186127c2158617093a111c3598287008117de01f803d0186127424f84470d660a2c5a582871a0a3ec475593f3174a183476b85f715f1111e1458b4b0ec2064c7d88eab088e4b449f9444788561d941cf83950ec21a9c05c8629056110ae1458441258a10ac01984471e0a08d44398e60888f00cc1458441044608744398e6488573a4c10e8e8e808b0a8431486b08087190c500403f9f4a0a2c5a5803d088200fc02282870086064c7d886bf090637b2141c26f085607c495280a083271d943af97ac808b0a2c5a5803d007e011401e81bb05162d2c68281930186127c74982331d2d030e1458b4b08820a1c06141939d4e036c79d40458d660a2c5a5803d007e186414386f7008a17549f981931f6218dc7554193807a0a2c5a58441050e064a022c03d05162d2c2208287008a064e24e80c389063782022c03d05162d2c22082871f62030c755849f28ae3784414848710622be40228ed705063c7a061c6b30c320a2c5a58287006609bc9cb8040807f0a1c3b2876303ba180c01f85f11406284c24e849f0c861d943af8685146a3aac36393f31e7d00fe30182870eca1d7c31186390d0a010c01f93f31d56127c31e8de0807f0e7c1ca82b3007d010e24e86b91c1500fe78f886f1e7d00f61458b4b050e1d943b1875f0ec207743658f730c0600f47bb86850dbe3de47c088770be2187c31d8f7d0f0237c201ec6cb1ee60a2c7b487650ec200f435986b91d6e3de201ec1931ef2186414580c30d963dcc3018f6916960a1c3b2876303ba340c30984a111023a6c4198077008a111c787803d007e010c31195731cda3b9c9bd813f0165064e06186530d963dcc301828b1ed22d2c3b2839f0ec60e340ee861d0be2002c0fa81931d3609fc25086e71439064e3658f730c0607743b187650c3a17c400581f703ea4b14787819305162d2c1cf855d27e63cbc10d8e6d26f64a949b546138d963dcc301828b1ed22d2c14387650ec6077468184a11d364fcc7978d070c2618743118f791e1e191c9f74d078eca1d8c2f88a030c8628d2681ce0b1bc2284c31d85f081871b2c7b9860305163da476380cf01863cbc9f98e9a97431a9c43bc64314051b2e1458f6916960a1c30b8ba11d8e2be441988771a063cbc68286cb1eed34163b2875f0c1209c43464ba197423cbc681c2331e912e862b28f49046e08847368f0f008e0a7c9bd947b0d5e02da439c047090601aa215c26f02b9008e011842a8a9f190ca98428b850e0a2c2a78f511f5208dc11082331cee3c5c79b862d174251941418fa31f4a21cc7674cb98c5a1ad610f8f1a8bef17dc30b93568bf35d1409240419dae3ddc02085f929290a2e145942c8cff3d5c11b8e7e8a9f0a2c7cf45438f021adc536428b8a860a2c7a882311e6d150e65c86f11742150c30187650ec6077431e85f1001607d4137867f0ade15942ae856b143a3e8c7b784a30a9d19fe3af8a13147619647d1454385161ad42a1860319d60a1c1cf83950ebe1d846a2867f265e0acc6a38d071a0a340c17087951e8d351e02d87611a8e380417096aa9a8f0b247a287811a8d351631c8d449a8f3c9c10d8f469a8b180c14387650ec60e341ca875f0ec207742f88a0b141a10244eb82dd0f323d1a35ac28b0c0633ac06e8f430a871bc465c84ee86833d0c10d8f22851739dc30187650ec600b424093f100d60124145863903250a2e2b284410c0633ac143839f072a15ac33f932f057613bc2a18cb905163cda143c3410d6a20bc31182871cee3d44696c21f1e2d1ad614386b515f933ae30e94fa99732d2c2b7855d174201b42644b4b8ade157426181bb09812b6e2ae856b1dd90d061a082870d6a2d2c7c443418d6a0a1c73b84631f0d0a1e35a802d050e5dc4ba7834115b63e221a0c2872e9e00b4bb88d2d009632e467583411ee533ae22d8f9e99731ad4143974f005a5dc40f88d2d008e09bc65c845b1da602fc7534cb995b63dca143c6b508ae0a1c6758cb91a7f32ac98b4ceb9e6e34b40258f17008e3b3c14380cf04323d3a437c6c7051234521a0cf0f043a3cba143c3951a5a011c024804b00261ad43b2839f0ec60e6c0ee8ceb1d923c447748d3f1f12180c43785f105623cc430f828706c20d047c74d3f9a5a1ad40258f111a7b08847a84ceb9a5a012c6758d339ea2088478b4ceb99d63e7c437cd2d0096011c22b839f071a0e54301886f0de20aec20582f299d734b41ca80470aca01240d9804b0d6a0e7c1cd856b0562) (ReplayFast.packedGroup 6 0x196432d8976834f069c8ee46178b5a14ea309c0cf140512ee1f594f288e317a42ed84bb08e1111e2f184468bf716c42b7c5910b8d115e1fa96088857155c93a40cf8016004c22b806b019d0d0622d91d8843b0ef4a0d40cf88ae178c2ed841d08360d04067961f0c8a1bc410e856f044e10aa2b7c34108361074067961f08ae176c2f186450de2087476f8afd0026002ca5a856f08ba086c8d5456f8836086c8d3442b819e107420d97e722d50876067841d0836476422e91dc819f033c21583410bb6002c2b786eb0de23b0c80f81f7043a401a067c0cf145e107420d84eb0bf61e5c520861307da10ac1a0856f0dd61b94827874d0f19184e20e841b09d61e944f145fb8bf627e420e841b09d610ac1a0856f0de2100c80f45fb868210ac2b785c58de201c22b7c41d083658ea2b5c5e90bc6176c2f685412c42299c3ca8a688a8315043cd879714d5150653687a114e1111e2ed86448857176c2f1845708361074b22864520910e6e51a87a114750cc650b8a570cb2296a067c41b083a2bf41988341019e107420d839b2c3e115c21586f101ba4772215c42b088e5562238c58f0d09111e20e84bd01a24282215c41d0026107c20d84212ab216342b984c90b624d9406290ea8737106c005801908ba0e6c2c68591013a034484d439b883e10842b985b107350e8651a8a410f3a278a1cdc45d0026106c00c80b3018a43a2067c41d08365914824834108ae178c2ed86450026002c00c86f109ce407c06180d71f8e033c04e4341883a106c1a090352076116481f4341883a106c1a0846108ce48aa1a0c41d083648b422e923e8663107420d8edf1ce90aae234903885170b9ca614289877656e2143c5892a3a3a7a141c3f5035d095650984d5146908d63b085af2565087611290288373190c03541a7a3da14a489641938baa177c34440db877e56e2067c5911e1a4d92061c0c301ba03260658fd681874374062901e808b1cacab04041876e196c2bd8770807f00fc0209133034e43aa020c45f2a3500fe89a81a721d900f60dc93688047163c12a40218042008c7ca402180425d3c01e872700423d44a71847d08f639dc11b8f9e807b0084417803d29c611f423d803f1eaa39ecaad86b4807f008401e94e308f611f4417803f1cd20884aad8e60807f008401e94e308f620bc11b80450ea900f67a88021007a11ec23e882f007e18b4020823701910106010882f0c5a1ad473d403f804200f423d803e807b0084ba7838d07360cc408a882f00de010401e80c3264201bc11b8021105e18b4064c2211cc1030e1c6839b06620454037803d1cd24c84022c62d04463c2a020c0212e9e0e341cd8331022a01bc4178f511cee188c696403d9eaa39ec65c9320804700f40118021105e010431684471cce030a020c041007a18cc01f8020808300f4010860f0082150426694e7195620bc022862d0eca106c3b1935f0aca15ac29c8c7f1e42538c31994751c5a3cdc3b08e3b00465d3c06482051b2e1cc406d8bc8819351ec68a82c72a2e372a022c021099a539c65580c3007b0104010803d08fe3e7a01ec041004200f4ba740418046008441780411cce39fc7ab867f043e3ec43118f1e8083008441780410c463caa021c7811c750106010882f0c1e010c0208e6508e21b1c73d861d1d01010602180450dae1b1c1a08021008220ba022c043004220bc30b861d1e861b0c7a34043804600844178287008601140648f3f0376035474940c9850e0084417804301920112020c61d00810326011821b1e3e06ec06a8e8e808b0e7c1ca8e651cc239ec30e82b31d020a2467e863b1a29010e31986171959008e01180e31e6d00f6a71806f022a2b6a011c023099a0084417860f050e1d943b181dd1a7e0aac655803d08fe187472a8e8109421ae4681403d899a15942ae85c5007a0084ba782ab099a32aca73811b1a7e20bc1c68565072a0e6c2458b0326421d143a1937b270e011c0d985cc807f4c84ba7403d8042133465594e72e9e183c20d87650ade0e842b2855d03ba1c14990402380b61334010882f004600fc6958043091600f2021c6231e2e086c79b403f8042133469f8023105e183c0ee863d00b6332c245402380b613343198023007b008469f8f2a804718cc01080230556185a011c5650042106c0ee860f0aba1d942b783a100b61334319848b0e0a194cba784c72642539a010c03f099a008c02d8021174e00f424693e2807b008c0108ba7007a184c693404184363c6a01ec03d00422e9c011803f099a2d2c06480d51da62e94753403d8046088c11b8f0a8043008c01f84cd169600f40208f8900423e2c682828a804300f47b080411f1200fc01182870eca1d84010882b046a088c43a8f311e2201147438f8c808318a4011c03f099a2d2c01e82870eca1d8c0ee821d0c062e9c7b0802300823e2c24e8d02808300f45d38f610c0600fc2668b4b050e1d943b1876103ba06ec0c980411d3a3e3424f8f91008617c430f863b12f63e3a011c03d043a2e9c0118f31007e13345a586b30da6064c7c54023843a00f45d38e6f2a0e09347b08603007e13345a582870eca1d840ee8d0527e63e2c74e85fb093a008c416887b05061acc35c80ce85071d943b194031f1a18743738a1d0be1087601f803d043a39bc14180d91d390a0e215802d007e13345a5855d0505))) (q (q (ReplayFast.packedGroup 6 0x18de11a8a2f0ad63aec52780a3099a2544789854f0b822184431928111321ac431b86f91df6296c0e68f5312321a244d846f9939e07347a988fd0d12267a31bca71137618dc0e694a3125d1ac65298a451df6270a30cc48100d515ae4a88235145e23bc2b589670d1218643cb899a8c3308d451788ef0ad60c942ed85ed0e5a259c30c800b03ea070c49c895503ce1c3c8c34689801600644884619838624c2309cdef00e115ae051800b00324b6c2ce809f097a33fa2a7c5a30b4229722a1c1cd120d111e1f6878c883f15ec20dd54f0081028e22385e90bb6107c051841b1316555c92d8686888f153c309441d846a236451742ab877e551a051c235145e150c5018543083a004c005841b088e028c921923100d615ac22e90428147150c15585e90bb61a2479c868d123a033c00580190146176c3829089212a07d4112916e8557150c2f485db003a004c00580190c321a3434486fb05d224747b8809f00d6082c8b782ab0e0a1ac230cc4470a86107420d92432462495c22d856b940225cc0058019013e4ef2223c4470a860e8432986f3019e15aa223c6530742186437c8543088d18662a185e30bb619142a1800b0032027c30c891d142d186600585db03ea45bc009854300d608d4517883313fe28d22b5c97314021974503454388361074241854f141a08d42b58235145e28342a7803d08361074242950722de17a42ed868907425d7c30c874d249e49442a192528c33002c20d80192b664964051882d12ee42a22b5c5e90bb61a24517861924b200f42b54a3585d24c9482382152369283611a8a0d145d1bee1d086fa92ef09644bb49dd873e2772510c58109f203ecacf49d7a282453c10d90048da3462410b91d28d63420410b90a487430e8411a8a2e8743075c36886b10742275a358c9d70d6228761748070942f033c38290a291f3073447c48d983a623624bdc3cd12f5284eb4197b69407284c2678a02941b135c50946d193ae1ba40eb86d0937729c44dd8f5314a51ac64eb88330bd2178c3584a0b85a6079c83749ff819e282c3cb8a0c930b0bac1de94908c33186453589850cba28824fcc41f0836358a4b3c1c312cd2776010827a92db0b940fa45a58b4616944b649d78bd2178c4a886a69337070c4b6498b8bd2176c20f841b2e5e130c26285990d0d23be0e681c311dd254611a803d145d250e4c58659133522fe0e181d3117d00f64eb8951007a286c0e1894293af20cc4d581d713c526ae038977b23712646189917a8dbf13c492a403d8efe16ec01e81c3039a1b7a155c41d08360aac820845b08c640ca155c41d083648a41559240930f20f443349819236297a4bdd6831b4125460e2895092e30fe415c48339066070c4a849298de24e8a419c01910651026b2e8408923b56cc33c974d0b3a0f3400c8f029223528c04f95e492171c9c9954421821e1082419c5b71065240e33c95b291c319dcad9487b8b3a0f34ad9966b10f522e61e586790eed22061e5955085a3079c168914e90f719e478148778cf233fa210c41b0842506243ac3cd034521ce1dd958a90df0fe4b0448339d4220c61fc93c2905f0eb4ac347c187661f047a9482da466128c854482b85fa20a61f383568fbb1f7445c81d312391f760e681c711c11c164838a01011625ca37bc6e901491b7e4778a1b12d91b5e39786d38b461f7235ad3370b810e86067854f13ad08d630982350c860e8211ac2350b96184c271858f001600642e385b10d6a027c04e8f5d12a20704368c07113c51ad696d84708cff19fc7e680c520d119fe06880bf1fb918be786833e846b172c31787c50c5e08d42f485db0d0a002c00c809d074213bc240867f0d8e1afc35a86cb8d96034406e908e8d97408c06b8fca8d8f02fc0628fca8d7f3f6c06890668d6b004c00c80b30996029233fca351476196450942358312164411a462f946a18bc51d8795148118be51d85e90bb618bc34285cb0bc61a9c1d08633019e280c5098a4109021964937905b0d2603740628991250e47d487e83ad07660a8c4f195d7135518de51295b1130d11c648881b712a10e86309867f08e2107420d84830d6a28d41d089e309c617a42ed86850c6e290451d83d9075a07440e58a13122223649b3927b11461b444d5463789c628ec17184cd075a25c40e582350b2218dc48595e701490e86238867f083a106c24184e30d6a28d435f81890b2208d41d046bf8bd2176c342800b0032027435f89dd13f2240c32c8795010e42cc4ff93eb0daa250c5e9908e8d7f1e8c0e589288d6b11c42c7875f083e10844f18971038215cc2d889508cff033c2e584e9140511c62f185db0026002c238807105d60ba42e581f5265a13a4314c06b274511c62ed85ed08e216c41f585c70816163c2c583bb0d7111c633f858f147618bc33f858f0b22172c23886b50b16176c2f686290f2a1b1c35f892e8d8f176c2f681b712da1afe40386b98e5a1d6235ac6290c6f004c00c80b31476002c00c809d0c6e19644a581b7121519fe2e385af0b5a178c2f6867f0782102c1f395dc8cff171c2d785ad0cfe28ec2f185ed0eae5ffc1df8a350f2a25b40db892e8cff28ec31785e90bb61a1400c85c7002602cc2d685e3001617b43ab97ff077a027c30c8637a16a02fc87e462f8b96138c309462992c206dc49146198c32287433089808c33) (ReplayFast.packedGroup 6 0x172c47893cd09ce2974035843b09d618bc2c8890491e31b1c52281df001200440ee894711e257bc4bc82d311f624fc17a8a3500d65b1a47dc3bf0c2523c62f585dd0d0e077447d891f124a23c40f39184928f1b1c4868a450bca17742f7859124f257bc97d83c92a5a24fc39695090e961d4a49fc9df038228dc16e89a714620eb449f8969144655149b392a7137124fe1d683d92b1e208444c8a0e90531634ab146c7839606dc52286c712c627d45298f0c8d8f0ee40c881b710521b1c4d04829836e0ee40c886c7127e55144de921c8d8f172c52285e50bba077c00885ef03ba01c4529957d1e1a171ca9685610d8e4e8c3ac8757295a1cb43a5851d02ee20a2363c2bd0bca177431986f10c8a1b1c2719287128d294e03885cb148a17942ee85ef0aae299c4f18183295e1d624dcc9b914a627441e98404924b249432d88f08d8f25740db891e8d7f1b1c35f4a678012006c2c58591024d297e2c5957c941f4d9c507482983be078c4144a5d8bca0044274930e944b1cc45124a57838e23ea527ca4f14ae446c233911694af11742309118949f3fb47f584591fdd29162c781df0022005c52283cd2b66194c786957d0b8e172c0d0859f099a12f452780b31e065e4c7ae82b500e2295c4ae896912663b6449f4a57879a163c00b8f031eba01c40e089de949f002400b95772cd6027a522ca4514ae293c0da88d4949f291445a81bd14ad291652b8a4f18ee2912527c58f2a5a3c34abe8a4e94b744a48b54a578b1e3c344a64a5393f60d8c4e849bd86ca0db44de4a4f8bca0024008801b0bde057c3a5817d2efa049a522c1c1036e23fa520c147282528ee2d997a6946b138c2e54a2f83121d7c1e692c2931b2534055898c86af0e141ab4a2585ee5e8a3c8c665144a1e442ab8563112a0e243284a25870a0e4444a855b0ca1285e4779480941b1cac9454a078112021c5aa4a0389c22c2a500c4e118a5078615b81e111dd27fe0068003013927e648593172ced278ea92872c939f1d6c2c088168aa3129c2a8850c939b0fd4a0f466b849219aa418c5b71061002e1fa800a93970b049a9412982521e3a419c3bf0b2254344e592748a074a34b5a88328297140c0a5853c926b005400789349397159c4cb8f28938716bc32a451f8a3e3aa428d49bb8b62216a005c5b1283e002c0d749b58b2254b2383c61f0e0e17c24d8c5af0171267e0328063003d266e3bc85570abe1e3c96187dc932f01dc018800a8cdb0f1c39097308c930f2c7b28299112a19b42f841298c4a225432481288e831d0477c498b80a6113a4bbc6490c4e17c24b9c76107f24ad24b3c4f90b4214b24b0c5ad289525569a095248efb00d4a55843f0c161df2005c00b251d254600592d69297002cbab494380165d7249cc00b2981041e0058106926b002cab54931801653b238dc00b0e3524be00596188693002c1a4492380163a920a4c00b0291247600594489233002cbe2440f8016103a488c00b1395241e005970891fb002c9ff48f980165d62477c00b2c491eae00587aa91b3002ca4d48bf8016589a1bdc00b06f520ce0058f00905b002c75747dd80163a623c6c00b1d4519a600586688e53002c982469b80161a6a382c00b25611bee0058f14829f002c0a746f980164be2368c00b2bfd1ac600587288ccf002c333411980160462344c00b26c504a600581288be3002c2f8401f8016007a204c3bb081117b62d9873f0f1517a694f8ae9038e2e322edc4f90b4b1604acf454f805e10e22a1d49d06b6081a2a0c4b728a91286a28806e893f127c2508c830cb2321a250c6610cb6354a24fcd55191219746b744718c465a4220ece311a221a4c71643a18772022cae1439b872e0e24196434d80763c84a6194b28663187c12fc0270c8909560f3825e82c744047f481631ff508d600393de845308a411a90a3093a426a11ac4a1094648b2114d24f215a127c91b420b874e563a005c235145e075c00540a3908a20ea01ec2e30db900762d7878a8017002c4f140198aba15942e4400b80161072009c2cf07c65572005c541014608d451783a10016004c789820b0a8600f42a7801909c2073447c8229125e24647e98ebb115e5c2caa640198a8208d451781cd1245004e238800b846a28bc01e80a324f20e841058543001608d451785a50a8209540e1899b129624d44b0879b059e0f8c34988870ca619644b3859d19fd002e05183a10416150c1de801300320faca488ebb26e2028c93c85410bd2176c3428235145e0e6c789854f07d60e84105854303120ef400e8013001617b49529275111e07dc9cd8267025604fc0bb8307202e0e8c1988fa50d120d344a189968d1329b4512865914e10d361f18693139a26d40fd873105ee0d322f1c3e729a915ae2d18fa08417028c964801d0026002c00c820a8a870fa417292d48a8355a4051422992461e6c2a040a38452028c11a87dc8a8300f44974421ad0e085411791c48453028c11a8a2f2fe222fa067d149019e08941148211233d033e36882132d9d028e2f180130ad6028c996820d2c1a0a7c03840a38ad6028c76683872a11028e2b58f1312a2028c11a8a2f0bd2178c2ed85ed0e963aec2a08421019e5cbc2a186370d0e27e427846378c861d5a2a0c56b1d7625442f185ed1e261d2c1f580a3046a28bc2ed86370a8201c4aeb86f12f29)) (q (ReplayFast.packedGroup 6 0x241bd46f980121f72334c0090cd11b4600487288d37002434d46b180121c12342c0090df5053e004814e8ccf002437c45f180121b422f7c0090d6117ae00486668233002408c45e580121e322eec0090be1007e004801e844f03ec2b492f48433155c0d741dd9ca6086c11390be8013002403881dc83bf0864112900083bb077416e89de83bb00240ef81dd22a2463410991d08b9f16449ed44218dda56ca0f1c23f2db906e62e791a522ca085481840698426471200dd221234a085c8b2401788425a1c8a6822322fd00462d68ef48013006c00b88eb03c6077c004801103ba4f342e5806b1251006e0f1801b002e0ba40348933038606f4465406980d2006c1df81e3002e0ba4a84893b03f6263400d81e30bde17742f582e90bca27bc0ef81dd217e06e4866406980360efc0f180170bde17742f582e90bca27bc0ef81dd038606f4055950900d242fc0fd89c91272231a034c1e3003617bc2ee85eb05d217944f780690373077c0048011045a08ac10990d103723f42034c1df03ba433444181fb0de2172c4e440178036078c17483eb0316004400b80b52786507c2b292c3077e28ac0e6890c8037006c0eb89de80cf15ecaa78f52803728ac0f1806700d2006c93d88d511fe078c2ee800903ba59dc9e685cb13ca10f44ea84e713b24b8c21280872135078e51881e300ce28da0f1c1e311c6019c0f188c111ca17ac2ee8189079249e434288bb0332075c0cc89d90cb23ecc47892c29177006c93d88ba91cb1e8c4ef48c185ea078e0f183bd0776019c47285eb0bba1a1c0ef81dd11824722472c7a100360662460c65b12f1078e20588e5123e0f9c1f683eb07d2078c0cc81c3118225a20f1c8e50bde17742f583eb0bca0fa44f783ed07ce247c47381e31183077c49d89131265078e0f180ab0d2643fa0f1c1e303ba006c19681b7037a23dc08688c091cf077c4e88969133a02ac0fd90d691cb019c2f585e50bba077c2f781e303ba1e543d0819908160f9c1f683eb07d227444b4892513de02ac00d832d03f643341b588e5021a239a507c5b11de1282697396c286a70d4c1a783a2940b077400f82470d125314996442b885606ba4fdc48122b927d62ea843a93e300bc026847300d527b639d830506b52776013975481831d4c060875893af139c2e549bd85ce4b024dcc3cd2cc526b6003800302b51cce3cf879715e1065e0cb873281f7164c07d49738b6e25ca1d0c5870741198e1dd8eb88beb17d433149a7804239624d0c021299d266601094b68ad71e6c2b5470783c61c1a0a5c5b5029524d60038934932b0f9c98f4045878e01124c9c5ab21c90e7e1c8839e9313180cbb4438d871a27724c0c66f27f909660108e5a80831e84020424f84b2093a186c3b50619258e162964e92bb0b14bda495987b65902394c3ef0e5125368a99694920f0fbc4834107878a041a3d9c3b92eb50dd61ba87b2917f0edc957439f873e22fa094c129267d251e1f682b8927f58e4a05409984820262465c8c11272264a45dc59111963c3445d48cb91964ddc4f64939a4f6006a495c3f7074524964cc89950f2a267248fc5eb0bca0fb453e421193ae0844113900e92271a4c0fd91ca91e3244c741406791e2019a489c9f109c20fd41fc891291e323c40eb8a2a910f0d8c17b97d480cf277c478801700ce221c48f88eb91d6256248fd74d0782167443b956e910f23c4033891f145e06641f483ed07a216740e18969126625742d186930f3613841679779110d247e03388f112b2019c475c1cd038623aa489c9fb131227c4482c5a300250d861f7836091f71b8437782b491e31aa400d48e592d206dc495406783161d7c03348e391aa277a46fc7971df5236e1e1832c91ab072c48648d18b5e57d2467c2171cc1232e0e881d711bd22d6095852c90eb1664bc146c78b3a21d230cc7951f4117a62bd87972e2d03ee272947281f3275c80d82152311019e1f583c12585006e2ee8009003617bc522861911f617a4396812500ce1b1c9e688b52a6603e407d8a5681f323ec004801b0c3217a40929533148a17742f7872d00ce1b1c9e688b5149626b4502891300c203e40ef81dd1fea3fdc7f18fe50ed208447f98fe711871bbc2e540fb81f6230c0308ff09187077c0ee8a090e1e23547fa48b58bba002421e801b024a17bc39681df03ba230c47288db119e1c3c45a88d1084a40dc8d4821522d122d646785e5002216342739479261e293c07f88b48d8f186447d85dd0bde29142f4872d00ce002400d81250d8e230c46d88e50e1e077c0ee88cb0b1a51e445a93a101fe235688482152219232e47188e50bd617740ef81dd0d0a234432c91c72306085482c40678012004403346c78c3217a4004801b024a0024008806702df05bc81481711fe105be0ba816f2229058e880816302d63ff22f4c6192a4a16c446a81bd129913ae0ba8169225d0df644f88a30fde2094b9c837d080901a69e685eb0bca17742f785cb09ce297449c8009002201a445d85b10d8e15bc47885e911ca232c473879909d523ee30c88d503a2277a478c1d1038e23fa363c011003616c44c046198d8e172c52281df001200440ee80170c323c3447893cd016601ac9d186f1018518662e58a450bba002400885ef0b16299c39681830c321d62478d57d147a28dc3ca8a308d8f177400480110d8e) (q (ReplayFast.packedGroup 6 0x14c44a94817902e170210cc3eb0431205e4c384a6901f29343cb8a508efb074c236463b92922504ba684e112bd00262db80088a070efc1f585028b0f0f342ce877d0d8e00e4746843f0c0e26e2298c3eb043251e2295c5770826106496d87db12ca03d43cb850d26961702236ca2d050f0a1c2368a3e894b104c20c841711a511b64bb881911d20a1c23684a50b5214ac09a89d307ce04ac2c38583030a542463b838714de205c1ad452b8b0e160c0c288e90826106420a852d139221343ad884314de250c28544a58b52161c2c1818511d2104c20c8415195e270c397852b0c7621343ad88430a1a201c07f89b688db253c1438a3f11d2161c20a85670256160c209841913861cbc298884d1086143407f880713510a1e4748587082610643ae88190b4e12940c28583101e2104143892d0c761434285812b0e6203d407f870b0ace24f44398936850f0a1c0d2833f094a20642d3875d0b0e160c0c281b5101e210441a81911276104c20c841508da24b431d850d00b604ac09a872f01ea05e442b44a5921e12942c688c51032169c45a88e8894b231440c85a7127623a441e8847094a24242c888b5906622da252c8c51032169c4748587082610644808187094a20dc41d884b108a22d42c8947901ea143245ac8e90832105447688b50acd129649d88e90826105c25284a70cb21984041950f124223cc4c288ec9203231440c85a70eba24ec4748413082e203c4808837094a129c32986610106543c49088f3077a232617594b10fb1211e4748413082e287c493950f1066020c4b284a7030e203c41b483d903224ec47480230e16205432985a70b0e104c20c8415082e142c42088471096203c41e852d030e12940958567129123162c385810afe28e4508890f1746172a45bc8e90b0e104c20c841528f20efc07a95090a1a2104425880f0a56061c398893c90af23a42c388b7119203fc2f188c4902f1d6c397863a901f106420b875d0b4e21522c3c587144e297c51f463b8832105431d458791d2161c40785b11066549448a480f9032161c40b8419082a215c4a988ed1e6a0efc19289372a1222f449e813107be2894407852c90af215c48b8325144d245e2c3890e90af0f9440c8587102e106420a88d7144e243c09783bf0a5a3cd4a848853135227044088a249033215c514481790ae169c2d589171066255a2c3c8570b0e167c2d395251485161e47485cb132e289c3ae82872fae161c4a283e5147206143ae8419082e162440b88191152228494c8784928b061420c8417128a259406085890e1628da2c3c4cd0eba28e43ca8a3309ce161c50849978b621d7442b85cb2a4a3c342668a430b1a169c2c38a14925b1d742d389c891a715fc051c4a7014614322c3c58711a524062098419082e161452248e993b22782469c4130832105c0c28087132d233624885dc90af16b42b789d913c223342d6838b147a243c0c281c7036e234c043875d0826106420b88e910ae172c41e84cd094d23a64e88a1691a7252478988d2919b27644668947125a23a40db8f1312d5233648089fd038e06dc466886f1281291632c952a947b15d42e348e991d224b24e4c419082a272251bc8552e3928c6333801f086a1472517c7150d3527be01a835e93b327644f74a2b8b1a3c32511c44d089e1754001843a942f16ac4a74a138c560cd2005c3c924ee023493a80930015283e20984191ea61c3c9ad49ef8382253a31dc63b29d52796a65850c93bf4b6cb348a1292a3163c2e3428792a20a1c4ecc1cb0bf6243a4a8c951129d2756165935293a33c4c46b49c98c7621342964287850e172a4c7c58d141d0a1e4a884cd09c613a44c78287129e26ae2c78f0c850f0a1c4f048e9838e23a2143c413082e28e451f8a111466253c3ca865910660a1c487498f89d225444f089ab129d25464c789511e6628fa4c7d3cd131d267e46689e72b5e24024c7c99f12a228cc2c781c113c231dc98589c10b8e263c2d68693250628a24cfc9510156263c98581c113c1265ea6f84a692ef57bc4874951a79a28e40e08a3512a225dc50884d9146525de4cb8a1092a325dcaf78950933b27844a38a28932f1d6c0c384130832105c2c28855106e12942538659010627cca878950931b163497e49799492043c49049778b5628fa4b4c4930ccd25460db890e9297196474f4555aa6e15524a1c70b004524ee26685ca927334540558c5283671bec0d94933a442415c10f91c48a2f12bc28b931c92530904173973c85230f6c0fd82c9052118ee20b8419102d17ae2178593021e57cc113946909fe13f42f5808f11d618ec24649258c8613942464923879a1674b07491f982e070c6bc491d80625dac0904919879a56a2489c6532b6500261f683c10b320022488d5d32049243616f879d23ad241e4839029042a456a483c213043e401a47fc0372ee123f61e481a091f30bdcad248f784820aea478c38f258d04a630f8027295d0026004812891df00244cb48eb8012267a473c00912ed192600486488017002400548e58012285a281c0090a0520ce004883291c700244a848d58012252a465c0091285041e00481068e37002438d434980120d22463c0091245052600481489183002448e48bb80122462207c009081d1f7600489108f1b00244834729801223f2382c00911f11bee00488ee86f7) (ReplayFast.packedGroup 6 0x2f9a496c5e10bce249e3558792924b1e840cc49218cb2196c65a49178216024c3ed41bf837e2c1a005c5910015230e0e08c4e837f074433a40f7837e03da42cc1bf10b1174e0df85d2800306fc00047ad837e1eb233acb07118619d248ac9151c5922fe631879518cd1e2e1de878a8cf7385c3ca8e188ceb071c5dd43778b021c3cbdd43738d26196426c82cf25121b641bb837325210e36161823f117d07861fa818b0cf60f0c12082e70cea0a2ca9e838d012e1a6cb2181e0921f1634271941c9187230c48749158f2a38c2487c1bd189d24260558d109203120c315943e91e753a499d93ca9187230c4198dc681330b9c04c48e98df65c6246ec2f70689230e4618e2a91af135c7034149a5ca217c9b9808f029222da464c4d710d11deeb2c877b2f520c1a461c1d3160d22f665f81e71aad22d63cb87a11c9121ce0e181d3153d215e17e97da9093168c3d095e2908f4694a789164907b57b4103805528ed20ee0f3836522c9178e2f193af132920de1fa89cd035e20d609b86fa903330dc47792da902f167443b480f918601c2224c4490911042608492f48f770b94445478b85d6551a1a5c62b06951df6305843688db18e42f741bf837e073423647098e4e21ca1a5d2f3266a014c1a54305860a3cb231dd6bb1d861c842f787430ea517ae3af96811d860f1c39085590aae19c4332899b0df20e3c384878b0d3a17ba2aac7430e721772298c3eb2c1a04fca84807102f20e1c17480470a863b32295c141147512fe0a18094883310bc49244178e5e195204ac08f012a007a209c19f070a5822143c8eb2b22007a10cc4e50bd5075603b817b2cca00a400f41c591d6060a0dfc219121e071423681bf1452074c46b87970b46070c0ea8f132c120e140cf81d70af6104c20b89e7116a268caf294a301060a1c40b89da850f135c4ed41d58af6104c20b81d712820c944a988b5126e528caf289490106135c40b41bf843228a420c81c508da243c0ea8a39050e168c3ae8c3701ea12fc0c381bf108e5f5c46e44bf83a622f20eac41908da27840ea88d6883311b40e284190f3614ac48782190a6212fc61b89f71e26070c4b244bf921e14ac20c81c508da1e6c2d1875d082603d4087810b097e27dc4f389f3079a580442388e126f23daa25fc90f021e03d410c852b08320714236879b0a62168c3bf875d1e2612fc407855512c912fe0e2875d08da168c07a890f077e042c3cd84132c0212fc9bc84a71ed6211c4bc4555830e211a298ca5913d229542ce83cd186e4b6c77b8cff00e2542448180f5010626bc32982bd138a573c4be44198a560714236890f043228a42d1853101ea043c0e184191e26278220cc413083225944a985770a1a210c43185c109ae18ea298cc37147114ae0eb846c894f17c43a196bc850f16d425d83eb25b630dc47781ae838b086451f899d050e28b40e28a290e7e3b544a744a585d65efa20ac141070304340be43798d3a17b219dc72f1da90866487846d0aaa28443be85550432058426b8c3701ea043c96d8083094a075c0e18857133d086641a8287145a0cec3ed8325043224043ad8379120228442d087db01061d6c2098419082a105c26b84a7106e20ec4258855108a259c0c3850b02561c2c38785312dce24da1bcc5a10106104c20c8415082e285426b84a7106e212c42a852d030e04ac40c433b843224043ad84130832105c07a810f021a20f4295808308da168419d8a1509ae129c41b8855030e5fc44a9433b88da16841df89010eb6104c20c84150a1a211c420884306f20e04425886322ae259c19d8a0f0b82135c4d2433b8826240420c850d10921eec2df9509094a26fc4d2833b1b0520f6236810f021a232407a89010b4220f447481d713cd23a62d084130832105428688411086212c43191570e5e23a426b85c091d31e943cb89411daa27f2464c2871432276c50a88e9134914ae08780f504321d6c143852b143228542d08847030e5fc44a4452b877e043408780f512020a1c20984190a56291c4d9850d0e1e211444e81991e7a5eec4bf8653119114ae08784d72fe2070c2d089530a5623ca10cc2870826106420a8a1f14ca135c2d08579121203d40878a4d0a1a129442080830112212c4c1852d079204ac0eb81c3034227dc10c896492130a1c53289090fb6075c4fb4909850e29942bc85a109ae104c20c8415082e020c2538837109614b409581d7038627dc298896492030a1c2bd8585143123ce50d896a91db142c9ac8f3c91d31e9445a48d3918214c241ec187038a234a2aac77d107a11b40e18555064a11b446281d712812316087819f1b4623122aaca2708da28e4a518da31352168445a85550e1e16fc7d38413082a23a47c98f8308de3daa474c41306be3daa469c9e70aaa268a462d40b070e023cb2488c1003e0e14b3281aa916f0fd437d81aa916b160450745558eb6104c20c84170b021c3c2aa483d8efa0a1c41e88e1033223842d084bf03ae27cc3cd89fd2542070c4a044bf91c256cc2098325186e4b6c5d180f5097e22d445b884714921e6c50d8a50916f16fc7b348b58b7e3d8a41ec4990efa104c20c883507fa5d341928c3701ea20f42d081c310ae15dc286884310c6170475d863a90af3aec4a948478826106420b857713c920f61438198906b0a1c51681d713c11df63be88d69033)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25fe26b8e0e92fb37046dd8f531a5d25e626b8afe92d70e44b5a868892d3135c6dc496791323d4c6e244bb8e221c84761807104e259ca0a7c14f097624ea4abc1fb2e8124ee0e685b583862cba25dc5b5259212ea494c13b003d24865538797154916d60a784bb0b6a55a40e189472b2a245648a8c710f4231ca48ac7970f3631ba40cc13b020205f22dac4bb029e074c0e188190b6a2a4493c81c303a62a642dd89472d062a9c55288d32ad24e122dac1170b69235e34483a29033070c0e9814f153612ecaca84bb2ad20c944a381c324f2053c40c8c4917ee311c6258c0912ae310240cc14f0976251cab481c318aa070c5fc8c5311a6315a2dac10d05fe5794046801f028a05f225dc1c303ae30ac0a7c18b0b6a054425d83c924f2235c1fa8241251a06bc0568819029e024c08b819b11fa00dc2ae827905020e8c17395192a09235e46b83eb09760f2420549098ad62c2a482c08d0102156c47e48d7a722235c25d48d98f2e373246bc8c30e731ce44b284152c16050420983c90b6a59e40c097e50202007c03b92db11fa156429d94a50eb2532439686052701230e4b2960b028214fc0a593d900a6156400f807711f922e6029801e897712ec1fa9609039a22d60e98a82897712ec43948a3839a2e42439c1cd0b73075c5c844bb82a23c4c25d83eb128e57b40e681d314f629dc54681fb0fb22a24349879b0172472a03dc1910b3a2124439888f19fe580461b8101064a228c0c4875f00e2286c38a8505116a21ec377807b0b9616e245ac191109221de0388f5d24b521ce0c8859d109221ccba688770da121ce0c8859d1092223c45197d72d0633fcbdb88b52cd212f42e58873033122d6424959503211a7600780030249111e37c869d088d17e601585f8860f167418348a3afe2212642488c31b8d112631e84489093259c4d5819086c308141b04835810a33423c8c3cb0cf224a445c473d8d421e44afa85571d5a1cf439b88350bde4b7a14cc9990569089e14c86f881f758c407d82272dda25a241ac6f92e7d1b46b0289de881f024c00f43078ee60fdc1e681890ebe5a0c20796012b661c5438e81930e52236499480eb060e59a4363440f879a5804bba840f0e2a1b423b9c2990c923d94368c7290e7a5cfa33dc7370e51042627f81088a333ca441a8566886318b43a54191832232340c882dd1b8d10ae1fa82410792259420e88b70df62304b60928c883b04dc080842a832338bc45a8909143a10c445a8909083a212433d88a3032106fe2ec944e832316341f48191037e172c038840b0b8e138caeb8387071215842b188bf29ee1464b7684bd2ffa06040c180e9032e057c39187170da2177ca6c864505424e8a28cc70b077216240df88d70a32147426480f50ca61dcc45087cb032a06dc4b54519886a1464b2348d7abfa13241af945f005e060a45fc75306621d62451c8b5259224223e6c9ff26c919ee21888b512120fa420e819110924b24aeb80a112761a2c33d8905216a06dc45f467ba59216bca9289148863242445a8a1d037e22d44248909083a159c09b8f29015a16c41dc85890322172c78684310cc65494964858d127613bc475818301ea06543e688a30cf6385c6b38e3f2a52333a33dc3b912423a7c46b867a92131074484893692d702145f34937836e313a484c849145610740c88849037e22d42e58071126e0bac37486ef0de2028449d85470eb21d5c37f896b016e242483381b718c925ae2d895450cc61d2c2ea89e2926f22d442485cb099a10748dc893712fa25ac3ca897892fb06dc6314979877225ac0db8bfd2b26310a4b5c1b718cd24de8dc83ed0b5e201c2059525077a24560db8c4318b23034a948be691af1e544b596ea883b22d420e83e92b7a2eea20ec849116a235c515858d0b9601c4abe84e7264e02dc484841d21fe24545e887951799245627383bf24f2184a46bc849037e22d446b8937177601c41df950f2a66542408080b7121243dc48a93cd05d624f6b99915d1a0124de2d8883307d62d8c5d7840b2a4a575c1de8bc516ea24f45a648d7abde2eea45ec2e72e6910c61fb95012aa61a8c37c802711a223541a58d410862019424448b59b8e072c6e38849177617ec46148499c5607345dd897912ce0ff40e18849077e22d445e96fb2b7215ec63192c909c2106c5f348b581b622d245ec96707fa21241df95b9037e259c1fe884912a60efc1f492c909e224dc46b8b17117a45ba4bcc967039a286c5dd4977916e1584080946e92d735a43878e4092cf38ac0eb8dc692cb0f245304937abca4a9408697249093371c4248e2a91374f2444d4849839a2eec0e18849126d257e04a92e4925b24b41834937837e0c9450d97f117fa2f9c62c8c67076e08fc3cb893725ca528c0418c0d1ea6227c3f781e704b524164908e2c909321245fe92791886286c63388d32ad2318a469c79709ae19644824849837e49e446983251436129445a88491a16385c7088e191a9e255e2b592cd1ea5234e48b95e5021a216604688d2909310746888e2d1c620f8c4244001800221624a9c59b25ca368ca3c808f0202230445b494f841217842ea872d2e252526ba784c8928b07ec14a89590d221cbc22349099212313a4a1c2372e3d2506132826d074524f63878552927724ec0448087169924ee65a8085175d24de5fe8c432536) (ReplayFast.packedGroup 6 0x136658586d10daa136441983eb161a19643ca92eb15bd136636881910daa169c56a8acf0cb21e5456f92c909b229cc00981b714ed2b5636881910daa169c1df950902b22c3432c879509b2004c557cac115362b7496481350d1644f236ac6d1155e20cc3318b0d0b0a196436a8b15151a2bec56b46d58b620facb5a85671066151c4e1934312365e3c56a92c92ef61ca43458a75211e009c85a86d521652abe6888a7f155e2b3c4038659150615fc0db8a9315f7021c452c70f2f7622943c44af5a5922b7e34580a114ea42d2567caa5036e2a2a368c9ab195e1b4453f933d24b64b2405c8d0300e2163c324881504e2556431e8d0a955f2a740db8a8494ff2a340db8aa68da356543684a7b955e2bec53f8af52a522b3a4a5cae515562b7c565952914f516ae6998a8287732a6c68185ab2bd622a444c83b9129534ce558952915a107ae0f5801e9a5f2bac58493830bf64eca696d5770da12b562d893e707f21d044b88ad48a8b13642a24d2bab6e395c4e54975ab9625d431c86f49a4f161432c8373017e2212583cadd0e622c1a688d5ef161d343e1c482472add2a46687844c94e729ccb718a908a8b004c2a288849a1f262c6834d0ba2ea485c116925e9a0f189c9f182b494eb02240438a749a0b07ec5554d038d262b02680cb0d15d61e8c5854cfd8e7e0072213c585084d338e5c787a717653066098812f1831337604182558cb601049e48254991f021464748f59d861c841e3967d11ea1c42668cb970f422e62667cc310f4230ca665c84d0a5d32fe1dd9508997332e43cd87a11c7932e671c87971c7532d615f96e0995b0f1c3908ec305fa5ba2655c8f51d8532962db83f92c665202645cea1285d32261238bfc86330dfc18c425585aa0952643d28119033bec5c24c7f9df635da63ec5a11c61319e0e993a903ae073457597f1150531960e68a8298c7074c54d4c5985aa079c8aa4c0d979a1e945ed4c0997d619846374bfd87de4d825f3c08916812f4e3cf87a71c752f365cc879717352f2659b865916712f1659b879b16752e9e0e181d315312e962dd9384903b15e441f881d2b7d0ee65858b0d15060ee411e4a79839a29e25c9cb630f2e2e4a5d0c1c3151d2e4e0e68a8c971b073453a4b7583862a9a5b1c1cd15152d2e32e953a960719847284afd89aa2efa57cc0ab18a92ba6a9397d726a12b6e044954a94e3168c62b4a298cb219745f648f5871e5ba2107c20f0a711cf6043808916911c361f18a90847b1e5411e45df8d1228a21b9c79506e507760ee88f4884f1e8c21343278e1a29c2190c32706410c1e39e8306888f177c22341e3858a078a4fec3d713f91e46b3e8790924b1acc49243058e760c12563c48127e12b160238888849f1d6c127437d87520df24aac58b12a910a61ea83d907ae3012213c6592f8d0006214842700012a7e6be95b11915252e53b8ac712962b12544cadd06c62b424e5c3a9139529f666d865919b929c664b82c305b633da513c6931b9524466e68db92536325a46bd6bb0e4a1772386c2e305960b5c63e46c783f200dc01986c687570eac51393d484371c348eb91a5043640c2386c91104621c32132d76725dd07b613281ed271521b643688d68e931d24bcd4a6fa62e3c2413d4a57877a295c13c416d82da44d22fec5fd2ec929b62ab93e494d715642ab853a94d3090c0404a67805e00ac28e4a6580920134ab6420f841e14ea530c0ab1a2d297662b80ab1a312966525853c94af0e442064a55aee609fa529d01f23a2087c8c6494392861d62528d1d123ca08848c645098a1247aa527c1831d1a12224a1c4831286122a51bd16f042b28dc8138215233528de1158de6920f241c51b822b043e451a483c9072339097e3a1825e928700bcb7b401b803601a60348221045a4532499c933128640c411191a4949b45bc526822d042646ca526d20d042e466a2f9c5f3243901a6034917e9497537429c4a498aae158c2644a478bb229162f0864494870904b65806b005a5a62520d4d70a7d28fe4ff96a6947b2b040558a9a947730143cb8c028d731bfc35c4a3995921e5c5634a37920e404a0b2d11d207e059489a4a338ab226cc97f8538824b4c340588124945b09fc30482789453007c2078080920b090c4824a2787660ec45cc48d991b2373a512c7a50f3e38f250fc7a51c7128666e5879b1b9d283627d948e8b2b165450649e189c2372a14cc9e118550a2e173824107860a2c13d936b0dea27fc0f58298942f1c9431f8758942b05549a44a118c56187c2454a0f89f614e402b86ac93fb0f641e98c2493ef0b8c1658d148e37166438d49f389ae2eaa4f4c57d0aee2e4a4f3c57d0aee2ee24f2c0671b9927860558cf093bf14f429c8145286d276e31c86e52b952766a71827c8a13444428491d893a713742708dec92571d84120892a93a3059c90e49c98156343a4dfc145027626fa4e2c2e30596300236cc659059e1b624e0c4e109ae36fa4dfc40f25b526dea0693e3148126ce2ac94c6935f19442ee466f8d0219bc2ee4949aae2252208cc4930231250e4a189329353138426b8e0a934b595c498432180420c824d1c3d907c6338a4cfc6ef09e9267631e86410bb906ce1fa81b293370ecc3b7499989ba135c6f04997a7c653fc96a4929828a24a2207c08d081d261e1d992ca9307051429d804d02f5)) (q (ReplayFast.packedGroup 6 0x4340c483bb07ce0bf41558941293d12560e181cd16490c3e081818285b359f465642958a8620aa148cb3d05b22d9a122c6b51df5004e655866319be0a4453f81d700260a5424a97891daa075c2dd8d372d121cdc4928d390796091214ac2952f121aaa14ac9851a61004e1488b1d14fe075c00982951a620ef4b1b93e7026e0fe42db96b529021d840c58ca50e060e8c436892c852b004c148821d1955025e0c589650792107435796b52dfa25ac436819b07461e4ca8285d906f6505a009ca7f1abe0a440a78b1d03ae29fc24a8d311d7606442d082950b762c546ad80130ca60c3c04b81cd16f6234c5b8409787d651fcbd280970122230436dcafd03010c3e2b588af107e16845e585c0852b2c7414881d714fe125469883bd0b7649e418780a7017213c4a4882bd1abe2c546ad86930ad6483c45687f90f6e0a5411086da892b0a4453f81d72ad234c2187c917120a2304a3b429194fe0a44187849512651aae69b879b1a7512560eb85bb158634dc3cd89251a764a8469c430f85222c7453f81d71a620c3ca4087032c6e5204052930106f601c431f86f703e22bd2187c29103ae29fc6988ebb15bd0a461488b1d03ae29fc6418d031a164f9c0958ebb1e2606442db83f90b761954052872f0c4a2c54b1c93c30d560c3c24a8acf2f4a1dea567c5a117962b3c2e04d0b839a2dba681c29114fe075c50d8d30990729fc58e82912c6e49c4a40870306f618fc0f8801a852332ac53f8291158624ce0e68b72852332ac75d83eb14fe56f4148877b839a2cfc5bd929b16e10d0e043808519050a4658e8cab07d63ae41c380712cb620f4ade8a7f0522155c2b183431266006c32186f10dda5ff4ac44291963a32ac1f58eb9070e596cade8f131d76064453f928d014e073459f8b7d16da08fc77d9293052109162db83f90ec2062ca1e82450ef532ae53f8b4183ae34c258eca7f03ae29e4bf88d308d3b4e7c34e939a962b13846ad4b078e0610b257ed6a128ed2bee06794a7202929e60e98a7895eb16fc5264adf9abe1e5c6ae493383725444499441f9692107c5e0471183f61c4256ac1cd10612b3e430884b1efe2a7e0e68bb894e70b145394a1194221d2a53fca7f03ae07343318a9e955f4a94a51810d2bca024c2ab97212db52a3654685c0953f2e4408690c10aae0f14049963d071e21f2546c86110c64a0444c8efb153e35d253fc1d70cc64e3a53dc56b177d092e1e7824a94ef074c5684a738b461a4c32e95e094bf2bf45d549278f4e1e9458e4243848612ca418c4e1177d179e01493be8bc31c0c9cb4505a7ce04dca40886f0b6e1d840c5859b118a20c403f85730a0a17642f085e70e6e0dec4934a3196aa3bec5a0461b8e76186a049c10d2bca4304049808d0aae23040d6974b02f123360e68bc08ee7528cb0995e48627444c189831722aa57e48f9424b83161d841fc80a51daa520412593e684a30bdc1d7882104a21ffc18d470d8b2628c2128c75b103e2084409889904a10976b72825c86874f44386430fa7da175496c430b8ed24352149c1350686400a127c1392f0908ee11f865b0eb608ec185824f0ee508ee3ad95d5061e23320ffc1ff0526185411d48cdaaf20972262c4c5264610cc46640f3870e03ca4bad7991c6d193e003800302bd092e125864e8dc71b8c0524237846e25d41168213238525d68be8221229508de90f915f042e4682117c237045e08ac1169054845f40b4117921e846f457c8be82372011252e8dd903e922700e421d48a583ce2fa2443d41728121cb2413cbe903ce303a346c6052bf61a320b9d217224605cc8264803935a4f3a02ac05503011e3eaaa885c86af0e1c1ab430386060414ab34711a32a4b3c8fc417587821c443908caa82d305a40ba816b1ffd05a6817816922611dce16295d88e3734840fd8da48a3f13ec28f470d9e32573426446d5898a131c21a8493003d1b1e38a93388cfb19f438d43a9875234aa1c1c3cd0b3a56ec363434585ee1d74aa183830f02202c1a242c1910e08fc16088030fde244c13046d187e2596a33ac3d9104d16ae0a08180859b1a4c16691f68a1b0db43e0436986d2307a26cc5852b051346201840123a912a617e9726844f0fdc11343df89a212a2081c1030222007a113c7730aae4adc3c786a3044d0ee65848d2f15fe1364419850d130a0ee4ae0815107d629d433a9565161a4f3433185cb018e0f7c17495b9071225d21efc94b07be29ec269875d14ea16aa33ac833130a29d45878547018e172a286caff09b23ca405383b910661434ab28b0d161619641b9879515ea2b02286c8332aca57044b8952d0cc62a3458f8b21162a15d456b80870cb2229226cc545136a0ee657f850d073a15141dc850d2a1e036c1df88331e6a020c68884d92ad21b543ae93cd2a120cfc26985ab8b0a2b045588ad115ba0b0c11f83b70cc25eca286caff07721b442868675160a261433185aa8ceb0ee436885450a1b0ff433a85852a660efc41980f51a224f34a84833f160a169c27c84250a1a21044258a9b160e5b4c56e46d587ca1c32368c4d9161a26ac2a2ca83036e2a6a26cc3b91a5a2c321dccaff1616136436886d50a8a297c32c87952a4a2b7c2d892c90771297e1ce8ace8a8b1b440c884d90daa543c1df883301062c3432c87952a1205642a28aae8dab34441ce8a5f14fd) (ReplayFast.packedGroup 6 0x2b54199c5a1082d052e43781910b4201142eb83ab15aa019a004d3e70256011400485d7109216845cd833b1efe214c3da881110ca21742e084e1172d02be5dc8045015e052c199960d143a1c0cbd481270a610d7e0338bc086673c4cba68191178628740098c81115222647a988cc829702bc789814b048b3aec0c8414b815e168475d841e815f2a540578849048a58241e883850282582c02285d70b4659ac1d58f530e1e019c44b889d099a4a0442287850e5e4f640a589b304c613dc285850f084603d40ea84c2848b02bc424845702a20cca057c0450bae2a542d184f90ef202bc357960d027e155c2b182450756019c7a9870f0b4a133444e80f5108a142c21184c300ee1f0c04d4245815e1abc2b1855707e204fcb068677048a2c5438184e5277e3dd41af87748baf075c5b743ab83ae2e62122c0af0d5e155c1f8813f2c1a168c33b8b15099a170443092810da61cbc33540af848a2e6c2668efb0e6222a445588990f6a3dfc09583ab00263d4c2eb8b69015e2e622ebc6770bae2c521d5c4cd008a0fd458a86530cee0eac3b888cc8ef32a542d18ad50b82091443088630d5e583409f83f1250222642ab86d30e5e1de4335830e8ef3075c3bc8b428da71b4c5c8466b93da0d741ad92c5040a0e1c33585dd0e3a59c23bbcfa11c71105e2e088611096105c7bf469987b61a62395c8991ea62f0236fcdcd0bb6371a057c8a9116222644128f53015e2e241b189ca8baf0e14b35457d8b422eea0f1cbbf03c62d22199cb9100260a461d38cef17860a4418795f111610c3e53d8b5e85230b1c148417985ee0d9407e409f83a6070c54e4045808a027c2be857b0aea05e479a81d32d022a2a0bcc045013e15dc2bd81792d06074c58941798aee15f40e98a84808b027c2be857b0aea0c2495281c3008a004cb408b38808b027c2ba92a5038615e42bb857d0af60c3c5968b391662175c3958045022a05e4a2d8332861f58bc1fa809f0aea4a940eb8bcb25d227a204fc83f013e4e42088ca31169902be5a981cf193d02b61cf8650813f02b404f94a32bca4a942ab830900260fd453e928c813f02b4a518309013e2454af297332cd204342548527015d027e056875129465794b999669021a027c057c15f02f9027e05695e5294604343a881830052027c12393e1254a155c2ac83c503865aec0be80af10fa28241c78776815f16ec50086de815b20fc184922f002658bc0568719290223540888333005a0c3a056c83f061248bc00983f52c1232ac54a884917363bec39888ab0f6a2a7c7bf812b035602b40578c82848b16841228b9a963b075c4b44b15835e2c5458e4b9b83ae4f4a54ac1cd03ae2e6a41fc83f18cd215e0e98a94907f0eec1848d331a7e0fac009960924fa56e442b8807107e043495294a30fb6155cb6d8a7da7c20c3a41fc767032229f441f8d41839a2efa41fc76703220104450883f0b42350253ec5a114fa22bc41f8d4195aa170269fc6ab127534f60e68b229a671aac6998ebb119934ce0e18175158534be0e68b5294fb07345184a178a4e0e023bccb9900822e5a3bbc2bb142e1a6a3a8c10d078a062417e83ef15ea562a1c0c10d0fb6528cb9996690952057c1c0446d94fa32f2180c3c70e421de42ac87770ea20c04236441f95aa107c5df4d2d8af615f45a94adb95b650ec5f14d2ba5ce0834311848a909f1c2c427459585fa5674644810282f3165408a972d0e5605e4199864f2bbd32260c78c889a07083415a4cadabca528cb34973302bd318e17a97008e331c64631430f815a02bc1874cab85fa04fcace960d015a320e081817c981b4a341239388979b48748bd822d0426498423891c092d707344f9495b810e323a499c93312d519f697396910c5a14fa2ebc5d50bae19f2353d2730d4d1a3e9ae895a820f166c3478106944b30343cf8bcc91b3289446c47338e662c3a63ec5a318f9318e39287290149313e2309244964b41447fe852920752c760d581af277e562258ad589006a29b257ac7350f192bc61fa970503551b3621887568d835a3436686bb0d824972366d2630d9a497a496c2470965226e48a877b002645840e1880703a62a9c1f18af10776168472796831e6a24b45738aa300e254241758a9511363bec45688af0ff220fc34c80cd0b812b9e2d084e10d6a3f4a572cae50f2e2b9a578c921154e23d43cd8aa28e9717642ea874a94e730943cb8c228c97192c3434a1f8af62f02493c92715de1e8457849158c76004c0e18c4e910b5a5c8ca463b922e1dec0098a1f110a070c403877b0026053c31d8b1d15862c943cb81cd162922160e1814f110a251c8f389150f362c9248ac1cd14e522160a78c670af23bdcaf289150106251c57a8c6f18e628a44424b25839a2cea58ec14f0d56319a48acef71436245258acb2325362ce2539cb2316762cdc1f18a7295eb4a6c5f588d317dd287e0e18a1e959f0b0c9e24a1f922e004c50f814f159e07343558b2c959f528c53f4ac3839a2ce253fc1cd165d235e46b8c56943f004c631489b83a62a3a162c23f058a226c02048d78d26314a34cc23f057e571a1bcd6bb0e7e0de42f6869911ae177431f874e92d7287c6e549338f421e9c6e6491783ae245a496c57b0aee317a48bc0130f27070c615477b8026070c5fc46ab87760434ade87db071e53e22a1d2a50aba))) (q (q (ReplayFast.packedGroup 6 0x1e088896b039a00cc0888007168e2d542bc8041008a2cfc00497d716a60ecc14881e28083075c5a14033839a00240888007008a16e41f597d700e22ba402082e91d72004c1c383a52cb620f4062810500660a461f5807105d23ae41c3965b074a5b7c385833b0edd04460e681111691078e0828b448223073400380090a4e078c26e8111173d078e4398009000e0114ba683eb0a4e01c41748eb900260e1c1d2965b107a03140828033022310bc2728643120218da019cb8116b6079c01941058af61684060884f0b8103165c4895716d101065be83eb00e20ba475c8b6b070e079cb2d8b8b00670d940fd8846802f079c8bd4007801216ec00380172b5e0c9434584f1006601040eb8c9c80831a2c019804109ae49640eb86611bb501060eb8dbe8067138492c81d70066325432c8c9e8067138492c865d09c249640eb865b1b81005e0e68bbf000e21cc1f592e900122f0c4d48041170a04fc357960d030215842ab80a700b6005c0198b471a5e0dcc59e403385b600cc3de80e50e7a2eaa020cbc3082e3bec454889900662d1cbc68d2e806722640208bc0802f06045338104800f002446281cd0b720fac9748009000e01142dd801700662e1409f86af2c1a04142b193bf2f4a194c5e18a1f16920ebc5e08771112e4a04187403380262db409f8104800f073400485bb082e001c5af803307d64ba4a3f8bc3002e3bec45488ad11321fe4088928d0ac2078ca3b870b118250840bb80c483c7078c696899b16a5078e2f48bc08223029c0f140c58b2616ec94685610a36031421997a50c9612ca019c33705222e42003c009066e149c2dd8017020a00cc1fa85bb0012001c00b8105026e1bec9468561118224b49748417066e149c15480c5022234b45a9870b130e22a2082c8b7020a05f2019c3f5027a04dc73c86fb251a158401942a98b76002400b83f5082e01140c0813711821bec496928d0ac20314afc883a818b0114bf78f19085e12e44e9916f05520c5487080c5204d0aa682280c521dd005e0028003022610d4465834909e600a4a35400780120cdc022841f0e3e0f3c0038017116e003c08284ff02f600ce97a806a802f0fd40c5813711821beca778c0c800f0114004871f079e1c8c38b83f50b26062c2dd8005000e000c08984350e1a53bcb4585610ad21cd41d1928d0d0e0aa4260966109e600cc014899d002d107e00483370a4e107c27b8505116e041427f94208a0b0fd409b8e790df650842b0928c89ef002420f84f7116e04140bd44f78012107c1fa8337027a04dc46086fb048e318a20fc113086a148219dcc87112d092e1b2909681e30e9c125400980120cec20f800901e20d7c43792a12fe201ec27b81d7122113de2d08d0918f2232468b441f801203c4437807b0b420d7c95097f11d4226a420f806709ed107e00497f1008a2d021afc41b0a0903c600480f106775fc40eb8dc481e7106c1fa818b0ebe30dc2ce87dd079a0404ab78247074653bcb0040f1801203c420f80f306760d7c03d80092c1658241c2955f0ab2054478989a30026168c9ec872f0f0a22a444c8f5309ef075c6e6435f86be075cbf8896886bf004c2d185770b82019c43092811df63664357813f07e258342ab85e12abe223c1c3850b0dae0d6a19dc009083e2464b05807b186e03d40788ebb163a13e42d185770b820cec43140f3883e03c4079800908ae01ec1fa85770666075cade835e89874a0477d8d9886bf168c4b48a8c86671abc09f835f0aae042c3e1819c81e7002422b807b09f2107c07885a30aee30dcb088587066603cc4208843025605dc42588630a5a170422084cd090a266220fc0090b36106c20f960b2c125ea41c281a10986025220fc41f0012075cbf8841b002613dc36f450b8b46279227bc0f50836368c2cd946d24ea023c1c288c1035659949cd441f801203c461b92db0202025420f807b2c16130e02385aa883f168c27c81d7186e03d496d841b0aee3aec470832705e227842e088631086143c38589b9097a477a20dcda301e604dc47488c081e70fd445b81af020210742b080f281e3002420d81d701e23c4cb0584571b86328467d89192536377a078c41b001201ec27c85a10aee25fc2e0886310860ccc07880671c790cce61b80f50665106e004859b0836582cb0484572f520e140d097e50129106e2cd807b09f2075c20d8013083e373c71e947901ea169220fcebb1b9d106e4a98dce86bf1abc09f89768677210c199c50f0e165802078c0451abd00260e68bb9039a0ccc00980f110de00249a8833b1d7606442d0841b09ae0d7a20dcbb513e6019a19dd3e7025621bcb1b884917360cec2d08f7f10a61ed4408886510ba4d3c2e04333839a03c49f3812b10de16dc004935108363aec750819114be0cca20dc86f0afa21249f3812b1d420cec52f8f7f10a21702078ca9f039a00240eb841b0026107c5c88f13175e2f4426b85a301e1107e0eb80090b422e445d58ebb16922f044b588688837115c63e81d700122e4420b8ebb143a297c1af4417808a2dca125c3630ce903c678980671d762f3a004c9e7039a00245dc40af89c2106a004c0af27ce04ac43785b7001203c40c895f500263b543978f7f0e5621320a5c045049503c61fc93e70b6e1d840c585991d4221d4a3f80f080134f9c095886f2c6e16dc00481910296) (ReplayFast.packedGroup 6 0x28402083c10612542475d97dd15b616622ecc041039e5d342dcca950f3e228a020c1cf008207345124041839e1764ab485b91a5e1e5c02045d983a62e4a2dcc3af039e01c415e82e9038607342ec85e9047e0fac75c83872cb620f42dc83db03f60d947838345057e2f6a36ad1e919291b4e35892dc8d9f022450541198d721d2c3ab41098c86139420c842f0212120c0268095268a0464bb1410585d61f641c881048b331664594836520e11b1e0fd836520fd068e9e8951503451a1e72e94a71dd517665b4879716d5005600a897a89ef1ac43ab41cf89ee1a1c0e78307245e3b5405287370e52009c38e8758839f070c0eb85bf0d0e13dc0e785bb0d8e4a842ce83cd2b6606842ec80b718620a64be59493059e436a363c1cd03ae13dc5c8441d83160f24b5a8965083a21b2343c4f7039e24ca27bccaf09ee5fc40e786739a821e8446644f794360fb40e785bb09ee249426ed2e909b915a6024815686f7138426b8c46839f15a4750968924e20dec31f81cf0b6e0fb418485bf043a4f0c03880050dee07c45264569839e286c49d44f38eae1d6430686f8839f073c0eb84f32542228a279c1d70f250b06b00870b05810eae4ad84f2839f073c64581cf22c10b4617392d483ab10942b441cf85a2075445187a5039e0eaa1d3c36511b90b46b4481c3074d075618485bb03aa0b440eb891e85a30c241b286732c5a57d42ab819d15c60b420ced3d12a2a0672339c36506121764339836505924742339c1fb05da4bec4a7919c8bb3070c0eb8bf283ab06243b08ea106f60fe49f392710bb218fc65281d507460f241768afa8cab2fbc3cb8bec8aa319543d385508cd722cc446466785ee08fc0f381fb06ca3bbcaf441e3875e078a32acd370f4a35ba0e4c1c9124d192e60987a1182118de5bc87a116f50afe15f81e7047e1d6c1ed82f706ca57543b495e88ad715ac3d387a519b1184666887a70f4a2f622f6cabb0f2e2ae22f4cb3b0f2e2ce22dccb8b0f2e2e222d5c53103ce2a3a2ccc1e7164515f61c495ca86970d2c76a43a798561e9462a42c1874e4b6c61b808301ea0b022bccc0717c2573c60b457783a6249a2b5cc9d0f42327a2b4c70f11d9154669c87a11a6d0316062940a8a9b23846e6454b808a2b42286c3d50a1914c61e58013152514b632886f88a571ae4522872c884f3004601842717ed14865138dce8a2f268c67d83db1afd143e5138cf08a171cfc4ef85ec858f0e9c163959885270bdc1b2829287bb19641b1958284970bdc125429387ba0a4a282c5930da90b363ce82cc89ff1e5469344fd8b0223e227bd6d926a90c6e1d3831a820f3cd408344cf80422502260c9790771111e2ea8446896b1dec67043cb8612226a121c091048507b601081ec848b12d428b410587965e7a077c557146502be0e18d3c800f070c003408b83ce41ea00bc8eb252a007a003c007020a005c1928a7e802f070c0778017000e070c6264017802e02bcb6f808b008a190c35c860d243a4984116917a815f070c0038c530982091400381050aee286c53880ae848b022c122408f9b464b9404782868983070c0038a7e8117005c08284cf0116107ead9974d0c6e190c2f880710c561bbc4a1408b8116133a00bc105008a005c1df95bd07ce2c5c20f4017800e011419f84c1018253dc00b408b820a5d3405083c1000e011426095092fba079c8b2907b06ca13cc0458c8e89e72f9c5c144dd83862b0a267d25b020913060e18493839a2c9a21ad515294e060a20fcbcd0d9d105e0288d2a879f0d946cb43a5838630a21b9c1c318590d260e18c3283c708fc15f81e2814730b40518c2685530ebc0f382a886330c6412d40a38af2133c212834910c617042a6854b01450d2641c88430aa10cee1ea8c0286370f4cba143158cb6388a181d6ef0a1d0b460eb81c317c10aa61b2831a852312e428e424f870a5dfa082c1c303ae0412122c00718a907e646b8bf883c70bdc1b28dfc835704e4181414b982230542b5877a820b001c61540ef800e2f9201ac36d05a1002686383ef049e007a003c007001200d40d58ed4806b001c01a94810b6e0414381801327ce03bc0048f132c6e01142dd84f113520c9405086552152277490880d103f2411c8b78e79223d04160038297006b001c1fc85b7001200d449f8872806b001c0048105021e2354a05803503c50416082814a83c7078c290414b8296001a082c009000e0fe4a9a8387014a3b5436389dd0e5103be00380ef001201142dd818b0ec216dc1fc96b527ce04dc08284fd0ad2091432a829713ba1a14b1c97a481df002400385b707f20a4429580ee8523502c20d9638848b0dec391863f086619cc30895150a41078e38280a4835727741bd40ef848a001c0f1804503560f3c9f383f90ec2062c0779634848b001c0f1834b035616dcafa8045079e001c1fc85b70ec200242dd93e70b26062c09e813701de041439a83a30ad2091c33388c1086a14843a697152f4a1304014939c83c73b5400341d5827e5d420d5c00711c60022082c5930ae6124c3864007800e04147898244820b00240038849082621ca020c1cd16a9001e0038041008a00241928b41021e5f340eb8d772816043c0cf8385070e59240828111825605e2082c1d503550316087859727ae147439196a88083001c004832503ae373a019c3872cb5)) (q (ReplayFast.packedGroup 6 0x2ba051c00d000e49e497d8767029e06443c9801312d2028a057c0670b820aac43092812e05028e0338dc4811700340e980a3015e022c5b183d71731022e05180af0386074c00685bb038a1044727974d0e260f0454083cb0a6226140508b8d14ea5f7404541c581460034003956901462e44057c0af092a02bc00680072ad23732057c0af0029028e0e280a317820d2424ac1d316190d262d1800d000e4bec93c814f1c2a01ec1a4844713521704430849525021ddc6914495801a2b9c68b4349801a001c0a7807b24f24bec70a8ddb069212ec5738cf88147074c0e280a309562a0c75d96d909aa12541f484dc89ab070c0068007029e2ccc3418ae915cd12ae05184ab1d764ea2051c1c51722074c5758c3701ea4b6c04196110386168c006800725f6040493c814f011a270403d80a3097658740068dcb15ce33c2051d61d001a010461480a30b82218494080172e0512ee006842b000d07160208e3d038601040e28a951d762cea0e2c1c50386074c02084ab1d762a9a255c00d2b2a001a249c2d719b505261df8148855710ac12083c903120aac603810d293e00845fe4447801a4b2400342ab85ca0aaa1efc2c90e621c421ebd569000d0e067898c66868b0104714430787d6166c1df92e528f2217c34e430380822c3a0e2c0411b9d041600681d315324a6c18140af801a240c00340979786010600685bb015e025c1a2804500823a8408287fb2bca4582020c041015e245a04bc0410ec200341a28045012e062c2db83f900264f9ca40885b2c864aac37d814f02b61c64b1f4097868a02bc0eb85bb0ff6003402291612bca0234041814f1092168477b92790786025c70a810d060e0d241b983a50cb213542e0881d10c6228441c876b07be1c2c19f893503890d160eb800d008202bc1c0834507ae001c0e98acc87af0104009842b14ed0d1602080af06890e060e685d6868b075c0e18c0683d70f0c644859505fa527cace81ea8083075c0e6804080cf16840068066808302bc0208b9086770b5c1718bea812f067c8b0404183ae02bc020814f001a001c9c74041815e010404b938e808302bc42485a1001a4584003927925f658744b4837309f2019c2e083490082218a04bc3f90b6e0c243b0800d000e10ac04b4307838630c2181c00d000e2a3a14bc00d18ce053c003428987ae0cea082c24107ee1a8445e40af820a4b24144800d000e011405797f114f10a2605781d3044f0034003804502eb070c54940af815e0a5c08240af820a003405792c9000e0c1c72740af83a60c2408280af001a16ec9648007174a393c0ba8a03077e2c5c10e825503ce020c8b792e509e108760068007174104160e99453020a5fc4006800718c90726006800702ea070c5478aa3058a4a6c04192e5174d05d60e18aa4820b02bc1f68105077e2b4a082c00d000e3932057c21d020a074c0e483bf015e05d4bf88b17016e003451e90c9038616aa0e7caf91a2d07260e480af191507260578e4e82eb003410e8044815f003410e8006801b02bc0068bd302ea02bc50c800d83ae070c0ba800d0392073c9509683180d073e0e480af038605d40068551199e004c38c857708561dcca4041c982ea073c0e48289044e325a144c175001a004c91741c9839e1d8405781c302ea00342a88ccf0c2215ac009871907ea0724b21963f11c9073e05781c302ea00342dd824d039e0d1414496ff014207345cb8ce316560b6c0448013014a520415384f121110a260ba800d1a15073e33980af815e075c14440af839e5a0c057428982ea228a057c0af0511073e18180af815e17ac0e740af87021e940e180af18a90e0605781c302ea30aa1a2c4e102ea00344e096ff1a6d0c0e0ba88d8851305d40068d5f0f3e34c20bac289060612ec144817506050a261448cb9100e0c0e0e1828906060d1475d800d18221e6c60a43458606070c0068345060e3aec2494345838600340098c0a8607070c144800d0c965fc40e6863685130a2447a81c3001a0a2475d8c0a851355a400683450512004c1e5863b07020c0c00683450512004c0e181cd0bd10feeab486aa868b0c0c0068ade8607201c0e7c0af001a070c6054105888e0fb435082e92b4615f4adc40db826a2512057c00d1d42004a020d60110861c2c181400d801a1e6c3d38041039e373a006c0af0f3e00340e78041143102be00681cf1c750106006804110ee01040e181cd1d7600340e78bc4808300340e78cb8801b073c020800d015e00540e98732815f00340208309015e2384ad9887b186e4b6c2f889031232194c03c80f50106075c0e180db01e61a7c8b1857907de5dda06dc1d7008202bc2f8863925b6020c61b887b00f256cc33286532c021c7448188e112320f343af800d031216fc2de81cf01b6583428b8d7705ee373c3ae8db919e2325c1d782c30955036e27b83fb2e8d02be0e788d9001b0104006801500820efc0e781c303a60034a8480db06122b9451c892107b60b240fd8365094a20f458b85ed075e08fc0f38eeb068a0afc590400d80820efc06d85bf0612067ca8480712ad22c5c05795b310f6584420f86ef001a01ac1038a36815f0c2402083bf2ad22c5cbf89509033e070c06d81cf1476253c53981fb06ca45040f38654802b005443d4041839e16e42cc80410612041475d80ae8b3307340e185d9049a) (q (ReplayFast.packedGroup 6 0x604ae88c5700cf1e540dc4045801a025c00083b3186257bc61a85a7014608f4614400d812e00043ad818701560f8400683bf064a543caf7808300e215bc15e89b12a1202dc03380451b2e0bdc80187d12f82330a022c1111c521c3c2c08045198d0446349879521fd019e1df95092a66040407a950f2bde0c941f080ab0b5249e4046955911d6060409581a90fa21f5c44c88af00ce365c71382f70ffe0ecc38783650639019e30c8e2907661c3c7a983772dd61adc8738d92808b08fcb78400d812e0004af7800d05e20c9c0558066801b372c93c92fb0b520c246e7876709fe18643ca92cd12f90006000800d02220704601400d801a01140888149279a15bc2e58c3b0ac202dc57c84e7018a31240998c5e82930704000413391e6044e21290e882230114006800107fa0c24af792db186e56cc1358072820b001c71a40458002004e0038e1c801b011468b8001008a0a2400985a7038231bc349879d001a1e1a009c001008a004c00381c118d5011600083fd079a011407e950d2bde34640e08c01138a1e742b795b313625f2c0fc91f681fb001c6894045879a167400083fd012e54340e080450efe169c16595b30ca65f2c075856f136202dc46b893921bd03ae76c82cd099a26c42e440458002025c0e083cd2a1a0ff416595b32bde5f2c2b789b1016e29740fc90de8003000407580fd1a2e011400080eb01fa31541df950907c61d740c38a612ad2366417b90032f86331207ec3bf2a124b6cba688172e66081c96d974d102e5ccc184961103e20c94038841f084218a2075c00110ee345c022800110ee0efc0758c6f0d2654241258c2281d701140008877077e02aca8480af25063662057c6931c71000602280010a9a028e93c832705e201e63bf80b70172143c14c90de800301140518dcd0efe0c242ce83cd2b5e4b6c61b80012aee55bc03c8073ab661994b008605079a1d7c0c485f10e2a18e427b809e8003001c61b80f525b6020c2ce85a70eba27ac6178dbd19ea37440c383e5015613e42bf96012b6621ec440870b0ca601cc64d83af058608fca7e826105f60be43f487ed0f9e1fcc42a884503522b3c247851102661a5400040a3808a025c6e692db186e0404ad9826b2f965804b0883cd0ebe1dfc18481890ade1c54aac89b1013e02dc14c8017011a0c9c28790de813f5414b7a4067816e02e429090de808b01140338045077e54240c4875f2c0256cc96d8c3701d609ac1d183ed10ee203c0454097800e0662045c00718da348438d8da501560a4a033ca1b1c7901166e795ef0083001c6e44013abde38f2003c1d7000d00364588825058d001e0e68007116a001c045809700260efcadc81d3001a028c93c804515a2028c9728083077e217c93c809f14061d9c1c08191001a019c02080af01fa05249b988b7025609540bc8d9681fb095458840af877e217c93c800d156605249b98aab022222da020c041163e095455d40a3801a028c2a587bb15a1028e04f85bb09e2280c3b3838103220efcb5983e903120c2403392c9162e45bc58285970a06343cab7955f0aca51dc1d19153069e085204fc1d3174a028c04f927925ca337410e40a3844e1eec0ba409f974a1d9c14b8191278e019c04f8a6301060954964821c812f001c045801303a62b0418183e3014602bc9d380970ece0e040c883cb060e49e41d9875b2b8a042441e8ab1047e2b7457988df05ee07ec02f81e711521a1c3d84097815e028c04b84c115820a5c3b38191077e003403380fd0b2e298c25295c52abe2534a3b40fd96024a6c2528ab2815f070c2984097812e4eb414b8767032200340e1810505d61e2c1ef88568147074c0518381015e49e4972808301fa2b045018767032216842bd800d0d6a242207ec04115922c7c1628aba815f0c0c5608b0b09fe2bfa051c1d3174a1d9c9d681c924f22e9c27f809780822dd2009c1d315d6001e006800701464b24051800d000e022c05795690b6a004c04b814b0766003400383eb0ece053c0c8857b038a09dc5b38b6116ae237c17b8365115203f444c812b0ede4d9ca3b81af02fa06043858b5d0ac2155c08997072ca109de04b81c50b6a004c00680070ece053c0c882771b2e237c39888ab10160e9a13bc00d000e15ec3b3814f03222b9c04b41c58b6a0c3c00680070da20e5c35785570ac25834bd48703027e004c1d98309077a15ec45488990ede1dc4385865302fa06040938afd0a365d3c140414b801a1d9c003814f032220c403340af814600340458767000e053c0c892fb12ca49e405784bb0026052c07a85db038a38140068767000e053c0c89569001a09dc45488992f1a389a13bc3451c4e237c27f8ce8838b12ec09f86af0aae1b6c447414b90b21f6a057c0a3088e003400392790146022c0e180af2ad20dea057c1c3001a001c93c8767029e06442bd8041015e312c5fb8ae72ad2311a057c1c3001a001c97d8041015e31845fd88d32ad23172057c00d000e55a4006857b0ece001c0a781910b421704430928100ce070c020814b0a8602bc63888df1b2d02be0e1800d0af61d9c003814f032216842e0886125020104033814b2bca219c3db886311321dec32c86d9059e224c34886dd0e1618ccb01826f04ee1b02051c08b172200343b38007029e06442d0857b00824bec93c80a308560dcc1d281c309ae) (ReplayFast.packedGroup 6 0x1c0cc8ea118a100f60038111008201e41d98001007a030420d80992b6a03ac60f8be906c60b5c3e080f30cea316c3858c6d021e50842b095f481d7070402040c1800e03040e0811901d6363c70f8cb705ae03c2075c00701d6324466b814f85ba03c208ccea10295030600383b3085658b40e08c6d183e31142c281c925f65ef201ec0070002030420d95b502320704634833b183e2fa41b1831b0cb61f04079882318b61c2c3db810f263630e426f86350079046693c80c1800e0004060842b02323824075c0072f3a03aa08cc0070ece5c6c1d98cd3192232dc171836307a61362060c007076656d40e08c69183e311417180c082230004199811281e70ecc202882f0a920942075c2d70cc202241be95b0813f5b7c2764079800e38d40038041000201e404f80f3012e2384b0095b30e16194c0e08be9183e31148b188a501120cf4154409f800e00043c8819881275804ad985f10e3a199431c84f680f3001c00087dd1c8d0006000809324f6337c039c09324f6000429395ef00e6027c41983bf2a1e54cc20585cb00e204041f39327016e01e407593cd2ad2139c49e40eb981602ac0888d5a813f024c2c88f0d012649ec000809f0382302a04fd27b1a6101e604995ef24f600046af4073812649ec00080731aba164467f880f10ed01ce049927b000201cc4d58d5c80e7024caf7859124f6000403983c924ee05e493a814f079216440c4875f1eca56cc135809e80e704642d3809324f600040a795ef0b2249ec61b92db2b66194c1358073064e0bc403c80eb038230420bcc59124f617940a1818100960d743a28649029f304c0e08d388233024caf7927b000230540e08d3a8127001c0008119096a3bdca5192a51a3e34342ab8575029e2ffc3578aaf0126599c6768cf518f634843989549075a19842d3879903de1e120a7c0071e6a346c27c8ef71a3e16a40e08cf514360fec6908d1d124a06a467681350e623bec45587b50a5d0466000814f023205e4557808a82f3286c0bc83fb012d05e60038d29181e35b4055900325061f5434987f91ad655a434c8c848233053c08981c32946579404992a50aae15d4b3381c500820464385967b1ebd04661d682cb02f21e6408c81c9ad621dba0e2c0071dee38d20e1c0010115053eae2814e8353150c254414f8002044c3578557254a022a089c0071c8d022e0038d588067518c0d7800d870a557a000c0010bf6001c68980070066044c165800d029e1e64045414f800e053c71b4179800e387c2a98cd68067001c0a78113059600340008033118a594c003850d1c4900ce00081790d5e155cb0683f10066557a0bcc6af0aae5834bd4813f11fa5f8c207414f800e044c006800106121d841af963727ce52042db83f9014a04ac05396390d223b54a05872f083a389400382cb07aa1c3c0a4823f2dae2b3c3c78d8e8293001c6604119800e363c94d8c908227001c00097f11b9103062c283dc801b00042fd80071a2600042fd80070002003471a80010b3a0f3404b88e11206557cb068007120633041608d94811703c46ca400d800e38d475d804080030004006808b0292053caf793cd0ade172c05b856109ce031447981130f3203045fd8bf51fc22fda089cc61187a29740898c4a81830004045814f0292172c27380c1187e4a6c5f240c180020034045814f2bde05249e6856f0ac2172c27380c50b220f2493a80f50182176c62040c188520cfc2c282cb01821c2c08c414f8116052e0038c508293022c00683fd00021d9c1848149021e052caf793cb25f610a40ba808323c20bc40a78c0518022f74078865b17e2028c0c184270d1600a4189837c829f57bc0ba92fb029e31c45f580f1253630840518c46829f57bc0ba92fb0766315c0788fd3115222c441289d512ba053c0518bde8297001c08783fd0766576c5ff8c6905961e8c97d940b17d20bc4041823f0cb65c441d483171dba08ea0a4c08b001a00040a495ef02ea052c5fc41758f461e64638414b801a000404581492bde052c163414f829e05d4623929b17d505d67e984ff115225745f1414f97de4a6c625414b903e208494088991ea631847e98c5c8293001caed8c5b17fe31a4387858105961e8c08cc36d105d028e08780a32795022e0e0800c808b1f04630400d80021d9c1848527001a011404583bf064a57bca8480710b961bc408c408b808a00349e6856f0b96158427380c509ce23cc05b82991b8a36e4089833e808b001c006800107661d9c1848041077e0c94ab480712b7a286ca8482bd07a22c5c045894f008a2ffc62d8be9183e229438783651de6199a022c00702921c3c68d8d9d015601120a4c149000e33b463d813505ee1cc41b282a90ffa0d1a0a4c007015601146ca4133800e02ac68940a3835612fc0be40678b021c3c4218899139e144424d8376808b0f840c383b30eb604d417b873120064a0c3e887d50fa61ec43fc880b051a2562006c00d012e01147cd80011a2a543c04692792a660404af783bf00e209bca84955911d60604ae880671a310116678800d812e003402295ef014615bc4d880b71272235c87940a3814657bc1df80010ade102c2cf89b107a2235c62b86190f2a22a49138fb512c62f92051d5ef077e028c638950911ae092c61040a3aa1e023493c9533020257bc1df800100e25564137950911d6))))) (q (q (q (ReplayFast.packedGroup 6 0x190c320814313ee0ff417987410c7a08243a096291b2d053e3a0863d0c82050c104864307fa0bcc2e584810435050e08881168233163c324411787ee5402088c67b2aa5043e1c294b08217001c6eb40f3800e3592078c00719221cc466640eb800e38ca06ac0071779031633b887514da27bcac44095a7f211dca064093800201ec4da800700263722006c00100f6582c00696088027000403d89b5000e000403d801310de3872009c009000201ec0098457012a104c0a880d5018a024c08240d58012000403d80d52c16004a06ac007123223840cc40c5800e25d2060d01b239e035484340a3800e4e9464d4095800e5632033c007104d00fe00397d0807b001c1698c9a803f001c6f54009800201ec4da8007001255a40cc4009800201ec4da8007000201ec0338009085609044b292790792007c3a1819911760b9c4de827b011a001c000807b12522064143818109da1144b2889892e9200f416e90d9019a473a01ec007185e00fc6d9401f800e000403d8067007a259412083c9033e206400f808d11fa066c4d9817703320b9c4de8a2d203a1bac35c401f9252007c143853f0302112c228403d937e30dc96d853f020200f4207400992ca0f243a38147001226cc04681a08127001c04a4067800201ec0338739012502566898d591c4a1e0c6ca4093800201ec4da800100f6019c3a38965016e2414003800100f624a405b818128f65d24009809280cf000403d88c3016e000403d8965120a24a429f89b304c60f2493a8067009a0602049c00719ea30bc6bc80ab2c9901e602f894a80cf042c08085de807b16742258648802f4fd42ee40018002005c086803d07d2528c95287bb0fb6155cb9180458002005c01e87bb142d00f600b810d000200f4af294a3254a155c02283f52e45011601e801700021d440868527195a05f201ec007007a005c000875124f604340c4964b0856579495281170aae156c2ae804500ce0eb40e082dd183e0da463687990ce9019e003801724f63722022c24107ee1eacb21882d266609d4296403d800e00f400b927b1c6900f677b80178002329c00b8045007a16440e08f0d1815011669880178002329c00b80450126019c01e93cd0ade15842e584e7018a164478695ef033a046403c81c1189901e627c862f0382458c03c83d90f321f044c885a480f32fbc03c8c4a812700f49e6856f0ac2172c27380c511e6164400095b30be2584496d89190dde1bacb998d0700d65afc317406780ce011401e8017279a15bc2b085cb09ce03146e68dc509f2325c6d78db900f316040ea4067808a00f400b93cd0ade15842e584e7018a23cc2c88f0d2bde00042939601012656cc2f88c372c224b6c1c189190e2a1bbc37581012e6623ec683815f00d610c4b5f8a5b03ce324a022c03d002e4f342b785610b96139c06288f30b3e164478695ef00020f242f2879105ce49d407a804500ce27f403c80950f32053c0e08c1d06da0b743e040958382312c6308c3d084a0b748ec4079800216443c88f0d0231019e6e78dcd1aee1cc46158187026a37146dc84f900ce332a022c3ef0286290c0c04017807a57bc2c880171e1a15bc2e58561008a49e45d180a300f20252051c591021e0a44a0540959b9e37346bb81c50351011601e85911e1a005c00080451a1e044401e8017008a064c05185911e1a57bc03cc079018205e203cc09501d603ca022c0a3007a1644aac8f0d002e57bc1e485e525f649d403180f50386011403c80c18f321e740604079808a03c41b18078808b011404a80eb838205d2022c9fd012a366c16e8044814700f42c88f0d002e00040518d0f01d604460cf940b070a5ccc17a97de81d700f400b80a3032657bc2c88dcf0222067417a81c501d5064e00092db2b661a9448c973303260bd468140a3807a556400b95ef0bca4bec03181c31b9e028c6e681c58f2a372a0e1c5910c92161c224417982f201e20d4cefb12ce22a2079cdcf13fa02546cd804505c6124a022c36303820112078c0a301e601e40e080f109fa0b8c62e40f393fa03cc261881e82f3070419d80f0825716c441b41119b9e028e6e68c7f259a028a079c20b0183070463740a392fa3d4cbc68dd280f3070460d4017807a16442b785cb0ac2005c08780a325f6502c28e81832e6652b200bc03d0ade158c2e585910002005c93c8da3174628d417a80792ca2060c0c088ef117e517cafe84c8812b07046394017807a15bc2b185cb00020fbcaa295ef0b2255640608d0f012a1a2c0ce82f502f24f2ca86810b02020e1c00b8081014e03cc08884d1006a11b40e0879d17d5044617a811106da475a088c1c1067503ce17a868b01d603cc08887951b7e1b3c64e41119bba32846e1865918b103ce6e780f30e5e0d6c095811081e703cc6e7417987de5ccc9b2973505624b4c96886b90e5a27ec3a983550301025600083ef0d4a0bd44914079abde01e40bc8095071254320bcc3ef00f20ac415b92d325a2548c396875506aa05f40c0810b00d503ce0758c2b1dfa03cc45440eb8d16376c64f80eb18b104660e08c548223373461589930fa203ce44c897d1ea656c464c40eb9bb6327c32e8dc08183179493b8965011a003c00b40959b4602540358101030501e61f78203280e567201ec0071ab200f46538000807b001c0008079008200f43cc81c11c6e) (ReplayFast.packedGroup 6 0x6dc0e6425581d6058412a81050822058400a403d85ba00f210ec73d080a087212ac1bd04aa07340b097f104c109560de825501d5089e11397f11691095647a816106ea0f04adc974d038e0a34bf8825503ba07545a480a103de022441e83dc851b089c148827b05120a34165823f058602241d795b32c0230dc17b83670ca61c2c07a95ac86eb205c4c285cc863f260c2074319872e4ec207fc2e725ed028e13180ff043600f4051808506321e243e487c70fde20041ba831e8857104435787fa883f104443787fa87af107c00343d5aa060f541eb903a885304bc0988c1a825b04b460c8d8c884f162ca46952488432d2c1a4441f824605ba20ec09308350c661d783190329106e02080d583960352180c72106021994338866d0e0e1d6220ac001082a2122209d5e501251016044808503dd0d3e126834e87f7093439e808517390fb639e86d5010a2e3a1a0d1e5068247721f2d13b13a2449a1f0c4d309be382a1efc6390c7e053a1eed7dd03f6079c836410783a21044083800684c30b1c0e3823c84ab0aac0e382608407080c0e3825487b30224330965507190f461e880b887af117c82443d588d6313a1e9c3ad1c150f46a0481a181b653d20b5d21702d644e20cfc559297505c60d08171033e456a1e6ca8915b22b321e5c3852cd904b660c812d18850ee62d685390ab254b21d6ce0f0d2634221d4c50f0a4233ea1d2c9b327b50e8e1a995d0870706f400380eb24f606dc5df4381a9b627621bec7951a2d041eb5a8106837f071c5a441978f2a28820a6d69100aa0832088c11105d20b941f4840b2b7a172c21a838105420a7c79483a306fa163451a952d0b8e0e0c0a681970c5a5ae20a6c1bf029a3a4436643838ac20e241c3959d040a065cafe84bd035612cc386419787125364463852b0c1617fc5248757032e4c0c0be437d853e0a84050868b07060df46618cc50cb232c21bec37d07520e9491286bd24450ea687c80bf21650e9611691850d7a46021c1c0a10d160c5c1c186be8747172c3a98759260604a40c0438185ca10d42e582e907023c3428c858d09de0194483438185ca10d41f4840b07120e1c2e595bd02220ba41c0858d146a54b42e388bf0ac20e9415d9393074659440a68e9127450e9696992d12a461cb43ab93a32916299cace806a87474e4c9df964728be29221c0c2e905ca1a2c1c083170706405a1c0c68b003608dc1be8315068e1e541c0411185d20b941f485472a0257bcbbd82a1022255f4013858d086a1a2c11b838386fa0d1c0db8b530cb22d1a1c0c1b716a50df65a881b717d50dee14481b705550aa60eb81b705510dce0de814a81fb0dcc07e420b844e06dc105406780ce06dc10581e703b90dde1f483bb05fa2bd4197429b85360d4a1b9c2e9012d0db614681b703dd0da606a81b702950c663e487c70fde200418c4363aa120e1c368435f800226d40c8414d8baa05321aed1af225614a48e6435ba6121a9a1a7ca07010a2eda18ac46d069e197418a434f960638821a4cb470cb62ed21a3ca2917c6196c62443459812311a19ecb5116962eca19dc12f02623082199c001063b171c2d6807a863749e4208431789023db2189c47f005e10f2003c00707710c3e0038dd88617001cb8d4307800e5a12181c0072d910be600396d485af001c4e342cf800e2a82166c00715690b2e0038bfe858f001c5ea42c5800e3822160c0070f510aae0038b868553001c62d4297800e3672149c0071ba10a460038b34851b001c6224289800e307a13dc007181d09de0038aec84eb001c6de426b800e3212131c0071a6909860038ae084ab001c58d4251800e2a1a11ec007163108ee0038c90844f001c5f4421d800e32da10dc007193508560038cc88417001c5a74209800e2e52101c00717ad07be0038bb083bb001c5bb41d7800e2f1a0eac00716c9074e0038b08839b001c63541c9800e37ea0e2c00719ad070e0038d428353001c65441a1a242442c10b9104833f484c10b919c833b011cabd419b80ee3b2a0ccc9ff22b9064e2c892a5012505d62d6898c829f1d8c3b285dc81b71d0431e864102860824321814f01b61aa408c858f195e378c17a81f3090205d414c80b703b905d676a80a50e9a3e643ba40db829e1d0431e864102860824487864302ea036c76a83f9014a1d34a1a91b905e633c40c98dbf1b820b3c0fd91931109064e6e58dcd059e19640fd919081b719040a180db17f2036c32081430b5e15bc0bcc1b716bd036e0ba814f0e8218f432081430412243c32180db02f202ac05b82c903f6432c179945305dd05e60a18c3118de151c4e181fb286a1d3405b893921ae0c2c86940db82ea053c3a0863d0c82050c104890f0c860b3c06d81790a8e50d41f680b703264bac177419383f60b3c865919115f2196461f4179816e0bcc14c960681b705d43a0863d0c82050c104864301560b3c05b8179128e064480187d50fa61fe440580da82f302ac16782f32c0d05d6af786410c8605e40a1874102ea339a0bcc7411b2d05d60a7890f0c8619040ba8741170a06dc60d4175859e050c3a085af07f20294a1a91b905e635f45bf96391aea1964043908e829f1d040a781750f463ccc6cc81790c8619040a189f707fa0bcc3a0863d041258a20bcc14f02ea1e8c320814303963cccaf78b6882eb190c32081431a2a)) (q (ReplayFast.packedGroup 6 0x157c2b888a683df4f7423a896083af18f4320814f2f364c7c1ac899d024614541cc88f10c9a520a0afc23503ad04667ea8fcf04263f42018c63d2c561d4c195944701b6190c07485cb00e211d499382ef077a0464a84840b07d602dc1dc819102be0a8401881ef000227fa150d50d037219fc0fc81b7177e2f0c349837c8437086c038832b07d24b24ade92e90816575c345881b0712549446385630ca20a840889017043b042c0db84210679086e09591b883df075c2d897f10cc60e744c683d683af03a40ac95c50bc6047a09ac0070b96139c58589b51a22543c00385cb097a2054586879524f22ac432d97f11536075c19b807b02b204d489e41d7ab8a2b72085c347068903ce07986ab01e6044c03e800103225794b0584570bc103ce20d810b00fa075c331836d01e60b0c11f828d2dae1c2cb6f809683af0eec75c820a821727e410d807d06021acc00f821d014256ac08582a903de075c269842509da4262154d6d12a2e0db407982a907b200fa085d5ab04360874050807d060a007c0f781d70216134c21286612132267c84f4305843601f400f80fd0cc60db415483d905190c0600f821d01421a2c18584f507c2429a10dcb490416072c331821a81a74dfc9ed40c18182034c81542ed869e32f200ac34300290b6616e82e1059233da165c0492d3651340ab417b830605bc003409f82f6027a0b6c16d207d01e603c848d003d0b1e010931729c612bc98c42bf9692071c1664295a2a626b404d40d381c2034c84a4293869a09f2030c061003d0a4624583d5003d0a2602b948684ef121c8f1801e827f5afc00f407d80fa09dc09f427b83a2074a13bc663272904fe03e96830b9901f61e3875f04ee09ec1f893f72c1a04fc03e92a3063202d213dc767007e1acc04b42779dee0da213ac425003d098e03f88b8841308e465a87eb0fc503ce07e888b01e5077686185e720e107260ee81e7075e529c142805b28f603ac1558687057e453209bc23b074e09aa063d64303d5007e00f8daf026e2bcc063827a83871d1c0d8ca590ead06a6bc797a0826f031c0d48071067e0fac2b38f29073a04dc0d882e90e06206cb2341b18352172c672862e83530cfc04b86b303aa07243ad83eb2bae070c0638b9f03520ed40c28085143a3ae40d88387047e079c3688cb5041236020eac7670782542401f41a983aa06a2063c0c72fe20cfa063c01f1b5d03163819650803f007c19f85b10ade072c5cf40158e7a2dc2006c0c504ea1d9c359800d007e163c00a89ab2aee1aa4063957d04c654b42e582770dfe1d643ab871d2a8210c421b82890dde203c42480010c5e5afc14a97ed056a4e4cb2342898ece1acc006803f04ee55dc06388150dea0bb43b386b3001a00fc2c7889507120e14ad9801504ee1bfca96957d0eae10c413a826313561aa406382bb27264d74093964684ef1d9c359800d007e163c2e385630b96031c31f86390dd6163c13b40c584ea1d9c359800d007e5d4c27380c51de909dea4488950e2a0e244d742758ece1acc00693cd007d092639e8bad010a32ca04fc163000d005600a809f04921d9c359800d007e1aa427384e90521092638f8e1b0dd61d6204fc7670d6600342e5803e808b0dac692400d813e19c433284f7001a163c04f86eb0c7217bca5d8304801b31dc12485f10c72003400a80452f162122006c249013e167433c8677001a0052124c2d904ed027ead9809f2aee09d204fc2c70526031c04f974d2eea59ac1c383850712536416585dc813f0a2404f871d049213da165c6d305d9027e06382490de6522404f4289851256cc2c7855718ee10aa144c0c72b66225467f83890ca2158c21580c7112a0e241444249858e0a4cad980c70c7e1bc431c85dd18ee0bb4124839f0b1e519c32842c78e2a0c142ac877484930bb412486510ac610aa149d5b305b25f6413b80c70dea18e431f858f2912225438a83890bba0a2632882578ac6171a063c7670d66095c01f82d9018e18e437385f12fb209de20e8410818f1d9c3598257007e031c338866509ed031e3b386b304ae00fcad980c704eb075413b8880818f031c12b87670d6600fc37e875904ea31dc176427b838e2e7a12bc5cb018f1b84ad987670d660a2401f84e72aee13a406382570b1e386c13d871d086e205413a86e50dd20a4a144c27b0e3a09d437095b31c361b9437497d90512163c273957709d2031c21b825705270a4c14acc7506810a4ea9693fa84af0fec12b429180de0f5a144c6e92fb21b84ad9841a84f71b84ad987670d665d7ca448775007e09de2ab842a84eb1c7451742638e3e386c4aa97610a82172a12ac2fd07ce0a520ead569012d06c607e80708293079c0a441058b224f2c93a96a7008e06c2075c2ab03f60752027d3e7009e5202051d38d000d00fe0758255020a00fc00380a311c20942051c0072e9a072c13b403f820a03ac01f82632ad203ac082803f04c6028c004841a84c7028c20e807104c60004253807a84c7028c050821d083a0af41e080fd2fba3aec0f1c20b061e019c744826305220aac0f181dc84c708fc0db83b5051209ec12d8209aa5e1fa2051d67d06023b0a01fc0eb020a5d34b3f80930cee386c341887503ae00fc38580d50412160c05141d783ae072c149403f807e08241d88262826704cc0a541ef84ea072c0f7428d858e) (q (ReplayFast.packedGroup 6 0x2ac04482eb059a079c1df830900ce166c0d182e900de017c05b8fce81630574045c03f01120c2407e806705d60ba415e85cd07d6322c10183e301160afc0f380b109ca1bbc037805f200a3c849e881f114925be2058c3f322de036406681dd22de037c802408b8eb60dbc1668251047e02142c4830c8113022c65f80b101120bac17480f52fe20facb76939b2d5e0a5207ac089275502c6045808900ce4b9433185cc8113022403394a30115022604595d707d60da201fc6b3007e0f9cade82e900ce5d3404486b3007e0d8c1464089847a0984bf881bd0399019e175808901420b1439e80b100ce0d1c27690a280cf02c404482eb00ce03cc07a406782f602c4033808905d21acc0df803f06c609820dfc2e905d6022405082c50e7a019c05880fd037e190c15e85530e161d620dfc1bf04d6001c1b1883d0d8e08ea0bdc0b10d66075207ad3c1000d02c62e582c505d60224050873d00ce05ec17486f1016203d41618fb881eb3c8407a417b9e520ba4062406782f60bac16280890e7a028417480b100ce3c840f280f59f7e3f0413286f109d23f24110830f01ea3eea132cfc11f8a12747e586ed1f9209dc1108e711f75079617580672a0e516c306875880cf05ec058806705d60b14044873d01423ee413281e520e1099617493cd2d49079603382eb058a022439e80a102f602c47dc907b05d241749ba916f0dd21bc483b854720e62974110878120da5a4c83c417b81120da207ace711f85019e03380f50de2172a07ac2c500ce0224175873d016203d40f280a105864f3417496a505d60b14044873d0142003440787572d2608dc8318c790cc2073a07ac06705d60b14044873d01420ba42e586f1016e03d40559065045a418207ac06705d20b141758089279a172c37788150de209942c585c70ac202dc39e80a10eb21c2c391817b084e03d48318b2f039e0e845f242c39f7e08b47e4417b8876517c533817a84cb019c16282eb0112028439e93cd0b961bc462682750eb21df4849822d2139055e0e381bd165d02c69e6805e80cf0224435800705d603cc0338089afe20ba404480fd06662b040de8bf881130b140ab831d000e0c9417580f3058602ac039807b077e5fc417482bd0d660034bb38265007e022411d821504d607ec1b2870f219a468c9cc80b126f21a3483f919709464682044c0890aa60e3438587f12dbe1ee41a380e580be039218ec15702bb5fc41b94157afe20bac174950f063a59a4b99815d000e06f402e89b500f6055cae28c1b040e10a40fd8ff886671644199436d838e06f459642c5858a001c1b681c717550db6bf881bd187d0b16162836d063a0bac17483752a8a0e7479489ab07d620f438195d703e22eac6588d8b1c0a38346a58185076a0f6c387866686eb30fc1b6831d036e2eaa18ec59100e60c721b6c2e91a11063e1dd8612818f0fbc06340ff85ce043c07f418d831e06344754367aa5a15644d9951f0c2d0d7e2d694ad08e6067c29d427f878609fa12bc55b04ad0d660e081b717210d460e0834f85c2047a18fcc2b03962cba17fc2c919e503169e680c484db0ff4209826d00024a94a5188490ab2155c07982ff063d007e31a801e869b11a400f405f80be007a1a3c4d3003d0d1626f801e8687119c00f434188ca007a19fc463003d0c66230801e862b117c00f431388ba007a187c45b003d0c2e22c801e860b111400f43018886007a176ca0705d90b0ebf8814a85731b9c1e842a9a9d20e02136c3fd012501ce142807284331804189407d8d5201f20f6c26d03d903ee10c80fa84bb0edc12e42a1829e24c210ecaa9157a00d455f421ba8ba5ca403c41d78c02244a083c235279d03be42497d70321004e00995f719fa03bc39f95c12a5a172c1dc89b300ae50dc98a874f2aca4f34443401392e2251c54b81d701de251c009841e81df03bc4a38107083e43042cd80410382074400384150295041e07789470b66107c0868a9707f2041c020416d82da482a0f7c6ad09f6292a0d0d5a12c2d03be2d9873f0e8225c40d0875701b607bc2e1819f0a1603ba0f7c73f0eae0de406d838b09dd068615c8385071e0de467e873f2de606843ab41d7928e01020afc84919fe064208fcb97036e30c2088c1cb03822f2459640af83a20ea2018c031288e1d6405784890522138c74640afa66a1d5a018c64301b6511c51a80310e9a008c088835f0e9a01c40119303288e02bc331811e815f1d34a23815f0776575cbc0861307d209c403680b701721afc33f81f907a606dc1c186591c7a02bc5b4415fa606511c08fc8ff120d044632086430e9a28d406d815502221d1c1a886b1023e08d4331839d07ad047e1f380e9023e0eeca8b832f2c4609c496484cf017215c49fa411182aa04443318159142a162c9ee847b14190556bf889b52b8a0562088c1231006162c28f4031946a511c06d86410c861d4c195803107d24b24ade80a102aa16c433189ab1e520e7403889e30d16539415381232f36405c18a849f022206e40f38cd506ca0eac83c878120ed055651a803107d256f496480a10ea6511c31e864301d2055403892e904364e4c964868b07d2575cade8111043a1afa0aaca3500620fa4ade815f03de4d2451a80312592190c1f495bd02be07bc09186a90d1649f43a985ad0656000c9c9815503ae1e341bb93070ada) (ReplayFast.packedGroup 6 0x53480b41cd8d7208dc11785d52d21072e39e8cb1010a2eaa0e4c1bd000d02eea909325000602ecbb841c58482265c15840bb85fa02ec375862307be043cb1589ed1349002693d80088267595c15041138836010408940f39ce2083a02cc059026500ce2c885b10065028e25780390a265602020c5fb0082028cbf880f304f5028e2fd97f1038a49e40514041afe201020e2d7f1082a00220e0c1c703a22e3a0dfc58d286106c630e86452a46009c08b41a5829206dc08541a38cb237320cac3132491061e916903f062648fa070c0e123b9045e00e81172811061619881ee82f707a46e6815d8f3a38f20a5c14b20760d34915414b867e0c3c81a4149867a2d2432e8348826f1d1c98f41339056508c4ca41278e4e5ec2086c5570ab206c2072c00701ca074c4c7813681cb074c0728567026d03960e9813701ca2ac41de9509259204ca072c9ab161a04d45418b0b0cb6039474f87950219039609a8a83010a2c2c44f82db0f7e3ca40538007024e0d140724137826a1512099c15922a60fac2d893c2824f025c2c685b125f904962578512821b2c3c0e987c5000d038680f831323b103568f291d9061e4772065c385280903060038683001a496c00380350d06003417a403583a601c4003977500fa1a0c0f9800d018200d416f80cb22a21d0448781431512007c10e966f03f634140f38aca806b356c01a8ab68197001cbba807d0d0607cc00682df22a2032c55d81e715ad032e16f890d0f3a08b410991f1232a188c51a864481832bbc5568acd017b0b540f391508127024c058c03f00e1024e27484e5016201040e880070126043413640b189d2010427480d4802f19a400b40998b5a4b8201ec0c5007a031404c8007131e02c204cc1d1038e17ec5c840458132011406580bd007b00f418d80a2813302f42e58303007a090404c80e1152d026605e80c1158a172c1838098818302f42e5803d06060af40608871203903061208307000603049bd827907921042071d0bb0a5243aa058c2dd05c22bba022c0450162038c003806101d640a2071c0b1024a0c6c01e409981ba038c8134045816201141ff8133024e0b8416482d315de2afc556809903c24db2099c0b1000e049e1ff836b1aed011616e83cd15b20112075c0b100dd038615e8af0817b03ac64680b1279a02f2065c4e9017902c606280b10196035c07e92bd20c502c60758c8d0326031407087cd01d632340c980c5024e139c05841278b9603aa070c0eb191a064c070802900d627fc092c9d7017903c687490eb061e43c2070c0cb01d632340c98fd701c203c487684e713fe0494874834d062643c498990ea824b538444885d5261e43c419f90ea81e3038415e80f105b243b409290e9069a0c4c87890eb25ce0cc415a81172a45049612084b914de27fc1c29700823f00a4b234101a156426c18790a081eb000403d40a9823e070405440f38126528c07940df86b20c7a04dc2470482026a045c08b1b890316047810101ea037c09280c51e51049616e80df059233c2047c0f502020af403880df18ea0e7406e82dd011e0bfa084c321024d040606f8c8d05b103f606e80fb81ae3f1a07bc58b09f655b4131857281eb0af4038830301bf037c15e8071017903c616e82e105a6327206fc0df01d70af403882dd0081037e22b80d701ba0fd42d895450256036446881af2aee26140c893cd0b960b746bb8dcf0e62037c3a5930305a21a7c675944481bf42bc014905081b30af403880cd85ba0b4c64b40bd85ba0b846e540b186a20d3c17180a983962cda047c9d7279a0aa481a808b84ea36e2044c5ad263101ce61287951845019e89792070a52486a02ac1bd026900fe03389d700ce0bac15e80fd007e0224184808b016201541bf823f00e6069478980cd044e036411d813706ca07ec404880d0ffe1f9c3d98239042a016c20c805e80e703f402a823f05d6082c17582e900ce0224058807301150156058808b0112019c17582e900aa0334039808b00aa03341b440558162022c01f80890612019c17582e9015201cc02a83f3294e57340f894f709ca1c0c02f81331fbd015617580fd007e022404580b1017a0c2417482bd00aa082c047870b2dbe017c06f81c9010a5ff40f140dfa00207ec1bd4055a8f60154103408f87660dec1ed866680e703f4039807b0612166ca3c810112be05141df81a30296060404780ab2d4a431205ec187029502a6058808906120bac17497f1107a02a40c280eb0d0e3bac06893d11d1502a60458f13007e02241d9875b01fa0bac054823b01b20f6c17b95c9074d02a6bf880b1007e02241d9875b01fa0ba415e80a901d60aac1ed82f706ca54bcbe087e10fd21fd411c8cb5017a1a62054c06705d20faca3f97f1016200fc04483b30eb603f415e808504b61fa43f8952f0f961e2414b859301520be42db804f0dee1b8c4b996390a0902a6175806701120c2401f83b301fa1d6c15e80b1010a096c3f4952f0fe21f2c3c482970a4616240ca82d70fda1f943f9808b061a204c0ff82fb06220974329865f0cae03ec2e9805f041207f407b80a903ba401206cc72f01e23b540e240cd85d20d8a058c2eb02920222045c0670116166ca3c82eb01160efc044830900ce166c0d197f101fa0ba405882cf0156033432181090bf204947ec40cd81fa022cbf880b1059e)))) (q (q (ReplayFast.packedGroup 6 0x21e188945d042e021c2009249063f0c7c91e408783fe0c44a2e80b101ea08745c88db9010e06640804349830e01e40c0805725590d1e0c1802f2c8d0436a11810c86230c440a0822f05b602c406f431184720c440c04345841209ea193c4cd03fd0ba617480f4857f037c07a93b482b7056415f815a85e34e0c57542b9838e07445c841f9853e0ae20b4c1ad035e0fd4381407f817201fc0b4418585e20c9c19940a7845e061204ec345039e24e452e8795017203d40fc926a80d300a412b80a7057a120404e947b024e01a21a2d7d7068907e60fc869302f10d164e48c4c80e704bc039434385ea23dc179407b80f62f421a0c007043a340219ac05f20950a9e35f82a70d95028e05181d683d307a419a433f89f603b2074c0e923bd0c4e115820329d10596b9b816480471824302802314ae1a2a0e2d3e3038906d692383132471065691e819520a5051e0a38bc282bb1e8c0ae4149821606d40a4433da3ca407c19f91dc842f085c903433383fa4792185c1c703a22d62119c22503f6288a112d331086e153c21c85d510fe0a420c3c187044a40d4185903a801308cc0ff84ef0406019c17a800906490c4e189904c81c70bd400480de80cf0ccc11981ff117e187c17582c9043e188c30e831705fe4af418c868325925dbc0c880e302fa0cac03340e38092193c035406781c6019c52d81cf14ba24e43ca821306b90cce11988bf0c46060c1958906865f06dc0fc4325859a037a191d45f03050c66177861307d24afa10fc6230c3e46fc18c9051043e486a18cc61f243607fc31191bf042645e4563806d21ea02fc857430d81ea037a119c6f103fd08960c38319068648aa10cc2030421085e909830f23fd025604a81fe83c3080c13541bfa2ea08b490b41478d262d7a04ac26b040613ba025c095009607fa093c2ef04de29a2056c5dd0d3602b204ac22f0092013418385590421012e025802b02fa02540938537240d049e3ab941505d50256025802b02fa025429b94150ead0256016916b00ca26dc04a8471042608948c5812905d5025601680d32489012e0358477090202549229207009608848d5404b80d6051c903818d26065a44a3d85d50096034e116916a8097012c9038f8701a6516c0fb83c304660b843aa91dd06460a7204ac06b090211dc04a8127240d025604a806a824f46ac1109244812b025433e40d3845e08ac0fd84fb14ca299c18181e100d5012e117804b03f62994a56404b805e012c30782ab01a5012e10c89f1005e049c8b69159042e01ac0259460824f06fc093821788fa07fa093c42313e2049c017806b0096085c8cc41bf843227c4017822d061a01ac02581be861b08b410c822f13e2018c23e830d033e051c50481bf842646b2048cf2129ce02440df425f84be009c52042018f5a1f7c100431d845e156c10741d3863a074a18fc30f24c10c763d187951b85009e2ff80270ea50c6e3058758862b0c6c916922b062a48d218dc31b247e0c3c926431b86160d049224097844a08cc8b8407780ee025a188c367012d047608e8096837f06fc04b41b18362025a004c009012d00ce0198096822f045c04b430d86be025a184c333012d0c1e30b80968607521404b40898112025a04cc099012d03de07b809685ff28ac04b40318062025a0bac175012d0bee4da809682ab055404b4135826a025a008c011012d0be64eb809685ef201404b425784ae025a175c3b9012d0ba62e7809685c70e9404b4105820a025a069c0d3012d067e0cf809681b7036c04b42e1aaca025a0a1c143012d04ae09580968327064c04b42df9356025a16dc56f012d0b5e4878096803b007404b42d592a2025a169c98d012d0b46aa98096859f20a404b42cd9e1a025a165c741012d0b264e18096858b258404b42c39362025a15fc9bb012d0af651a80968573273404b42ad8ace025a011c023012d0aae156809685433ca404b42979dea025a14ac39d012d0a3640a809684f74f6c04b4279aa1a025a13bd50f012d09b6a0f809684d754b404b4265ab82025a131d525012d0986aac809684bb3ccc04b425baa8a025a12cd463012d09469e58096847f4dfc04b423da6de025a11dd29d012d08e69e680968463151c04b422f8b5a025a115c58b012d089e2d88096843b139c04b421589c6025a108c5c7012d083e2e180968417164404b42098b1e025a101c58d012d07fe2e5809683fb47641a6901e83f74f7404b41f38c424f8c19a82b483e3025c2c6861d06b507a62ea843c83cf55f404b41e5812e15942ae85c683c74b9c9d141df838e052200cc019012d0776af78096827f122409f41d5a4ee025a005d279012e4b24004800b2772001a098c259119e39ea07cc1d522a204c407c41d5842208c40ef4131842608ac80641138e765e6a074d01f0632477204bc097022501ce0988073067501560ee85912a5a01540ee81e505ca078c09a95332bde00fc0ea97f101d101560ee81e300a903a605c80b703f205ac07482cb2099079601f876c83c70ccc0ee41e182ee5cea0eac1d5012f02c404b41dd807e025a0eac05d066604d203fc1bd03f101de03f807725d9074e6e0879d1c4504cea84947106ad049e904821923f5047630d83e7073a0eec39382fd2a2e1c24093811d0bc61d64197874513ba3dc4a5e81330d624b242b882b927e905360e683170c7a) (ReplayFast.packedGroup 6 0x3ec01492d100360254a2e80f5257a00bc04d80f101ae03b418f924a8137019c18d402f80b603ec968801b012a5174033807101ea0b94bfe80fd005e10cca71860b295a0d1ca38910f11e25262014c10d00360254033810528ba080c07d80f500b6027416692bd01fa03c4014972b0eae189404d80d701da49aa04dc3e901360aea04ec095005e10f444884af01d60bfc04a8071005e51c403380fb00b64af404e82e50eae189418c409d812a4af4283801b01ea016c05c809d021e035c0df410f8172035c87d410d80ce04141018095003603ec16692bd288a084465f810d0ac21ae453381ab026601240bb870d06062244259410d87220e24205406780e2025400d8479004e019ca57410580b613ba07ec0f1017e040207dc0710036025407a805b04620b2465781e7100e2ea4a32812904060ef4277805b0d16019417794a711aa069411b40c9834a42b204ac0c9012a006c19140eb8406538c058894881bb293c3ac4095812a016c03880270306060401880090c89035e19780d6819b0a6c9924095812a11d40ff40958c42006c22981808037016c04a8175019a0b84789805b01ba0784025844104ca07fc03882fb281a03ac00d868b031e529c0d2814c803703740758065009611041358559060e04ec1438f1305c209940bb814503fe016c0f08071281a1d5c3a1969104ae004c17d83bd25921a2420580b701020e3c0938de9065a4c9c05b805b029a006c076888301f60f3c6ad40fb8d921adc87d40ed94ba073c3ca893881d7016c04a40dd83c206040c1805b03fe00c427740d7828e2efa066c07103fe016c27783170193060c0188180816302c41158ed112164a5c23e820e8163242c08a8346815f02bc5e180b1036e315a058c0b1052a38a2058c0af178606dc62b866305be0fac17f840b1abe38f470783bd2a52331a057c52701ea010409a81bd18ad023e11c800d043602ba008c239001a016c0fd8011000e089419380af016201bc04740b1801a016c989941529ba0592057c239001a016c0378186815b00340ff407d80fa048a049c2ad27ce0a0c057408585aa0642041c68b03be42b2028c3e724fd00ae277800d81260874006805b00c2001a006c00d008202c200bc105005614942168258801b024c02d806f002e00fc05886f7043a414c056805107da0bb43cc800d007b00f439e8085176901460568093002e1bbc19a803f00b608740038051262e40d425181c080a3005c17380930de20874041870327464f8c028813f13ea4cb2041c0170dde02b404183cb04da02c2056c0170dd2413473b803f0dde02c4113818b00b608740038fc713fe0284137826705ce09cc9c08fd7015a081c1d1947c815b404c147830a807b1cf465d401780e2016c10e8007012602b400b93e31522262c01e90cf0615005e049805b043a005c058822704c6032409f833d29d203f2056c0170162089c02d821d0126098c05680cd019328fc2a780c8819b01c400b80ad0162089c131826b043a024c09f833d20a60c4c1548fc708060fb2056c26b012604340f280b1044e062c10e809300b6096414187af14262c1c38180f70a7a03b404f403d8162089c04994ff2d5a50da00bc0b1044e01c410e80930422095c1159331007a0334175861f0dd608740498e6b0162089c31f80ad002d0336058809329ba534412c401780b601bc28080e1002e31d201ec093043a02c4113821104564cc4038805b2e5201bc01e80e08193035406b810081771f3425680a0815b08bc10e80931cd607cc31f86390a0202b2058c0b10176016c10e93b7000d02ee02d821d039100d601a8260811f01e41198290806b07fc101806f0d22037401a82f50d063404030808f0d6e02ec19a9051096212dc19880eb027d023e03080c90662412201ac0dd00de023c01a8340811f023c25b810e811f033436286b7011e0cd2066c69100c20334198801d20a21e046ee82dd06e2406a066d021019a04fa06ec06f0d7a03ec58580dd021e052c0fe80cd85b2011406683ef0389043e03084b9203e03fe16c8293019903ee30a806f1616037419a864709320bcc17a8285049a17d434b887881d74f8caa085350a66284c098857307260d0a06ec691096e037404782d9008a03341f79797038a0814748813e81bb1a4417a89810d02032419885552a8204fa064c69105e60b44030804320a102ee3c086910e5e007458786b30d86018405d806f09de40fa05ec6910e5e00743c0805b1c7602ee6e787a3040638f403e868326fa357c17a80bd198d023e199845501c1022e0e98e0a810f182c11f94c91cce4fcc263949680b708e40ff8087043a016c78e81d70305016e0ff80870b8a022c02d831103fe021c37886e50dd603d410e80c901420374120825b07ea276a045c08b00b60c440ff80870dca1bac07a821d0332031406692bd01fd022e058808a80b707fc043825700b61bc437286eb011e0324058808b01d631d42fe827d021e18e405d8113002d022e0ff80870de208748f791d1080203ec283808b23b103ee18880f501be0a546e240c980b60c440ff80872e521bc407d80e0811f0c440ff80872e521bc407a821d0332038404780b7019103767a080a104820a2c1278a5480b707fc18880870de25ca402d80dd01c1021e188808706471d5c3ac9541064604fa043c1ff043a1d64043802f2ae9)) (q (ReplayFast.packedGroup 6 0x18c202dc01b00b60bcc05e40b18036016c063813905e60b640d340918002183c790804b00f2085431e803e80f3012c16b80910096085400c80010c1e4fcc00d805b05b200bc148803b017201e2048c0011e4209a430793f300da5d3c101804b042a008400d8019018e02c4b8096cb2e0a0adc3948045012102c600080212e9e3c84063860f27e6012c10a801b003202c403b829081630fdc1c9800100425d3c79080c70076080c02582150036006423f804501222684529409184f6212450881a680db012c21780011e425d3c01d860f0406085411e802100324d7405b81eb048202c41488417017e024405992bb019201b406582af00f318f403c40cb85d205fc08482531cbe3ad473140c98482080c263827f0ae20a8c1909664817f012c10a80011e4202c400c82910c7a19ba058c2030096085411e80b700020084790974f26ba07ac00d80632e1e4c442638e6700ef0114017404b8002006403b93f10162006c02d804b027e180c0d8932f0c8a02fc07080d92f2e011205fc009027d02f616c802e80ef000403b80b1ae9e02c4a7140778002016c00c804b017a01dc09f8603265e191400482b4817b0064000805b036204fc03bc02d0102591a025c01b00b60bcc16c802f01c1000600d80010096078407a807708e2096c06f40778096000400d805b040602f401782d901b2090405f8215031a11fc11e8077056a032c15881f1071e24aa03bc077250902fe02d81b1056a0acc1fa92bc817b012c000801903fe08540578009080d02be10a8203015e0b3495e40af80b608540d8801b05ea02041a1811f0795017e15a83ef05660e5c12392bb06c1012e025800100b60854198805f20a2016c0008215003202bc0d881b5003602f40ca40af842a016c30086450c46002407c4001803200040578291097204fa057c0010036080c0f0808101ea047c10a80ae8003078407a80010036085410180af847a037a04bc0bf042d000600c80af01020d1c07e8217062a4af404b84cd000201fc05fc0bf045a08848a2830f228502fe8b88213236d02be1488215027e12dc05f80af0036016c07140bf827e006c02d80aa815f4e8c09f8291096e085400d805b00fe02ae07f833c80ff006c02d81f905e5016611380de807f080c2ee866f09b5007e101849124e606ec17b4019857a4f8c00f80592952006400d9015007e02ac11881e1089e262c226950b01ca000c15085d503ea4b2403f40ab8032007c9f18059295240541019437000600fc0f392d112da02e203cc5dd130207d200cc059003e00649f194a9202a01e4055800d05ea09c41378a4903c2113caa0844d2a16003c00187550baa07dc0d9832b030253349b640ab80f20034044c2f305b20cca02cc01f27c60784a2e93a2803f0784b94401980325ca411780aa803302fc00f8627015e016404480190406131c18e93fa803327c400c849727c63afc9fd822f0406067c2b940898c1e538c9f984c480b34fec11789f127c6016473e82c680b317dc257800d286e000c9fd89f127c63afc044843d00264b4200fc9f127c64e8c06484af017e0084155860f00765d3c0fa89810bba18ac00f822f0112283c651401f896e00344f882031316542c0af80cf00360a8402c80e500c241247fe801f0675033e4c584b9023600349f182f306860fd4058936c819302fc06480cf0c1e4fcc16740cf93e24f8c9d140c993e24f8c73393a2817f27c49f19014815f181c47340ab852e3d32045c485030d008e0ff8023001a383470587a31b71008e7068023001a382c3ca8e0e809f0eec1f382fd0e8e5e2c09b81a112dd008e00d800701160db400982cb0462006c003808b001a0ab4150804f1236454cbc797a90996050c964802303be5d14153408b801a02ac0ee808a815701040068309000e382c16d805503ba0efc0aa95c505f6103409683e9058603b41d680b721790276017809b015e027405540afa5ce4fe497840ab805e407a04ec2232319026e0178633067a0a4410a80dc805f0c9c000c001013606340318065005207948e891e5005e04e4528822d06aa4544502875506a60ca4a64402f80022944017809b00ca006c0b0947b02560afa017c01b03260204b3c802e8137026c0f080f50406006c192409b820a477a000c01b00b6000442481e1064e477c24084ee8003025404083470002006c06f809523b24744040801b00b60b7c04d850904ea1d348f782cd1daa080c045409b803647bc14a84011b89025624081fe8097080c11e804a810305dc014404b85d200ba014c029009601a6113828280cf0b44351875902860b2c27995970e4a0732025c01b008f0c2406f402f8036037a014c02f003600a4186402f84b2011c12d947b0036016c17981ff02fa503c24087590656033a014c04b04d61104535401b83fe01c400d809501ea016c07d802918ee0a341e082df04ae00bc7cb8de908160e441f480b70102184c341826100c6026c06b806900ce24dc5dd406780ce02ba04dc10311b501a60bc8bf880cf019c605824b1835019e05581b725062e12014c0710036025407a805b0052019410a8067077a0bbc09581cb01421a2c0644067812a00a400d80fb00e203d402d86132a123ae417280b9016e035c04d80ed00ce01a4913409b817243ca033c0b901da02fc85b402f870e5b12014c10504060b3402d8067020a) (q (ReplayFast.packedGroup 6 0x26004803500aa010a004c011002e000402f80c5005e0204018964700fe0d1c016800b0012006c0ff80af005500460c18001018a058400b801903ca017401d800d025600e409f8011009500660c18029027a096c00b8019007200dc09f93e90371006602a82d3000200a4062830902560034028803d0185005e00b8019006b010400082b88033005c0de8001276d005e00b80010032011c019c001276900660208057266a00640038031006a4bcc31e87568033015400082d32a160504178401780aa02b40008029002e4db40c58169035a06bc141806100a60e5400382d3006a10b498980490111005e02a80ad00520004105820f03ca00cc93c82d3003201949da81ad0506005ca68818480cb06f49db806180aa02b49a3809302d500ce02a820b041e00ac003847508de07440de8c2b006606b414181d5011a067405a405f818a0194017812b0019017602a8007005600c411d82250691014681280d12121013e80f80d1211500d602a8034807f0154108403d91de066c0c140359316542c0d64031828200a200dc0ad1d2100560568e38802302b4523400d815a0bca000c05504c60154018875900220b4c00082db00360034b9b8e8d065650440f1813e801b00540b780350002006c006944328560a82006c0310eb20034392801b002200d40138239002a0ab41f296a3007a221c11880ec801b0154006801b00220b4c16d913f006a009c01886ff0472005400086b90776198c204839b28865a8c177828107ca1a14076803da17642e40b390e2801b006c01688710542015416d801b001900d60188759002a05bc01a860d0062005400080350baa5a440b8403587d2009c01895d70d7100c60088015006202540b7403180aa004400a82db003600c4b9b9411064e00d423a816c806b01540088031055a00fc169806d002a006c16d97372822036c31e8001041a247401a80372726017402a80152d3a0ab400882d304720b6c08c80ed259200f47e3403f80aa00440368031002a006c16d973728225a7411c80db055a00040c880731ffa004401884eb0029009e02a82d48023009c02a82db052e0042013c261003f015410c401580aa006c021400180aa006c00087470eae1d4c0138015000e00fc1698297009e070c0f787010e59005602a80010e8e1d5c01387530a4e0cdc16d801b07fa02b400a804f00de1914311861d0c420144162821f024614ac2f981730ece1e042e8866b0581005602a80010e8e1d5c00a8153015a009c3a9815107ce0b2c16d82d3006218f40a7805f0476083c1a2819f0abe026400f94151e9a1cb43fb85f30e924b4c01180f3017608a202fc0010e8e1d5c23a82ea803f0eeca8b80cd13290056056853f05c611d412f400187ce005403089ed0002007c056805e803f015400a8061003e0b6c00d80a113fe4b2412a88890352058a02fd76f00aa0054030801f05b601ac036868b00be0524856405f80be2b6a036c05505b6006cbeb807c80bf064401e805e80d7015400a8061003e0b6c1f282d503221a2c01e90ad021604bc835403d8e7a008a00ac055003e0f9c16582db00360a8417f829505be198c20580ad010a0f5c1de85e701060bb401e80150e7a09240cb8e0a80c3007c035816f00360182035c055003608d416d8107023a4d2202cc26300ab01ac02c805500e101ae1178059003e071c0de8227165d018e0568e3a80b308bc03180f500b100a6014818080c7018c11393b880c7089c9da405f825e44ea008c2390022017c0474061ae8a15a202fd3310efa1d62024c7032f5203dc0f440438432001a01fc01b018100ee113818b01c20cf405180e8806b0cfc1834025815a372a00fc01b01c900660c484b904f209441e28125048900360ab8544801704fc10b800b010201ba005c3150016212406a800d0032448492283050602007c18a800b027e035400682f3012e5cac14f80fc803f48d4012813f15ee00b48db82f305ea4fc403581db050a09bc0788049020201d489b80e70672080200cc01901a604fc01684a0803304fc037830f027e591c016822d22cd002e09f801b00dd000615e80010076002c178800b00760ae2005c03f003e006401a813f097212dc17c803b001602aa01ac03f00820be401d801f000200641018331036200d405380ef0016010c311805f05b2069c0708159046a12e42578eff129203e202fc2b500be1a3c02281a6806b0be401d803524f20bd201ac2f9003e00fc020803b0002006401a8043836219147488601066a06d407086bb277500d60d88043036a00d40ca40438c460aac07c403f85f2010401d803f00170bcc00582f4807f007c00c829105f2022c30086450c4606c4198803b01d2011402f82d880770af4101826b015a000407280610076007c00c833103620b2482882ff007e3a443118043209a414c36286c30f02407c81f84bd1f8e018c59282351ee2241a031c19100f61a0c41a4043a09a010c829403f866a413482986b7008500ee00f800100320a4409f84b904ee0bfc0f0815701c9008605682f4803f00040ff821500dd000600c8001009608540108483003e2672010c04b042a000400c860f00765d3c790806d048601e401f809105220204031818d11d624bca89805b0042269c31282b5010e158c16940219e425d3c1e1805b00424aa400d81e1109202c403b82a5053a) (ReplayFast.packedGroup 4 0x1f80030002082400a80248007001400180130a4e0a2499a801c8007000416580450026149c002834b0056036c00f8003028600348f2912d013a10a4003400380020b2c02280130a4e0014978802b01b61754979804d000600348c74003800a004c29385d525e60134978802b01b639f400080050026149c2ea942525e6013400f8003061227fcb47802107ee003c01692f10056036c16581ed2745000e00f80130a4e1754979804d0006003c02c81dd0242027a002c02b000a0024005801f03ba0b2c009852700d2056cbbd978f00024e1c022804e8017036c062977b0015002600281dd004e002400f80230056036c0008059005e006c01481a28017026c8f2400580b200ac06d801f001604fc00b80a507f2006421f80050021005e0ff802b01b6002c09f82ab000202dc7ec825d002d002e02d800b0056000402f942e8057007c01581fe802b005400440178012073c14c87a3002d00560ae8014804b00246e681d90049004e0138031000221240098033002b005400440338002009200ac0630f320052018c00100122124009817a805f02b4033402d815a045a014c0ad0221006e05680a8803302b4a044017815a24e2008c055278500260008009008e002e00093b90065)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33031 : (runProg 6 (evenMask 217) (s33031,get4 s33031 0) p33031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h72 h80 h84 h92 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33031 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z6793,(R u1 Z18 1)⟩,⟨Z962,Z4556,(R Z7692 u92 92),Z962⟩,⟨(R u16 Z1625 16),Z5231,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2551 113),Z5785,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3824,Z6963,Z244⟩,⟨Z1146,Z4912,Z1146,Z1146⟩,⟨Z1863,Z5433,Z1863,Z1863⟩,⟨Z2779,Z6016,Z2779,Z2779⟩⟩,⟨⟨Z486,Z4147,(R Z7177 u92 92),Z486⟩,⟨(R u93 Z1287 93),Z5022,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5546,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6386,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4356,Z7557,(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1478 29),Z5128,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2335 45),(R (R Z5664 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3216,(R Z6568 u128 128),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z6823,(R u1 Z39 1)⟩,⟨(R u20 Z998 20),Z4616,(R (R Z7722 u92 92) u128 128),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5254,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z5813,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3878,(R (R Z7002 u44 44) u108 108),(R Z297 u72 72)⟩,⟨Z1181,Z4932,Z1181,Z1181⟩,⟨Z1940,Z5463,Z1940,Z1940⟩,⟨Z2822,(R (R Z6074 u44 44) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z507,Z4175,(R (R Z7272 u44 44) u108 108),Z507⟩,⟨Z1341,Z5056,Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z5580,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2985 124),Z6434,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4426,(R Z7583 u92 92),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),Z5151,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z5698,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3278,(R (R Z6634 u44 44) u108 108),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,Z6857,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z4648 u39 39) u103 103),Z7770,(R u93 Z1070 93)⟩,⟨Z1765,Z5278,Z1765,Z1765⟩,⟨(R u124 Z2668 124),Z5842,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z356 8),Z4066,Z7083,(R u8 Z356 8)⟩,⟨Z1203,(R (R Z4971 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1971,(R (R Z5483 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2847,Z6124,Z2847,Z2847⟩⟩,⟨⟨Z545,Z4211,(R Z7490 u92 92),Z545⟩,⟨Z1380,Z5090,Z1380,Z1380⟩,⟨(R Z2240 u108 108),Z5611,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3032 124),Z6478,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4483 u39 39) u103 103),(R (R (R Z7617 u44 44) u108 108) u128 128),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1530 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2456 u44 44),Z5723,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3397,Z6721,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3758,(R Z6890 u92 92),(R u20 Z161 20)⟩,⟨Z1119,Z4696,(R (R (R Z7822 u44 44) u108 108) u128 128),Z1119⟩,⟨Z1825,Z5297,Z1825,Z1825⟩,⟨Z2754,Z5980,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z372 8),Z4104,(R Z7120 u92 92),(R u8 Z372 8)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z4997,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u8 Z2050 8),Z5516,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2869,Z6244,Z2869,Z2869⟩⟩,⟨⟨Z565,Z4240,(R Z7518 u92 92),Z565⟩,⟨Z1412,Z5108,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z5633,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6536,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4523 u39 39) u103 103),Z7662,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5211,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3508,(R Z6747 u128 128),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z6801,(R u65 Z22 65)⟩,⟨(R Z984 u84 84),Z4582,(R Z7699 u92 92),(R Z984 u84 84)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5238,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3830,Z6974,(R u8 Z263 8)⟩,⟨Z1155,Z4917,Z1155,Z1155⟩,⟨(R Z1868 u108 108),Z5441,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2783,Z6047,Z2783,Z2783⟩⟩,⟨⟨Z492,Z4155,Z7212,Z492⟩,⟨Z1307,(R (R Z5031 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2156,(R (R Z5551 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2942,(R Z6406 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4378,(R Z7567 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5136,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z5670,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z6580,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R (R Z6832 u44 44) u92 92) u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z1002 20),(R (R Z4627 u39 39) u103 103),Z7733,(R u20 Z1002 20)⟩,⟨Z1730,Z5259,Z1730,Z1730⟩,⟨(R u113 Z2614 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3882,(R Z7015 u128 128),(R u8 Z303 8)⟩,⟨Z1186,Z4952,Z1186,Z1186⟩,⟨Z1947,Z5468,Z1947,Z1947⟩,⟨Z2835,Z6082,Z2835,Z2835⟩⟩,⟨⟨Z511,Z4184,(R (R Z7313 u44 44) u108 108),Z511⟩,⟨Z1351,Z5061,Z1351,Z1351⟩,⟨Z2209,Z5593,Z2209,Z2209⟩,⟨Z2990,(R Z6450 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z750,(R (R Z4439 u39 39) u103 103),Z7594,Z750⟩,⟨(R u29 Z1502 29),Z5156,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z5704,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3287 u60 60),(R (R Z6648 u44 44) u108 108),(R Z3287 u60 60),(R Z3287 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R (R Z6863 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z4659,(R (R (R Z7781 u44 44) u108 108) u128 128),(R u93 Z1083 93)⟩,⟨Z1801,Z5283,Z1801,Z1801⟩,⟨(R u113 Z2708 113),Z5859,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4075,(R Z7094 u128 128),(R u8 Z360 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z4978,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1975,Z5489,Z1975,Z1975⟩,⟨Z2851,Z6136,Z2851,Z2851⟩⟩,⟨⟨Z550,Z4219,Z7495,Z550⟩,⟨Z1384,(R (R Z5094 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u45 Z2301 45),Z5616,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,(R Z6496 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z790 16),Z4494,(R Z7626 u128 128),(R u16 Z790 16)⟩,⟨(R u93 Z1534 93),Z5174,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5727 u39 39) u103 103),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3455,Z6725,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3762,Z6897,(R Z189 u72 72)⟩,⟨Z1127,Z4708,(R (R (R Z7826 u44 44) u108 108) u128 128),Z1127⟩,⟨Z1834,Z5303,Z1834,Z1834⟩,⟨Z2764,(R Z5988 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4119,(R (R Z7130 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1236,Z5002,Z1236,Z1236⟩,⟨Z2073,Z5525,Z2073,Z2073⟩,⟨Z2876,Z6260,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z570 16),Z4250,Z7528,(R u16 Z570 16)⟩,⟨(R u20 Z1418 20),Z5113,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2322 109),Z5642,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3169,Z6540,Z3169,Z3169⟩⟩,⟨⟨Z908,Z4531,(R (R Z7669 u44 44) u108 108),Z908⟩,⟨(R u93 Z1581 93),Z5217,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z5760,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3527,(R Z6753 u92 92),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,Z6810,(R u65 Z26 65)⟩,⟨(R u20 Z990 20),(R (R Z4591 u39 39) u103 103),(R (R Z7711 u92 92) u128 128),(R u20 Z990 20)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5243,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨Z2574,Z5796,Z2574,Z2574⟩⟩,⟨⟨Z283,Z3861,(R Z6981 u128 128),Z283⟩,⟨Z1169,Z4923,Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5449,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z6054,Z2787,Z2787⟩⟩,⟨⟨Z499,(R (R Z4160 u39 39) u103 103),(R (R Z7231 u44 44) u108 108),Z499⟩,⟨Z1317,Z5038,Z1317,Z1317⟩,⟨Z2161,(R (R Z5560 u39 39) u103 103),Z2161,Z2161⟩,⟨(R Z2969 u60 60),Z6416,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4392 u39 39) u103 103),Z7573,Z671⟩,⟨(R u93 Z1490 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z5676,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3261 u128 128),(R Z6600 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R (R Z6838 u92 92) u128 128),(R u65 Z66 65)⟩,⟨(R u20 Z1006 20),(R (R Z4634 u39 39) u103 103),Z7743,(R u20 Z1006 20)⟩,⟨Z1754,Z5264,Z1754,Z1754⟩,⟨Z2626,(R (R Z5827 u39 39) u103 103),Z2626,Z2626⟩⟩,⟨⟨(R Z347 u72 72),Z3886,(R (R (R Z7021 u44 44) u108 108) u128 128),(R Z347 u72 72)⟩,⟨Z1195,(R (R Z4958 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1953,(R (R Z5473 u39 39) u103 103),Z1953,Z1953⟩,⟨(R Z2839 u103 103),Z6094,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z522,Z4196,(R Z7349 u92 92),Z522⟩,⟨(R Z1356 u92 92),Z5066,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2213 u44 44),(R (R Z5600 u39 39) u103 103),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3018,Z6460,Z3018,Z3018⟩⟩,⟨⟨(R Z774 u80 80),Z4448,(R (R Z7605 u44 44) u108 108),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z5160,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z5710,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3325,Z6656,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R (R Z6867 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1102,Z4671,(R (R Z7799 u44 44) u108 108),Z1102⟩,⟨(R Z1814 u103 103),(R (R Z5287 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2731,Z5871,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4086,Z7101,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u20 Z1212 20),(R (R Z4983 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2042,Z5498,Z2042,Z2042⟩,⟨Z2855,Z6146,Z2855,Z2855⟩⟩,⟨⟨Z557,(R (R Z4224 u39 39) u103 103),(R (R Z7505 u44 44) u108 108),Z557⟩,⟨Z1402,Z5098,Z1402,Z1402⟩,⟨(R u45 Z2306 45),Z5620,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R (R Z6508 u44 44) u92 92) u108 108),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4510,(R (R (R Z7636 u44 44) u92 92) u108 108),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z5733,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,Z6735,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3774,(R Z6948 u92 92),(R (R Z193 u72 72) u84 84)⟩,⟨Z1134,Z4732,Z1134,Z1134⟩,⟨Z1847,Z5309,Z1847,Z1847⟩,⟨Z2771,Z5998,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R (R Z7152 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R Z1251 u72 72),Z5010,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5534 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2885,Z6354,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z577 16),Z4316,(R (R Z7546 u44 44) u108 108),(R u16 Z577 16)⟩,⟨(R u20 Z1430 20),Z5118,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2326 109),Z5649,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3182,Z6546,Z3182,Z3182⟩⟩,⟨⟨(R Z930 u84 84),Z4538,(R Z7677 u128 128),(R Z930 u84 84)⟩,⟨(R u93 Z1591 93),Z5223,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3533,(R (R Z6757 u44 44) u108 108),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3594,(R Z6817 u128 128),(R u65 Z30 65)⟩,⟨(R u20 Z994 20),Z4603,(R (R (R Z7715 u44 44) u92 92) u108 108),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5249,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z5806,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3874,Z6993,Z293⟩,⟨Z1173,Z4928,Z1173,Z1173⟩,⟨Z1924,Z5457,Z1924,Z1924⟩,⟨Z2815,Z6062,Z2815,Z2815⟩⟩,⟨⟨Z503,Z4168,Z7249,Z503⟩,⟨Z1328,Z5049,Z1328,Z1328⟩,⟨Z2182,(R (R Z5565 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z6426,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z715,Z4414,(R Z7579 u92 92),Z715⟩,⟨(R u93 Z1494 93),Z5146,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3268,Z6610,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z6848,(R u65 Z70 65)⟩,⟨(R u20 Z1010 20),(R (R Z4643 u39 39) u103 103),(R (R Z7750 u44 44) u108 108),(R u20 Z1010 20)⟩,⟨Z1760,Z5272,Z1760,Z1760⟩,⟨(R u124 Z2659 124),(R (R Z5833 u39 39) u103 103),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4052,(R (R Z7046 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1199,Z4964,Z1199,Z1199⟩,⟨Z1963,Z5477,Z1963,Z1963⟩,⟨Z2843,Z6114,Z2843,Z2843⟩⟩,⟨⟨Z541,Z4204,(R (R Z7379 u44 44) u108 108),Z541⟩,⟨Z1368,Z5071,Z1368,Z1368⟩,⟨(R Z2236 u108 108),Z5606,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3028 124),Z6470,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4466,(R (R Z7613 u44 44) u108 108),(R u16 Z780 16)⟩,⟨(R u29 Z1510 29),(R (R Z5165 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2433 u103 103),(R (R Z5717 u39 39) u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3337,Z6717,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z6875,(R u65 Z130 65)⟩,⟨Z1114,Z4687,(R Z7811 u128 128),Z1114⟩,⟨Z1819,Z5292,Z1819,Z1819⟩,⟨Z2748,Z5974,Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z4092 u39 39) u103 103),(R Z7107 u92 92),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1216,Z4991,Z1216,Z1216⟩,⟨(R u8 Z2046 8),Z5504,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2864,Z6154,Z2864,Z2864⟩⟩,⟨⟨Z561,Z4234,(R Z7513 u92 92),Z561⟩,⟨(R Z1408 u92 92),Z5104,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R Z6518 u92 92),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4518,(R (R Z7645 u44 44) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5188,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z5746,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z6742,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3810,Z6957,(R u65 Z226 65)⟩,⟨Z1142,Z4908,Z1142,Z1142⟩,⟨Z1854,(R (R Z5423 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2775,Z6006,Z2775,Z2775⟩⟩,⟨⟨Z471,Z4136,Z7158,Z471⟩,⟨(R u29 Z1260 29),Z5017,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),Z5540,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2890 u128 128),Z6362,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4338 u39 39) u103 103),(R (R Z7550 u44 44) u108 108),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1471 29),Z5123,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),Z5658,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u128 128),Z6556,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z934,Z4548,(R Z7687 u128 128),Z934⟩,⟨(R u93 Z1595 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z5779,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,Z6766,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3568,Z6794,(R u65 Z19 65)⟩,⟨Z979,(R (R Z4560 u39 39) u103 103),(R Z7694 u92 92),Z979⟩,⟨(R u16 Z1626 16),Z5233,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2552 113),Z5788,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3826,Z6965,Z247⟩,⟨Z1147,(R (R Z4913 u39 39) u103 103),Z1147,Z1147⟩,⟨(R Z1865 u108 108),Z5434,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2780,Z6030,Z2780,Z2780⟩⟩,⟨⟨Z488,Z4148,(R Z7204 u92 92),Z488⟩,⟨(R u93 Z1292 93),Z5024,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5547,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z6402,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4363,Z7558,(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1483 29),Z5129,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),Z5665,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3233,(R (R Z6573 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z6824,(R u1 Z42 1)⟩,⟨(R u20 Z999 20),Z4618,(R Z7723 u92 92),(R u20 Z999 20)⟩,⟨Z1712,Z5256,Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z5816,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3879,(R (R Z7009 u44 44) u108 108),Z298⟩,⟨Z1182,Z4933,Z1182,Z1182⟩,⟨Z1943,Z5464,Z1943,Z1943⟩,⟨Z2828,(R (R Z6076 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z508,Z4176,(R (R Z7274 u44 44) u108 108),Z508⟩,⟨Z1342,Z5058,Z1342,Z1342⟩,⟨Z2187,Z5582,Z2187,Z2187⟩,⟨(R u124 Z2986 124),Z6436,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z722,Z4427,(R Z7585 u92 92),Z722⟩,⟨(R u93 Z1499 93),Z5152,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),Z5700,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3279,(R (R Z6636 u44 44) u108 108),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,Z6858,(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z4651,Z7771,(R u93 Z1076 93)⟩,⟨Z1773,Z5279,Z1773,Z1773⟩,⟨(R u124 Z2671 124),Z5849,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u8 Z357 8),Z4070,(R Z7084 u92 92),(R u8 Z357 8)⟩,⟨(R u8 Z1204 8),Z4974,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1972,(R (R Z5484 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2848,(R Z6126 u92 92),Z2848,Z2848⟩⟩,⟨⟨Z546,Z4212,Z7491,Z546⟩,⟨Z1381,Z5091,Z1381,Z1381⟩,⟨Z2241,Z5612,Z2241,Z2241⟩,⟨(R u124 Z3033 124),Z6480,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4488,Z7618,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1531 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5724,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3451,Z6722,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z176,Z3759,(R (R Z6894 u44 44) u108 108),Z176⟩,⟨Z1121,Z4702,(R (R Z7823 u44 44) u108 108),Z1121⟩,⟨Z1828,Z5299,Z1828,Z1828⟩,⟨Z2757,Z5982,Z2757,Z2757⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4106,(R (R (R Z7121 u44 44) u92 92) u108 108),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u8 Z1221 8),Z4998,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2067,Z5521,Z2067,Z2067⟩,⟨Z2870,Z6248,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z566 16),Z4246,(R Z7520 u92 92),(R u16 Z566 16)⟩,⟨Z1414,Z5109,Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z5634,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6537,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4524 u39 39) u103 103),(R Z7666 u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5213,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z5756,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3509,Z6750,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z6805 u128 128),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),Z4584,(R (R (R Z7705 u44 44) u92 92) u108 108),(R Z985 u84 84)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R Z5239 u39 39) u103 103),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2556 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3847,(R (R Z6975 u44 44) u108 108),Z267⟩,⟨Z1158,Z4919,Z1158,Z1158⟩,⟨(R Z1869 u108 108),Z5443,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2784,Z6049,Z2784,Z2784⟩⟩,⟨⟨Z496,Z4156,(R (R Z7220 u44 44) u108 108),Z496⟩,⟨Z1309,(R (R Z5032 u39 39) u103 103),Z1309,Z1309⟩,⟨(R Z2157 u44 44),Z5553,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,(R Z6408 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4388,Z7569,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5137,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3258 u128 128),Z6584,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z6833 u92 92),(R u65 Z63 65)⟩,⟨(R u20 Z1003 20),(R (R Z4630 u39 39) u103 103),(R (R Z7734 u44 44) u108 108),(R u20 Z1003 20)⟩,⟨Z1735,(R (R Z5260 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3883,(R (R Z7016 u44 44) u108 108),(R u8 Z308 8)⟩,⟨Z1190,Z4954,Z1190,Z1190⟩,⟨Z1948,Z5469,Z1948,Z1948⟩,⟨(R Z2836 u103 103),Z6084,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z512,Z4186,(R Z7331 u128 128),Z512⟩,⟨Z1353,Z5062,Z1353,Z1353⟩,⟨(R Z2210 u44 44),Z5594,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2991,(R Z6452 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4440 u39 39) u103 103),(R (R Z7598 u44 44) u108 108),(R Z771 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),Z5707,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,(R (R (R Z6650 u44 44) u108 108) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R (R Z6864 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1091,Z4666,(R Z7793 u128 128),Z1091⟩,⟨Z1811,Z5284,Z1811,Z1811⟩,⟨(R u113 Z2714 113),Z5864,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4078,Z7095,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1209 8),Z4979,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1976,Z5490,Z1976,Z1976⟩,⟨Z2852,Z6138,Z2852,Z2852⟩⟩,⟨⟨Z551,Z4220,Z7496,Z551⟩,⟨Z1385,Z5095,Z1385,Z1385⟩,⟨(R u45 Z2302 45),(R (R Z5617 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,(R Z6500 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4496,(R Z7629 u128 128),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1535 93),Z5176,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z5728 u39 39) u103 103),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3456,Z6726,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3763,(R (R Z6925 u44 44) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z1131,Z4716,(R (R (R Z7829 u44 44) u108 108) u128 128),Z1131⟩,⟨Z1837,Z5305,Z1837,Z1837⟩,⟨Z2768,Z5990,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z4122,(R (R Z7138 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1242,(R (R Z5004 u39 39) u103 103),Z1242,Z1242⟩,⟨(R Z2077 u103 103),Z5526,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2878,Z6349,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z571 16),Z4251,(R (R Z7532 u44 44) u108 108),(R u16 Z571 16)⟩,⟨(R u20 Z1421 20),Z5114,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2323 109),Z5643,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3179,(R (R Z6541 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨Z926,Z4533,(R (R Z7670 u44 44) u108 108),Z926⟩,⟨(R u93 Z1582 93),Z5218,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,Z6754,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R (R Z6811 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u20 Z991 20),(R (R Z4592 u39 39) u103 103),(R (R (R Z7712 u44 44) u92 92) u108 108),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5245,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z5797,Z2575,Z2575⟩⟩,⟨⟨Z290,Z3866,(R Z6982 u92 92),Z290⟩,⟨Z1170,Z4924,Z1170,Z1170⟩,⟨(R u109 Z1906 109),Z5454,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2796,Z6056,Z2796,Z2796⟩⟩,⟨⟨Z500,Z4162,Z7233,Z500⟩,⟨Z1321,Z5040,Z1321,Z1321⟩,⟨Z2171,(R (R Z5561 u39 39) u103 103),Z2171,Z2171⟩,⟨(R Z2972 u60 60),Z6418,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4402,Z7575,(R u16 Z682 16)⟩,⟨(R u93 Z1491 93),Z5141,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z5679,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,(R (R Z6601 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,Z6840,(R u65 Z67 65)⟩,⟨(R u20 Z1007 20),(R (R Z4635 u39 39) u103 103),(R Z7747 u128 128),(R u20 Z1007 20)⟩,⟨Z1755,Z5266,Z1755,Z1755⟩,⟨Z2628,(R (R Z5828 u39 39) u103 103),Z2628,Z2628⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3889,Z7022,(R (R Z348 u72 72) u103 103)⟩,⟨Z1196,Z4959,Z1196,Z1196⟩,⟨Z1957,Z5474,Z1957,Z1957⟩,⟨Z2840,Z6096,Z2840,Z2840⟩⟩,⟨⟨Z530,Z4198,(R (R Z7363 u44 44) u108 108),Z530⟩,⟨(R Z1357 u92 92),Z5067,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2229,Z5601,Z2229,Z2229⟩,⟨(R Z3022 u60 60),Z6462,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z776,Z4451,Z7606,Z776⟩,⟨(R u29 Z1507 29),Z5161,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z5712,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3327,(R Z6688 u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R (R (R Z6868 u44 44) u108 108) u128 128),(R u65 Z127 65)⟩,⟨Z1107,Z4672,(R (R Z7801 u44 44) u108 108),Z1107⟩,⟨Z1815,(R (R Z5288 u39 39) u103 103),Z1815,Z1815⟩,⟨Z2734,Z5954,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z365 8),Z4087,Z7102,(R u8 Z365 8)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z4986,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u8 Z2043 8),Z5499,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2856,Z6148,Z2856,Z2856⟩⟩,⟨⟨Z558,Z4227,Z7506,Z558⟩,⟨Z1403,Z5100,Z1403,Z1403⟩,⟨(R u45 Z2310 45),Z5621,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R Z6510 u92 92),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4511,(R Z7637 u92 92),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1554 29),Z5183,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z5734,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,Z6736,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z194,Z3793,Z6953,Z194⟩,⟨Z1135,Z4904,Z1135,Z1135⟩,⟨Z1848,Z5312,Z1848,Z1848⟩,⟨Z2772,Z6000,Z2772,Z2772⟩⟩,⟨⟨Z455,Z4131,(R (R Z7154 u44 44) u108 108),Z455⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5013 u39 39) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5535,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2887 u128 128),(R Z6357 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,Z4332,(R (R Z7547 u44 44) u108 108),Z579⟩,⟨(R u29 Z1468 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z5652,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z6548,Z3183,Z3183⟩⟩,⟨⟨(R Z931 u84 84),Z4539,Z7679,(R Z931 u84 84)⟩,⟨(R u93 Z1592 93),Z5224,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z5770,Z2522,Z2522⟩,⟨Z3536,Z6759,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R Z6818 u92 92),(R u65 Z31 65)⟩,⟨(R u20 Z995 20),Z4604,(R (R (R Z7716 u44 44) u92 92) u108 108),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5250 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z5807,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3875,(R (R Z6994 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1175,(R (R Z4929 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1930,Z5459,Z1930,Z1930⟩,⟨Z2817,Z6064,Z2817,Z2817⟩⟩,⟨⟨Z504,Z4170,Z7257,Z504⟩,⟨Z1329,Z5050,Z1329,Z1329⟩,⟨(R Z2183 u108 108),Z5567,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2979,Z6428,Z2979,Z2979⟩⟩,⟨⟨(R Z718 u80 80),Z4416,(R Z7580 u92 92),(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),Z5147,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3272,(R Z6628 u128 128),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R (R Z6849 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u20 Z1011 20),(R (R Z4644 u39 39) u103 103),(R (R Z7751 u44 44) u108 108),(R u20 Z1011 20)⟩,⟨Z1761,Z5275,Z1761,Z1761⟩,⟨Z2660,(R (R Z5834 u39 39) u103 103),Z2660,Z2660⟩⟩,⟨⟨(R Z352 u103 103),Z4054,(R (R Z7061 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1200,Z4965,Z1200,Z1200⟩,⟨Z1964,Z5479,Z1964,Z1964⟩,⟨Z2844,Z6118,Z2844,Z2844⟩⟩,⟨⟨Z542,Z4206,(R (R (R Z7382 u44 44) u108 108) u128 128),Z542⟩,⟨Z1370,Z5072,Z1370,Z1370⟩,⟨(R Z2237 u108 108),Z5607,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3029 124),Z6472,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4468,(R (R Z7614 u44 44) u108 108),(R u16 Z781 16)⟩,⟨(R u93 Z1527 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z5718,Z2435,Z2435⟩,⟨Z3339,Z6718,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3738,(R Z6877 u128 128),Z141⟩,⟨Z1116,Z4688,(R Z7814 u128 128),Z1116⟩,⟨Z1821,Z5293,Z1821,Z1821⟩,⟨Z2749,Z5976,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z369 8),Z4094,Z7110,(R u8 Z369 8)⟩,⟨(R u8 Z1217 8),Z4992,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2047,Z5505,Z2047,Z2047⟩,⟨Z2865,Z6156,Z2865,Z2865⟩⟩,⟨⟨Z562,Z4236,(R (R (R Z7515 u44 44) u92 92) u108 108),Z562⟩,⟨(R Z1409 u92 92),Z5105,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6520 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4519,Z7647,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5192,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z5748,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,Z6743,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3813,(R Z6958 u128 128),(R u65 Z227 65)⟩,⟨Z1143,Z4909,Z1143,Z1143⟩,⟨Z1856,Z5426,Z1856,Z1856⟩,⟨Z2776,Z6008,Z2776,Z2776⟩⟩,⟨⟨Z475,Z4138,Z7159,Z475⟩,⟨(R u29 Z1261 29),Z5019,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),Z5541,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u128 128),(R (R Z6374 u44 44) u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4340 u39 39) u103 103),(R (R (R Z7551 u44 44) u108 108) u128 128),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5125,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z5659,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u128 128),Z6560,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 Z941 20),Z4550,(R Z7688 u92 92),(R u20 Z941 20)⟩,⟨Z1604,Z5228,Z1604,Z1604⟩,⟨(R u49 Z2528 49),Z5781,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3542,(R Z6768 u92 92),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z6795 u92 92),(R u65 Z20 65)⟩,⟨Z980,Z4562,(R (R Z7696 u92 92) u128 128),Z980⟩,⟨Z1628,Z5234,Z1628,Z1628⟩,⟨(R u113 Z2553 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3827,Z6966,(R u8 Z261 8)⟩,⟨Z1148,Z4914,Z1148,Z1148⟩,⟨(R Z1866 u108 108),Z5438,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2781,Z6032,Z2781,Z2781⟩⟩,⟨⟨Z489,Z4150,(R (R Z7208 u44 44) u108 108),Z489⟩,⟨(R u93 Z1293 93),(R (R Z5029 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5549,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6404,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4364,(R Z7560 u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z5667,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3234,(R (R Z6574 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z6828 u128 128),(R u1 Z44 1)⟩,⟨(R u20 Z1000 20),Z4620,(R (R Z7726 u92 92) u128 128),(R u20 Z1000 20)⟩,⟨Z1723,Z5257,Z1723,Z1723⟩,⟨(R u113 Z2612 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3880,Z7010,(R Z299 u72 72)⟩,⟨Z1183,Z4935,Z1183,Z1183⟩,⟨Z1945,(R (R Z5465 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2831,Z6078,Z2831,Z2831⟩⟩,⟨⟨Z509,Z4182,(R (R Z7275 u44 44) u108 108),Z509⟩,⟨Z1343,Z5059,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z5587,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2987 124),Z6444,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z724,Z4435,(R (R Z7587 u92 92) u128 128),Z724⟩,⟨Z1500,Z5153,Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z5701,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3280,(R (R Z6640 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,Z6860,(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z4652,(R (R Z7776 u44 44) u108 108),(R u93 Z1077 93)⟩,⟨Z1774,Z5280,Z1774,Z1774⟩,⟨(R Z2677 u84 84),Z5852,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4071,(R (R Z7088 u44 44) u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1205,Z4975,Z1205,Z1205⟩,⟨Z1973,(R (R Z5486 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2849,(R Z6128 u92 92),Z2849,Z2849⟩⟩,⟨⟨Z547,Z4215,Z7492,Z547⟩,⟨Z1382,Z5092,Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z5613,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3034 124),Z6488,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4491,(R Z7622 u128 128),(R u16 Z787 16)⟩,⟨(R u93 Z1532 93),Z5172,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5725 u39 39) u103 103),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3452,Z6723,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z182,Z3760,Z6895,Z182⟩,⟨Z1122,Z4703,(R (R Z7824 u44 44) u108 108),Z1122⟩,⟨Z1830,Z5301,Z1830,Z1830⟩,⟨Z2762,Z5984,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z376 8),Z4114,(R Z7122 u92 92),(R u8 Z376 8)⟩,⟨Z1229,Z5000,Z1229,Z1229⟩,⟨Z2068,Z5522,Z2068,Z2068⟩,⟨Z2872,(R Z6252 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z567,Z4247,(R (R Z7521 u92 92) u128 128),Z567⟩,⟨(R u20 Z1415 20),Z5110,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2320 109),Z5638,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6538,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,Z4526,(R (R Z7667 u44 44) u108 108),Z883⟩,⟨(R u29 Z1569 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z5757,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3510,Z6751,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,Z6806,(R u65 Z24 65)⟩,⟨(R Z986 u84 84),Z4588,(R Z7706 u92 92),(R Z986 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5241,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z3853,Z6976,Z281⟩,⟨Z1161,Z4920,Z1161,Z1161⟩,⟨(R Z1870 u108 108),Z5444,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2785,Z6050,Z2785,Z2785⟩⟩,⟨⟨Z497,(R (R Z4158 u39 39) u103 103),Z7224,Z497⟩,⟨Z1310,(R (R Z5034 u39 39) u103 103),Z1310,Z1310⟩,⟨(R Z2158 u44 44),Z5554,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2952,Z6410,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4390 u39 39) u103 103),(R (R Z7571 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5138,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z5674,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3259 u128 128),Z6588,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z6834 u92 92),(R u65 Z64 65)⟩,⟨(R u20 Z1004 20),(R (R Z4631 u39 39) u103 103),(R (R Z7741 u44 44) u108 108),(R u20 Z1004 20)⟩,⟨Z1737,Z5261,Z1737,Z1737⟩,⟨(R u113 Z2616 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z3884,(R (R Z7017 u44 44) u108 108),Z340⟩,⟨Z1193,Z4955,Z1193,Z1193⟩,⟨Z1950,Z5471,Z1950,Z1950⟩,⟨(R Z2837 u103 103),Z6086,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z518,Z4187,(R (R Z7336 u44 44) u108 108),Z518⟩,⟨(R Z1354 u92 92),Z5064,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2211 u44 44),Z5598,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2997,Z6454,Z2997,Z2997⟩⟩,⟨⟨(R Z772 u80 80),Z4442,Z7599,(R Z772 u80 80)⟩,⟨(R u29 Z1504 29),Z5158,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z5708,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,(R (R (R Z6652 u44 44) u108 108) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R (R Z6865 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1095,Z4667,(R (R Z7797 u44 44) u108 108),Z1095⟩,⟨(R Z1812 u103 103),(R (R Z5285 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2719 113),Z5865,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4079,(R Z7096 u92 92),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1210,Z4980,Z1210,Z1210⟩,⟨Z2030,Z5494,Z2030,Z2030⟩,⟨Z2853,(R (R Z6142 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z555,(R (R Z4222 u39 39) u103 103),(R Z7500 u128 128),Z555⟩,⟨Z1386,Z5096,Z1386,Z1386⟩,⟨(R u45 Z2303 45),Z5618,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),(R Z6502 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4500,(R Z7632 u128 128),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1536 93),Z5179,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z5730 u39 39) u103 103),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3458,Z6727,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3765,Z6946,(R Z191 u84 84)⟩,⟨Z1132,Z4720,(R (R (R Z7831 u44 44) u108 108) u128 128),Z1132⟩,⟨(R Z1840 u44 44),Z5306,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2769,Z5992,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),Z4123,(R (R Z7145 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5007,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5527,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2879,Z6350,Z2879,Z2879⟩⟩,⟨⟨Z573,Z4252,Z7533,Z573⟩,⟨(R u20 Z1424 20),Z5115,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2324 109),Z5646,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3180,(R (R Z6542 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z927,Z4534,(R (R Z7671 u44 44) u108 108),Z927⟩,⟨(R u93 Z1583 93),Z5220,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3530,Z6755,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z6812,(R u65 Z28 65)⟩,⟨(R u20 Z992 20),Z4595,(R (R (R Z7713 u44 44) u92 92) u108 108),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5246,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z5800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,Z3868,(R Z6984 u92 92),Z291⟩,⟨Z1171,Z4925,Z1171,Z1171⟩,⟨(R u109 Z1917 109),Z5455,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2805,(R Z6058 u92 92),Z2805,Z2805⟩⟩,⟨⟨Z501,Z4163,(R (R (R Z7241 u44 44) u92 92) u108 108),Z501⟩,⟨Z1322,Z5041,Z1322,Z1322⟩,⟨Z2172,(R (R Z5562 u39 39) u103 103),Z2172,Z2172⟩,⟨(R u124 Z2973 124),(R (R Z6422 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z696,Z4406,(R Z7577 u128 128),Z696⟩,⟨(R u93 Z1492 93),Z5143,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3266,(R (R Z6604 u44 44) u108 108),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R (R Z6841 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u20 Z1008 20),(R (R Z4636 u39 39) u103 103),(R (R Z7748 u44 44) u108 108),(R u20 Z1008 20)⟩,⟨Z1756,Z5267,Z1756,Z1756⟩,⟨(R u20 Z2647 20),(R (R Z5830 u39 39) u103 103),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4050,(R Z7030 u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1197,Z4961,Z1197,Z1197⟩,⟨Z1961,Z5475,Z1961,Z1961⟩,⟨Z2841,(R Z6098 u128 128),Z2841,Z2841⟩⟩,⟨⟨Z531,Z4200,(R (R Z7370 u44 44) u108 108),Z531⟩,⟨(R Z1359 u92 92),Z5068,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2232,Z5603,Z2232,Z2232⟩,⟨(R Z3024 u60 60),(R (R Z6466 u44 44) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),Z4456,(R Z7611 u128 128),(R u16 Z778 16)⟩,⟨(R u29 Z1508 29),Z5163,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z5713,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3333,(R Z6697 u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z6869,(R u65 Z128 65)⟩,⟨Z1108,Z4679,(R (R (R Z7802 u44 44) u108 108) u128 128),Z1108⟩,⟨(R Z1817 u103 103),(R (R Z5290 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2736,Z5956,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4090 u39 39) u103 103),Z7104,(R u8 Z366 8)⟩,⟨(R u20 Z1214 20),Z4987,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2044,Z5501,Z2044,Z2044⟩,⟨Z2858,Z6150,Z2858,Z2858⟩⟩,⟨⟨Z559,Z4228,Z7507,Z559⟩,⟨Z1406,Z5101,Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z5623,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6512 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4514,(R Z7638 u92 92),(R u16 Z796 16)⟩,⟨(R u29 Z1555 29),Z5185,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z5743,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,(R Z6737 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3794,Z6954,(R u1 Z195 1)⟩,⟨Z1137,Z4906,Z1137,Z1137⟩,⟨Z1850,Z5420,Z1850,Z1850⟩,⟨Z2773,(R (R Z6002 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨Z459,Z4132,(R (R Z7156 u44 44) u108 108),Z459⟩,⟨(R (R Z1253 u72 72) u84 84),Z5014,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2082 u72 72),Z5537,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2888 u128 128),(R Z6358 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u16 Z582 16),Z4334,(R (R Z7548 u44 44) u108 108),(R u16 Z582 16)⟩,⟨(R u29 Z1469 29),Z5121,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z5654,Z2329,Z2329⟩,⟨(R Z3205 u128 128),Z6550,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4546,(R Z7681 u128 128),(R Z932 u84 84)⟩,⟨(R u93 Z1593 93),Z5225,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z5772,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3538,Z6761,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,Z6821,(R u65 Z32 65)⟩,⟨(R u20 Z996 20),Z4608,(R (R (R (R Z7717 u44 44) u92 92) u108 108) u128 128),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5251,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z5809,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3876,Z6995,(R Z295 u72 72)⟩,⟨Z1179,Z4930,Z1179,Z1179⟩,⟨Z1936,Z5460,Z1936,Z1936⟩,⟨Z2818,Z6068,Z2818,Z2818⟩⟩,⟨⟨Z505,Z4172,(R (R Z7265 u44 44) u108 108),Z505⟩,⟨Z1330,Z5052,Z1330,Z1330⟩,⟨(R Z2184 u108 108),Z5577,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2983 124),Z6430,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4418,(R (R (R Z7581 u44 44) u92 92) u108 108),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5148,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),Z5688,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3273,(R (R Z6630 u44 44) u108 108),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z6855 u128 128),Z88⟩,⟨(R u20 Z1014 20),(R (R Z4646 u39 39) u103 103),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u20 Z1014 20)⟩,⟨Z1762,Z5276,Z1762,Z1762⟩,⟨(R u124 Z2662 124),(R (R Z5837 u39 39) u103 103),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z354 8),Z4055,Z7064,(R u8 Z354 8)⟩,⟨Z1201,Z4966,Z1201,Z1201⟩,⟨Z1966,Z5480,Z1966,Z1966⟩,⟨Z2845,Z6120,Z2845,Z2845⟩⟩,⟨⟨Z543,Z4207,(R Z7391 u128 128),Z543⟩,⟨Z1375,Z5088,Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z5608,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3030 124),Z6474,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4470,(R (R Z7615 u44 44) u108 108),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2451 16),Z5720,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3393,Z6719,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3739,Z6887,(R u20 (R u8 Z158 8) 20)⟩,⟨Z1117,Z4692,(R (R Z7818 u44 44) u108 108),Z1117⟩,⟨Z1822,Z5294,Z1822,Z1822⟩,⟨Z2750,Z5977,Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4095,(R (R Z7111 u44 44) u108 108),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R (R Z4994 u39 39) u103 103),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u8 Z2048 8),Z5508,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2866,Z6185,Z2866,Z2866⟩⟩,⟨⟨Z563,Z4238,(R Z7516 u92 92),Z563⟩,⟨(R Z1410 u92 92),Z5106,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6526 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4520,(R (R Z7653 u44 44) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5208,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z5749,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z6744,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3818,Z6959,(R u65 Z232 65)⟩,⟨Z1144,Z4910,Z1144,Z1144⟩,⟨Z1857,Z5427,Z1857,Z1857⟩,⟨Z2777,Z6010,Z2777,Z2777⟩⟩,⟨⟨Z476,Z4144,(R Z7166 u128 128),Z476⟩,⟨(R u93 Z1281 93),Z5020,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R (R Z5543 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2892 u128 128),Z6378,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4347,Z7552,(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1474 29),Z5126,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z5661,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z6564,Z3209,Z3209⟩⟩,⟨⟨(R u20 Z942 20),Z4551,(R Z7689 u92 92),(R u20 Z942 20)⟩,⟨Z1606,Z5229,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z5782,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3563,(R (R Z6772 u44 44) u108 108),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z6799 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z983 u84 84),Z4576,(R (R (R Z7698 u44 44) u92 92) u108 108),(R Z983 u84 84)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5236,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2554 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3829,(R Z6971 u92 92),(R u8 Z262 8)⟩,⟨Z1154,Z4916,Z1154,Z1154⟩,⟨Z1867,Z5439,Z1867,Z1867⟩,⟨Z2782,Z6046,Z2782,Z2782⟩⟩,⟨⟨Z491,Z4152,Z7210,Z491⟩,⟨Z1304,(R (R Z5030 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2136,Z5550,Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R Z6405 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4368,(R Z7565 u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5133,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z5668,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3235,(R (R Z6576 u44 44) u108 108),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z6831 u92 92),(R u1 Z45 1)⟩,⟨(R u20 Z1001 20),(R (R Z4623 u39 39) u103 103),(R (R Z7729 u92 92) u128 128),(R u20 Z1001 20)⟩,⟨Z1729,Z5258,Z1729,Z1729⟩,⟨(R u113 Z2613 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3881,Z7011,Z300⟩,⟨Z1184,Z4936,Z1184,Z1184⟩,⟨Z1946,Z5467,Z1946,Z1946⟩,⟨(R Z2834 u103 103),Z6080,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z510,Z4183,(R (R (R Z7277 u44 44) u108 108) u128 128),Z510⟩,⟨Z1350,Z5060,Z1350,Z1350⟩,⟨Z2189,Z5588,Z2189,Z2189⟩,⟨(R u124 Z2988 124),(R Z6448 u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4438 u39 39) u103 103),(R (R Z7590 u44 44) u108 108),(R u16 Z729 16)⟩,⟨(R u29 Z1501 29),Z5155,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z5703,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3284,(R (R Z6641 u44 44) u108 108),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R Z6862 u128 128),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z4655,(R (R Z7778 u44 44) u108 108),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5281,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),Z5855,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z359 8),Z4074,Z7089,(R u8 Z359 8)⟩,⟨(R u20 Z1206 20),Z4977,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1974,(R (R Z5487 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2850,Z6132,Z2850,Z2850⟩⟩,⟨⟨Z548,Z4218,(R (R Z7494 u44 44) u108 108),Z548⟩,⟨Z1383,Z5093,Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z5615,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3035 124),(R Z6492 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4493,Z7624,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1533 93),Z5173,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z5726 u39 39) u103 103),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3454,(R (R Z6724 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3761,Z6896,(R (R Z188 u72 72) u84 84)⟩,⟨Z1124,Z4704,(R (R Z7825 u44 44) u108 108),Z1124⟩,⟨Z1831,Z5302,Z1831,Z1831⟩,⟨Z2763,(R Z5986 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z4118,(R Z7124 u92 92),(R u1 Z408 1)⟩,⟨Z1231,Z5001,Z1231,Z1231⟩,⟨Z2070,(R (R Z5524 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2873,Z6256,Z2873,Z2873⟩⟩,⟨⟨Z568,Z4248,(R (R Z7524 u44 44) u108 108),Z568⟩,⟨Z1416,Z5111,Z1416,Z1416⟩,⟨(R u109 Z2321 109),Z5639,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z6539,Z3158,Z3158⟩⟩,⟨⟨(R u20 Z894 20),Z4527,(R (R Z7668 u44 44) u108 108),(R u20 Z894 20)⟩,⟨(R u93 Z1580 93),Z5216,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z5759,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,Z6752,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R Z6807 u92 92),(R u65 Z25 65)⟩,⟨Z988,(R (R Z4590 u39 39) u103 103),(R Z7708 u92 92),Z988⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z5242,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2558 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z3854,Z6977,Z282⟩,⟨Z1167,Z4922,Z1167,Z1167⟩,⟨(R u45 Z1879 45),Z5445,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2786,Z6052,Z2786,Z2786⟩⟩,⟨⟨Z498,(R (R Z4159 u39 39) u103 103),(R Z7227 u92 92),Z498⟩,⟨Z1311,(R (R Z5035 u39 39) u103 103),Z1311,Z1311⟩,⟨(R Z2159 u44 44),(R (R Z5559 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,Z6412,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4391 u39 39) u103 103),Z7572,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5139,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z5675,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3260 u128 128),Z6596,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z6835 u92 92),(R u65 Z65 65)⟩,⟨(R u20 Z1005 20),(R (R Z4632 u39 39) u103 103),Z7742,(R u20 Z1005 20)⟩,⟨Z1749,Z5263,Z1749,Z1749⟩,⟨(R u113 Z2617 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,Z3885,(R (R Z7020 u44 44) u108 108),Z343⟩,⟨Z1194,Z4956,Z1194,Z1194⟩,⟨Z1951,Z5472,Z1951,Z1951⟩,⟨(R Z2838 u103 103),Z6090,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z519,Z4188,(R (R (R Z7346 u44 44) u92 92) u108 108),Z519⟩,⟨(R Z1355 u92 92),(R (R Z5065 u39 39) u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2212 u44 44),Z5599,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,Z6456,Z2999,Z2999⟩⟩,⟨⟨(R Z773 u80 80),Z4447,(R Z7604 u128 128),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),Z5159,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,Z6654,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R (R Z6866 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1101,Z4668,(R (R Z7798 u44 44) u108 108),Z1101⟩,⟨(R Z1813 u103 103),(R (R Z5286 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2720 113),Z5868,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4082,(R (R Z7100 u44 44) u108 108),(R u8 Z363 8)⟩,⟨(R u8 Z1211 8),Z4981,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2041,Z5495,Z2041,Z2041⟩,⟨Z2854,(R (R Z6144 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z556,(R (R Z4223 u39 39) u103 103),(R Z7501 u92 92),Z556⟩,⟨Z1400,Z5097,Z1400,Z1400⟩,⟨(R u45 Z2305 45),Z5619,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6504 u92 92),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z793 16),Z4508,(R Z7635 u92 92),(R u16 Z793 16)⟩,⟨Z1552,Z5181,Z1552,Z1552⟩,⟨(R u49 Z2492 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,Z6734,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3773,Z6947,(R (R Z192 u72 72) u84 84)⟩,⟨Z1133,Z4731,(R Z7845 u128 128),Z1133⟩,⟨Z1845,Z5308,Z1845,Z1845⟩,⟨Z2770,Z5996,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z4124,Z7149,(R u65 Z446 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5008,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5531,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2882,Z6351,Z2882,Z2882⟩⟩,⟨⟨(R u16 Z576 16),Z4314,(R (R Z7539 u44 44) u108 108),(R u16 Z576 16)⟩,⟨(R u20 Z1427 20),Z5116,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2325 109),Z5648,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3181,(R (R Z6544 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z928,Z4536,(R (R (R Z7672 u44 44) u108 108) u128 128),Z928⟩,⟨(R u93 Z1590 93),Z5221,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,Z6756,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3593,Z6813,(R u65 Z29 65)⟩,⟨(R u20 Z993 20),Z4600,(R (R (R Z7714 u44 44) u92 92) u108 108),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5247,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z5803,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,Z3873,(R Z6988 u92 92),Z292⟩,⟨Z1172,Z4926,Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R (R Z5456 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2810 u39 39),(R Z6060 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z502,Z4167,Z7248,Z502⟩,⟨Z1323,Z5047,Z1323,Z1323⟩,⟨Z2180,(R (R Z5564 u39 39) u103 103),Z2180,Z2180⟩,⟨(R u124 Z2975 124),(R (R Z6424 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z714,Z4408,(R Z7578 u92 92),Z714⟩,⟨(R u93 Z1493 93),Z5144,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3267,Z6606,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z6845,(R u65 Z69 65)⟩,⟨(R u20 Z1009 20),(R (R Z4642 u39 39) u103 103),(R (R Z7749 u44 44) u108 108),(R u20 Z1009 20)⟩,⟨Z1759,(R (R Z5269 u39 39) u103 103),Z1759,Z1759⟩,⟨(R Z2649 u60 60),(R (R Z5831 u39 39) u103 103),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4051,(R Z7033 u128 128),(R (R Z350 u72 72) u103 103)⟩,⟨Z1198,Z4962,Z1198,Z1198⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨Z2842,Z6102,Z2842,Z2842⟩⟩,⟨⟨Z539,Z4203,(R (R Z7377 u44 44) u108 108),Z539⟩,⟨Z1360,Z5069,Z1360,Z1360⟩,⟨Z2235,Z5604,Z2235,Z2235⟩,⟨(R u124 Z3026 124),(R (R Z6468 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4463,(R (R Z7612 u44 44) u108 108),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1509 29),Z5164,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),Z5715,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3335,Z6713,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R Z6873 u128 128),(R u65 Z129 65)⟩,⟨Z1111,Z4680,Z7803,Z1111⟩,⟨Z1818,(R (R Z5291 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2743,Z5958,Z2743,Z2743⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z4091 u39 39) u103 103),(R Z7106 u128 128),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1215 8),Z4990,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2045 8),Z5502,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2859,Z6152,Z2859,Z2859⟩⟩,⟨⟨Z560,Z4231,(R Z7511 u128 128),Z560⟩,⟨(R Z1407 u92 92),Z5103,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R Z6516 u92 92),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4516,(R (R Z7642 u92 92) u128 128),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1556 29),Z5186,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z5745,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R (R Z6741 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,Z6955,(R u65 Z221 65)⟩,⟨Z1140,Z4907,Z1140,Z1140⟩,⟨Z1851,Z5421,Z1851,Z1851⟩,⟨Z2774,(R (R Z6004 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨Z465,Z4134,(R (R (R Z7157 u44 44) u108 108) u128 128),Z465⟩,⟨(R u29 Z1255 29),Z5015,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5538,Z2083,Z2083⟩,⟨Z2889,(R Z6359 u92 92),Z2889,Z2889⟩⟩,⟨⟨Z593,Z4336,(R (R Z7549 u44 44) u108 108),Z593⟩,⟨(R u29 Z1470 29),Z5122,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3206 u128 128),Z6552,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4547,(R Z7684 u128 128),(R Z933 u84 84)⟩,⟨(R u93 Z1594 93),Z5226,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z5777,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3539,(R Z6763 u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3614,(R (R Z6822 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z997 20),Z4615,(R Z7718 u92 92),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5253,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z5810,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3877,Z6996,(R Z296 u72 72)⟩,⟨Z1180,Z4931,Z1180,Z1180⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨Z2820,Z6070,Z2820,Z2820⟩⟩,⟨⟨Z506,Z4174,(R Z7271 u128 128),Z506⟩,⟨Z1332,Z5053,Z1332,Z1332⟩,⟨(R Z2185 u108 108),Z5579,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2984 124),Z6432,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4424,(R Z7582 u92 92),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z5689,Z2382,Z2382⟩,⟨Z3274,(R (R Z6632 u44 44) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R (R Z6856 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R (R Z4647 u39 39) u103 103),(R (R Z7769 u44 44) u108 108),(R u29 Z1044 29)⟩,⟨Z1763,(R (R Z5277 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u124 Z2665 124),Z5839,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4056,Z7082,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u20 Z1202 20),Z4968,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1969,(R (R Z5482 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2846,Z6122,Z2846,Z2846⟩⟩,⟨⟨Z544,Z4210,Z7489,Z544⟩,⟨Z1376,Z5089,Z1376,Z1376⟩,⟨(R Z2239 u108 108),(R (R Z5609 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3031 124),Z6476,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4479,(R (R Z7616 u44 44) u108 108),(R u16 Z784 16)⟩,⟨(R u93 Z1529 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u16 Z2455 16),Z5721,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3395,(R Z6720 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3756,Z6888,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1118,Z4694,(R (R Z7819 u44 44) u108 108),Z1118⟩,⟨Z1824,Z5296,Z1824,Z1824⟩,⟨Z2752,Z5978,Z2752,Z2752⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4102,Z7114,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u20 Z1219 20),Z4995,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u8 Z2049 8),(R (R Z5513 u39 39) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2867,(R (R Z6206 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z564,Z4239,(R Z7517 u92 92),Z564⟩,⟨(R Z1411 u92 92),(R (R Z5107 u39 39) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6530 u92 92) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4522 u39 39) u103 103),(R (R Z7660 u44 44) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5210,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z5752,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z6745,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3823,(R Z6960 u92 92),(R u65 Z233 65)⟩,⟨Z1145,Z4911,Z1145,Z1145⟩,⟨Z1860,Z5432,Z1860,Z1860⟩,⟨Z2778,Z6012,Z2778,Z2778⟩⟩,⟨⟨Z478,Z4146,(R Z7169 u128 128),Z478⟩,⟨(R u93 Z1286 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5545,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z6382,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4351,(R Z7556 u128 128),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1477 29),Z5127,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z5662,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z6566 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u20 Z943 20),Z4552,(R (R (R Z7690 u44 44) u92 92) u108 108),(R u20 Z943 20)⟩,⟨(R u16 Z1623 16),Z5230,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),Z5784,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,Z6775,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33031 ok33031)
