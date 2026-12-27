import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s36174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054703836) (lf 118758262374436) (lf 57349)) (node (lf 97318121808009) (lf 109964249595968) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 1116987273641721900) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 16845832368) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140924421) (lf 3457321) (lf 16510287990) (lf 1140924421)) (node (lf 105015240155303) (lf 136350381572192) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 9298239976024551850036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 78074452492296) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 112155286831120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 1117002666804510792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856946257) (lf 91268860657676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29140078370853) (lf 900827139132686376) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 112161460944936) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130522262853320712) (lf 2056403) (lf 2056403)) (node (lf 69826975162455) (lf 114359142055956) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1335443) (lf 1148555360443547838) (lf 130853024677926) (lf 1335443)) (node (lf 7181017131) (lf 139648916504640) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874249) (lf 11677466670) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 138004682702958) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3350935) (lf 118760544075846) (lf 9597722763)) (node (lf 132503030849709) (lf 1144050655733727352) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 12214599734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 972874285662797832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 3277175) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1135019264605519888) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1135019264605683788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919587504) (lf 9002983962463372509196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 125906229502117) (lf 11544059948) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 1144006672785342504) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1130511268005314572) (lf 8523604055) (lf 8523604055)) (node (lf 140204310421687) (lf 936849887629803542) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 13288996934) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 112163273048140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502109321) (lf 963865984212058158) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820840) (lf 1130538759688732742) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797121270329483268) (lf 3293511) (lf 130856380121176) (lf 9887797121270329483268)) (node (lf 16308936883) (lf 810742494416699408) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078722576) (lf 1144026463994478656) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104127393965) (lf 8560226073697495678984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877321) (lf 3506559) (lf 5972877321) (lf 5972877321)) (node (lf 136901614280873) (lf 6715389554328785485864) (lf 136901614280873) (lf 136901614280873)) (node (lf 8120967257) (lf 138554572243056) (lf 8120967257) (lf 8120967257)) (node (lf 8121131123) (lf 936845489046421518) (lf 8121131123) (lf 8121131123))) (node (node (lf 96218610196615) (lf 963865988708352046) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 819749694476828716) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581)) (node (lf 66528306077785) (lf 1044931881579905060) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 16376004724) (lf 2617434119)) (node (lf 8707709976289488486564) (lf 16643981379) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 900818887963639860) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 1130538761970434152) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1215997189164187654) (lf 3318163) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 99517816152213) (lf 98960341893136) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241853509) (lf 1135043453861691456) (lf 6241853509) (lf 6241853509)) (node (lf 13503584177088541540398) (lf 6051207673089068548108) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1564823) (lf 1597456) (lf 1564823) (lf 1564823)) (node (lf 94905178124558540946620442) (lf 9371765736944066543656) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 9298276037806919712880) (lf 761931) (lf 761931)) (node (lf 1135043461982863588) (lf 792723704303091732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 57727112241189) (lf 107214464090164) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 112161729380396) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130533258909286422) (lf 1876069) (lf 1876069)) (node (lf 9187586568371679461560) (lf 8781532974780047196196) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 127554355527716) (lf 1106053)) (node (lf 128105521225897) (lf 1335360) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120453641) (lf 9372062976718496792620) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 138004279984232) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605864921497911300) (lf 3522861) (lf 108864805060676) (lf 79791760605864921497911300)) (node (lf 131403519221903) (lf 138546787385411) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 1135007169977516086) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 792723703497785352) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 131948912050192) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 9372081006510169096264) (lf 135804250415315) (lf 135804250415315)) (node (lf 1657386792662138960) (lf 1098975075497836556) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88253503491431971867082756) (lf 11275624488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548469) (lf 9150503887250951602216) (lf 1548469) (lf 1548469)) (node (lf 794717) (lf 1130537656016338952) (lf 794717) (lf 794717)) (node (lf 113039213253971786519593046) (lf 828752501456273430) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 872488965) (lf 3187075) (lf 118759605272664) (lf 872488965)) (node (lf 11611234443) (lf 109962102308936) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 109962840309806) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 891820483057057819) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3473729) (lf 8560262142076933308496) (lf 13624270987)) (node (lf 1080961229026328744) (lf 1144052856904466556) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750395977) (lf 9150548930943806783542) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639757) (lf 972878683709308936) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838921751) (lf 3187075) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669463) (lf 16107044880) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 9372062994310682837068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085497268139327664) (lf 6051207674188580175886) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8412490009117514285188) (lf 107213927219244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800657) (lf 1130531059214909452) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310192311) (lf 118757322850326) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 13960085584) (lf 11074183301)) (node (lf 97318390292621) (lf 1135019269370642508) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 1144009971320225838) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205353373736) (lf 13959299099) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11610988677) (lf 3457357) (lf 11610988677) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 11543085072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16107839692) (lf 16643981376) (lf 16107839692) (lf 16107839692)) (node (lf 9298240007368015970476) (lf 9002983960264349253640) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 153937533648916) (lf 92369915805712) (lf 153937533648916) (lf 153937533648916)) (node (lf 136351858475176) (lf 783718698434543656) (lf 136351858475176) (lf 136351858475176)) (node (lf 66526963769417) (lf 139654889193596) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727597867061) (lf 972878684111962126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 127004935774343) (lf 107214061436974) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 9150404810258172526636) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130511268542185492) (lf 1876131) (lf 1876131)) (node (lf 136905775554777) (lf 1107982276363206692) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 13154844740) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 16912449603) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 12080382004) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 16846258284) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9346855575561) (lf 3473761) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 1116991671687872528) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852466197) (lf 918844281589432392) (lf 7852466197) (lf 7852466197)) (node (lf 132507192058031) (lf 828752500785184780) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1827007) (lf 6442999824) (lf 1827007) (lf 1827007)) (node (lf 2056381) (lf 1080956277062369320) (lf 2056381) (lf 2056381)) (node (lf 1007711) (lf 1130481580922486792) (lf 1007711) (lf 1007711)) (node (lf 1135041812513980596) (lf 7969732111551181389844) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1333122667058085896) (lf 100066497396790) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 98531217821732469624815622) (lf 9150503889449974857772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 96768030105636) (lf 7047258149) (lf 7047258149)) (node (lf 1024123) (lf 7969885242734605287460) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529086) (lf 1044931881714122790) (lf 1597573)) (node (lf 8560118009301034123428) (lf 6442999872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933703852101) (lf 9297969756748374245422) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 138005219508342) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 3424565) (lf 8560262135479863541828) (lf 109960357789828)) (node (lf 131403384938639) (lf 139651063988320) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301325) (lf 900819987475267638) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722662989) (lf 792724803009429512) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 918844280247222288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 136353133035596) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107185) (lf 972878683977744396) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88255274414894044026257412) (lf 107213658783784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2072765) (lf 131952670539816) (lf 2072765) (lf 2072765)) (node (lf 1024093) (lf 1130481581190922252) (lf 1024093) (lf 1024093)) (node (lf 136905775538359) (lf 8560027923010472411158) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 135252279689334) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1117002669690388552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 918829987938271278) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1130531062973005892) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582155) (lf 3178821) (lf 127557308317776) (lf 24740152582155)) (node (lf 1466419) (lf 900812289282998288) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 1144014369366736950) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 7969876220142187741192) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 131948912312336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 136353804124246) (lf 8120901719) (lf 8120901719)) (node (lf 16443662547) (lf 7231862345302922264590) (lf 16443662547) (lf 16443662547))) (node (node (lf 30239724216359) (lf 1135014320024813612) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028284) (lf 783720899605282860) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 16845471756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968232630) (lf 7305658340891777351716) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1105927) (lf 3162383) (lf 14496956504) (lf 1105927)) (node (lf 130303739125901) (lf 14362894422) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 9297978767246163886132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 1130533263338471512) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891447050372) (lf 3244369) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 1135001672419213328) (lf 64324987297813) (lf 64324987297813)) (node (lf 712787) (lf 1117010363385823296) (lf 712787) (lf 712787)) (node (lf 69826572574827) (lf 130851011411976) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220749) (lf 100066497314832) (lf 1220749) (lf 1220749)) (node (lf 499755) (lf 810740298346299432) (lf 499755) (lf 499755)) (node (lf 136903762043081) (lf 1144031961552781398) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566517) (lf 8560181040999756775438) (lf 8389566517) (lf 8389566517))) (node (node (lf 127005875298439) (lf 1144009973803499566) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 11543248940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1130533258775068692) (lf 1892515) (lf 1892515)) (node (lf 136905775325369) (lf 1044936279626416164) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 1062963873617641552) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 17047249022) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 139650057355316) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 1130538762775740532) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1224988445433233416) (lf 3162467) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 900819985864507408) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262711205908) (lf 13422559304) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1144046262788374758) (lf 8560027917512914272268) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 319523) (lf 138549404860432) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 7527172394363048755240) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 138000521560072) (lf 1827037) (lf 1827037)) (node (lf 66528440377431) (lf 101166882127892) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 92919941079177) (lf 100066497658934) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789314) (lf 11543511084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 1130511269750145062) (lf 7852564549) (lf 7852564549)) (node (lf 2056435) (lf 9076689887159191650340) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597575) (lf 140204310388959) (lf 114360350015526) (lf 1597575)) (node (lf 8560118009301034107016) (lf 136350381572160) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933166948361) (lf 819750796135940142) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 138001998348358) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3424567) (lf 7969930297422576746566) (lf 1138699)) (node (lf 8781505959783715651726) (lf 1135039058432458864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 112162400469046) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792429645) (lf 101166882029576) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 434197) (lf 3457393) (lf 434197) (lf 434197)) (node (lf 101717107957927) (lf 1144024264971190288) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 9150548943038434689100) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856689) (lf 108861046964236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99517145063557) (lf 819749701120606252) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523358271) (lf 9371909852132142661672) (lf 8523358271) (lf 8523358271)) (node (lf 2072797) (lf 138000521592844) (lf 2072797) (lf 2072797)) (node (lf 136905775440087) (lf 90170020102166) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1044942877501489220) (lf 4630814725)) (node (lf 59926403964941) (lf 13691543628) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013061) (lf 131953073193006) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 3162439) (lf 135253889826896) (lf 42334217707533)) (node (lf 7717969971) (lf 1080956277062172688) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192721) (lf 1144024264971190336) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057627309) (lf 7969885227341442498568) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782145159) (lf 3539325) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 1144046255204073488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 16643981408) (lf 66526426882121) (lf 66526426882121)) (node (lf 16309182643) (lf 8781388847497343172622) (lf 16309182643) (lf 16309182643))) (node (node (lf 88859811084653856798556166) (lf 819750800632234030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 98967589650476) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1130537656418992142) (lf 876645) (lf 876645)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764803079) (lf 3490065) (lf 1071986465498316908) (lf 4764803079)) (node (lf 130304007577741) (lf 1597536) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1116991671687970868) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 16846094424) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215980696489771014) (lf 3490135) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11363716799950764670996) (lf 95661806960656) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16309182611) (lf 138546787385408) (lf 16309182611) (lf 16309182611)) (node (lf 13503584177088541573222) (lf 792711609138135052) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1810573) (lf 112161125400592) (lf 1810573) (lf 1810573)) (node (lf 516139) (lf 819747497601056808) (lf 516139) (lf 516139)) (node (lf 136354006221000) (lf 1144046255204073568) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104933028069) (lf 8560262105793049591822) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8486322021408760414342) (lf 963869287243235380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 1135001672419377196) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990851) (lf 138001058545686) (lf 1990851) (lf 1990851)) (node (lf 136904835801273) (lf 7305793448880598712356) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 15570763880) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 131948912312355) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 1116991671688233012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 828739306377019400) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080250834952) (lf 3309923) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 1116992771199516688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 8855401035659521736776) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788341934) (lf 9076536751577721241612) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1368227) (lf 774711505823563816) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 8855337967672552390696) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 891787497707888648) (lf 1827027) (lf 1827027)) (node (lf 69827109511223) (lf 11812372500) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 101716168335497) (lf 1116992774085738550) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 139649520484396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1130533259983028262) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050675347516) (lf 8707836070477622345764) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 286725) (lf 1139548161054703804) (lf 8707908128071660404772) (lf 286725)) (node (lf 128104984289445) (lf 112161125400640) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 1135001672419639340) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 138001864065092) (lf 15906676901) (lf 15906676901))) (node (node (lf 2751602697) (lf 3391789) (lf 7674737355146901635140) (lf 2751602697)) (node (lf 97318524477583) (lf 136347495694403) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 12214337590) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 7674512142180183867400) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 524304) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 1144024264971386952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856913489) (lf 101166882062348) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139809902597) (lf 918826688060915747) (lf 29139809902597) (lf 29139809902597)) (node (lf 8389107765) (lf 7896125290236420390952) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1130531058946473992) (lf 2056395) (lf 2056395)) (node (lf 69826975162423) (lf 9002983966861419020308) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1597587) (lf 1148555359906676926) (lf 107764488994884) (lf 1597587)) (node (lf 3154468875) (lf 139646432993344) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745161) (lf 95663954591790) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 138005085356148) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3375425) (lf 127556637229126) (lf 11476770955)) (node (lf 132503030849705) (lf 1144050653250650179) (lf 132503030849705) (lf 132503030849705)) (node (lf 8707854107422429315212) (lf 131953610063926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 1044931879700856840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691175955) (lf 3424633) (lf 3691175955) (lf 3691175955)) (node (lf 135802505339063) (lf 1144026463994478608) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 1144026463994642508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8892402629997261095088) (lf 118756651761676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 125906229436549) (lf 963864889196724268) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564855) (lf 9372026945722454507560) (lf 1564855) (lf 1564855)) (node (lf 17114587351) (lf 1130512367516958732) (lf 17114587351) (lf 17114587351)) (node (lf 135805995245751) (lf 12349259798) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 1044949474571255888) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 1080976071694614604) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 1080959575597514798) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 16845946950) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988683) (lf 3342663) (lf 134154915053656) (lf 11610988683)) (node (lf 12282388627) (lf 819749693805658128) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 14362001472) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 9002947931467330224136) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5972860937) (lf 3539327) (lf 5972860937) (lf 5972860937)) (node (lf 101717040857256) (lf 774711499179786280) (lf 101717040857256) (lf 101717040857256)) (node (lf 794713) (lf 139654083887216) (lf 794713) (lf 794713)) (node (lf 8389566579) (lf 1044931880103510030) (lf 8389566579) (lf 8389566579))) (node (node (lf 127005338443943) (lf 95663954444323) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 7379517379178834346028) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1130494775867523092) (lf 1925349) (lf 1925349)) (node (lf 1693419988264583256) (lf 1062946280089419812) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 16510222454) (lf 4764917767)) (node (lf 8707655931444491223180) (lf 16644595832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 918833286473154612) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803273) (lf 16846225512) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222795) (lf 3375457) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 12080021520) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852499033) (lf 1144050653250650176) (lf 7852499033) (lf 7852499033)) (node (lf 140203907735787) (lf 828744804203675660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1826967) (lf 117658683621392) (lf 1826967) (lf 1826967)) (node (lf 1564861) (lf 900812289283194920) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 9372081032898448162936) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 828752501322055700) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 57727112241161) (lf 1135006073083625524) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858498) (lf 7896125292435443646508) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315726437) (lf 1130537656955863062) (lf 7315726437) (lf 7315726437)) (node (lf 1121531562716496056) (lf 9002893903664964468772) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 129753378816036) (lf 1138821)) (node (lf 128104984289417) (lf 548928) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745223) (lf 7527082325669036064814) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 138004548419692) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111943) (lf 3359023) (lf 7969930296323065118788) (lf 110512261111943)) (node (lf 96218744414351) (lf 138551552344160) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1144014369366474806) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 828752500516749320) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161207443) (lf 3342701) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 136347495432208) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 117661435084876) (lf 119311441748119) (lf 119311441748119)) (node (lf 1657386792527921232) (lf 11812306956) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88255274414894044227608610) (lf 13087604776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091061) (lf 9298077839840896450600) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 1130538755527983112) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 7231862349700968775702) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 127555698294888) (lf 2483101701)) (node (lf 15772000427) (lf 109957605818435) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 900815589428756526) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130512371275055172) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3506497) (lf 8707836094666878156880) (lf 13624500363)) (node (lf 131953275027628) (lf 783718697226534928) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535388905489) (lf 1080963973644025910) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639725) (lf 12349145096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777044238822162438) (lf 3219847) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968418967) (lf 16643981328) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 9372081008709192351820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 6125057700878335901710) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412526037914533249156) (lf 1080971124496269356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2089151) (lf 783720897457799212) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 1130533258238197772) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 792724804888477732) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 1044953872617767000) (lf 13221666949)) (node (lf 130304007577771) (lf 1144026466477916236) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 9372026949020989390894) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803303) (lf 13959651408) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758472325) (lf 3539277) (lf 13758472325) (lf 13758472325)) (node (lf 1482805) (lf 94564442800144) (lf 1482805) (lf 1482805)) (node (lf 16107839688) (lf 16912449600) (lf 16107839688) (lf 16107839688)) (node (lf 9298226494919463764140) (lf 118756383326216) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 153937533648904) (lf 94568939094032) (lf 153937533648904) (lf 153937533648904)) (node (lf 136351858458792) (lf 783718700582027304) (lf 136351858458792) (lf 136351858458792)) (node (lf 6510288969) (lf 1080981565830070358) (lf 6510288969) (lf 6510288969)) (node (lf 8121131061) (lf 12349194254) (lf 8121131061) (lf 8121131061))) (node (node (lf 100617059360903) (lf 1080959579020197934) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167980613) (lf 9297978762848117375020) (lf 5167980613) (lf 5167980613)) (node (lf 1925351) (lf 1130512368053829652) (lf 1925351) (lf 1925351)) (node (lf 136905775554745) (lf 11812503588) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 972886383511928902) (lf 11208302727)) (node (lf 1433647) (lf 16913031292) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 131953475846196) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 1130537662861443182) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859493557) (lf 1135006070465789968) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852302357) (lf 8855355999663247949896) (lf 7852302357) (lf 7852302357)) (node (lf 140203907735727) (lf 7231862344203410636812) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 122058542596238) (lf 13087014928) (lf 122058542596238) (lf 122058542596238)) (node (lf 1564851) (lf 1116985074618204200) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 1130484879457419272) (lf 778267) (lf 778267)) (node (lf 1135043461982748852) (lf 8560027921910960783380) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1333122667058069512) (lf 100060054945846) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 127008023060679) (lf 9298077842039919706156) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 16845668388) (lf 7852630117) (lf 7852630117)) (node (lf 1040507) (lf 8560181053094384680996) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 11812519974) (lf 1138823)) (node (lf 8560081976655523119240) (lf 13087014976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 9371756733043346669614) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1441819) (lf 7047274567) (lf 7047274567))) (node (node (lf 900812293645844612) (lf 3506485) (lf 8707836088069808390212) (lf 900812293645844612)) (node (lf 7010555477762724118670) (lf 1117024657037197347) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 8855337975369133785142) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 828753600028393480) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3556941843) (lf 3285391) (lf 3556941843) (lf 3556941843)) (node (lf 11437512784544503578646) (lf 13422362640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 138552156323916) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192074449) (lf 1062950676525318156) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99517413531813) (lf 1080956280485314600) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 138549740404776) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1130484879725854732) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672231) (lf 8707601875600417259542) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 1507504) (lf 4630618117)) (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 9371864819434403758126) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 1130533261996294212) (lf 16577781927) (lf 16577781927))) (node (node (lf 42332338626571) (lf 3195205) (lf 129756331606096) (lf 42332338626571)) (node (lf 3691421747) (lf 918826688060915728) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 13422362688) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 8560172030501967134728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159239) (lf 3441021) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 139646433230864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729175) (lf 138552827412566) (lf 729175) (lf 729175)) (node (lf 16443662515) (lf 7305649321597894688782) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628540153895) (lf 1144008874291871788) (lf 56628540153895) (lf 56628540153895)) (node (lf 175926223028284) (lf 810742495222071340) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 1130494775464869902) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9150697582724241866934) (lf 7969741127546529169444) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 1062977067220303976) (lf 1006706695)) (node (lf 97318390243469) (lf 786467) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 900818886352961588) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 1130534362850115672) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 11363464594523139899412) (lf 1144008871808172048) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5839151123) (lf 1144031961552699456) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574767) (lf 134149546344456) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1548437) (lf 4295254032) (lf 1548437) (lf 1548437)) (node (lf 499739) (lf 819747495453573160) (lf 499739) (lf 499739)) (node (lf 14564376776) (lf 9372062999808240975958) (lf 14564376776) (lf 14564376776)) (node (lf 139104933028083) (lf 7969930266636251168782) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6715398561535624495238) (lf 98966985769012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840344261) (lf 94564442964012) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1130534358286712852) (lf 1990891) (lf 1990891)) (node (lf 136905641238745) (lf 1062950678135930916) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 13960151120) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 117658683703382) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 963869282746941492) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 16846323828) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10035389073414974177288) (lf 3195235) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996881045) (lf 918834384642424848) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063285182484) (lf 131954818023496) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 9372026984762366017710) (lf 8707601870102859120652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 352291) (lf 138551552344080) (lf 352291) (lf 352291)) (node (lf 2056371) (lf 109962437656616) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 138001058430984) (lf 1810643) (lf 1810643)) (node (lf 66528440377399) (lf 972874286468104212) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 101716705222823) (lf 107214598307894) (lf 101716705222823) (lf 101716705222823)) (node (lf 963880284776317062) (lf 131952938975276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 1130512369261789222) (lf 7852564517) (lf 7852564517)) (node (lf 2056427) (lf 108862657576996) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204363) (lf 140204310388927) (lf 8560262118987189125158) (lf 1204363)) (node (lf 1400875) (lf 136347495456832) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 9371765740242601426990) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 138003206307928) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3359035) (lf 8560226107782356140102) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 1135039060579942512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 918834385984782390) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 882802293115224072) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147925139) (lf 3482023) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 13690830864) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 9371909871923351961676) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057660081) (lf 7969930265536739541004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125906229469349) (lf 94568939257900) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 1080956277062631464) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 101164465217548) (lf 1826911) (lf 1826911)) (node (lf 136905775440055) (lf 792724803948953622) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 13154779204) (lf 9463472261)) (node (lf 59926403915789) (lf 13690830915) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 136351119769646) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 16845930564) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3211591) (lf 127557845188696) (lf 9887797105876965343236)) (node (lf 92487031301390908245950482) (lf 1134999473395925008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473473078755400) (lf 13690830912) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127590605) (lf 8560181037701221892104) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870385950048390) (lf 3359103) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 1135043453861691408) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401673) (lf 16912449632) (lf 5973401673) (lf 5973401673)) (node (lf 9224480056519836713138) (lf 9002749776382260445198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120682653817520134) (lf 95668450885678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 7896017206044386557996) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1130538755930636302) (lf 942181) (lf 942181)) (node (lf 66528440393833) (lf 101166882258980) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1543626759) (lf 3522833) (lf 1099008063262589036) (lf 1543626759)) (node (lf 130304812884133) (lf 16107462768) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 1135006070465888308) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388457) (lf 1130533264412213352) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448974183116652550) (lf 3359067) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 11677319184) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771729391762) (lf 139646433230912) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 110621361578709332567834670) (lf 828740406157099020) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1810621) (lf 112163272884240) (lf 1810621) (lf 1810621)) (node (lf 516123) (lf 8855256902879259574312) (lf 516123) (lf 516123)) (node (lf 16644776136) (lf 1135043453861691488) (lf 16644776136) (lf 16644776136)) (node (lf 139104933028021) (lf 118756785979406) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8486322024707295297670) (lf 98962489376803) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1144008871808335916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1130511268676403222) (lf 1990819) (lf 1990819)) (node (lf 1121531563521933528) (lf 7969876235535350530084) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7305658333200028598407) (lf 3260711) (lf 15839199340) (lf 7305658333200028598407)) (node (lf 97318524510375) (lf 131952334995552) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827885064449117683724) (lf 1135006070466150452) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 76974940848136) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3342691) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1135007169977434128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 9150548940839411433544) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144045712696983726) (lf 90169349013516) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1400995) (lf 92369916002344) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 9150485872852442087464) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1130512367248523272) (lf 1827019) (lf 1827019)) (node (lf 66528440148023) (lf 936849887495585812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 128105521160359) (lf 1135007172595253302) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 963864884700430380) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1130537658029604902) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050675216444) (lf 8781623046772594769956) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 90119) (lf 1139548161054572732) (lf 9003056033251550101540) (lf 90119)) (node (lf 101716168319113) (lf 112163272884288) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852103) (lf 1144008871808598060) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 138001998282822) (lf 16443547845) (lf 16443547845))) (node (node (lf 4899086345) (lf 3440941) (lf 7969885260326791331908) (lf 4899086345)) (node (lf 131403519221927) (lf 136352529055840) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 100062001102902) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 81372987424776) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 117653516058640) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 9298239987019668127816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695761) (lf 936845488912203788) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29140078338053) (lf 918826693899681832) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107757) (lf 918826689403387944) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967398977738) (lf 1130533257969762312) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975031351) (lf 118757188632596) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 108864000622662) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 918844288233209928) (lf 7181033515) (lf 7181033515)) (node (lf 99135164195684672269221896) (lf 1135002771931004974) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1507355) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3408193) (lf 129755660517446) (lf 13624254603)) (node (lf 132503030833321) (lf 1144050657881211000) (lf 132503030833321) (lf 132503030833321)) (node (lf 8707854109071898083468) (lf 138550679928886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 11812274184) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838659603) (lf 3449251) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 14362001424) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 9372026965513663807564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919390896) (lf 134149814779916) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6641602578041397330052) (lf 94564442800163) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 9298275998224501112872) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 1130517865075179532) (lf 1827031) (lf 1827031)) (node (lf 140204310323415) (lf 7969930271034297679894) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 1062963873080770640) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 1080976073842098252) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668971721) (lf 1116988373153349678) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751456828358694338600) (lf 1130531063778312272) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758472331) (lf 3457353) (lf 135254426697816) (lf 13758472331)) (node (lf 16308953267) (lf 94562295316496) (lf 16308953267) (lf 16308953267)) (node (lf 14027423944) (lf 786496) (lf 14027423944) (lf 14027423944)) (node (lf 9298240007368016167084) (lf 114358336749576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 153933104447496) (lf 112161125400643) (lf 153933104447496) (lf 153933104447496)) (node (lf 136351858475188) (lf 7379472340983537303592) (lf 136351858475188) (lf 136351858475188)) (node (lf 729161) (lf 138555109113976) (lf 729161) (lf 729161)) (node (lf 68727329415221) (lf 11812323342) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100616656707719) (lf 95668451147822) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 7527091331768779194412) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 138000521658388) (lf 1990885) (lf 1990885)) (node (lf 1693419988130267224) (lf 1071953479344177188) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 972885284000301124) (lf 4765048839)) (node (lf 8707709976289488486540) (lf 16912449571) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 9371864822732938641460) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803241) (lf 1130534364192292972) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222791) (lf 3408225) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573461) (lf 98962489376784) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852466245) (lf 1144052852273938496) (lf 7852466245) (lf 7852466245)) (node (lf 132507192090799) (lf 6125057699778824273932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1564815) (lf 117660831105040) (lf 1564815) (lf 1564815)) (node (lf 1548467) (lf 11274813480) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 2056219) (lf 778323) (lf 778323)) (node (lf 1135043461982863540) (lf 7231862348601457147924) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 57727112224777) (lf 1144013272338382900) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 918828888426643500) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852597349) (lf 16845553686) (lf 7852597349) (lf 7852597349)) (node (lf 1121530463204868280) (lf 9076680879959936892964) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1204357) (lf 69826975227999) (lf 134151425392676) (lf 1204357)) (node (lf 128105521160329) (lf 1597504) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 98967723868206) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 138004682637422) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111941) (lf 3162419) (lf 8560226106682844512324) (lf 110512261111941)) (node (lf 131403384971431) (lf 139648916504672) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 109963377180726) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 7969732104954111623176) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161436819) (lf 3162479) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 138546787123216) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 13690994764) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107241) (lf 882806691430170636) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274378863047984037892) (lf 963862690173468712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548461) (lf 9371864816135868874792) (lf 1548461) (lf 1548461)) (node (lf 8389402717) (lf 9127026696) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 7305649325995941199894) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 129754721550444) (lf 4630585349)) (node (lf 11745452171) (lf 109964249792584) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 9298059828740921819182) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 972885277557686299) (lf 16040911047) (lf 16040911047))) (node (node (lf 909820592747806859) (lf 3522881) (lf 9076770976141740277840) (lf 909820592747806859)) (node (lf 131953275027624) (lf 819747494782369808) (lf 131953275027624) (lf 131953275027624)) (node (lf 62128917192781) (lf 1116992771199860790) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 7305793433487435923464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159251) (lf 3375485) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 16912449552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 14362083414) (lf 1777753) (lf 1777753)) (node (lf 7986896947) (lf 792723703900438542) (lf 7986896947) (lf 7986896947))) (node (node (lf 8412526040113556504708) (lf 1116987276527599660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 7527055302971760164908) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1130537656284774412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363734) (lf 828753601907441700) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 1062968271127281752) (lf 13221798021)) (node (lf 95119232770189) (lf 1144026468625399884) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 100067638165556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 16846028880) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835717) (lf 3178833) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 1080958476085461008) (lf 64324987412517) (lf 64324987412517)) (node (lf 131955422757064) (lf 17046683712) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007367613317292) (lf 127552476479496) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 153937533632520) (lf 98966985670672) (lf 153937533632520) (lf 153937533632520)) (node (lf 516157) (lf 810740296198815784) (lf 516157) (lf 516157)) (node (lf 8120967257) (lf 1117010363385905238) (lf 8120967257) (lf 8120967257)) (node (lf 8389566565) (lf 7674737325460087685134) (lf 8389566565) (lf 8389566565))) (node (node (lf 127005875364007) (lf 1116988376039227438) (lf 127005875364007) (lf 127005875364007)) (node (lf 6778626117) (lf 9371765739143089799212) (lf 6778626117) (lf 6778626117)) (node (lf 1990887) (lf 1130522263658627092) (lf 1990887) (lf 1990887)) (node (lf 136905775456473) (lf 882806693040783396) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13289062470) (lf 13355786375)) (node (lf 61026049810471) (lf 17046986878) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 136351522422836) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 1130538762373087342) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361898505) (lf 3514795) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973625493) (lf 1144013269854748688) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262711205956) (lf 9298077857433082495048) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 140203773485231) (lf 7305649320498383061004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1335331) (lf 131952334995472) (lf 1335331) (lf 1335331)) (node (lf 1564843) (lf 1134999473396121640) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1130485978969063432) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 8707601874500905631764) (lf 2023543) (lf 2023543))) (node (node (lf 97318121824421) (lf 107214598045750) (lf 97318121824421) (lf 97318121824421)) (node (lf 118210990497927) (lf 9371864818334892130348) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 138000521805862) (lf 7315693637) (lf 7315693637)) (node (lf 2072827) (lf 8707755005684329529380) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 12349390886) (lf 1204359)) (node (lf 8560118005452542083208) (lf 131952334995520) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 819750793988456494) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 2056368) (lf 7047274535) (lf 7047274535))) (node (node (lf 109962438189190) (lf 3522869) (lf 118760409858116) (lf 109962438189190)) (node (lf 8781505959783715651750) (lf 1117024659922944112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 9298059833138968330294) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 7969741112153366380552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3556941829) (lf 3375473) (lf 3556941829) (lf 3556941829)) (node (lf 11437512780695877238806) (lf 1080973869248479248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415255) (lf 139651667968076) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074417) (lf 12349177868) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95119098552453) (lf 1116985074618228776) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 963862685677174824) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 1130493675819008012) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672215) (lf 9002749780780306956310) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 891820490170613828) (lf 2483200005)) (node (lf 24741897609229) (lf 1144024269602144328) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 117659421818926) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 1130534361507938372) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740152582149) (lf 3227973) (lf 130855843250256) (lf 24740152582149)) (node (lf 3557187603) (lf 11274616848) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 109957605818432) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091597) (lf 107761266884616) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14429642887) (lf 3473789) (lf 14429642887) (lf 14429642887)) (node (lf 9076626847213796245654) (lf 1117024657037197328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 139652339056726) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880275) (lf 7969732108252646506510) (lf 16577880275) (lf 16577880275))) (node (node (lf 56628540203047) (lf 810743593928343587) (lf 56628540203047) (lf 56628540203047)) (node (lf 21475369022) (lf 7379508371979579588652) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401323098192) (lf 1130511268139532302) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957162926262) (lf 8560036937906308562980) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 1071984266475061352) (lf 1543577607)) (node (lf 130304007577765) (lf 1335392) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 12080119860) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 1130537661385048152) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25839664226315) (lf 3424597) (lf 25839664226315) (lf 25839664226315)) (node (lf 11363716799950764785700) (lf 810743593928343568) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16309215443) (lf 131948912312384) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324271) (lf 135249057988616) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1810581) (lf 10939269136) (lf 1810581) (lf 1810581)) (node (lf 1007677) (lf 7379517376979811090472) (lf 1007677) (lf 1007677)) (node (lf 16644776150) (lf 1117024657037197408) (lf 16644776150) (lf 16644776150)) (node (lf 136905641320629) (lf 8560226076996030562318) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8486322024707362447522) (lf 98960543318068) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713432342661) (lf 1080958476085624876) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1130537656821645332) (lf 1925315) (lf 1925315)) (node (lf 136905641238713) (lf 1107986674409717796) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 1098997068683182168) (lf 11208417415)) (node (lf 11142328842320922066958) (lf 117660831187030) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 9371909858729212428340) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 16846340214) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1225023080250851340) (lf 3228003) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460773) (lf 12214255632) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262711091220) (lf 138551887888456) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1080995317913796782) (lf 8781388846397831544844) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 417827) (lf 139648916504592) (lf 417827) (lf 417827)) (node (lf 2056363) (lf 7896107275837910876200) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 882780298318929928) (lf 1810635) (lf 1810635)) (node (lf 69827109511271) (lf 1062946279015677972) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 97318121824393) (lf 1080963977066709046) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035937878814244998) (lf 136350985551916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 1130522264866586662) (lf 6778560549) (lf 6778560549)) (node (lf 2072701) (lf 114360215797796) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335435) (lf 1148555360443678942) (lf 118758396592166) (lf 1335435)) (node (lf 3154485291) (lf 138549404860480) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 900815587818078254) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 138004280049768) (lf 7986798663) (lf 7986798663))) (node (node (lf 2885787659) (lf 3391803) (lf 114362497499206) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 1144046257687216240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 9371864823832450269238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 891809492369981448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925125) (lf 3211639) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669491) (lf 1080976068271767568) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 1080976068271931468) (lf 135804653068487) (lf 135804653068487)) (node (lf 132506789224625) (lf 114358605185036) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125905424130181) (lf 107213926957100) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341879) (lf 1116985074618466344) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 101164466003980) (lf 6510338135) (lf 6510338135)) (node (lf 136905775308983) (lf 101166882144278) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 972886382975057990) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 13691805772) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 138550143057966) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 972886377069330459) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 9003074076237361938520) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 1144006672784883728) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 112156629106752) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675913) (lf 3383707) (lf 1543675913) (lf 1543675913)) (node (lf 136901614297269) (lf 1144050653250650128) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901719) (lf 17046683744) (lf 8120901719) (lf 8120901719)) (node (lf 2007157) (lf 90169483231246) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952352403462) (lf 918829992434565166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 810742497369554988) (lf 614467) (lf 614467)) (node (lf 876647) (lf 16845488142) (lf 876647) (lf 876647)) (node (lf 66528440393817) (lf 891809494249029668) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 2617368583) (lf 3391763) (lf 15839133804) (lf 2617368583)) (node (lf 130303739076749) (lf 16107724912) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 1144013269854847028) (lf 5167996939) (lf 5167996939)) (node (lf 136904835899593) (lf 1130534363923857512) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1215997189231337482) (lf 3391835) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 101716973740181) (lf 1080959575597105168) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852417093) (lf 1135039055815114816) (lf 7852417093) (lf 7852417093)) (node (lf 13503521126143666995246) (lf 6051198665889813790732) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 120958896734348) (lf 286736) (lf 120958896734348) (lf 120958896734348)) (node (lf 1007679) (lf 9150404808059149271080) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 1144050653250650208) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 6051207677487115059220) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1384489) (lf 98966986031156) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 7527172396562072010796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1597603) (lf 1130522263792844822) (lf 1597603) (lf 1597603)) (node (lf 1121531563521933496) (lf 8560172045895129923620) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1122313) (lf 3309863) (lf 15973417070) (lf 1122313)) (node (lf 97318524510351) (lf 131948912312387) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 1144013269855109172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 792711608869699592) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3178857) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1144014369366392848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 9298122893429356281928) (lf 65426915254295) (lf 65426915254295)) (node (lf 1974385) (lf 792724803277864972) (lf 1974385) (lf 1974385))) (node (node (lf 1466531) (lf 107213658521640) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 9298059825442386935848) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1130517864806744072) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 12349243412) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 128104447402121) (lf 1144014371850010678) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 9371909854331165917228) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 16845684774) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050138345532) (lf 9002983975657512042532) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1139548160517701820) (lf 9076843009546522525732) (lf 77978150488493595035746308)) (node (lf 101716705222793) (lf 524323) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874311) (lf 9298276000423524368428) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 138003206242392) (lf 16443547813) (lf 16443547813))) (node (node (lf 40134926016521) (lf 3457325) (lf 8560181070686570725444) (lf 40134926016521)) (node (lf 131404458762415) (lf 138549404860512) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871749) (lf 1116992771199598646) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 82472499068936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 3195245) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 6442975248) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 9372026963314640552008) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792662171728) (lf 972874285931233292) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 55528894341157) (lf 918841537642201128) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 8855355982071061905448) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1130534357481406472) (lf 1810525) (lf 1810525)) (node (lf 65427854778423) (lf 6125057705276382412822) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1089541) (lf 3162371) (lf 114361558761552) (lf 1089541)) (node (lf 11745468587) (lf 963880284506996808) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1144009971319963694) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 2056376) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3440961) (lf 130855172161606) (lf 11476787339)) (node (lf 97318457409704) (lf 1144052854756982908) (lf 97318457409704) (lf 97318457409704)) (node (lf 1712209) (lf 139650191573046) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 936849886690279432) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691175943) (lf 3539321) (lf 3691175943) (lf 3691175943)) (node (lf 135802102669479) (lf 786448) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 9298276018015710412876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367650955440) (lf 6051198666989325418510) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8412526040113757855906) (lf 94568939520044) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564847) (lf 9372062974519473537064) (lf 1564847) (lf 1564847)) (node (lf 2089183) (lf 1130522263121756172) (lf 2089183) (lf 2089183)) (node (lf 140204310323383) (lf 114359276273686) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 1071971072335528016) (lf 13221601413)) (node (lf 97318390292645) (lf 1135019267223158860) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 1135002771931267118) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487591464) (lf 1130537660848177232) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552835723) (lf 3391821) (lf 135255768875116) (lf 112711552835723)) (node (lf 16308920467) (lf 918828887084204048) (lf 16308920467) (lf 16308920467)) (node (lf 131955422757064) (lf 16107044928) (lf 131955422757064) (lf 131955422757064)) (node (lf 8855504637150434525356) (lf 8560262102494514708488) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056275651919880) (lf 131954482479139) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1116994424628740264) (lf 774711501327269928) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 991321) (lf 139654620758136) (lf 991321) (lf 991321)) (node (lf 8389599349) (lf 936849887092932622) (lf 8389599349) (lf 8389599349))) (node (node (lf 127005875314855) (lf 95663954616366) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 819749696624312364) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 138001058529300) (lf 1876163) (lf 1876163)) (node (lf 136905775554793) (lf 1098975077108449316) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 1062957276547874884) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 16912769148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 117659824472116) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 1130537662727225452) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95667109314694) (lf 3440993) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 1080962874132037648) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973254165) (lf 112163608428616) (lf 5973254165) (lf 5973254165)) (node (lf 140203907735783) (lf 792723703766220812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1826959) (lf 10939531280) (lf 1826959) (lf 1826959)) (node (lf 1548459) (lf 92365419708456) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 1130480481410842632) (lf 778315) (lf 778315)) (node (lf 1117027414004498612) (lf 7305649324896429572116) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1333088032240467976) (lf 1144013269854871604) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12027736542807803314182) (lf 8855355984270085161004) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258181) (lf 96768029392923) (lf 7047258181) (lf 7047258181)) (node (lf 2056315) (lf 107763145932836) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 101166882275366) (lf 1335429)) (node (lf 6789194545579406164104) (lf 10939531328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 810743596881182766) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 138005085290612) (lf 7449944167) (lf 7449944167))) (node (node (lf 92368171745412) (lf 3391797) (lf 114362363281476) (lf 92368171745412)) (node (lf 131403384971407) (lf 139646433230915) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 7896107283534492270646) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 90169080578056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 3211631) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11437260579116744491030) (lf 139646432968720) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110881943) (lf 131955086458956) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107217) (lf 936849886958714892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88255274414891845003001860) (lf 92369916264488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 11275075624) (lf 16980091053) (lf 16980091053)) (node (lf 761933) (lf 16845438984) (lf 761933) (lf 761933)) (node (lf 136905775538391) (lf 7969732112650693017622) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 134152768061556) (lf 1409392645)) (node (lf 15772016811) (lf 1080973874818842696) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 112161863598126) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911015) (lf 1130522266879852612) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3547567) (lf 118761215164496) (lf 1155085)) (node (lf 131953275011240) (lf 92363272028176) (lf 131953275011240) (lf 131953275011240)) (node (lf 53331750395921) (lf 1135007169977778230) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 7674728314962298044424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642899) (lf 3391869) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 17046683664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 131955757547606) (lf 6510288983) (lf 6510288983)) (node (lf 16577896691) (lf 828752500919402510) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 1135001675037114412) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 95669054717996) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 1130538755796418572) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363702) (lf 7231871364596804927524) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 7231862348606289805445) (lf 3326221) (lf 1098997068146311256) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 14362001475) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 819754094670823476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 1130531064315183192) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758734477) (lf 3211601) (lf 13758734477) (lf 13758734477)) (node (lf 64324987412501) (lf 1116987273641295888) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 117654187327552) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 221203) (lf 107214463729680) (lf 221203) (lf 221203)) (node (lf 499763) (lf 7379508369780556333096) (lf 499763) (lf 499763)) (node (lf 8120901705) (lf 1135024762163822678) (lf 8120901705) (lf 8120901705)) (node (lf 68727329300533) (lf 7969885230639977381902) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 127005338427527) (lf 1135002774548742190) (lf 127005338427527) (lf 127005338427527)) (node (lf 5167947781) (lf 900814488306450476) (lf 5167947781) (lf 5167947781)) (node (lf 1892547) (lf 1130531059751780372) (lf 1892547) (lf 1892547)) (node (lf 136905775456441) (lf 891813892295540772) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 972891881070067792) (lf 10134610055)) (node (lf 61026049777679) (lf 17046683715) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140421) (lf 138550545711156) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 16846274670) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361882121) (lf 3539297) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 100059853537296) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200349672228290580) (lf 117661166649416) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 140203773452463) (lf 7969732107153134878732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 303139) (lf 136350381572112) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 1144006672785080360) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 1130494775062216712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511283) (lf 90169885884436) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 101716168335525) (lf 918834390481076278) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 117659287601196) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 138001058676774) (lf 7315693605) (lf 7315693605)) (node (lf 2089211) (lf 9002902910864219226148) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 7969930279830390702118) (lf 1335431)) (node (lf 8560118009301034123400) (lf 131954482479168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57730333745221) (lf 100067235512366) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 138001864130628) (lf 7986864231) (lf 7986864231))) (node (node (lf 109962438189188) (lf 3359031) (lf 127556503011396) (lf 109962438189188)) (node (lf 8781442908838841073806) (lf 1117024662070427760) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 9371846809433940754486) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 91268592222216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 172037) (lf 3408241) (lf 172037) (lf 172037)) (node (lf 11437512784544503480342) (lf 1135017065582231568) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116164807) (lf 963882476886474828) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507191877809) (lf 7969876222341210996748) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 125905692598437) (lf 1144006675268616232) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 9150548923247225389096) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 1130494775330652172) (lf 1810637) (lf 1810637)) (node (lf 140204444672183) (lf 9076536757075279380502) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 972885283463430212) (lf 4630683653)) (node (lf 59926403964965) (lf 13690830883) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 11677728814) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 1130537660042870852) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42332338626565) (lf 3293509) (lf 134154378182736) (lf 42332338626565)) (node (lf 7717953587) (lf 92365419511824) (lf 7717953587) (lf 7717953587)) (node (lf 62127843385361) (lf 1135017065582231616) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091565) (lf 7674737322161552801800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429905047) (lf 3506557) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 1135039055815114768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288983) (lf 16107044960) (lf 6510288983) (lf 6510288983)) (node (lf 16577880243) (lf 8560027918612425900046) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120685952419553314) (lf 819750793317302307) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 21475369020) (lf 7527082324569524437036) (lf 21475369020) (lf 21475369020)) (node (lf 843877) (lf 1130533258372415502) (lf 843877) (lf 843877)) (node (lf 9372058511608756486326) (lf 8707610890496253411364) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 15570698344) (lf 2617319431)) (node (lf 103915728511117) (lf 786499) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443753096) (lf 98962489475124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 1130538760896692312) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 25839664226311) (lf 3359063) (lf 25839664226311) (lf 25839664226311)) (node (lf 11363716799950764785684) (lf 819750793317302288) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14430134419) (lf 136347495694400) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 6051171644292049518604) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1548429) (lf 13086752784) (lf 1548429) (lf 1548429)) (node (lf 516147) (lf 7896026211044618059816) (lf 516147) (lf 516147)) (node (lf 136354006221000) (lf 1135039055815114848) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664576181) (lf 114358739402766) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8486285992611741450374) (lf 12080930868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649893058) (lf 1116987273641459756) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925283) (lf 16845537300) (lf 1925283) (lf 1925283)) (node (lf 136905641107641) (lf 12349374500) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 14497022040) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1080981571400237142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 1080962874132398132) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 792710509358055432) (lf 1925227) (lf 1925227))) (node (node (lf 1225023080250851336) (lf 3260771) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 1080963973643681808) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 139651399532616) (lf 1761367) (lf 1761367)) (node (lf 1144046262788374702) (lf 9002749775282748817420) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1351843) (lf 139651063988240) (lf 1351843) (lf 1351843)) (node (lf 1126004373065187498) (lf 900812290893873192) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056413) (lf 1130511267736879112) (lf 2056413) (lf 2056413)) (node (lf 69827109511255) (lf 1098975076034707476) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 128104984289447) (lf 1080971125167358006) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466154191170060422) (lf 138550008840236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675347548) (lf 8560262117887677497380) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1597579) (lf 1148555360443678910) (lf 127554489745446) (lf 1597579)) (node (lf 3020251147) (lf 138546787147840) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852041) (lf 918829986595995694) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 138004548485228) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033287691) (lf 3522875) (lf 8560262136579375169606) (lf 5033287691)) (node (lf 97318524526761) (lf 1144046259834699888) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707800064226900869260) (lf 117659958689846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630988) (lf 936845488643768328) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 98966046916740) (lf 3252619) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015777091751) (lf 1117004865827602448) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1117004865827766348) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587536) (lf 8707836057283482812428) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99517413499013) (lf 918841537910636588) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 1134999473396383784) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 138001058463756) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421719) (lf 11812388886) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 1044943977013116998) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 112161125564492) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 139649654702126) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 1130537660177088582) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887797121270128132100) (lf 3260743) (lf 129756868477016) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 783720896249823248) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226405969936) (lf 1080976068271767616) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 130307497500845) (lf 7969930263337716285448) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972877333) (lf 3441023) (lf 5972877333) (lf 5972877333)) (node (lf 136901614297257) (lf 1144052852273938448) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288969) (lf 136355548954736) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867123) (lf 101166882078734) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100617059377319) (lf 11678277678) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 9297969755648862617644) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1130485979774369812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440295513) (lf 972874287541846052) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 4764852231) (lf 3522835) (lf 15973351534) (lf 4764852231)) (node (lf 6936768500368374268044) (lf 16644333688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 7896107282434980642868) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899561) (lf 1130537662458789992) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1215997189231337478) (lf 3490139) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 134702591025331) (lf 1144009971319816208) (lf 134702591025331) (lf 134702591025331)) (node (lf 5570600981) (lf 1144046255204073536) (lf 5570600981) (lf 5570600981)) (node (lf 13503584177088541573166) (lf 792714907673067532) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1237135) (lf 1335312) (lf 1237135) (lf 1237135)) (node (lf 417835) (lf 9297978760649094119464) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1144052852273938528) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 6125057704176870785044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 22542605918217) (lf 98962489499700) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878448541828) (lf 900814489917128748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 1130531059885998102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1121531563521802424) (lf 8707745998485074772004) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1140924423) (lf 3326247) (lf 16376070260) (lf 1140924423)) (node (lf 131403519221931) (lf 131954482479200) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939107644646129676) (lf 9150666023434607001652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 828740405888663560) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3211625) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 109955995140112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1080973869248675912) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946281) (lf 828753600296828940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351717) (lf 900812289283219496) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 9371846801737359360040) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 972852292208517128) (lf 1728715) (lf 1728715)) (node (lf 69826975260727) (lf 7969930269934786052116) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 101716705222821) (lf 1144014369366499382) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933166964805) (lf 1080958476085887020) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 12349472795) (lf 16443613413) (lf 16443613413)) (node (lf 139104664527037) (lf 9076770951952484466724) (lf 139104664527037) (lf 139104664527037)))))))
set_option maxRecDepth 524288 in
private def p36174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ac47985be8fff1b0c36387ff231907660bc81d8a45317ec338522785e21d9a912c0a101cd488e19381d8a44319ec37a521f8e1a188c37a521d89ee0c1409d5215878248528fbd1f70d8546ce1178376916746cc459521b82e2187c18681baa42b012c90a521982e218840dd41fb8c5207ea90bc93111ca16b290ac43f07b9484e4609209037148461dd861d09f20fa2907c28522bd095e10380948493095c1248376a41b44a445d520b85e2047a904c8e110f947f646091fd0c7d481e2bd849aa40b09fc38f520384d61bf4156520184b21264068450f8bc61912285c50f0a1616128ffd1f90c8947f64708900a3f719141f391f9a33a23f28fbc5d30ec146a63d786ed0bbd14a61e1842d2351149e29385790a5144f603c913ca3eb1cbc30285dea1b70f0486d51e9861a47a28f9c61d09fe0fa2421c8e110850cde0348092866b0cd41b58336a3e300ec3da51ef8bf21f5433851e982e247a28f6c8210df5215648f8854a3d7144c1fb51e98c2a01840dd51278e5e1f2c3d943f187860fc2430c91310c10fd6106844b01290c0e03983f485ff0c0c1b282fe923b01e489347898b7e1e24479892b12392efe1bf837b06fa2efa8f3c5770ae20e9441051e58076023c00980d08ed71e5c8b1476582ee01140d246cd8ed617143b246c98d9a170c36451e38fd2164c05c917f0d3a090c8f0c935110f246c4434889915e22228efc6130c8909de10e8276a3bb1cbc3b151db8c0a1d8a8ecc12d02120c041a2432386460c741bb51d787420cba8eac4b909623432481c8a1120506360b7803104760632823c103023d21ce322816f047600c443947b5814203423d8c7b10b9a1ed2821d045208e1bfc82151d382f2076e31981daa3a3039c11480a104cd473e34990b2913f0d84457889ea39b0c4c49f8899924a22628e5c7af0f5a0cb429151c982f608a401251c78be621b28e2c0170bbd470e31083e787760f9a436c02b10d947061dd806507d146fe15e8376a37b05e431785dea3771be441e51b98216142c26d51b783f218bc03581d6a36b1d2c3a38aea90db05bc20481df00ae0634044886d236724ac41f51b18df223f28d7c4b9156946b6276893311ab249446a51ab878211048d4c04107b9469e2ef87f10e6a16128d2c6230cd9468e003886b1252209a497c397075d20ce497883311ca16ba491c9330f8620d641a8922a34316343fb43d187720f428cfc86b233b24a445c519b82de06323fcc7e90ff146660348090a32f084410c81c1012146563f483830ff11cc63f88730a3270ee42f3841307a14646425886ea31f1bd41138376a31b092c1bb47318e6216128c5c5e7082e19128c4c5a70756208a8c3c5610b5d46163f785a30f5220828c1c66309861ca28c0c39722ad45fe1c2869d0ff945f62d885618766120647588ed115511ee23d8561090145ee2c4853f0b55435e2c9869321ad201e2ca8806a2f31fb440288070e5e17fc2ef409782ee00fc30382ef040a06aa04ac097001202528bbc069012920b602583d89057001c416882aa2eb1a0423251738036029409d851b0b090fe603b83f8a2e31fbc3c688210af21cea8b7c5b1102a45b686888e2a2d7239c433c92510cd0fe61e1851f0c620fe28b4c3a9104907ee0bc832503f607628b3c5e9031945960bc81f3064a07628b1c3a5103d458637a867b04cd457e0bc862903ee075a8aec2c506ed456e15e8330a2b3012c08f515786fe0eca8aac92911f9454e081813a904b1fbc41243f387860fca486c929121945468a788fe916f238445b514f925621b21f9c513085e0fca8a6c6272289452e0828376a293012417b811e90e7240c0c68831906221ca140c28104f60dda8a3c3c307e545161e183f4a28718b431a8294a27b0f0c89e514185c6181c39987688fef1fa43fb513f8fde076c3178633104944f631a83f4a27718cc0ec513982f2076a89bc5d30ec544d61e183f8a26744842d85131878618d41fc512f82f218d40ed484b923e212a484c91f121122563978760907720ec44a512d871644ae3f68806a25324ac45951278c6a0762892c8e311af24f446b512391ca220e4988882a243434c472511f8cce115a46cc8ed11b1447645b88e110e1446e3348456903f1fbc40f5119916624ac47f4c1d87320e7c60e50cd8b7e433448251178e920e0c3fd51158cf61b1248ac9150e0d444e4488925126544461138294a21f089c35f819704c119d62e087ae8ce719cc2e08674a21b17342e986f0a21717042e186f0927718ac3d74915927624f448a49198e0e20de41b8918a2134344496510786720dc414e510582f605f41bb5103844e0992880c4610b0943fe3f6838f0d82202287ec39521b943ee87283ae90b322ac07a88399072216287cc193070e097a87bc2d721eb2294447c931111d43ce1e283c70b0943c62688504a1df0b6c87550d5a1aa1c2a876c2bd21d7089c1c38376a1d304440a450e78fd21d241d787f921cb434c45250e3899e1612870c38704ce437e1328193055943761598312a1b718141ee50d990d61be649488748def1bdc2e586f891e30ebc456c83b115920a641488f10b7d222e49e888aa1af1c1c3fe90d5922e434e498892ea1a324f449d50cf870e0982866c92911e1432e1d983b7927624f445143b5876e0d341da45b588be126a2d9c5b50aba16ca864c3950769) (ReplayFast.packedGroup 6 0x4ae631287cf0ce13e5e10580949f2b17ec2fc8f8b09ca3e527c7cf8f09f23e5a953c2bf021d4a2e161810e8c934a9c90946479dc23e447c68f8b0c26017c019928b242516de32485b70c8d4ade77084fb1ddd4ad647e863ea28f01b48a3517380da45ca959c5a702d54ac623080aca20f0e848834f2b9e560252799c05f1e663ebc196862903ae09ac06f885310aa44a445e83e70b6e18747f28ef9255f11cc1e84faf80be3b947d792b3013603647dec85310aa44a445e8f2d87a216dc1f34f2b9e5a07f4105919903ba01a4006813b060a4abc8b9803b1fea3ef491892b51e554abe0348f2d22e646640208ff51fe60ff47f34f2d9e5a0252953c007116147ce95380d89e67017c8e188bd10aa036404d8ee69e5b466401d8041004e00340348ff503ba04ec18292af23e63cdc7998ed71e62484c45886f924323cac0fa8f2ca3e74abc7fa80692332010401d81dd001a04ec18291f3256248c495acb1301d63b9c0fa8ee4a5673b942398faea563009c7f58eed1fb203ac04d8473242622d442580baa55f01a48a351f3a28e47cc7f584131fb14aae30983e6a4ff179c32152779fa2101c7e7526d9f7a101c7e05231a38648269049218a42711cc8c951f58fca1cbc3f151f3880e0ff47ee51e39f7e13e47e451d9918621fc0dc51cb850a46a631781d6a2ff18d41fb51738c4e0fda3ffc5ff0ffd459e08191d8a27f004c8b95117a1e649da887c62b2351435e31991ca927b18ac93f49318fd2435a495c619242524a630c86dc924b0e148f1492182f244fa48fc7f30b09246e1e092aa922700ec94448fb80ce4a2247cc40b24d923de1e091f491eb019491848ed877647ca475c16f22cd23863f4917e831705bc0c5419182de06420c4c16f0311063e0b7818e837b05c40de43e987760fa20dcc171037106de0b881b690231fac40848178fd6205a409c7eb1025203e3f5880e91bf0a7c88748af8fd2445a3fdc7e90ff50f961dd83e48ffb1fa43fe48158fd62052080c8af0201216e457885a90bf23b442f48a191da23aa434c8ed10d1213e450884e905f238441748c191c22302426c8e11099232648d88c8918b246c46248819236220242bc91b10ad2246492889090bb24c442e436192620d82413c931104d231e49888c68adf24f42b74897927a225a46ec9131241234648f88d0909324ac42442bb92520aea003c929000d16fe47d85be91b723e42df489d91ee16fa446c8f50b7d15be46d856e90bf237c2b7485d91ba15ba1b0c89d06c10aee44682ba8203217c080482790ba0402003c827000d20be4178006a55b174c362525780be495a915c069247948660329218a36f1034915430387860c0a2f7c179236d06362f7818ca3730f1c8dc51c380ca470a8bac3c522e9201e3f68806905b0f0441643f380ee0fca8b2c07522c91cee3f8873a846305ec118481d8fde2072410c7ef1041208e3f7882283af05e40eb41d582f20752232c3c508c906b60bb81ac835705dc0d541a782ee069a0d4c1770351074e0bc81d287b30f041ec43df87820f7a343c7f30d0d20163f6880490071fb440148018fda20021fbc3c307ed0b260be82c889b70f1c26d41a582ee0692404c7ed10110f6e1e083da87af0f041eb432d80ea0cb2931c63124c507ee03a81faa2bf01c48af5185874a46128c4c7ef231144be03c912ea1ff165487f52ab891e0f6a954c37106da0cc21f1c613077647fc1f152a790a222c28bbc20722ed44ee0fc891c84d318c41949126837718540b8913b0375098e131836704d14a9637f863ea54701b48a252a18136036a94fc62d22894a76308913b23d14a6e33d86c2a51748341f3515580d64a2a43ac61310ea45548ef5299855a43ac157529780d2023a94ac2ad055e43b61d090eca527081c925521d8596047a45cc06b03f2488a43fc8a110fd21d60b883bb10ea22e40dd921d07d14a4601e9198a51f1184250528d86320dda945c1f5011d4a26103808ea50f023c942c00b01cd46c68d88642a50701042208336a50304ec006808ea2d3168c8b4527f87821cbc8fa86ed0f6d44ee8d88644865b05e4196913aa4fb47e4321527b82f20c9c31981d4a44705e4911527991ca234e49888d2a44f1f2c913526b877649aa93bc7310b0a042c26d52758fae155a939c171037549c61c58376a42705c492b826f242549be074808883b701d40bc832d03b549b62f287c123bd24760bc891ca4d713ec1f4491d864a2472934c0732269485e90b88d2a44f1cbc3029226a44718cc911526784a20dda917c0792261240e88c91de908b211448186428a3b1474917526590fe16fc45088faa3d701dc8f55263878601dc28f83f691e716fc487892b11e545be2cf916e920f24ac483485192522142488c91f1221498601e8092a42b17ec90a525f8082024244dc93d11360d8292ec27f06ed496e1c38300a4b30e241bb52578c320f9a92ac5d30de9494e01e8090a4a305e448e524f8f3a0cd2926c79d0a4d0f761e083dca49700f4047524987ce491e06d924590aa22f2921c6250cd949062bf857b0a4148fe1b88292a47b00ec047523b80760242914c443245148e61948348a46f0d2c1a483a3246b0ba416e8376a46719e435051eb8c4e0f0c21991eaa2bf0a0c8af523187760c348f9921924134824460522f8a2e1612916c78d0bbd48ae02c9210a31b)) (q (ReplayFast.packedGroup 6 0x21542608f2b08960fec14344c180ba48ac48942878f723fd414384c10dfa2c9427d8f8f0c4a3e5433645a99e5610dc7f942878a6a2c92134c09f1fc609a4795828707c21ee47e98555089911fe894805f07763d9477580fd01363edc41542879e563fd41f0852d089a010494b85a90f721f047eb834b1f3204fc7b782f1201909a67dc8ff51e56027c7f18269050e11fc7f584351fed11fe23f83fb160a10d47c68fcf240218f47b3815110a23bb231ec615077201740b880fd006e19247768fb5232622c445a86f9000e234493981bd0c7a035425f4b059fd201b491e8eef10a303ac7f64287a4562c140758eef086a3bb2134cf2b04d23fac036842d011e3f7401e92cc84d33fd479582690f821efc2968fd7050e3e342268fef1fe10a1e02e806d085a48f4047803d25864afc4588851050e3bea772c06d011d09a63df805d00d248ac94b8269001a04ec7eb832925263be276bc47123252c165828fb1086a3eca582c47f00ba2c1421a8feb23e63bb2582c05d1fee47cc777447f88fe10d4913447f9fd210b47ed426982423fcc2168fdd0f7e1f041348fcc813f3f8c795809f0896110c23f8f351e622c14794813f1e4e00f404780151e5e13949058f3a960b4a5c01e84e71e4d11fe795809f088610dc2258fe307f63fd423f84bd9f623ecc02f84bd1f0e13ec1f288bd10aa0a1c772813f02a23d7a25ed22b252e3b9401380eb1f5d11fe795809f08963f8c1fd8ff500ba11fc8e188bb117a44a442a84bd160a0a1c777803b247a004c93b81511ed23b5c01b871907a217b47fc4ed79ed200dc1e882af0bda49b2143c0eb050d2c167fa8f2b07f612f48e188bd10aa01745828ed701d63dac0a88efa9ed73fd479583fb238612f458285b9027e3dba7aec71523493b5e795844b050e3b5c0a892b716493b5e76b85b8960b22f442a805d24564a5c01e92cb12270a1c77d45b989ce3d7225ecf2b08863f9a23fcf2b013e10dc2258fe91fc611fc9158f8d027e2c1223fcf2b013e10dc2218fd90772112c7f4805d02e23f8c1fd8ff51dda03ac04d803308e611fc7c68ff5164a3e2425e88cf024a20aa23fd297007a139c7b3409f813e3cf206cc3a506ed027e04f89131fc63cac1fd8ff51fa611347f983bb00be3ee40b892bb2386036445d88c301d644a443f85b91fba3bc49158f9108fe400c12c91e508ce05447b5803701fa0f4441585f101aa40140de83051fa21f5c1a4447f88e217b41e8803708fd16e67dc91c3233a23f445e891125763cdc15485b90bce18fc37e82af04b2402a2dccfdf04b20abc15386fd0e2209ac31f8fe10b7224a2154c0eb1df5036680483fb1fe6470c8ce88fd117a215495d805f1e6e036406f826b04de0ab415486fd0bce18fa06cc0d901be026c135826f1de60ab43888ef4a4030c1418683490fa23fc28fec26b04660a9a7f6c05d23e53f4e220900085533f7c7f082590e220aa27dbd147005e3d927dac46708e2479412c8fec8c930ee402e81710c91027e04f8f3c9e7344343db409f9e56244c296844d00823f8c1fd8ff5013e3ed47d8805f0c260f9c8ce88fd1e6e3edc94b8f871e7203ac77282590932479279cced71f61027e79589130a5a11340208fe31fea4aec79c809f1fd64a2403485a99f2213ec59280eb1de204fc23fc1511ed50a1e04d80d8813f010479592890026005403483fb1fea027c075847f027e3f4c8e1919d11fa3cdc2d4915902a20b741788d951dee179431f86fd0e060ab494c82871de93f4e7768b0582a23d9a23fcf8d08fe470c2f1870523f916a67b692011db9027e02e83c907f63fd47e991c3117a467442a88d111fa027c96484c088ff3b849008f92813f16a406c80df013e026c13582ad0dfa18fc25f85e308fe232c45683b50a6e2c127e9c3fb1f1a3e2409f8f671fa605447764fd39fea026c7e98b24a40718043614fd380ba04a406c885110aa233443c84c1240606f27c4c53716493ce67e88f2b122614b422680411fc6023c034801325760fec7fa8fcf1f12470c27d919d11fa2c940758ee924023f4c79bc5e30e0a18fa76bc4fb1649244e7dc8f2b085a01b41fd8ff524263cdc79886150bce3cbc4898ed7228e44a447f863f0e063ce43169134a4273cac216806d086a3f8c7fa805d1fae484c7fb8fdb12263bbc949c0eb23e5484e7fa929324254b362738f6aa57f139c95f52c98dfa0ab4962c26b01bd4a4e036929300da244c02e92c525924b2e07592c6a593244c8f992c789ce3b72962d2c51de147ce04d91f3228d484e795842d00da10d41fd8ff51fba484c03689131dd603ac03689131dd6026c30a805d011e003409d830501b2214442a88fd10f206f4135826f1fc20ab437e87110c7e178c7ef52c588e600cc04d80eb258a211c05d5213a526484c7c552c590a20362961cf8b258304fc7b252bfa28e3b7294ec5e72539489e2208fd89fdf3fbc913813f1ecd3f8e95f8fca84d33e2c7f282691fc54afe1038fd6a57b10d47f9527788ce11c4068926d84b23fe2324c09b00661922918cf8d1f163b8402f809b08e63ef67de80da9e573cac04a52139eca04fc7ed4f2b9e5607e40fa8fbaa28f00cc9094f2b812a3f2c8a38f2b1f32081c0ee926d19de04a47e792311f5949b604a926d04163f2a936c095228e3fd493b820724d94aee30a86211fd549de7fa914724ed) (q (ReplayFast.packedGroup 6 0x5fc11e52c98c660752963c21d12494b1626b810ea58701c40e95245a48a24ca960c38103020b6295fc60303514af62c987fca5771cdc7de493f8f8624fc40952b79f964174957c603034d4a863cb8820a53315743fe52958b1215042d552938c0e180c4044fe18b3e3f8293ec54109e149de10e8242a4e30e44895526f8b262382936c37d24aa22941d7835906ae090c16b889111094956441888f24a949ae2c887faa4ab090c1af82d6a4931d6c40252478aca13c2922c8d509e148c60e591d6a44f1b34861521d8d661a9c2ef500d8b4240327f7c3991025245e1c187510ff5236646c8504922b245438385671fde245a909c6d31029483e15e82fca41b15ec250520b8d9a41d2900d0e50ff547ee30083dca3e743ec3fd51e3838a0cba7eec5910f863f743fd51d9875e46ee87287fca35315fc2504fed87063fb43fd51738c5e0752898d18d1175444e8688814a1b7077c8084927915a249a806c7771025401e0c982faa00b06c4188500380e200927ffc6d312293fee25889309ff31adc8954ff1926e22842d54915922a20527f7c8c708f93ce63158f389fdb444c16b4feb86020dc41304fe98b221d1c3fd493f906a24fa7f2c78510253f8e1ce8fe18ef2204a7efd10b0c4619ba7eec8351265236646c89409fb7181c0d34fd988ca1612464c935119211f27eac04903493f4e0df82929fa317f40d34fcf807e06a27e6c43722e53f2631081b89f8b1d9c3b082bd24e13ef608282c89f6f3dac1bb42a980e20aa27dac3ab10413e562588f949f6301cc94f426980e209a27d7c5cd24a93e6602281a89f2b0f4490691c29ec718247b144bd8bea12f2399c73305913e4e0eb90ed03b13e4603a832503b13e3e4218f669f1b012430382f703553e2e02383d89f1310a41ee4f878c1201341ef4f6f814a45d2422c613081e00ac2f488449edb08c41bb4f6b8d0608c27b4c5d30b861d9a7b3c02900a649ba7b2c10305da047a48ec1ef12393d8e02683dc908b2114044450d8a1a141c2c24f5f850648927aec26f09493bc630787031de11b862fd843b0dc1246e02590da8dc3011c48d46df85da06aa2dec6df0b7a1b8279ec07722993cee2fa83d09e4f186c01480e91e4d3cd62fa92ae9e671c7421d866e9e63117c3434f2d8c4e19ba795c2bd06653ca630d805701da3c9e1378089237606e2339c7d9088a19ca77cc63503ad3bde12383769deb4a140484ef389ee1562778d27d07cd3bbe1e891190c853bb630381aa9dd700e4200818f1dd345448ef4ee1857a0e841994edd8ae214926e0c5c12289365601f8092960b0e1c881495d8bfa06a2489c03f252d240e8ec83e8917b18240d54855888e0252415c71d0cdd191e30481a88bdf094c0d445bb807e06922dcc06d229916a601f808e89b3006c08f44bd807248740c744a58c2a078c0dc449f893e15d4252447f8bce240c8a342a9852218bc89c4269852246a20fec11f02a646fa06fc3a30665036e26c8737021d027e031926a800b3cf404f806b1e563fd4134844b03fa110c91e800501d6492c77592c71ddd001604f826903fa01ac91e862903ae09ac7958443086e112c1fd8ff508fe017c00280df01b63bbc04d847300663ef206dc06b03fa18a40eb826b247a037c06d8ee1027e3b742728ef71dd21f54178834a81b7017c04d803301b648c442a84fb117a0f9206fc05f0552037c92283e4800b11fc02f8ff5013e09a40fe806b247a18a40eb826b1e56110c22583fb065a12f490780051dde3ffc04d861d2491001602f85a9000a3ccc42a8033117a484477c45a980be3bac7f2809b248e484225ec09f04d207f40358629065a07ec23f805f247a075c1358f2b08960fec2d48ffb097a3bba2d4cb2509f23f5225ed2570136491a23fc5a904d10aa67ed84fb1f1509a604f806b1e560fec7fa84bd00be3f5c0fc88b9247a09a48038ef10c3a03ac1f388bd10aa16e47c884ff164909a67eb809f00d607e491e8ff505523cac1fd8ff5097a017c30983e7117a027c7eb88bb10aa01ac0fc85b904d211041f0923d0c8e22e49258b2512ba13fc23f91f31df109a67fa805f07f6184c1f388bd10aa01ac0fc923d11720f842268041251217bc02f861307ce467447e88bf11ba22f442a806b1f7e09a48f18fc91dce18fc04d85bb01b61e2c135830503a517be4158ee70bde026c13580da919f0944143c67f050d23360198473119921762d7885d11c9233625f88cf119a44a48ce8f2c90a3040c8ac482b8e063f12324c63303ad18f60a882fe897b3cac95e809f097a07e40358f2b0c7a023a25ec4bd1f9d037e7c58eeb00b64a8206ec22f0bbd001606f800501b918f60209131089916e619292c503a5130630985e723f512f604f806b226112ee3418287814608c2134c7bf1f7622e47e4409f9f963cf47f18f2b07f63fd4134844b086e110c25e8f2b04d2112c04f8fe320023cac22183fb1fea16a48e188bd11a20a1c07584c10b7218f437e87190a9a12ec23881511de518f63dc81511b2a192477445b98f7218848e188c310fe03ac31e88bd11a216e437e87190a8212ec2388f6d027e3e4a2dcc6212386230c43f80eb0c7a16e409f8f631b8219261a49295069518f602e806924564a5c006813b09ca0c1477b81bd0bf209bc7ae8ef489833bac9158f8b02a24b02143c5a91e560fec8e188bd11a2) (ReplayFast.packedGroup 6 0x20729f7c341055e34dc82e86951f6a1e543e88bfb0a6641429f6d2bd17ca1a549d753eb851e05aa9f4c1291a954f861a0833d06fe0ed445288a921a6215c9f082ad27ca0e1c2cb80cf02ba0bb4131527ba02649ec7da53e5876a22a444088571146222c1c393e51a3a2e1464d8c3101060e540d881e903ce05fc1318261015e086c07c870304e54f961da88a911022294869838706fe164c95e87fb173632ac621873d010606c40f3817f04c609841b8815106014f863f783a927ca4f849f153e78dde177a9f1c22707520e1c1a087ef1a3a2e1404191d527c54f9695e8d36a7c3089c1c380cf27c14f8e07c80af27c343ac9efc2db04cd4f763d085dea7b713248e753938d3a4e4a9ecc0b901e94f5e1158f30a7ab1f943ef865d24594f4e1ca90faa7a30e340678264a79f1e5c7da53cd8d9e46229e5c6eb27930a8439053c786fe49bc492893906b223c29e2c3a306ed4f0e090814a8bdf01142f750d58d2612c486a92bca7830dfc1da93bf914a434c7f452bd8d264af29dec6890b224eee9cf87fca773066c10c53b783ce05fc17f82fb02220ac40a683110a5a1db43f053b58d9e09ca9d9c3d30c154ec645290d3275f16443fe53ad86fe2a44546875d0eaa49ac49c88ad23020ecc6248393072a32c415e93ab0fe619fc92c53ab8bbe4e5c0e68330a7531a5483d53a786e2099a9d2c2e104cd4e8e3a1918ca7430dfc935939f927222b41da539d8d2a41729cdc26304ce089c156526b8e7a49aa9ccc08302954e5e3c8879b0bbd4e56094814aa72702e4121539182a20be206fc2bd01bd4e3e0c98218a71b0e1c15081a1044e09829bcc0b925e91b9637286e90bbd3ffe1cf8ffe9f2b12dc7ca48cd87fa23328b7c7eb22dd0d5e20083569de3101c77853358c2a4cd2987c37f261d49f62c4927c9dd717d4775447f880e11fa793c05d1e4d130620084c0a5d318149745213873e484a9b6c2a126f14d4e2ce936ca54b183c95253518bca4d4a99cc5f326a14c5e02c9338a00f17ec98b4f5d870e401a799c5fb1e6521160f288449e6b015c7ae414f80623cd2080c14f02010aee0ba82ba904f053c4134fe5873a3f929b4c38b26d13d7e0388f5e9e7700e479d532d83ee4cb27e4c0651f91245e2c889169f13012c7c448ed80c623b2873c37f21cd12563018494a6af0b949ab53558c0a4d52323c04d0c8d4b862cc92e0a2ff01e48bf538b8fda0e4440486bb0d52161426a85dea713057448d92e6a70f162c25685b0a70b07140338212a3af06fc8eb4fe58b423f929c1c7910f364c429c0c5a107321ddc96683b4a6ff0df41d652e987ae165c974537d8b3e16ba9bdc2270fde0ea437590eb20070afc801537983861ba488853778dd646226d3cda70b094dd68688815102215ac184889aa6e714dc2d953718b5e4dbe8b68812a6db14bc8784fd387423f4a7dac5a71f694dae24085b0a6d31d6c401536786e20d940c98260a0070a5414c80a120054d961bf8fe8a6c70db41b182a50d7209929b0c4b101e9474e03891d2a6bf012c8fd535d8d82201a9adc3a90dd6207a916c79324594d661d585a723122084373922ca5670eac9594495808a09740d64487890e12542c243578c26179c1ab854723bd0d5e47e919d062f14cc9914315862e0d5c18a46db8cf21b6a9abc1050e65129602b84a4897b453c25e535580960f7a952c5e3254916e622185b8a2a701a48a951f78bfe47da9a9c6110f7619129a8c2d1031d3bc60328ef0a69f07fc17e534d91fa19128d8d1b10371490e1049242a23b17d401c911c92570194495534b807217d48cd534988e62bca8e2c019238944761e8911d23354d1e8a888eaa68b179c1e85133a2661ff29a0c04526814d0e0268840a65b1c64314932ca683180c12e81a8a67f189491452438f9e490a99ec7190bee1b1a796c7190bee3cb299dc62b0de9210612a92be817702ec4258840a64b181499250d9a1b2466a99cc40307cd19ce38e82090ce54cde0ef8088a66b178c0f186429df301e477c5333914a0eb2998c88711514cbe19c8348a65b17dc33743db8c02010421e83daa65744741e8521f8cf6487a994c7530e754c9e3a98804a64b10e41eb5137a26e1b12980c0492601211602c8844a64701641f453218cf646f298fc3c10786114a98ec6110f7e19121edc48d07b54c6e1378c2ea633172c3655317887e1f643385315a1b20632989c47708360f42988c6a50d62177a987c58d23b14c362d2879d026e1492985c3910b324b84895875325f54c26331879907d61ba40e1863691330ec444c88a6a60f1fcc3408584a60b04bc09a8024a607156c293530185ee4b6297fc22d05314bf61e083c509354bee35786a30bbd4be63ab875f0bbd4bde2cf8fe122da16ba97ac08301f1334e2ce859f19a54bce2e685c10ecd4bc606280249fc30e747f052ef8b6603d442dc85b11dd4bb604380f8a5d70fac22652e98c0a246c1ee835181960572122c57f0af61492120c24506a20902973c4cb093d4b968468ec10806426a971c41508263b3284bd08f1d6a108484b52e18722201296fc4d10a6613c296ecf6f0b0949c62cc9270a5b70df493b52d98c0e06b27f8c3a905371e542d18820852f0a6c1b6829691c3162c7f888e0a5af1ad424d52d5837e0cd2968c6eb25a14b4e3669060a5a30ea441152cf875e4b361db8812a597)))) (q (q (ReplayFast.packedGroup 6 0x34749e38bfea2e30b043aa9170a883128c21c84a0a87f034c07b493d927a46228b4c79522d150f6264940b28420f7a9c9c2bf004924f649e83a90fde4e4c35f9438a727165c9c95439844e0e1c2cb80cf21d6099c170815ca7271bb437783a90fde169c8799438927b1bb41d49393053e0a2449e86c304aa17fc30085f705fe132408e85a71f6a05ac1fc929708a124f652c8227070e24f4a1e81a10bf218f4133543d8dda1bbc1d487ef287124f69c98289053e132449e543b8eba1f72a1cc38721d6441416085de927b0ea42d38fb502d60ea43f790eb057e0b041fc8387220a43b437686ef044e50e42e381a104ce054491580c901860bfc2289305127950e68e285df02760f0428a844ca7271bb43778227070e0ea43f793930d8617fc0d0943585fe054412f54318fde20842c284db07da14242265393844e0e1c1308177034243ac160927b94b2177a050c0a11989247e06980f0814334f4634931f0142247ca0e937724f64e4c8c4542f8b2e05729c9c6b10d4a1fbc37385a707563ed439ac3890b2e441487985df05821cd41bb94370b0949ee9bb943106fe50bc93d83b5114a220c8699365272550ce057815ca85f50c4386867b0d961804a1793eb067650a2a17cfb50f2a50baa18c70f231150be3c987d128154f76433814a8f4f1e9c9ee5423845a0092a10d40b0012010489a8454907320e445552fd852a508c14c491f9a7a31a498f80a128424ddca1984c3054e0cec10383410cce50c41d5859725fa0e243f791050b4e2094a1a942f06ee50dc250891f018a08c2a1bc45f08c208c2a17c3711e6250baa1ac6310f4a155422a491f8b96174c412891f0f66142428b8454a86350cc261859725fa0e2415386670fde1b8c373943107564414a178376a8670a9c19d8341285144fe06887b5227e05aaa16c22d053950961d487ef0f4e1e8406ed10501ba0ddaa10cd3d18d24c7c0509425285a5082a18c4bb046202ac250542f85be0b6c16093b30bbd50b619d83410cce1ca42619428a72731146008d1f043a4e4aa15c04512b95086a15834906fe48e41d688a51106228c44b866323061ca47da84a70eda2e3ca1080d3256604846508313062a0d7c0d88bb1272630c291cc39724715086a1083aca8570cf49f55429a84e4f1c1da94131a3d509e1bf8c01282e2f1aa12cd3d18d24ddc98f522380e2488aa11c07103b150864548857010603da050c0a1198943be0c98212814343bc050941d8e224622a0dc5870ff949ee3318726a4730e5460c40a1814246228b3c01f01cd028693d86e70dd61c3c38683870fde0eac7da910501424acc194923907f2076c0c982130116506c2268515224e459c09d541b86521a9c1e088f7243a459c3cf813a81430eac7da86e70dd61c34359941b05520d240c982130116039c05380a121f14f2e1608376a4f71b9c387870d070e1fbc1d58fb5220a1e343e8921d07820f0c22650efa79643bc93d53fba74e0c02877d189054a43bc38a8717070e1fbc2d383ab1f6a3bdc91c816b28220d248c28554a4f743bc9e5927b27f61964333864d2839507e1bb91050456177aa0ec5a70756209491c816b0692506e1c387ef057a1e841bb8229045650668e280e6a7f743bc1c38723094e4fec19d819304c2098c1b680af28324604454885701ea03e4069807d2566084c2d3807512415066a0c8c44a7f71c8c25390ef076a22a442b85a7075620941a483ab0b4e0e1c3f782bd06521e843d3837702d608a411580d301ce03d48e280af27e70684131527ba1de1b9c37187ef0b4e0eac7da927b0cb2199c9f99239045205ac07391c50f420d2293dc729094e0dfc8778d3924f60ceca0c918121ca4feaa0cc37f1832505e1ca83b1282722948699364a4f73ed41d585a724f60d241da9057065222a40b5885701a62e3c0f180f6a1df0e1c3f783a90542089c8778260a7970fec33183b51152215ca0991890cc64f2c1a083870fde1c5c1d58fb51dee1f44a0892b307f211542268041252d50468e8941100e61152a09d3cb06821ee41c386fd0fde1ca4390905d24f6415c25386e30c2a178c1d5863f220a23fc8a7941303c6078475280f71f96034c0cf9415a52e4acaa09c2331322062c9ac81a11f95504603391d09def0e1c16d8ef6a81f011c1ef540d803604ea98fd31f1989502e22b844d00da44d2a04c06b03a54ef603392b2a63f0dfc9de931ea80f03ac78553af8d124eba9fec7ef07524ff4a00c38702ba0b7487553fd815e4fd40678b8523aa4bd29fac0cf1a394f8626491d520914c7e1bf93e127ea0ed445290d3263e0aac9fe531fa8020cec9fa83b5114a434c1bf87ef07524ff410382090b4e3ed48c4827f051205ac1c4910f87f218ac882837705821ecc28a8453263e1154887940587a613229fed05d27fa1a547f48c00a8034fd49f5d3eb0fde0d2415e83a50712169c7da918906ee48e4341816b27f3029c11853eb87521fbc1a482bd0712169c7da918906ee48e49f553f5870e0ed445290d327ea4fe40c993ff2802500e067826704563ed499d9188a8030dfc95e8fe91a3d4ffe1bf93fd9fd235529fdc193070e4d9c131815124d60c029fbc62b27ed4fe61c387ef06920af41d28fb523120ddc3d393f784561bd29fac7ef0752089c87693f3053e0d229f9c38704c24fbe16d8376a7c34f849f753f18b4e) (ReplayFast.packedGroup 6 0x225c6508d2d036204a418a4ef79a7a1fbc1d5948123123bdc74b871529773a3c0f08ecca96f0b2c2488095296e52e60418eaaa96f2ddc0428eaaa96b0e84113838703260cec0df826122221c3410854b38b4e0eac15454b1857e040c17c5479a8f232baa57c37f0ff552b63d48824a9571d6c97054a98ad6204aa53d39106ed529635b9368a947133483954a19e1603a47a2549f89621b4c383426d84da2042a4ec0c321f1526e03e8218a93318ac3db53a7870e4e9c17c549781d23aaaa4ac193054a098aa49c6971a41524605780b902ba165c690548f8eba066c17f548d8d72098a9acd1890dc64d62999d2db06fa220c999548ba3aa34daa44d0f322f1521e0cc82f8a90b05fc17d54838d762022490c3a90b4e43cc2ef91010dde0a72154c92105524fc2a40c3ab0b4e45cc49093f0a8ff0db4133547d8fde1fb46af547b8d6a201aa3ccb9f0362311aa3bc6690fc9400e1b58371200551d67b194738ae615fc251547182fa4e4aa37cb9b257a2e12906c571241950fea1f816aa8db1fcc1158376a8d70e1c0d0875d05f550ee2cb9464a6eb4dd41395431907203da1afc387054a064c1af542f819e50ba40dc76d1f690d7e17c82ff26ce1cf440d43118cca0a940c9821084db0d7c1368310a8230afc875527b8cba1d743f0510181ca44027eec7470a8e3f728b3c11d06a144fe26186b90e3d20669b28b9c892334f463480a109222064a1d927b2312459c97883890756169c3f786e3227e0ddc11880130036029c055816b0276161428d8fb4a5e3165ca14513f85820eac2d382a90dce1b8c8b387ef1f6a44fc97890330e221c5ca1483d3093d4bc61c4910528a61cd42ef93c7148144fe15f82c1071244140ac90f30bbe1964a089033054e0854046808b25e244fa8b3c38907561fbc8c486e322ce006c15f8f6ca2cf0eac2d39189055245c433187ef071244148b3875d0fca504481982a70e220854220860aa823066c1539032a4f751ac93d91890dce0eac3f7838706ee4e441158229220a169c7da945b11ee1cbca0885c70d6619640d0826305f21c5c08d8155023a127c01284652861516e1c382fb048e40caa08c76128b54e461c3824d272149ee8c486e70dc60b041b883ab0fde0e1c8828fb50f665044a34927aa8230dc437386e305820eac3f78387220a169c0ac80c901864b7487993050a12177c90e92b30cb206841308717282151ae1d587ef070e44142d3917123121b8c373946b28b61d749ac802322cd51ae1d591710fde0e1c8828371057e459c3ae81a10c7a51a28b3cfb50f2a462437386e30756169c8e29167027605aaa34c3870d6606841335167a3121b9c3719359238a459a96ec159019e4b72a33c07503ad50eea1d9188a8c31d8417e545d81ce4acaa1dd43b0b4e1b9c37193cf074a0af43f78389220a0ddc118801f014e05ac09b85551f6a1e9c32c9033054e1c5c0cd940b0c0a4962a1dc5a70dce1b8c1d282bd06fe1fbc1c391051f6a1e84a2d873d11ee4e7c3d483a50fde0e1c88285a70dce1b8c9e787fb0b0e43cc3d386592066155438b940aa807046c08e8024a7ef1d8417f493d804a04740d182f890371a243fc481989224ddc69e4491814231a469e893d092246247da945d287a1fbc40d838720664fdc40d88190c56518416082ad03261fbc1c3910506fe48e41d988a521a64af41c387ef28ca500c2cb867b0d7e50eaa32d3651a3d518e1c3837105c2097aa30c37f24720ecc45290d327fd51767da881b0fde50f415e838727ef4fdc1bb545b870e0bec17e81a102aa50ee87985dea827355462193d5a8264602248cd3d09224622490c1db124201c495944919a7a31a4050893d09210aa6154892100ea05aa248c4910b8e17242e1865d0eba50ec9ea87950f2e14b4a1e923906fe0fec1c381a124b20bfc088945b0766229486992bd20660ab40ee945ca8bf1afc9d9545d84663f5c0a8911d04ce1804834545b9886352c655918102525142248c491287b0aac8194491892219a486fc2ad2065125e0d8900e8923169c1d58fb522e212447da87950c560eac8b885a7070e1fbc91086f504561a041bb82bf09b616140aa815921be0bfa248c7950c560e1c3f7910506fe1cf43e484910bbe272487991810b0e4802248c3870fde19ec115868106ee50f415f82e309b6099c2c284970922502a49ec93d231234f2a27c3d32815512e1b8836701b9511e0e0808b04295016229940508a949661b8836705f544060718024927b34f463480a1127a0ea43779447289e3ed440c944b0b8a171c2e4925928b61ecca2e86030bee0bfc81982af05120a1410a808d0fde05ac0aa9100a8bb40cc157819b0cc24ecaa2dc2bd07521fbca2d52598b92171c2e288190dde0ea43f786070bf240cc1578289050a09fc10a808d24b21ecc0b5859722034c1428d9100a4b31fbc15e9258a8971bb437783a90fde512c160945ba06609fc92c545985821ceaa27cd3d18d20284a27545785f60bf402481a8a8ab0e541d95453934e26a42ef544f8dda24f4a2786c50bfe180c2fb87e505fe50ec2a8879720660abc1448285042a454c9595451829221a4455544f875245c4a2386ed0dde24f4a25865d0eba4ecc0cd944d855e40caa25c7ef24f60e24882544994f629fc2ef54478d9e24f436484c906fe510c8ea89312166511634a8be4a887)) (q (ReplayFast.packedGroup 6 0xed4453886729724f92189c08328dd088e1bf81b304460e641d988a3114a4344869831314520d0419d93ff297e328436988110ef234e2514c31306fe088c0d983990766229c43388a521a6228c44587e9055a28a419e8a2d1a06020c9d78b4b16b2086c36993749a0728b495e8e130fd20e1c75294092026340ca17949d0222086c0a2889b060e3282681d46f186206c464d4a2d9736310c6558a2b810606c47529409202528a649482229097020c5c7463b8b42484a189c37f044606cc1cc83b3114a434c86f8a2b0366088c86f819306fe0e641d988a910ae2294869823305963f5c49487b9062618ec36bc08519e118ee81981dd1d56082c0fa9079202a17a430a818b10de453c42588ff0c8a190495e84b701f203dc018809b017d0c4e3dc8fd703ba0fec3348313042a41e489785e920da3ba40c5431387f640cc0ee837f07320ecc45290d3041607d483c90150bd218540c5914f11fe4d943224223a96a088c15e833b27423d72111d23906fe0eb445290d3296a0b2c248822320660d0436b4223a4720dfc1d688a521a652d40c981dd0596124418983410412081c0f98d0303660dfc1d688a521a6229c43388a910ae228c16584910fd20e1c11993b71d9a363c6c68e8f1d2e17a431d8615031621ac43786f91096088c10d889b060e0ae42a2814a862748e40d9837f075a229c43388a521a652d40c982cb09220e1c18994131ab201f469e80850fde33fc5148a2d257a169c1d58ce905520ddc06782150582438432f86530d5a177a6acc1931ab1504e93592589ab349ac75582ff041604446ac87e4a76f0e1c6558c91257a326c9db942ea72304446acc52d02990c4e91c837f075a229486982cb09220c4c681c08505710c4e0d9923906fe0eb445290d3296a064c7eb8e271c4a22a442b88a303ba0b2c248838704663aac10581f520f240542f48615031621ac43786f910960c4c31d91891f6a0eac111862b220a0dc4115945b2722092ca0988f7257a4b9ca32463b9ab2357431d8d028447225c3f48fb507561db41bb82b10446226a189ccab192218ec65642238626048409392b30372034c11180f101ee00c4a6080bea96b06cc1da88a710ce229486982cb09220254156837f27ca020c75253e5870e51bc5bb942f010a4ede08893b6a75f06cc15683b5114a434c1bf949d275e4f92a4ec387285e033c176825ea71b0e9c87549f38d664e320d9cd3b03660a8411382cb06fe52740c990f9019227cc1a08665232e12441cc90fb0326530a4f9c1b3044e0a841c3949d0326098434490f9019e52d41bf89f307320ec445188a521a2434c9bdc7fd0aba164c4098c9b0ef2347a4f9c1b305425274a5a822721f203240c989f3072a0dfc87d94c293e70a844f989f126f632c2878c38706fe0ed445290d321e152760d9837f076a229445490d311022e3c04182a1044e0e9ca63817f033e52740f38e99035e023c0728292a98f0a84a62c22729870e1c878549d874e089c1c3817f05da0b6c0f390eb035e15dc6b8829302ba039491e50f1a75e0982750cf8707be30ae064825e938f0e8c1978121026e052c2998d4e938714cc87849338f3a0d7e09b8332836734ec1bf81b303260a94499839913860d043328311043201ac87d8179054a3a841af9139023a046c2e78025239252724e1c93307320dfc87d8933073206cc152819303ba0dfc37e823305963a844e183b107f6199c45190d11f96415c2f4818b229e23fc32186110c1e2042499c1b3054a064c1c382cb092224cc1a08665062208640358091019200f487c837105f124ce16584910366271c19d838703260af417c811106fe3a84499893910ce22b48c08c2b290302149dbc54502993a8619d8a2b857a49ac7ae49c7859612444e1c1b324720dfc1d888a521a60a9436bc55b0572151482841b383662e3c36b89c3067a0e1c1bf83990766229c43388a91102229486982bd24d60bec17e817f0222020c0f38145035e04841d1832e93871b5c494c37f123f0e641d988f3914a434c9b28d388daf2e3c0d982cb0922025436b833d29711b5e1da88a521a60b2c2488095171e06cc04182b90dae461469e46d78ab234e42a78eca85734d9468041e98242057495980af123d06ce1bf86fd070e48e41d688a3114a22a445390d11116225c8698881118a219c75093b706922e3c04186d7012a0ae44e189c7183230ac0f481b30a8a05340a58111061a50bc4088c310b220f2c25587fd0ff610942f586790e8623cc49442b981060ae465041e9a98607a215cc7b90dfa06c40f481e7290205bc2f494c314560ae2a61ce97225e07540e98ebd0b82002420083dd1d691b5e0418c370dae3282a60c59308ea1ff236bc3fb0f721bf40d881e903ce05bc2f4948114ae0ae6a608811200a1b5c15c92b4a9831dfc3c192b590524ad2a40c2250daa09ca9dbd23906fe0eb445388671152220445290d31146225c5c7808329024edc04a8eaaa76f30dc3318083070e49ac65081b1276d520691c837f075a22948698eab28124054a4094bfa6ca3112a40c1b119413bde964912f03a601d42934ea18596124404a923906fe0eb44518ef7297a0d245c78d3d01060eac2d3882310421b9c3b687cf0fa21e547518ea107e2520474e840b185552f604a8e99296f020c0428b769def0b2c2488095296e2e3c0418ef6a903) (q (ReplayFast.packedGroup 6 0xa9c38887190ab60fac3e190db038e1db431b491f82c6445a11ecd3d00b650f461b920100b62fc4662823d1a7618f61be891e847b016c5f88d3b0f720df410e839f0fd6016c1c494df278e22944538d0d10ce165c83f90331c4a08f41538361015e077433282b102ba1f9483c82fb022214b42f281ed0292053480a8055010a0c1c0dd423d91060e24a42823d1b3605fc31e54f180ee04ea900cd3d240234eaa77c385123e3312900c05b17e21cf41c292011989088e1d18222a78b0af49e25485910652141b054ed9846311c5d88c4906fa4806a6f8591240153ae05c884b01e14e7617d837702fe086c11f4c43988e4e7462154e985f6180ca2b54e781721a7412054e581062e7a23cc545079613b42b68478a9c7165435a8808a6eb0e7c4459374a9c304dca0d54df87320ecaa6ec083029909b61cd90d1112e09b444d54858562521411e54db80ce023aa6cc5a502d505160418144a9ab1e5c19954cf8cca25721afc2bd06bd53364338146a987169409b816aa4cf18c43d74ed987360e7c6584e7f8c661eba514c1af04e1207e373881e810f03bc73f405b810e016c970491982420522154cd550a8e053202dc08700b60aa41d39266855328a402d829f2065016e043838726ba021c3af87570eb6166451481930fda0e1ca6694c306760bc416f815d015e533c02d83ab0b4e0aa4882946d049243cc2ef83b51152229c42b88351232151c76c4fab87d6149a76cc0af0e7a28a40c987c50c72084c03e8faa9233355468f84b101f201f404282130caa340202dd4cd299e021c3af83870b32530c178815d01920f7c514833b0eb61cf40c981dd046649c4933868904b205840b289191f9640ec7bc8f9f1e8a53540b783b9269600e402d80fd1db1533e1c380870b32530c178815d015e53346118cbd0b1e533c1d59266a9af215c07c54cf99aa336c93886891229530e04394cf299a28a40c981dd04660b2c8198fd704b2530c78a816500623d2c0c480eb01d221ac8398eab233a13340fa843107f640548e1906ca9ab30641da8927286924666aa8c451a3e357425886d312320ed2a69c5a721e5533e9388086a76f188c9db54cd810e437e35b9270a1b7437c6224fc1844e0a7c130491589620e7c36989149f57522c07c4e899d123f0486d8ea29d133a240f181e51f5528a6514808729560d241d19266a1bf50d460c4a299452021ca6690df0542530aa53c1cf0539074697c802503a204cca0d54359892151ca674a29a1be089c04387ed070e5334875910521da1664a1a82e505c6529c0ae86b70d56522451485cf0de24bf2514c7ed0b32529c3558227298e50448808a2925f2073c14954cd874e437aa53c387299a529c1b882e304c153361c3826305ee0572a1ac5990fda0e1c40494d306e250d41c382e12999534e1c38377049e0bea86fc08724e21adc86f54898fda3ed48c485a70c56522248cc919115153460748e98a99f1de43e154cd84ba0572933c7ed070e1664970927105e20b7c933815ca9970bc40ae54c99d4a404c0ef8fca9d133a240f08e90a98f0e1c0cf8c2aa98b173c2ea86f0a9870e1c9ae87ed0b324b8493886ab04b21ffc172815ca97f18bc37954bb8c5219b2a5ac6d320f93d0639e82f11e821f0aa4ec4d50f1e1d54a2c546f8afa05aaa2dc449012950e62008eb6a8370af419754138ae60572a04c55b20a14ef603493bca8033a940338f449f37020c0d891a300d2019c7cd816b0252169469653ff827a375a9fecea527cb3de409e8f9ea34706c47484f41828204fc7424ed981aa468a74fd4a11d4939f673e8ed901de3d0273bce7d1cee03ac74f53e381063a629dbc62510494ebea5d8e96a75b335c15e8339026e333c29e87770aaa43129d0c3770b0602b29cfc6250f5d4dee26d8584a50f0e7c806528185c20dda8f1d22123a1465e1c3819f023a0be2878c067250d021e0438cc4a1c30af43cb8330a0071bdc83e4a29819228a265ac08519693e56a588ee980d204ea6c6c0752395356646988649a0701a49404b9b839a0a52516c06b03b128a61c3815101864e4c17c42238266478a0d9c5f500723e52043cd3b0446089c1bf8387010e0e6451483b11146229486890d30366064c14f834106760984a4e868926f506ce043839906fe28a41d888a521a606cc1118d37257a212c1d383871a0615dc2be8e151b1e2e6c0ae811d252e28b2681c387074e43ac16e942f1a192e6e064922b145b23ec0b54a29810e0e64111837f145243ec14f8193298928a6514837f010e0e640d983b3114e219c45290d3114643441118e2721da28b495e884b074e389c755809524d6343487582c1070e4414a1794390222492c35f86ad029a00642ef852d0ca21f92516cb9b24d632ac041907f1fca3aac6a580950aa21f9483b844309ca41a2514c37f123e021e1118227010e064c14f90f0810f28a4165849104460dfc0d98095076a229445488a721a6215c43380871a6e4af49f28083145a348c6c780cf0b2e0e9ca004a2da57a0e1c3f783a921d60b74a1793e327fa1a24a0d4087945206cc1da88a710ce229486982cb09220254111837f069243b415c93e5010e363a514c2cb0922088c11381b3070e28a40c9829f04c243e406780c9232e17dc36187f30baa175c2e5867b0cd6400c8758f5d07524eb2514d39f03660b2c248809506fe) (ReplayFast.packedGroup 6 0x4af4a228ece90a723cc0f4805b05964b6c151939110a632140428c9127621242429c8f325b60d040f482a3071233141bf839507662294869926b10a6119c1d382cb110e34f424887ef0b4e0a6c7da9189220a4a84376922d0aa6197c3f2488786fe0e541d988a521a6214c77e8467114643440f483a707123f94713910514b2057c0b193e52995214e1bf805b27da510a070c385257a43544928935043e215c443936129ce03842f4818f229e214a9c8c8f325b64e44642805b178e4f1c64d859703d20a8c65582cb276232c42488c9122ce132c25b8ec4a76332ac5e3869506fe4ec4a6f539191e64e4496d5435874e0e2413e9434a72333141bf83950766229445390d310ce49ac1a08eab041608043f2939105fd53b636494d706fe510c1ca83b3114a434c95e93a917c9535e5e98cd5197a0e1405c92bd0962535c49a5435a86a0dda96dc84b028b3284479805b055e05140f49377198a0ed445190d125b64f1c6868d3d03d2509c9f28efd074e0e247f2942902c64a5c6c7910529974a849828d2ca8533f9452c54279dfa0e9c1c4827d02ce50d447d8d8f06ed296652a8a58a7d74c149f2c22d018a4ac2915c0d102b905160f4805b11e60abc9bb8d3d19422e3c02d81e917e20e9c1c48eab1c4e441466283b5278e228c45388672456048494b8145029601042739068a45743447f28a58925308dc3fc48f380b640cc479833b067a4fac81988f31a7a34ec662833d125123ce69d922b03d240cc16588f310164ddc05084cb209203bc0768f0b1e8a05440af93e4a813016ca13522b9a7648aca658ea5101640cc02d82cb0142459ca0481590b2e14b4a1494f717a5532e69d88f3a4564f2c47983b4a97b4d946ae53cb80b64f2c5f854b78712034c88080f1023650ca915d0330682212c69d8ca12066016c0f483a7071238547529105296e0d0404a83a70712057c0b18069252e48ac7a281d92496003401f8f0b01d60dc40ae813b060241242b985510f9610c429054b79f3e04a45f88cc5278e296652c8d2d1a1a4b161d385a502d603940718efd286a009408d92c4a92304440ae54899ef251e681d84e720a14e860129101045a4e82918c133246151262ff86c4a86b0afc1b9817d08ce3bf49509100834704740d182fea7970e146428cdb19ae1de47ee532ba1962052978d249023a046c88092ff052e073c012524982f605e414a502da05a3eec11d8f02a3670be4a4281a8a1b7180c3624f6b9d220bec0cd94489e0b070c14b4ed9857a1d743aa93aa9d231fcc8d94e7d826604b40124e7783b201d41494b9d8e8e2e72624c7f12795076614c82930c5e0762622c38b24912d2e995818e900f539405094b689c7029c7b5423d81062d9a0f4c1e90fda0e2c86d823c850f441431e423d83d2016c1c587ed047a138c15e83a3050e0dda36bce771cfa03a40768f04850f16641c5927125c20a1ca6544e389c64b6c76c81e90b320e2c11e927125c21a24178815d015e4ccc66244e383d20e2c4e284e30c7b166493894890cf64622271c05b1762308c1be81e90b320e2c3f6823d18920e641d688a910ae138c15e833b067a0e8c5a58c4506ee020c9c08c412986034c05380f101ee08c405780b9094e1a1433f84a11861138e11e805b1762308c1be8c4907320eb4453883503d230642718341188a50d497044e3847a07a4a5583488573165440386a9291107a669d805b047a07a419d82a7198a2fc415c884b1d490ae619e833b0596025431e80a083d334ec11e8e9109c6202c02d82cb014230dc662923925e21b5ca5e8385075a229445388671152215c86983891a720ae42a7814d029604440f4516787123e6c08e803b02b93e6e9de80909dfb165c1c491669d23138ca5983ab00b60e2411e8341054e53b46018c47173e51e465780831f363a44925923d29223bf2a76c05b047a0d0415384e310160b2c0508095296e3a92271cd3b1a7a138ca7792da89c708f41a08b8f09c63282621d24b247a0572271c05b047a0d0427182a71455138e6248c2318320ed445190d11fca310411e8c23188e016c1da88a521a62ec49e38c3106822d2c0418385054e3a9404a855120a253b427187fd0d12460c62146758e5e19d43b054f999ae14f466754f799ae32f42a380b91e0d521e1c4811d290d50d639e9434a9eb19a404854f390ce0522a5ec05b18024f545e953bfa77e46029b0c0b926c124ce1d18932a87b28fc5208024a54343cc2cb8a40a3c352147cc82f889b749bc8f094e6847b0e2411e87ef09b6436e2cc927107564624882867b2911136e02d84db28791cd61d292a089b7331411e87ef1016016c1c482cb0b4e0eac8c48fb50dc61b9c96d84db296634ec24890db0b2e1cd4a5e865b033608549de9167012152f615394bca1b7124486d44dba3121b9c37183890fde0eac8828fb50b4e0af48c287a106ee08c400d801f0156136c2ef858502aa521617c860705f9436e26294851a1a1c4486d9026a90b1314686869d21b641c296dc05b17e1436e2558cf0847b016c1c4823d24e21a2486d8cdb189230141cb937f114a220c96d80b91a4651eca1e50db80b650f41c4823d28f633141cc92e10eae1d6c39e92710d12016c86d8bf126fe229444192db240302e46865117a662090a86dc399138a27245d88c4525f64dfc9c08547114e40cc83b8c41106a))))) (q (q (q (ReplayFast.packedGroup 6 0xa044038fd704fe02d480a8f4b20fa186c02e81b901d203ac43b82a90e16453c2f4818e8103119c34482cb015e05442498499048223cc10d837705be3df40409069006a0fec2fa8b4a924b1b1c264948b1d220b7c839464fa5c21d7c3ab838b24e20a8ca3d864f003e00444d48a4101a202e4785464f85460e2c3f683a7220a166497d86e50386193c978829702ba47c43da8199042523ce1be824283a301a43f681e9074e0e2c882863d1a7a016c03492710d124b843ad838b0b320744178815d015e33143f6875f03d20e9c3ab88f31f8a086c1cc8bf126fe0df488b41d183d201a43f692e10ebe0e9c3ab875b11e63f14116838b057a3a4402d91050c7a16643cd8cc502ba047408d880703a2530c5488a85270229d2479c06925c21d6c02d8349289a016c03492e10eb60d241c5947b11e63c549008bf091e701a41c592e100b61d6c1a4947b23ca212c755488782be4ff2429c38b29d2202240cc2fd00920bea403c16721e644023cdc15123c11766009800901a102062ad8081014241ba0c5cf1501c3525c7a540a19a6e12dc67840818a8a151c680406983d2016c4798069057a0e84040838901420cec15780e128fa1e6c6af40e1810201a4050833d1ab60cec66c805b18062a2c54381e907424e041da8d4f1152530c09b92c510ae034ca758d20814307a403482bd074202041c48e9115162a1c479923101421fbc140837728360cc4116812d127a1e9a050c1e900d20af491883a1010233641c48e9115162a1c6af8399014206fc8eb94870662057c09b812d274217640a88ed905f902860f48069057a48c40408cd90712016c601837d15162a1c47994e5075a229c43389c7050203846b9924b290902060f4806907420af4479805b01420cec1578389031602043f7879b8b4e1bac1bb93f104fa0ca40b5418b87420c944434081810201a4050833b03d223cc02d8925100e214c1da88a3114a22a486890d310ae062c0af8163026e04b43cd93c714b250ec40c946501063bf49f2808f004a363c879418b871207a41d082bd00b60ce43b6818b0f364f1ca1d893502d609f41bb8c491ce61eb45ce85cf28ca020c77e85d1296d24d62cd8fef2979062e1c483a1057a0c1413584f7298609f414483771ce637947378dfd173a018430d81bd10f6218409580fd0106062c6eb485383d20e8442983291269214e02d8bd3070a07a41d082bd06721db442949918af205aa403c08100d202840f483a1100e0ca409b8935132229665468a81270229ca4c8c05b010201a40508807026e1e6c1c2873d03d20e841948935076a229486987fb0aba4f1ca1d88a321a204b40b1815f124a34f41cc88150d9e0a741ba822d21e6009477e8d1f2702345a49ad3ad19b5201e05082f10e7a2494040806907120cec0f483a1057a0b2c19c876d126a0dfc1da88a3114a229c86890d3106a1fec2c3855d02ba3fbc91e88071aba3d0474349358eda016c5e9838510a52496034808103d20e8415e805b01ca04cca61816b06721e6c2cd876d070a214c1da88a321a23fbc7ee8d5c90a73f7466b40a1871207a403482bd246202041d088f3014206fc8eb94870662057c09b812d028a17662ec85db0ba21eb22ecc8530f5a1764a118c4890a7173c315942d00491e6e5e98c01180a4e045fd40a191e601a4040805b03d20af41d09231126a389c14083772836086c1168163026e04b42aa80a120ee2494a7c92a1076a00944528efd21a65192040c38900d20cf40f482bd11e6016c42991d70546058c19e83a1057a06fc19887910f363a4404082fb05fa3dac0bb819b21b605542ef945321e61a547344081867a0e8415e83310f221e6c74894490eba02049d4945290a707a41d0833d057a48c449a88530022264404794b8926b003c882898f011e020c6b94887850651bc140485383d20af419e92310742016c7488ed928ae068c17e811b02a24e820c5d24b1b1d05163f7925d2311038615e83a11d22073413d8c490bbd0286600854720ed02061d08a7f14f64eaa03fc69d1a3901a669d88f303d2214c034814500fe0ed445188a521a2434c04080e101423282070cefd08ce0e9c1c487ef0b4e3ed48c49105254250d413f86ef25664f9462493050f650286479885300d201fc0a283b51146434445290d306fe016c69e8bf11a7234dc7f18695253102061bf805b05961b24a2192bd17ca326c68f8695010a1ff483d8ce90aba3f8c050407f80b6051415781dd00fa07a41d3838904d60b2c5e98a13141e32d466a808100fe1a540708cbd27961fbc2d38fb523124c7ca1a827f0dda1bbc83d92b31892177c2fb910e828b07a4151884a80d307a442983a7071223cc1658145054601a440587ef1f6a4624882828904fe1bbc9598c4907f21ecc28a818b076a124445284cb2812434c9e3943b22ce3af47658ec5080a33c20c5c1e900b6284ca6b8efd27d501a642993cb076a2294869806926ca32b2034c8f303d2214c0a282a327960ed445290d303ba09ac02d82cb110e01a4a1381f30412081c0ff8e811d2e3b34747805d0c2a17a40dc8877229e062c0c780b5006a39ec0a88e8480d3016c47981e910a6051415193cb076a2294869888708ce228c86883a707123aac7138201220a01a4a148d3c80d33bf4233838902be058c9f2806929624a84012488786fe1b24a769443040e) (ReplayFast.packedGroup 6 0x1a2440a93f52206224a110c05b18d234dc69d83b51146434445290d3053e34e461b8ce9115d07d6662809d00b608840fa870918d107d670983b5114a434c44788a321a2016c5df83990fd631dc53e8d571aaa2ffc45790e70aba1a3c34d81f51fc63fbc40a8cab0eea224c40b81bf0662404a110c05b044231a24e3c3451c4d0886662809d04421c261cc8d3b17e21a548738d3884430aac13583b5114a434c44788a321a2016c5df83990fd631dc53c8a7d1aae35545ff90e7115e1a6c347855d0ac63f8c7f781f519561dd411081bf0e120cc4103820911fe407c74b80850c85027604e8d3c8e9f0ed49f388a4813b271c970875907221fb43a7809d198a016c62083b5206622943eb888f20a20e9c5fd935d044e3a841bb903b26ae139c7bc4c4180b64b8414f83b5114a223c5fdc73d17e231a4650850f8702143a5a5c04904bd271e66283b5114a016c4e38c6894b30e34067942f04be04440bf82d280ff01fca498c02938f4f9c69d4915922e355a439c37b06fa2ef226cc2c309b11d3e04e833f198a40cc1da88a321a206fc19f8873240204dc927422180b60884819829f177e0ed445290d311464344819829f10e6157469d874f0ff921ce1d081bf07323fbc40a876d0d9e4b544e3815f05391d3e34a8bf0844306fc80a830507321fac02d8c771aae0dec1d888a3114a4344348826b036e21dc869888f14fa05c47129033053e2ffc38491950e9e1d1411f822106611c2634d868f03ea4632348c61b0c3e2042198c17124ca06da0fac2b70e8a2d2c44d409d83ea4b8439e809d198a016c1da88a5111e0cc46078c1906f6143e1598a58896309641554331998a02740fa92e10e7a0cc41da88a9106e49c434486d30e0e3d1c155935d23a90cc61cc805b18ee32ac136c37b05660eb4a1488a484930dfc7fd41f5986e07d47b58d3683eb34dc61b805b18d233141da88a321a2484c2ae88a521a60dec0fa86890ffa34ea0faccc506f60e641da88a321a21b4c40892130aba22a445290d305560e3404e87eb0f72400c0ff81f524ba4dd43c1877f02e6086c1128267015e245c6908915106e215c5448d2109621a4407c8709105202149a641f591460e343f580cf04ce086c9ba8ca0835f43443f594a904d9027604e805b067e40cc97087530eb20e4493885990fda0cfc155825504960964355815d074644141bb82c3023e004401e85df0ca62fea04eccc5067e016c1da90331146229444790d3013903861bf87fc813b0e6419f90d118821db41558e2501c20ac40fa868904aa09647eb8f15035e02741bf87fd181e33a463b409da1a20e643f5837b1136027412487fd0aba164c40a8c310da634720d7c3a3035e311a124c031071a08cc233942f017e044442682d710e217cc8cd41f5867e0aac1cc8c4118d20cfc83d876d01c20ac4119837b10e607d40fb866904160cd42668eab02be41cc0768f4a83eb1db43dc90790fba178c308873d05ae0b5401a88eb229e23fc320850f0e0a0feca5140e18746389c124833106663c540fa815f01c121ce3b6838d067e50bc067811110e607dc10192a904cd21ce78a859720f61db43dc90790fba178c308873d27120b641fd8872988342043ce8d4b188150ee3b687daa86b1e3c26a8520a85b1e3c3cc921ca853223c52c542789ae043c1b98584a34f18c48d35423895603e2a04c11925bd43562e090d48a9f153c0a653ed843a0e041b053eb8d724f42648c0851921136619f91d6859b002c26c423f91060d84166823ea537442c94d53e7a1a6245a9e5c7310ed14ec6105903280ff01fc349944480ff01fc5ff535d871e4d72993c38f264d4eb61c7837691bf0ea411387ef06ee237c39b8068a7530cfc19853a1896e132c8245391832e098a9a7c19704214cae30186c2a63f02a423253018036005407352fd856649aa978c2b305a94b6e14f81bf0742444296cc39926554b16a7a820ea5333e0409e8fa6858f1fc41638376a4d71d442c881191fd9497664d8cab257a32ba900c5a11a5947861bd94dea39b1ddc3e151679ef244de0a88f0aa22f19a48a64c418eda1e7440985a11881443e0bb8179042143562e186fa9ed71b4c7a3c6f720bd224e61b88178da634da31dc0e702d509d60948892835f0e7c44590d11aae18ec36994c3026e034c40b81af04e918ee6ab863b1a9d352e1cf8813102216843698d4a9e830e541cc8cb090b321641da4f3f8472226a740d10d053929ce1088a73042d20063ac88009cf70e94a564d5d838e0cd2680c6270bbd33a62ae921299af00240734cad8746530a5fdc1c704292e763348216950b2a147e94b4b846e0b52546c6890e412a161b891d694f70e549bf4a75851e138a539c03f25b1224e1ce8785239a3f92434c14d10d2224a52cc11905ad29062ff9136938f09ec954493d9e161d947e54817866a493c3b68d4f0b42205a13cceab24963df213ac27906b209d244cc89921f924d609f87c2924b1b3c97e48bd809a22f2479c00d002a023a327c26504c2124e0228eec855315ec24e41e99e1e3a9c0748f4683a30df411f40b5a69e0c02040cf0329a23cfa034c6ed27cd016e02d81e900d20744327838b0fda0e9c88292e10eb649c434485990ebe33140ee826b05960ed445288a9114e220c41b8867124a3bf45f8808102ba044417882e502364c048198f1506ee)) (q (ReplayFast.packedGroup 6 0x41220fec3ab0fde0e4414341ed82be028404e83ab279e0a6c0f6815702a63d14a508f0b1ef23a9407593bd1dd241240068091088e10f4a3c41ed813a07b41d5829b279e1ee402d8fb50656048405081dd231218ac367876d0b4e1fbc882863d06ee05140ad868310f6178432f823104d60a341fc90572026410430a8fc90df223f432283fb274101fe364807f0992522c82241ed8026006c08540a1813a0eac2d391891f6a1fbc05082ad055e089c144838d06ee05ac02d832a828b4a845458a7f0492284a085c3ab279e0a6c09d40a1813a0eac050838d053e46247da805b03da042c959933b028a51b20f6c09d075602841c6829f23123ed40f6831d0ff107b604e87ef1f6a46241d580a1053e016c1c6810b256618ac10f8f15113207b41008195048e0cbc75582c301de41cc26481fd285d226614f8899065e0dc48b04899853e07148f1421f819e087a085c38d0215224e9f48caa90fb18549a3864490c3321465782491935056e0ad8caa8e1331ec6238cd9072e0dec44c415b99aa355c1bf8860828b4c04348410b86561fe2050c09d0756169c8c48fb50556016c144816b0142042c1948344821702741d582ab0b4e4624144816b1f6a016c19581450216056a195c32b0e11056e0ab818a821702741558fb50756169c8c4828902d60fe4142826b00b60774100810b02b61c240a2839102ae44547eb90151e2a41b483d93151f91056e04e83ab0b4e4624155828902d61bb47da862b0f420caca2981450722055c88a8fd71e2a08ec83d410b841602747da83ab0b4e4624144816b07f20a1413581dd0c56171408587b309ee145483b8f4b202a41e4836840b00ba1854481410b813a0eac2d39189051205ac7da832b021605140ab8234821717242e384cb099202349f28e7c814302741558fb50756169c8c4828902d60fe409086ed00b618ac3b687ef279e0a6c384814506f2056c0a990f310f6197c08581ff040e1f443e59405099602847fa889310fa3242449cec11d063adc75f8ec305a2102c630487d810a32d44258c6090f71e3491691c5004204ea085c09d1f6a016c1d585a723120aac144816b279e1c240a281570536062c774800d013a3ed402d83ab0b4e4624155828902d64f3c384814502a6055c0ad829b0dda1fbc9de80911dd2006c085858508ca0f4c43d8235846a3d2a43dc44720d23df4273907690c3335463b884b872a226240bc00b19ad138e18e84e30ff351b499d47758d7a1d6440142b98fde441415c470982121a421a8c4e306a11a4639b82c889c71fbc18e832906ee0a3c95943518fde0c74194837709c64aca198c28b06710c6e0c08b66863317fc3b4423fa1963f9211ec65108a508e61c6942e813b34f402d809d18d1087e2648238813b087c1c6809d047a1fb49ae859925c249c411f826b044e0e9c1bb84c92916412412c815d26ae0c644258ec486330c64839431383c6404a167c343206509e61a59032847b0b3c04e821f047e09e418d823d29ca0e641bd83b3114a434c189431b874e089c135838d00b613248ea8e4d1d8a0ddc839834306330c1404a83fb06360c6418e8fa7203242e4030861f037a21f446088ed213a01b421a842d249642bc84784e71f0109e604e884b043e0e34a178111047e0e9c113809d00b60cc41a18e271d5609e41bb801501ca01ac74082c88663016c04e821f047e0e34a1780cf08ce0e9c113826b059e08cc18281f51b1e0ddc88282c3058a047c8ac8011004e012475a82671d1e0ee435f86ad02de17d43b485df1da618340e68e971d560c6c18e8e871daa018439581bd10ee44a48a7918d1e76466c36883fb275e3f7c768423f813a08fa167ccd50e9e355a11fc2ad0e1108e6a459072846b3c540759072844305747c6825e843f016c634809d04420abc02d82350722087c7e58b8f03022fc211ac37b07320ecc45290d3055e1fac02d891517e2384c11a8b9f03023f2c95b893d1fb63f5411c90611ef20b3c1b04235a1a6384c34a92b70ff20b4411f8f79046a44da110c05b18ae027402d8b67055e33545e98181256e1a2434a927119b1087e7ed92af100507d6925803d002a047a04ec09d1a7903f61379012813b0774662809d00b607d407e821f053e088416bc345206508869ae92710d124b6c3678d37076a22a441b91d50e0d087e0fa80fd26ba49c4970873d072216643f68cc50e12016c34483b5115220dc10f88a5111e0964125815d022204ac15882b306ee08841d18c19293e326a110c3a31955087e6078c77293e318a095c37b05ad03f602d8c69198a0274095805b03ea4b843848399076a229444788a321a21cf41bd8d39201a03f4696412b80b631a4662809d03ea0ed44538835114a223c451889725c21cf41bd812b1a723284159877905ae24d487e412b998a0dec69b809d076a22a442b88a5111e228c86881f525c20e442cc87ed07320aac1d391050e7a34e45f8900d1a5a530c069827d26c20ddc68682b105860b5c403811106a102c610f80b1048503f61359033068a0c140df813720263e7c34881b700c221ec430812b056a03f416b41f5998a027402d81f504420cc41da8e15114a223c8698709044e0e341d38377056234ec1bf92bd18d2296468647098dee224c82f4331871a0e6402d8c771aae35541bd94df0e92228c45290d121a622bc3fc855d0b26) (q (ReplayFast.packedGroup 6 0x363a98cc7f30fde4c6299bc5510a414c6631686fa9c1b18b470653158c561bea96dc5e70bca38da87ec4ad0d2643f2966c4f90c3a1e2a8d8c2e11f7943ae30a8644a0db0bb43b24f338c2a46c22b0c3990b1a158258ec541118716249be484f8da645ba41ec3850d2a43f22dcc0350be60642249c2ef0925082e1c390eb28da1bd2101c20304163af2215c42b0b72428420490ae8b73103420f909c88573b2c76284051d7907de0fb909d21121044850420ba1121064850420384063b2c201909484070ffc2068eb483ef07dc84a83fd215d07de1f08405259902f667587cf0c4a1f3483b8b1d017a07dc75585b920da1014839820b206507de1fd840d20da498c96d40bd8f9e2c7405e8eab08864ec404a40bd8f9a1f3c83b92db163a1f3c05e906d0856498a05ec7cf03ee02f480a41f78f9e0cb40fb9032817b2c743e78625017a20f48ce91c2817b02f446191c2817b0164427815f1e9640cc799907301da02f478a93151fae080c8e0531580564cda05ec0ed00523d9c04d81dd03be3f5c3239343046641ec23a80bc9e671b847998f1503ba3d9a96dc1411f454706129942a963b1f1c3e78b1c84171124105482b8c424702105c20b10554b3684783ff21394b0e01c8190a56f0e642d092cd1d852c763e68b1ca553132c8574ceb8f9a1f1c3e785fb163b41dc83484e520fd2c566758b1509522c72675c4b5095e33aa7fdc59f1ff54a8625984b91621485e2c4859d242e4b7a94ac38703264fea932c38706e24f7a13ac2b304e93efe2cf837f1f7d15861bf856126f9497649194ae88d715043a385930fd213442ce929511c6239446990d309da1fec3fb835308d615ba8ddc37f0d2a46ec9bf50038eb6400a92ac707106e23a2922c54d0b6548061d88893115547ce3548f30a3c70dec1d845358b3a14d42d751d5922e1d449225161873e3a0a1ecc3d90836103c81a463d872218f2870c33d21c10c461a083108eeb0e3c3ba51378b3e4802899c035267121d60328874a22b16649c551138702495287ec58d2265432e1c4940328e20c0284cc39d18293fde2cf8ff70b5d406e289901a98370e641cb8395183542167698cb51d633ac42098ec6a0bb0e143fd4a278a5e289a822d26f1589406e03b83f6a01b18d42ef4cab893232aa751c32d0a410f6681c8403207d013602683d89d3b167c8be4e9b9d463a6c2008e9ca00b17041fb5003871620227fdd36f0b613fde88988e29fd7167c7f74fdb86d60d8c17d4fcf8b3e3efe1cc917c9f6f16cc7d9c48107693b560bb8ed49f5b11441e083d30bbd3dae0f18dec9e930e648b7464980e219227a3c41b21152dee7b18253093d24565bd89148a932e9c2a48b7e9e0f167c2d84ed39da64244201909e9dab05ec1304ed3881e106c8424ec386fe537a750c6030d95237e1c4940328e2237a559d27f22324d12324d2c30c923caa558c38b0fda16641bb82df10112456559891515613a562fc85fd05f53a4e2c492f69d1b0ed42cf936a99a31de43c28cd0988f0e6453a404d809a311a743c38b25f22022741c59f26e1355e15f8d569d031abc35a83de9aaf0dcc160937a9aab0e24a3882fd05f605dca014d4b8b2e126a66ac17719a934de3018fce9a3b170498c4ce98b1a162c5904cd7870e507a66ac179041d32d684c90a9081e3afa657c3871fd50f5e30083d699571804a074bdd88ee2f72648c06d1b290b9e17393ee81b31fbc15e80d898ef057c0874c61a0f231840f081e51d25318674581e31f592ace25a84a915652dee5bd8c6103c2079474a4c619d1a078c7d94b7b9fee3b1c0ef901a8a9715342a58b7a988f0e1c023804b27f531061a493a69857183c3214bffa01e3a640f1902a97f701bc038941a95a30df41bf89ae94ff0e2453ed10527260dda53cc8a10b6129d61bf91f294b34d941bf90fa927b434c93749359e0e08ec7df4915895e2dc2481c39b2009237e0ae80250ae6043a44cd48528c1224e45085b290f70df41bf8ad090c350c41da45018b3a14023fcc5370a9a33423c6cf491d5203a4788470980265032271c3990923432c80642b987560ae20a2c14502d509ce10e827286a3191c9578765093d0cae2fb9114863b181c3b1428d8e8e1d2c63d4287a0e63c540778eaa8493054497341db867e06fc9548fd282b7181c3b4414586560dda050c01b05863eda04ec341291d01fe04e80a100b601fc13c93cf059d01fe02d80a1028a0b5c0ad807e832b0654615415b871a0274050918907563ed42719032828b056c04e83ab05364f3c3f7807f071a44140fe80a123121b3c2d38fb5028a3e7c44981db11be4f820edc0a1013a46240ad92b31f3e40cc03f8fb50fa24144069838d0c560504a008ea5040a478a0adc09d07560a6c9e7807f071a016c0fe80a11f6a462431586cf0eda169c3f7880b02420caca368377044e076c0a2815b10f6065c32f821104261f2c9de91531dd250bc00680911f9641847bc886105a21c242488c5680ff016c04e80a123120eac7da807f20660d141a891850652054c7cf8f79027e07b62aa905080ff028404e8fb503da01fc0a98f9f1ef204fc819821f8fa2414203fc09d279e46240f692b314ea3ed43c683ab05361fbc2d386cf014207f40a2805b220a0ddc3488105003600540868f9f1126039c034807f0cbe165c82b815d0b0a122c242905d0e0a) (ReplayFast.packedGroup 6 0x2d3c09f8dde90ab000c42a8e3709ce375471188bfa716009a42ac855117e2a4c517938b004e262a517c003182e184c04f88c1120216041f0857d0a5a048429187c10fe20dbc3f78373065e1edc3158e211c024a945174a93807e4e2c54992971bb12a4e01f800327162a4c5a7802709ce36fa5a7c03f27164a5a45fc855000622fc27284e91bb637249ef8e1695274a5c6ed48bf80061f043098c17013e22fc46e84e51c7237c4395830d259921560358633807e4e2c047431d8e2e33fa001ce2700060c7473a43478fe21fbc31983270f5d0c7672c83471cb20c744c543478fa2131c60b938b0fe21fbc36f82ed1faa17842e08603068e1eb419384f710aa2a4c7188d831cb637dc016882b11763824894825307a211dc6d44a939b1e37f40f1937491db33e4321461d96fa1d445a74027807e0bb4479811e8007131c1f080030dfa389c013861d1c9e3414229461d804e389c00186fd0c3a131c60b831d088e38ec5498d831b12179c3dd863f11fa467427588ed1ad64f7c6b64a93800638ec2638e6300b2187460b85e71526341e47e919d2555009e71380031cb238ec18e861d098e305c9c58d07004e251c2f393df1b9a362454988fd233a3632549c6fd182e2a4c31f4d8d8c3a36326e6c5e70dfa18743dd84eb0c7e23f48ce8d6b1b1b4c8c27b85529a0f15f43b6858107c214ac2a94d05807e38bc2f3861d182e025c72a87bb0c7e23f48ce84eb11da37347b28ddc99ff1fcc3f78285297d2a5e6c290db1ae1009e01f8447066d000e00184c71cc639647378e3b1526385454b8e690fde442c2f38c172716009c2f78db108ee4d144589129233a23fc47691df1bca33fc6828d8d1bf934160f192971b1d33fe3f987f1002200fc8de8cf99b1e078c6fe4027a716009c01981a904a636c2549ca930db52a5e86d8e14921b243470a40038006170472c8a932716389c36f898b9ce638ec2758dd68dbf012436f4947898e398a001c98b0006251c549c31d1c4d28be86d8e1e928f4e2c0bb87f10fe6177c00881ab098e398c3f78c170776187426386db25b6251c54982ed1cd2436c6e28e0309d6383a4a3c6ff128e2a5c2a88a2e95273804486d0db1cd1000e2638603000639a437f8e628007131c30386db0c06178430e8c170006396c31f88fd233a23b492b8de102be36da001c4c70c0e1b6c2f0861d0776305c9c58679000638c471b863f0e5623fc47e918d233a05c447692571be2376c6da8f9128ce0a0c70040038cf2131c4c586070db6178430e876d094e0f841dd8c17271615f42c080030a5604843b687ed0fde24342a887dd1a0e34145bc8cff1f2220342c885ab1bfa398c73988e703c613aca66490d8fda2a4c6b08e631ce61d0c95a46db9cc6075e3dd8e728007181c2f0898b098e305c9c58e630cf218741dd87ef0c7e23f48ce890d11da495c00188290e56378c6dc806f19f21df468386db1746111c1358d8903ae36560f18dfa99f333e499184471b11000e30e863f11fe44a4001934508ce13224c5c61d0eda131c1f083bb182e4e2c2be85811c9e38bc29085e71316180c3038e511caa1bfc33c872b0f7618fc47f88fd231a46740b88a9311da37d43f08f911bb9262e2f38c170fe61fc43f781770bbe251c72890db1c0d251e37f8679128e2a7c53b87770efa4ad2263c4c7088a262c9c58e031c0e139c2728dc51f1a383a4c5c4c7088a17f486d898b1ca636547338e3309ca39426cac4c7088a17f472991c127161c748d2866d0c4a374c30694bb077619e46ca8e371c5e37c471c85eb02e246dc39591309ca71fc43f687609ba74e2c71a8e5309ca139c7358f8d1ba5262e26391c10bfa4e2c3f987f102ee19444c585dea7f738ec6cace5909ca39ca4c5c98b01062582263ce150e3a3654263534399ee1b4c67951c1a716516c6c74d95a74e4e2c2c1857721b647042514c179b2a305c1fd8f6326854fd63ec855aa74f4e2c2c18577093a4d0424d4d9587f64e2c04a4d7da7160dd41b481a50356180c1324c918f721fc43f78e2f19224e9c71c4c918f721eec70b93891c6d1a8633c86ff0d41305e60b83fb1ec638ea60bc3c30fe60dd42c187f10afa0dbc2bb837302ee4fa420d8c91201a469c2ef862d1afa01dc039806d1ada0ce414e8d691ade362c6c3830d04de305a6bed3e908360fec6c7938b1b2932469f48413082e106c1fd938b1b8232446be4dc18c0e180c2e085e707720dbc1b983031b82014403b807900da35b46b78d811b0a36246b4861526f6361c33c826f27ea362c9d8832f26994fd60b8872b061a16fc43f81bca7df4e2c04953e99cc634060bb85fd1a014dee3f987ef0c5a4dec9f0c7170de14d363f887ef0c624d329d1c02d1dad40363f987f107864032483c90727461a7a7dfc58d1f7d4f7e0248f64a7631fc43f787d1274d499e3f887ef24cd4e263f887ed27114e9e31885110f594e8671b87c11c5d390671f87bb1c810c763f887ed05de1f5c18e53938fe21fb40adc2ef02b54e2e71381ff1c294e26177831ca6f71fcc1ba836f0fde18b47d882930df54dd63f887ef0f5a1ebc27b8305241348244154d018fe61fc41e18d00a6e3119c9b7c04504a61ed286dc71b21b54dae01480ef01114c4e01485e326254d8623b83d0a1b71fcc3f6825521b54d3628887b6a68f178c37f8640a687390c99cce3b0806)))) (q (q (ReplayFast.packedGroup 6 0x1296129906c83af24343679129128e4e4c30786790bc6305c9c5891d12fe05c40f18057094a49cc18281d70e8125fe6f88db302b601cc9128d96928f178c60b837506de09ac14e84a51be2056c0168d9726e24d1248ec5e31bf6247413584a4923b38dc6dc815b00e648946d6474184d6183c33c873d0e824ec49fd47418e7a44a42f186390e821cac8c6897f132a10bc3ed47419c7236ec0ad8073244a36ba0ebc90d0bc61ee40eb938924ce38e473883b90e824632345c90d0bc6305c31f87b927120f0c4868c170fe6160c2be857702ee075c48e87c11cea469c9d883471bea4cd43458c90923b36247389335068e37ea0ebc7b92712075a249c8550c1e243437f85e30006305c7158e051af63864249912911fe4cd431f8df30f720d1c9c48e408927305c9c5815b1b46094c24987651c7e0bb42758dca91db094c3cd876490ab000c7218841807e01b421893ee8edf4e2c2be85810c6a494403c891d064e451489a842f0a491a2e6c0842f1b81131e0018e4288ff44f49bd435789d637441768e1e80671fcc3f68ea0804f01ac047400386ae1fcc3f780330006188c37887151c29000e71d802708e64e2c42080031c76009c2388e0a800738ec013847108e6000c9d3938b117e36ac12985ef0eca181c70f82ed1315009e0198e3b00064e9c013847f1c1217c472d8cff1bee17b460b938b0fde442c8e185ef117636a4894815a88ff000c01393a71a1e009c00193a70be21c147344027806638ec00193a7182e4e2c263868b268222fc6d4847f1b224e2c1348ded004e4e2c0f1876f1ae11a2e26380331c76009c00193a7182e1fcc3f7872911da398c23f885526de365c0f18d670d16367a42ad38b1b6636440f188551ad111fe23f88bb22524d1401b8dd7119b05446d844c78dfa000c26387291cc61fbc3f9803311da38ec02f9147225223fc46648ed850a18bc37d48cd9c4e38ec2f38613182e36f434588ec898f000c9d388bf1c29017e02f80eb119900ce73780031c764e9c2638033128e17c472d87031a1e000c9d38e3b07c2131c0198c17128e17c472d870319e611449c584731b56215470545f18fe61fb4995403380064e9c71d84c70be238ec9c5934100064e9c45f80330bfb11cc6cc40339c76000c9d388bf1c12179c1f08c1719ce114401983d1225217f2019c60327164d0401b80331b261b7c6cf45fd8c32305c9c588bb07ce01442d445f180064e9c71d871f098f1fcc3f881770bfa131c2ef8a3d08e211cc51744c78bfa305c9c587f30fe21fb431484c70d86251c6fc91c31176382c89485ef1b5600cc2398ce707a219442f887611ccd251e23887011a1d131e2fe8c1727161fcc3f881770dfa260c2388473128e131a4c1cd0f19ce28f432685de922711d407584be917f1fcc3f6860304aa1b2a3b7c0670b511a2e01f88fa88ff017c95540279c76000c9d383bb182e4e2c3f987f10fda1fbc0bb8027006e11fc2f688bf0bfa0d5c2388b711716261c4c18b8d07a2177c458860d0ca2188c312864d17122e1c380868b1cda1dbc41448bf88fe009c01b8003182e22fc3038a93122613ac72349139dae44644894a9389d6397a45fc47f0bda009c01b8003274e0eec60b938b0fe61fc43f687ef02ee22fc5498e4508e22e2c4c38983171a0f445c3868b0bbe22c4380860d0df2397441491bd0c5637dc730877f24312a4e45f847f00064e9c9c5835708e21c145c348bf88fe1a2401380370006305c9c586fd1cc622fc2f78728917f17b4309864311fe44a476b815b1b4911fe0018e4d004e000c9d38c17271605dc54988bf0c0e0c743dc847f09ce1fcc3f887ed1ca2393c361864b0cc626042ef447fa716160c2be85770b02139c23f8e512682369a45fc8bf004d2a4e0138a93117f22fc08883690aee50ca45fc4eb117d2a4e3f887ed0c0e1d843dc87d31cc611fc517ce69128f4e2c42049138c261c1493f48bfa716399c9a08dac90ab094c8f24027804e0d5e0018e4c82b700cc9b040279bae056c238847306ae009a420d3411b61131e2638daa86af01249c585fd06ae4d04263c5ef1c150d5e9c58dab10823662013c47308e2009c6cf938b2682387a18bd23d1b55009e9c58f8d00060f8460b87ed0dbe0bb43018e670c3a009c228415b80064e9c9c58b80812f4e2c23884731ba24d046c94003982e4e2c0018097128e184c0ad8f8d063a1ee418b83572316139c47e8d6b233a00fc3098854862f056c001938b1f1a372418b813f1bb50c5e0ad800327163e346e48913028635da0adc9470c26025c001852d182e4b6c0ad93a10c8a23f48ce809f1bb62d3c18b8d7682b7000c4a3809706ae131c0ad4855813e4a5c6df44c789ca139c6c488bf1ba9056e5178002812f131c7318097000614b41f087f10afa1fbc2c0815b0f721f043df831d1b1239c40f190d71bf50c763038e5282b7184c04b8003182e4e2c0ad8d7703c637c4701831d21b638d471992a511fa46748db809f1c720cb46ed415b80061fc43f6885502b6000c04b885527162a4c344860321b61b7c54b81431b892a4e70a8003152633e62728e669527000c04b8a9309ca36546c44a9380060c746c78c1709ca39ac95288ff11fa44a48ce931324ae36b47af8db890ab2154517c4e51c4521569c58f8d09ce371a04bc855012e389a42ac003098e215470e88bf1b9e) (ReplayFast.packedGroup 6 0x12424d5c1190949267e1c8815c932b1654622498b857a0e94a6a49878e8e29d2248c37b0921260e1c190fb122d25fe3f6859921e5251e1bf9454923b0d040c982fe922712e44ad490d87323a0a476c3fb0786390c1e080190022024499c48d189ca396245fc717231122d69f388e491270e948704855895e16c2420c121027a05ac06980f28b5745b42d54829878a0f0496b47c18ed21f923b7c76f148a1a744d5476f8d261a544cf4633a07e105c81a45f18be218ca3b2c401206d1d0644989368e7f49e4277469f9da610342118419210d1a2e1ff840b1d6518ce1e083c30405182620d94388bfb10441ff8eb68be30fec2f7c019002202422f6c3c32082100c75244fb82e605d41b044c785422c121ecc3d90b5d12fe334808e894b25ac02d89e087b3167452840538a8616ba016c4210bce00b41e888b300a50c7e18f928c86af19ec33f8298863b17042e586c680a7014c076842101110c5e2f4864283af0f6474d415b870a1a542c687fc812f17b40ad40798b1216ba019c4fb1bc9000e9c580030c8e389c30486df04723e1a001cc17271605dc0eb84a7274e000c03e84c71a0200cc04b8ef90c6a01e480685e10c0e0c5c8e58283227a44d422b85110aa214b418e83571b6a32440768b2a86af1c1423893a3116a23445c08083097d0c767188e5f1cba39841dc802d08e20f4433c86170e5622dc51b88da862f131c04b938b24a201e431a8d01000601f40eb84a706de0dcc18b913d226a115c28985111bbe0ccc09e8dcf00920bb40a88d7c862f05dc2638097201a181c2f0938b24a200cc00181d7182e1c1470193a3225223fc7078e01064e384430887bb0c7d06962a68560812f025c70181d70066305c00184c71a02025c7048705274644a447f93351bd9025e2638d01012e398a0b8c2892631025e019800303ae129c9d38c1727161fcc3f787050bc6025c6f8861503c6015c99a868b11fa09ac37c927302e211d46d085ef26de17046da8f350df638d20b8c305098e3404001807d03ae129c9d38c1727161fbc5b88b8d08ae14b49a68c911c722e243c285511705025e60b80030066075c38293a3225223fc99a8dfc8067131c1e181d727161fcc3f8817702e20c5c71984731b5601140198e650c5a177c3038e671c16094c1ab81a480670c5c2638d011cb6075c253938b0d9e1c0c04b80330e462e4204bc3171c66075c2638177063a37e480686071cce139472880792716494431a8ef902e211cc6d5804504a6069489a85130a223b841768096863b0c5c0eb81711c6611cc6d584c71a02396c001802d094e4e9c60b81e31e5236dc9b78e0a862f05c40eb84a7274e4e2c9a088bf0bfa075c25393a7062d05c60eb84a7274e0c742638d0103ae129c9d38633000600b403e84c71a02075c253817108ae4e9c60b938b0fde179c8c988b122521be447f84a5171a1a7c2f887410dfa30aa34fc5e7094a131c0018c170d3e37e430a805721d649cc1828779269a431a34fc5e7094a131c60b8177201a181c7339351218e4ec470f44a5898e000c0eb84a7274e305c9c5803303c622fc70f8df927264ec403c91cb1cce431c73286110f761c0c31f4171898e340400181d7094e4e9c60b938b16e200cc45f8e5b03c644f46fc4033898e340400181771c12382c0f18603201a37b2001c003006634047214033898e075c25393a702e21a7c0198d85117e35c204bc4eb012d00ce019873f094a1d0472881770fe21fcc1e18e650c5a177c3038cf88e830f0c0eb84a7274e1fcc3f881770c0622fc70685de8e7f0f0c3f987f102ee38cc71a86030c5a177a019c1d7094e4e9c019831d9c660c5e45f8e028067305c30781d70e06179c25280330c7e23fc894914700da129c9d3938b062e4d0445f8d9880670f0c0eb84a7274e1fc40bb87b9063a1cfc3e087bf1cce39c42f880330c62487239fc3c30fe6160c2be857702ee394472a86030f76469c72b44a580da00fc9c584a48d3f05c40eb84a7274e18ce72d88bf1c1105c69c58171007e3b92252c435012505c60b883c303ae305c9c587f30fe205dc6c18d871aee18b42ef86071b1212943198d6709d635ac6b882530eca0bb46b946338e0a178c8a3912911fe18fc30a8d6f00f2472c6b844a58f761f046c58d81276235ca0b8c1d7182e4e2c33c8701094a360c6bb85e30c1e11c46b886331ace451c45888b52252242446888ff0d3e3cdc3a08d6902e235bc1418ef882e335dc1dc8171105235cc39f93931b111d0638089128c67075c6bb84710d9e129c9d38c1727160dd41b785ef26de17043038d691b1213946738d810c6644d403c8d6f053a4c6a319c5110aa2362c3dd8d10894b01b431941d7898e4fa472681d70006390c4208d8e83af131c0eb8e4d121a178c25287411cdd1a2e0f1868a8e831fcc3f7862d0df61bc4249826b0dfa1dbc7b58c171bda1a2e02b8f32894b075c7268e011c42124e3f987ef0c5a4f820ebce4d03ae3804726890d0926075c42a8d8f094a44a448685e3182e4e2c1b483731c2e056c4768d9e894b183c37f85e3182e05dc47f863f266a37bc80686071c461f0489e842f1c35075e24988550c1e243437f85e3182e4e2c34588ff11fa44a437c8e1527261dbc0eb8d771b12056c2758d67094a35aa0ebd393225224342f18c172716075c79a8df11bf6056c2758d971b86)) (q (ReplayFast.packedGroup 6 0x39649fa8e26808725cc73a857d06de0dcc2c0852d00ee38ec0218de50a4a13f48bf8dfd06720c3464784170832398c7e68d8e808701dc4b98e7500863cf47314043800637ac71d8e270fe21fb430887bf082e1394273918b1ce6375c47f82f1020612f402183190b3501de4b983db0c6a189c73183f700ee108c6c78041233101de4b983db0c6a189c1fb8dfd028601dc6c743f79cea398c3df8dfd0a5a15f41b783730b023794292833909fa0c34654813f12c21f6a1edc52d12e639d40018deb0afa16044bb8e630bd20f6c98e88fd0df20fdc6f2852523d245fc6fe43f792e625dc1ed8e2700ee363c0a18dfd22ca38520a1c0031bd639d473185e9263a23fc8a7802b031e0b2c47e86f90c2214b47138057028649cc6eb830512361f6c1a2407780ee497a1edc9731cea25dc73187bf0c2214b4713857d0b02108c20e8d8f1c9a01b494f83db06060fdc7378e691b7a14949a3913b11fa37f437c826f00ba06e24bbc7f30fe217ec8e2914492e718c44b992a31b1d25ce9318de51c4e4ec40a08e5892c3246c6eb48d18fe21fbc9cf4829802205e43f987f108160ffc7318e3b0c5217ec2ef46e1800637ac202840b07fe39347318e3b0dc20f6c6d8818d1cd1201e31587f10fde24ec3db84f707d2102c05e8e628c77389c00881dd000637ac3f987f11c2a02546c781e503be398c6fe915f02f218a49968dbd0bbe47bc2fd8e731c7618ec33988d08c7738ec73485830aee393424d80ed082a11c4588459b9c7639a40018deb06ea160c1b485771b62099c251823b17b9161e1b8836705f109060c08240894b150c2998b9488eb32f46918c631a2e124468f429b853611d478d84711e2d11d623a847721150a6e8558f1f08e6424a00cc39926fd00462528543141a004414d80190c76161a00cc0110032201c4d5429b802225fc2cd8fb30b5e16cc2c584a714ba18ec4148a4c802300447d98b1c8033004400c89a912ee15844b9897f12c20e643bb85891d05006600c85710b3225cc1bf85611fba25dc3b6881c802328344ab897d13020a6c4bb801113572a7c4cec4b91f6d25f64ab897d1303201c552497d8536161e554858d1f66161c2d749658986154a4b0c5a512c900461c8947b0021255e7d988c2929f12e42d948ed8d1249c242ac79d1629201e00c91888f77167c909476f815e4bba336c4b90c7b0e7c42740fd9e8a03f482f45f18a824bda2f7c59f10a917b62d58fe08bbb150c2d945d58a864bba2e7d3af03be079480f401f803e3eea2e3c0d325dd161e2cf8a70863f0a2c18f44bf90661ff21e1c375129d075e20384211d59008e2c884d10232475200cc0190949007e80781e1205500660eb80190b16161c5024019803212fc2cf83c30b6100460118011003e0e442cc94ab21be047c9154587897e006436785891e9112fe4b081d7095e28f21ecc599078b047c0ae4019803218ec53843c38d9e238c86884be87830e748b741db8e1e49c20ebc3d900320f141e081d71a961c4482441d78b2e00644d583d9078a0f04261870f094600642e785d50c761bec00c870f24e21c5c31d86cf07860f042c381db146a17bc0eb41db8b1a02bc2ee80230022167c8b785b107320e7447188e912ae28044f690d110ae17c440792ed11da201c3b6897d195a076c2aa4587878228cc2f785ed20750f661e283c1094e352c253801910521a2435c858714d616341ec87fc8b0f006431d892d21a229c4367859f097f20541cc8a0c87b30dfc1c2899c80331294a6289c900310f1e83f90790f76420200cc3d9003253143f785a7142625fc1e38401899242ca1ecd4c5003226a42ea85c707b21b1a1e3c76f153626c434b8a4880330064a6287ef0b0d00661e394c5094a0a6c2ea85cf0b8e0f0c00c801107821bd4142829f203219b404784012162114476281e313010f1ea6284bf0bba17542e785c70c7a1b0c37a94c50b4e0e343f783c725ba440a4add2550b65253e001826088030f0c1e0908f213a10048584913a5c6425a2c3c4c90b4e284a25fc3c50782165c067849c87b31654362429b941a0f64548829b0c7629742f885a70fde17542e3897f14261b0c26484bf144e28cc5128693215512fe2e783c3003200441e0940b097e113a1ecc02300320a6c4f089a90b0e2a4429683d911ca434c47488570aa6042c3f785a7142625fc1d5863b07860f040b580d312261324228807d01ee256c4b9894f2579244e256891285370eac14d93cf0c7629dc50b89f70c7614dc2ce89a90b0e17742d788ef115a251c31e8a9a969f0deca2a4b15867e4b52582c537230d297652e84b912c1253e1bf837b12e652ac4a74a97899242ba549cb15095a4a82531c40f1d5d27863e68fb493570f141e087130e1a352a31dc63b0bba18f44f08a3d141a298c535854126ca24dc45089ab0b652a461d5829a8c77008c00c801f0b4e4ddc1d5810b0c7528be33380909427165c87949c9939227862cb89a8939328f44d5c4af12c126a63f794d292d71ad493844a59426129451783910022008c4f0947b003e49c435b896b003250f44d480b925c21cf434489ab13924dfc88988a495170e3c35b880294a30e3c7fc49c993922782414c595105128be51784a4948b053443388a7076128de3a88f76945f278450989c913062a2a4e4c397073227249bb8a9093c301fc4b544918732) (q (ReplayFast.packedGroup 6 0x4d0c61440338c7600cc73180431c86389c2be858100de01543e787d900ee148472c818d081a0ffc6c78e3b041a010419b405580de00cc73180431c86389c2be87ef0b02022404980551cb210346c7820d267e2e9c2a485210a72354202ac0550066398c71380431c8601bc04985fb0afa1fbc2c092b91cea027c6f2852b09fe2e62049ce3b07fa0ffc72683db1cb1022603780331cc6010c7218e270afa1604049862511a20224194852300aa063a049c06f0066398c0218e431c4e15f42c080930a4214ac02a8171013f4a0c6c7840907b63932049ce75013e01bc0198e630086390c7138143031a024a0c7d00702e106366f28e7506de0dcc20688291b1e37f419c820d061a2d5a0a1c09f00de00cc73180431c86389c0fd8dfd02862e5c3bc921910ee453c2ab8e59081a1b846c7417187ea4ce20a1c0331cc6010c7218e27041a363c2068092813f00cc73180431c8613dc0448e7509f2024e2ab8e5881131fc43f786250f5901de3e787d91cea13e472c40558066398c02a8e2680df00cc7318e271c2a08245b9405584123852019c0431c86000c6f585e900ee396420580331cea13e43df805507c500ce71380031bd600cc0f081e51bfa22e46c74033812639bc0218e4300ee39642058e270fde01bc1a38dfd26ea170404487b1060a0ca401992088113010c72180931cde01dc72c840b000637ac70a86131c4e15f42c084f70a4620ac8bb80890056363a037c40b0c26000c6f585e90f721f2c3228e7311fe23f48a7919d2266027c92b8dd71bca36f4081832900de21d409d8dfd09ee22e49918d8e8127010c72180771cb2102c3098e27000637ac3f8857d0fde16040498dfd0c5e050c86b832711721f2c3db8d8f1ce613dc0f2932323f223e20a1c0110fe21fcc0218e4300ee39640498dfd237a102c31c8e270afa1fb42c08e750a4213e43df8cfd19f61f6c3ae873d0c0a317c71d84e109ce3fb4159863b191e0cfc5ba40938816000c6f585e903c201940498e75263a47e4908409380ca000c6f581e10816184c2f4862b26ea1ee487581bb11fa0c148ce880680ef01dc0a18d8e80ef389c03b87d1068e37f402a80431c86184c0018deb0056103c9ba85c10c5639bc0448ef3264502260018deb0fe61fb445d88c1229e2404475831704661bf437f86c51cd101de02a80431c86389c2be85811cea050c6c7840f00ee379429584ff11ea2dd40448dfc80ef010c72181431b1e103c0018deb005639d402a86130bd218e41dd816f0fda1fbc03b8dfd031a477c3dc86db02e20c140499219241239a443b887f0eee1dc48a785bf1a121a3c475418d881e016468341718086390c20780031bd600ac30985e90fde05c40c7877b031a4c8c8cf919a831f48243bb8c96831b08cc31c86db0f72103c0018deb0056184c2f483bb02de1fb43bd8773264622ec460914f231a24040c7868f062e0b2c73486fd148105c63f687ef1a121de464a40938fe21fb42ff876080ef000c6f585e90086390c71387ef064a01dc044c1f31c2901de207861316fe2d543c2877923fe4c8a02ace27000637ac0f28318808718ec71380431cb2015403b8e630c4e47ac90a90071bca375c106813d1b1d01de02a8e2700ee022472684211b1e01b40208093040e3852044ce270086396402a80031bd617a40448dd702e2453c47f886f121225cc73a847f1cde0c0c247818d1b610c0e30880031bd617a431c87f30fda4c9436d8641268e1bf49018e68831b000c6f585e908ce1234734823b0d4102260018deb0bd201540218e590b0615dc7c48601105a39a423380891b62128411d818d10de24243508e6f09263852044c055105a01dc2478e4d0842363c036923a80ef000c6f585e900aa010c72c89731cea389c2c1857700ee02246f2830302e2375c7c48601105a0544250430390d6453c37c88ff23d24d446fe8e7302f218148064171800637ac01a87f10fda063c89982cb1ce61f5c8ed40898086396402a89731cea389c0018deb2036144c2e092751f1239cc6eb935122a244ca03bc1431b1e01dc6f293ff00aa010c72c89731cea246c7c48e730b8220b49a88303091e24046de8f8f1b6101de02183f31cb101560218e5912e639d47138e3b00ee050c6c7817107b6398c02a83f31bc901561fb8611000637ac2fa803900aa022409e8dd70ab61ee432288ff2252453c1e8934b017223321fbc611000637ac2fa80390fda20fc421914f1202063c9a88645059639cc3dc86cc87b719cc70a41719c2a39340a18d8f00ee38ec4b98e751aca1fcc3f387ed0fde0f6c6d8817116fa2dfc1fb8b7108de11c42348e6904b21b2c3648b450bfe1c449378e731cde24dc40684dd10bd0fde72680770286363c1ed8db102e2000c6f58e3b0bea00e44b98e750fe6160c2bb87ed08ce126c79d82591e5a44a473188ff0c223bbc9a886fd289239ca0b8c1431b1e01dc0018deb1c7617d401c89731cea389c0f982091bfa398c30f83f708ce00b47778dbd0e0605c473743f792e639d471381f31bfa187c1048e6300ee38ec0218e590fe61fb41fb84711cd2096468e86cb203617fc6f286db25390fde0018deb0bea00e43f6911d19da3bbc11986fd0d2a1b2473443db9c9a38ec2c18577015e03bc239849d1621050e0a18e2680ef38ec71380771cc6106c18ccd8f0287095c70a40778086) (ReplayFast.packedGroup 6 0x26c64df8a5b0f7629524d7c3a329c126b6133871b04bd26ae9f88289256525c60be817724b5206e40d89268ec70dfc9e987fa886f16443a3853124b90bae2c694ae836717242ed833b067e1d8a02bc3f712aa06cc21b833b12a20e541a0896f00ae0bac4a5837d075a228c868896712c2258e7f08974886f0fdc02b81b30b92176c21b894d12aa0cfc3e5895112ce0e547da89750b3e24068f188d191561b1645089a2886f1d8c29a834480af0fdc4b388d107ee06cc02b843706760e2c4b0895112ea15347494437886e06cc1a280570a6b0e8c46f405791a21b1421b83f7036605e40be89710a9a16342b0897512c20eac1c48345129a22bc02b89370eda228419c8535026e258a468c43707ee25ba461c54100f121de2c685ae8d8b0fdc4aa443783660d0419f83f7129a254415992e124d625c21fbc1b305d20fdc50784370d8a4b8450e46c58682274c19f92fd13d111263e88fb4886f0d043eb89d3001e008408f81190a863dca1fbc1b305d20d041fb84370fae11241c8859924e205746559488889317242ed8768886f0fdc0d982e906820cfc970843712c2055c5df89d7089227ec08c8a368893169c1d585d70b92005c0108177072a0acc548813b02d621dc53d88a3089224043624877930626ba224c8d110ee0b446f48de71dce3cfc7e1443783660ba41a0833f25c210dc22489e513fa4bf45534449a5c206cc1748341177e0e641d888ab114226a221bc9dd150e3d044c143f783660ba41a0800f0042047a174c1b307ee10dc22488c305d226ac0a8805b02f60ed445388ab10ce2284088854d029a16cc03e84a701de1b5c6cc8165246926ae4d689f914f622ac45089611542016c4d4c59f1347150c03c48c3889210dc1fb89a313520e2c4d589ad13f229ec45588a112c2016c4618aa0935726a43f68437071644141c9844907ee26ac4cc937f115622844b0805b163a27f24d5c9a9086e0e2c0be817706021cf44d18449124e1de44b08a6c924f1f0c49383b4935310dc2e485db02fa05dc3b083890601268e21b805b0a9a297a4bec58d14e925863f783ab220911260d9843707ee27a45078a1902fa05dc2a6838912c21124180496182f6162497b8a210fde0eac91a4449943217242ed876111be16241d592f7144110de1fb834503650fde0d9833b07ee0e8c4e98a190b92176c46f8a1d0ec61d2483043f783660fdc21b844891a325f482d444983660cec2248a5e90ef3d8476f823b1ee911261d185c902f6176c0be81771c2a3f2c1bb88df02a61d8c7bc906105a225844f181a513c910de00b801d1f6a0ca4a2e43f783660cec52f81dd074617442e4817902f6005c0be826b1fa60a540af86cf06721db421b87ef0f520fdc89a81792082404c7e48877229e05dc7e588d102a641848998f78886f11241da88a321a210dc1cc8a6c886f204446f89e50b9205ec2ed817d02ee1d8c5538749086e383c0ab8376889326cc1cc83b5076e204221bc74912fa439a0d9c90919aa443c0bc800f002e05dc04889a30cce110c21b844912de06cc54a49a399aa443c00780170122112c2a390288367408c8128fbb201e06cc813498d8b32267a1ecc00f00420f624c0c6cf01f925fe40a87010b6125f6784823b1f8d25de0bb8fca92e7104c7774961950227743a48a86927b1b0c133491b8d863b52484c179001e005c0bb92c5221d240600b801d26ee039a47cc3991305237e3f68391220923462e4800f02f6005c0be801d09c20ddc1c891dc8f4f1e9c1da454f810a153a466c6a3119a208c2b8857b22560d9c34348cd86c60db489585750d0d22e623491628dc31e9437048258dd62092459cb13096712d42598b2890ff12e45f9469f9f423dec09e8ea68d170a641f182928bfb1a7c84285fd0d163ab243ac29924921232437c6c127a1217e11791f2908722a41da48399f66177223cc58f08f120ce42d80f6905314dc2d7480d8b3a01e2403c4af0b651f9e26b812f0a491efe00d801500211eb63d2879f03191e9e24085ae8ee70dfc8ec47718b3e162441989168dff49e427846e5907203e2370c5a31039015e3a4925c805700ac0ef805721b249ca12dc24f04b60dda36dc07f12cd1b2e4c689a303022762350c8050ae2208488283f48177026c07480bb1ecd0dbe2e5833d057a17342e0836e8d1f0e3c993877522561aac0c6467b8c5644ac33d818e8cfb19ec316818c8ce70f54065849c8c8b0dfca0b463b89a21674281463586e61fb41b4800305f21da2302c5e70c1e1bfc23b8eee8bbf1ecc06c87ac808f011c65583df0c0a2022052c67d014a1192008c0111aa9166e00890ca8aaf004466b454980223a1a29cc01128e113f600888de89cf004453e44e1802229fa25fc011280512f60088e7c89270044a16448f80223b62034c01100d11236008910081bb004406e447f8022512a237c01126b111a600887a687ef0044a1243f5802248b21f9c01127050f8e008932087b7004490e436f80224eaa1a3c01122290cde00886e4864f00449cb432580224c1218cc01126150c5e00892fa86070044988420d80224be20fdc0112391063e0089178831b00442ef4025802200920b8d1450b9611920a7c5a30f2a20720a1c9cd137627049c089d0813f16342cf84be812716448ea4089a32202fa03bc14f11664daa037d3ed1149015649e88a48087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f3a07ec01d1312015c0bb817b071a097c2eb85cf019e3b542e881790bb6258470a901312be0e8c0b08165074e1ebc7cf80fd20c61c3c186904913e2254425789ee8baf00740bb817b1312015c1c6825f019e01bc18388df12ce25bc4ac896d095a15342d988e321a2258a2e7c01d0bae17241c680cf1235106e2a6918683771c6493841b3a12e244c858841b1d8905b680a8fd703be3aaa0a1d079202a07847eb40218b9e4ebc7dc81e320110076504801d028629b44ec8a54803b00749bb802102872704533402194120dfc36d858d003a05e40078017074e00840b6829f12be023c4c28dfd1b1e077c4a489970286264a0b6c3b506fe163445290d301c2296c34a894b1366050e25c8fce804300741d386db0fde257c1da88a521a626840ad8a5a803b1a2c0a1816d138200744f489fd13f626e44fa9181114627c486887ba803b27040b6868b0bae174437986db004200740d989cf154e52d454c41b393c216341bf930f14ea0ecc39e88a321a229b42cf85611fd63f847e788150a5a1db438087df15290076345816d13821b6c01089e1055a007410483b51146229486890d303760dfc98782eb0d121cf42f28a9d257a06cc52545e586fe16342cf85611fd63f847e788150a5a1db438087db152900860b6868b1442008450a895513760e7c2c6884e8377273c55387bb153106ce06789c4828700741d1895f0bae17440b6838d12e21bcc1828233138217240bc800f002e05f41568dfd1cde06ec0a1815f06720cbc9219289036617920a1ccad0f7a09bc0a141bb80660fec4c281791bfa0774182817d0f720cfc334832f02be398c3de85e900ba06ea2f2cd8f1bfa26147318e730bca185401549718fde0e94882495f871a44120b6c16d0d1700741c6896082db00744e0816d1442274455389e123022294869868b1496164c53a87730e7a1a244e2815112e2245c4f2416d938200741528179001e005c0b68955143a26ec4bd839f0d16280c2c98a0f011e12bc2f7808322de23a442b80f704de3a5a0b6c9c1003a257c0b68a870d16291c4a2c58b1f6617ba0b6c01d13c205b4345c0cf0d7227120b6cec3114a434c45190d106fe257c00e86fd046605b44df89bd147e25142c68feb05d61a2c3b986170e5617ac36a90cd246526fe1c68ec31156228445290d302fa05dc2c98c470ee61cf434489c502a20c042f7891713b91ef66de91048043270450e401d941226fc4e08ad114aa0aac15389e30f7a299c52a800f02f6005c00e8a6d0fde0eac95984e10042275a3dec3970766228c868859f102a1b3c3de8a6693c7005c00e80e68f7b0ecc45190d11fd62294869858d05d615843b98fcf0f7a1a24253871f0cca199c4b784b5146127662a1856093af16344df89d714be27361cb874914e9008600b80210215272e25c883c93930e1c06c49c582f605dc1c6826692c70e8c1d5896312a1270603788df12aa259c1d589750b3e23441da49b1832e3f024d3d2511d4520262ca880889b303940718025097a136201fc6650546085c01f8210933f467c1f447918f220b14199499b8fbe02f43f249998542440a491c58d0e92248c457498b8722200a177c2ef1dd92096006800902751c361c293ba8d17167c96c467387420dc4162868a891f0cf424746358fe218d231dc52f0c75096e001825a8c13165c339441388261822195c70d06551f9e2d287e687530ea441247bf801a1efa2dcc33d131511fe2fa92c285a30b442dc43c386da11fa052c48b01490da61b483c2931f1ab49eb4985800637aa0d7c39b035d08861c682208f370e243cd448f8742123a4bcc397266501361eb804c92ef09545bd484b86f6212a173c00305cd11fe1ba847e9287168c3d688208a6b12d425c8b7889630e4487f86c1019e08e47c6939a871f089c9f54307871e0c1a1fbc7ed27590f660bc89772026078482b43078d6e3b52037c7ed00de0e3c882830700de0e3c0bd8177074e0e8c52a83d913820fdc13386890d8212c451089bb142a167c7ff44b1860e12c44a1859f1ffe14d42c58a42928727f486485dd915622842ee45358b3e3ffc4e444b1860e27444de89b91396167c2c589cc87ef0e9c1d1816102ca0f6418383f70bae1744379927125c212c407e87cb20650fde2eb85d10de6176c3d79271096203f60bc90131f3e418c07e830d13710f6686f806e860f01bc1c7896085d303a4762406f80de055c4b083071412237c1c98a6d05d2250c456937f13410ba6007801d00de03440ab947b136101be183806f12d6005c00e80e70bae17440bc82ab0dea03f44df406f87ee01bc17485d702f205dc1c8898d0a6a085497082f107b114d699e927087ef0ba41538307874e237a037c2e902f2003c00b807d251228e41fb805b134e277405c88df0726283c1d18161074e3b8c77f8d9d1b364dfc4f889c5060e01ba1fbc58b095e0fdc07c8857115223a446f839307460eac29a937f1e0e288229ac99b219226621fbc4af0b1602e446f899b07563a344d942e9801e005c1fb808f0b32267c1fb817902ee14d446f83930756059436b84a712f23a2417480810faa4b824bcc98f12f625e44c2899706fa162c74e42e9802e0ba492589d893c30e641cb89d093b30d2404049d38e1e1c6c14b49c991be0e8c4e489f4909f12e442749cd897227262d888ef115a43224e0c4b914b5) (ReplayFast.packedGroup 6 0x330c18b8d2f077316341dc43179a66330c69784e51a6a252c5f7867b12620c5c68582390222024c6334317862e342a498c37f0b1a1a4c49887730d9e34c41ca93f10f2e327a4a5cd2f186a2c948c088ab1142150c4a74317874e1fbca088227071a31244e483770b4e033c11c85971dfa46c46ab832504ce118422f92b30d7e139c03a831692930a84113838d074e27cc62494c7031e0a6443a811b28220afc2c08c7692873bf41c482bd067a483c91887bf07b224ce19293e492434e3c877833b2965246e067948c922731dc192490b8b1213e2484c2b3120524162578d0a91ef448492245df9892177a478c3850ed523361c190fc917316c4437c59f1a69217625c8d2e903b4f940124801841a173a09dc6bd00d10426084813a8fd7150c8c3476b9fd24484461413b80ea04ea240c4811d850ede1bf8fe3076e5152258c22709620a7c43744e589ca3b0a1fcc63107f11cfe32c872887f344d41fc807325651c363cb87350af21c348f3876b0dce1b8c0bc880100691c361629328860f1fb4622936907161d6c2b985710d5e1a8c350830706d61cec40e86e702f11b863cc878f00691a561168346863b0c7491045f989aa51622fbc6e3119914a6057811113190d561aa8a5689eb15e4087448b8b424b62216c5a502fa05aa1dfc0c5019600921dec5f90bee262a1dcc6950e190d562a184f50a520ee4505858d06a90ee62168a4f09ea14a41dc8a1f0732167c3f583bf077a16244d1885d11de0d4c47843b989ea14a41dc81110b3e1b821dcca0b0a5213d41dc873e877716140529270877326342cc87ed0b3e1fac1dc83bf077a16242d7885d11ca234c1dd898b0e7a13b21ddc3b9077612642458e2d0a1a38a239fc5290e7e162c51d473f89ea14a41aac59f06a91b861dc83bf0b121cfc03c45298a5213d236dc6e70dc113d627a86db14d207f453746db94161b6c530435f87561ea41af44f5885a29bc5488a4e86bb135c097811b254d0d6e25c867a86ab16bc47788ad077e0ef41aa885d06b60d4c1d8435586ba0d541d8442d89ea10b4294c5291512242c50888f913bd14a61dc890b1422277c1cc837b02320ec445288d309e6140e39e92e0808f0e442cc8047131a012c9aa83df0c02262a280c7d7100910b627a85a109ee0ee41dd85890a0210b47168e290aa610d42818d74885b13d428085890b4213dc1dd842d0aa638f429485031afd10b627a85010b1216841dd842d0a0716bc1dc83bf0776238c47288d711a6140c09e84ee885b10b471e84411af110b6214842d1afd14a603690050a5114062c485a10fd60efc1de885c89eb23dc5348905151e16742c883bf077622e4280880d13ce1db447188e511ae234c28184f5024204a455189ff07460cf47954501877e0eec2809125101924162c888b90fd20efc1de8905121227544ef837f0b3a01e442e88ef06b623c2484c90b0b3a242403c490b80b625a2484c3bf07760ef447188ef11ae15bc456850306b60d4c0908129076216e44f549059212167448280789213284436d8a82920b16443f483bf077a238c47288ef0ade234c456835b06a613d41d88a1a862b06c418a48f791ee16740fe8a231f6601e247bc1fd151d13d61dc83bf09e9237e3a9818e91730ee41df89170ea246b243ed2e92129212e094884a909f082410384568f7b03bc52247ad857a24ca379c5b500691b6e1dc83bf0e8e16448d6936489eb1d1c2c884ec89e713cc2af84f48d9705445a5811e8d8b1cf486982ea8d1f0c940b5468b8a9a332233ed2cb060119ee2a68fb68ce30af419d9487044600922f2c2bd241e0c0419d8f988ba308e423245cf844e0d9416182611332011401245c9873606c4138459b8cc6130c22b40938a86245c04989370aca1b12146c28d18f21d446ad4549853e3f4a27ec58b0bdd13e61be8fce89d340741868fa889cb22ac45088a321a20e642cf858d12fe4c3a26cc2010b51003e00784d8897f003c4a144bd801e22e2249c00f0cf9123e00787ac891b003c33d446f801e1a3a1b7c00f06dd11a6007859a87eb003c2a443f3801e3eb21edc00f09f90f6600784be868f003c25e4337801e124a193c00f091d01a60078068864b003c2464321801e11ba18cc00f08d10c5e0078920860f003c1fa4303801e0fca106c00f07b506e60078346831f003c19b418d801e0c9a0bec00f064905ee007831882f3003c18b4177801e0c0a07ec00f041901be00788f680c3003c0c74035801e0632012c00f00490076030921a802f241448586f9106206e48fe919a801f00748198035001e077400e817b002e385491b4017806a01bc00b800f003a05e40be83a306721f3c1ec406f801e077400e817902ee01bc19e8321065204dc70a8fcb07b25324831895f0fb23f34365905109f24102037c035002f003c0ee834305e2003c0ee801d02f2005c0bb83d9299241843ec926108864144272903a80af04fc7ce4035801e00747bc83d9206600d43ea87d920c213a48284035801e05e400e817729920f640ee85d10b9219c4914844b28f1003e00e898900ae05ec0bb838d04be033c07e890906822584007806f060e259c4ac896d12ea25544a6858b095a175a007c01d1312015c1c6817b02ee03f43dc825f02a208cc0bc800f002e173c332821301220fec7bc8fcb2026415c01a85e910f9176e2c585d786f6)) (q (ReplayFast.packedGroup 6 0xe342648009195a00ac097813502c2174400580c91416263436b8049055a4e6c11386ab140900ae00482e921be16941c6816b06da0e9c156802b001a0324365898c805700ac4c586bd0d561694004816b06d61504370873b006a437c17483a7055a0db46568343099216643f6838d0356097c0a880a50b0a135c2e883ef0a4e154404a8a930d3d00ae2a090df05d21694004816b074e0ab41b684c9008e16643f6838d0ea61d6432782210d56032405286e1006a161426b85d107de149c29685510fa6025450189f88013150486f84c905d2167c285805313aa23a442b92e102be05940698047071a08cc3a9846f0016002406480e7131a089c7c689b307ee3fd41418fbd01ee4064182879d2172423c30f85f50055142e970815f02ca437c26480470b320e343a9846f001600240648a0b01ce263411389b307ee0a0c7de924f0a021f541da845711562a4c53c446fa1be16643f6927108de1aac3cc83bb0dee4c042e8807300e2149c3e986368777169407189f106490ba62a085fd21be16643f685a509920eec65682e9025e04d40b085d100160324505898d0dae32ec50890df008e16643f6838d0e6651b423287ff0a160a6e2a1829a85d3275402988e321a2437c2cf85a502d60e4c1d388130dee1db42cc87ed24e211bc7ab86ab0ca6280417489f30ba10ba60648a0b05d23c722fec3bb195a437c02385990fda16942648a0f025e04d40b085d100160324505898d0dae0a7c2fe8a1193161aac1258a0588ca0fdc2c284d51f7917f686f85990fda0e343a987590e6651b401a84650ca61614285851908ae17f45024a0fa1be132402385990b4a05ac1d386f708de1e643298a011406282c2e88091141b15443f34a0b8192282601e898c94070e640d98a0307d6281654980431e91280e29384510a5a010c7fb4a0187de072431b45d1823e0094061898c877705941dd930124e217444ffc9bb13fb4a1408f45d18d5616643f685a5131a030c2e88259092a0944073858507ee01c403384d505920cfc10743bb82ca16643f685a5071a089c14f89b3032a263419284d7077515062a089ef00a6239486989e993d231524fdc377027a04147c049f980a6239c4338c5516ca0464a6e47fb93c21fec2a692f70ac2314239dc4d50e7527de29689f58eda24324f7d2e11ed216643f685a513de27ce00d89f189ae3f624f7d2e10b32169493886bd0d561d9c3988465014a27b6005811f131915062cf83b5115622842a04195871a06524e8cd471f6627424f5ccc91fc2320a0c3c0c3030d27a648b8cca8a8313f42d785411a21260e63889831a91279e64190ed184127964d8818e93c716246a2854d25ee32920d2cfbf034a273a403cd490a8630fc8c088ab1142201c68a47fb8b120e642cf8543134624347fb88e511de185c86988ad136e30443fd8c0a936f46048648c508ff70dfc3fd87fd128e1d343a1868d136e1e2a4f0c58906f6277e1cc89dd8b3e1faa4ebc2270542097a029c59f00a527562578cba93a334542579244939f12bc68845ef9fd6250445085ef17012726254917a8dd71bac8b449c5963e12b459a49c195fa4bf457649bf80e600922d5c59f0b122be456b8af715e615043dd84ad0b5526f618c935a93770054004811e937304f47be49b3844e1b2c08283f69343120c2644997803604147b64993a2d653724bdc3d928c608a41fb49758a86151c6a64969831e1c92482c0b911730464889485d8e961f12084c1090525176e69683170bb625ac42e45db917225a46618317164a24142ed8fb312e9176e2cf94ab0b1216c447788ad07324dfc5f185db177525d627e85b30a9a34624b4c8b919860c5c59281fd1a362ff425780b90cf6354c93892e129561a2439e8c751197046493648b990ba437c18b4187819200920c2c185030e258242ec85d12e9222608c84f090bb2c9442e8cc312d2162445c435986fa12e42c580b90d2e25ec9c3856708fa232c456888906b125ee1be88e511de220c456835992f60d649bf4989823205224bfc74b023249f24bdc0b90d2e090a4bac07f164925c635e86ab006907b62a181ec84470cec0c982bd04464f124b7c33b03260af406c82238b0e088c8cb822902360092095c74b023204aa4b6c543133925a60fe831692cf083439049638b8a4ab24b0c82f11b5257e2c685b1224249ba4acc2a5269d223633287dc8dbb1b74488888c91bb1fc48ae489d871a033c11c83772362099a3c5c78b11ba2272483c387252a0ab4132435586aa241a003c355000d22361aa888c91b70d5446d495586aa46322dfc3550b7d22761aa889c905f0d54417478986aa1e22263c229068d03361d386b9070e089c15089f3098e31241b480cd031e504443a4951810a508a4a6c341055924c635c80cf241913ce1e484f290df1134318940a89cb0f242764317862e353c6678b2500b61d3c63943179a66330c18b84e510de4ddc4ec8d34871f0a841c7486f964a12d425784a70b1a24c41198c351a1633bc1cb918114ea4c3c45288ab0e7a1a2486988a1134621bc9b289171a62319c19086630e524ecc0cd82a6926312bc253858d17de30d468591810d72033c11c88a51156127c08888d311420f242a189a30aca13ba45ccfb31171139649884e492970b0c192493186fe16347e793771a69139661a85dd23010c5e592885d1a66) (q (ReplayFast.packedGroup 6 0x14b44e88fb702e312bc68a40e1844e0e341bb800304be0a0c14f834b065d036e2d283a7054205ac1748220802b002400a854313de39647d480bd195a036c7c2813d1d9641dc1a5820720a1036e1d18543071a1fec113837705861b2c150873b152d02f61a29076802b14d400485a513a227bc05e80db13e205640a880c30192136400a84d7284e148c7b78171100e198c9e440db8d660cdc29284d5041a1da432587da817b27bc004853513a216941c684c901c205640a880c30192136400a84d70fce036ca138523014a11940b888070b8602f41ef876908ae1f9491e82051f8113662d2880702830e9c34740e193de002429a89d10b4a0e3407081410f3a4c343f3857302ba047c407819500924e6a0a0c807074e089c881816b04ce0a7c07284d9068641dc7d181411d550386004853513a2162434483b5114a434c0708d4893df002429a89d1026e057c4f788070ba213240ca80c9068608d24f8c38d1332201a4f7c137026a05840af88070ba2089c150819503b1274662e8ce5136b0464049485b8972350a29ac53513dd203e1c68151023e01243fd826706da05aa39dc9d113a9189e2d9885b01f114d629a8599071a437c280855109922a4c83945358b32002452884c90a86345425790ae890742bc7d381411d89080e2cc87ed071a0fdc13382c90d5613547ec4009801208e4067838d26ba080c29a848302ca1fec113851b0ab60fec30e810506ee000c12f829f0696389a30ec2270472119c1c68233023e4564365803d00920654141834b02da41a488e8fd68a37089c0b28239019e165c2d2838d0a36135c08282c70fce1ccc29183770c62000c01a86bf04cd146e113823908ce0e34119811f22b21b2c01e8049032a0a0c1a5816d20d23aac83b8fd708324472241c6cd019e1694656816b06d60db41c9858909061db439d861d0a5a156c7fb86cf131e146c26b852b085e0fac214880f093d146e2c4859f0b5e238c8688239019e0e3408f804904ce1a2428d89ea8c3b32b43f383450472033c08f803d031514d61018009047226ec9ae80cf0b2e16941c686270aa200cc92989b10e6626d40b287fb044e0e3c1bb84cb020a047c8ac82210092065424f82830d7e1b842959145229a17340d980210ed2187429a90b6936b154429685a5195a05ac1c983a70b123a0c7fb876d0faa14aa4d8c57f09ae4564a39849d0d72132a3eac9bb24a645148a685cd0b821da47c487dd06864d8c26581b30085189e1018009047226ec9ae80cf0b4a0e343ea81650ff6089c4a0811f044201241448267131e1afc28f86e1249a237401a87690c4e1f6a4a0c2391376033c2d2838d09ae041498683770a3e000c13347fb93764c044fe47d5847226ec06785970b3e16941c68cad02d60db41c985890a3e099c9e8864f009213643b68799023e204c26b89410e66148c45086e1228a16c467583d3094e115a28fc6bf0d5a1b84292852709aa0bae3b487fa8407002411c80cf026e04bc0af811f007a1f542d2800926ba04dc0b0815f047204bc08f9159040614b4090855104720444175414586860512175c59f0b1216bc47388ef10ce22b423782ea840708e4024803d019e080c3ea451b873211bc98788ab1a8a08f64508b1c8407033c2cb838d047a1db428f851b0f1e1e641018733006a1afc675826708a6089c60e89258b12120e2a18e82847b033c2cb84830a424904a1a9473093a1ae435f86ad099608f401a4483824208e44dd85970a321ccc3fd8483228a17342e08768890708e49ab80cf0b2e0fac24184a30e62203e35f8034890708e408880cf0b3e0e342c183770906127c25385890b62239c3ffc8670a860522241c48304961b5a3fdc7df0fb6445c1a147d5868a062a3c5cec51eae03a478e4733a60e263a348c13502be05f4337c1fb2561193e2d287e70a4a4564a39461f87d600d230bc4b5095e339a2fec4c50d3d00262c480088ba304d409781fb0a151506064817c85d7051c0428c53012632da0a2c02b06ee0b2439985c50b9a50d43ee85510cdd00ae2c093370065002600485410f7216941c684f7135223bc45682eb074e089c0158137025e04d40af850b019206540ec83430542132423789d51eae3c7472680e906ee05147628733012a15443ef450b825e0e340be811f018605742ba80ac805713dc2a087b900120bac11383a7135223bc45688e910ae238c86885a5071a05ac069802b001a03240ca82210542132423789d501ee39341bb82b101062db49358b4c88df0e6476183b306f631ba110c227071a1b2c881825f02ba096c2b982210f3a1a42110c52b044214920cac227053e0652175c9a911de22b447290d311c643442cf89e913c20e647f587fb18de205430b830506fe1ff417591810bd619e439589b50f1500ae0b280d30b3e0e34113832500560ed44ea846f054203dc2648fa71c9a27ea237c22705d21db43ce8799124a203a174c4d70b4a1f9c29582218aa206aa015c165071a089c19282c709ae03942d2829f001e00ac264822113aa3e9c7268377020a3e0417481ab0aa204fc85742e98a56148c2a887d101221a7a110c4d70b4a014c7f581ab0eda28320d5d13d1f624442029c52b13ee148a015c29f0b3e19949b6820d1362063c39184a7098a16c42a888e30a4a43443b68feb10260e74641400985d2437c2cc87ed0b4a) (ReplayFast.packedGroup 6 0xf7c4fc85c10b861bec85a44dd8dee137485a49fb83260bb432489af0d87069436144dd9c9639242c483fb006227e484785f508fe21c445b83d1012e11b485991f7216e13742b7859f199a35249b28d4693f30fec1ef843f085211042f090b1213a3b140c8860f233e4c8a4f8c16502aa04443f6804725c2038417287570ebe155c4f889f794a213224f8c06700e6034c228864d0caa0ab4824940101de459a174c5a50d1e00241ae811d028203a465689c70b4a1a3c0b5836d01d204fc2ad83fb00120d7408e8141071a011c97091490eae097c13386b712e2132437b82ad07d6077432a845122aa0ba44f1c4b9084f12bc68742e99eae42d484e892b203104fe2d2868f00120d7408e80e9071a04fc0b282e913361ffc26484c5084e10ec291858109aa278c4f3c8151359278e1b881fb00ce114c32686590aad10ee08e838d00e60fac0fd8c49102a08341334427898a13244cd858907be4d547c3843b084e10f4a3486b324b2149ca4a92230eda00845b285ef0cf62e9a4cdc4af13aa05c42a1854b8ac2344a174c7ed008e4b8407082e522921d5c3af82f100e6019c03885570a4e1894229821518c2152c262861720dd04fe2d2868f00120d7408e814101d232b44e385a50d1e05ac1b6800906ba04740a0838d008e4b848a4875704be099c35b8971055a132409f8a9305d2010c54b908f1f2e105c858413f87d6195422640e9801203a409f8551009a23d6262861711ea3e02492c141032a067c04a804e91eb131430b908f20e61f5c27590b680871bdc02190b4809b0e34974804c827f0e34074815d0aee15cc004868f2956169498685250eda203c1358949099223d40b890af1f0204fc7d348f5924a0e641ce89e6901f203c416c81312491b0e0b8907285370e341a082e7055a097a074c0090d1e0d742d28155023a0a6c2a88033105a03a40b284c50c2e3e9c84786c3045608a40fd846500e6019c0388585213a3b1480c8509080642e404188f48d8748d483940e98536154426286171e3a3d5c07483379d8a412412b907285371694347800906ba04740a094ab0b12527414d8165133601cc03380710a4e148c3b687990b020cdc1b88557034251ac675802106822d942f78806866f002434794ab053605944cd80730a4e16941ae811d02820e3440a825f04ce0cdc361499b80120d7408e829b02ca1694347814129560e340fd881523a2097c3618719066e1f6c17887e28d870ab41a0899b071a1d74172946d0d85205600192808537002408e868f0b4a05ac1b6838d06ba05044a689e307b60f7c1c994ab293a0a6c4f7859f13522494471876d21a2149c40a83ef07da01b436791c505d2083434349ef89b2333214dc5a502d60e4c2bf829b0a460fb403682e8853716942bf82450a461db419b83ed098a249426c829b1981278e056824508c61b824a6c36d06d60684a359469129a097a347c00906ba0e3409b813502c2057c00a868f0a5a278c07089ef02ba15d42a089c7033e0e341138949032a26dc13349ef86ba04d40b0801501c2057c09b8121071a044408e83d903f615042c18463246a0ddca3182e126ae099c4f78949053e1b0c2e0910b1f260a724f7c9ef100e338c672874720fd27be4d489eba9e6239a4f1c68f0a2600540af800906ba0b2c1c687b90aa2278c0ae85750a82067c26286171fea3d5c78e909d01d23b148248041012a3e5c84781dd1dd642c24f1c5a50d1e144c28a802b0aa200540af8161026a04dc004835d071a047492981fb098a48d41bb86d705c24d5c13382e90e321f724e8d2e50826298c84149b7a3ee0d2417f468f871a00544db815d00120d7409a816102be038434781370e76271e40781a59352069447190d113d526de004835d026a05840af8015023a07ec2a08583246a260e2a19076834b06944f1481387321e2a347c38d001200541ae813502c2057c07084cd02ba15d42a081370b4a1cec347880f900e333239dc35d002a15d42a0819f0ae604dc2d2838d044e25240ca8267134e4a6c14e468f9352238c868859f0d1e27543c588130eda1cec26287ff8a8642ba3c5c39f21311cee1c6815d0ae60b7c290468f9352238c868859f071a05742b983991fde20543b68521225e0b7c26286171eae40648578fbf04de14fc61642df833e0e340ae8577293a0fac347875d006a155c11582df298e099c3f186a70cd20ab2347c19f071a0c0417f87db06e20d0433182ad298d150609a817d03f602b2266d49d06ba04d400a8137071a04741ec81fb015a160c231923506ee4d5c26686e119d61f92266d2410fc208848a640e1931a047497081fb05ca0fda00ac0c30a810026266873b001200549ae89d10472033c2d2838d0d1e0e9c113816b0f160fec2a8861d020a03844e383768f1714b429a8fb68e77002400a935d13a208e42d2873b0f161a3c1d3851b02d51e2e39d85430ed304dc05e473b801200540678239099a4d744e889bb0b2e16941c6868f074e089c0b58941023e1b2c024828904ce263c35f851f261a493446e861f13611a3e3fd8cad1836260a266c015047204440678009024204dc097815f26ba1a444e8803d03160d0c0ca84cd0ffe229a29ac4b519ed133660d91e3136e304a1e2c3430fc90cbe2b984d707890ba62668a930f150b0e8ac803d08a50886328865d006900560048535002a)))) (q (q (ReplayFast.packedGroup 6 0x2477e80cf06ba1a44015805100ce01c400b83fb0026059406981410472165c165823309ee018c0ee867101d2149c1f4c7af0c1a150c85090011e460fa4018919f031103a60ee83fb00a20b2c11984f70a5a03a43d7893b0c1a189489f90ef042a0f4491a824b09b210e426e84df8972350c6a08561198d137612792ef1fea4274014899f031113661fd8451094e093c9778029012e22ec9918453a14642948448605214d025e894914f0312402c04b8fe687a326146d88dfd1c86398c018882b233e23aa074c52b0afe510435c86bf0d5a1bdc8e286550c6d018e06780e90a4e148c031858109b21afc1e9947281d301c411c80cf0b2e0e3407485090e66018c3d58bfb238a0bc435f83d327660dce222849e80c70e3433a834905f60dcc03140e98a5615fca2086b90d7e0ab43b09463265e0bea00bc239019e165c23382330ab6148c2bf80e909961bf435c891b0e2e0a9438e84a300420f742a185e1002d00ae2d2802f019e00241ae8efd0d22050411c8597071a5274015816b06da253495883d907a20fb41f783dd238a1ab422f84a287a300bc11c8009019e00ac2d2835d1dfa1a440b5836d25620f641c68141129a32b42cb836ba93a0dac17b819305da0f442a885270a463bdc370857f00f61ab4250843d09450f4604a807b2592075431487dc86d7097c13386b90d5a1bdc15686e1238a194c500402b801200bc17f949d06ba0594177802a85ff1d6c87f42ef9dfa08e40678597071a01cc1ec81fb08c2205413386b90d7e1ab401a83eb027f132c074402b80120d740178efd02ca52742d280cf0d22050411c838d05d204fc0fd91d104be1ae435f86ad05360ab437080351e5600ac329837726ae1f72174c239019e0e340d082e104b651b437085270a561544a3a413f80120d740178efd02ca52742d280cf0d22050411c813f0a4e148c92687990afe160417482dd85de0b749ab947700c50bbe1c6946d0aae08843ae945e85d301c403380510472033c2cb8467046607dc07480630996155c37e86b912361c5c38e85e10042150c00bd0a120023c8c80e90bf218200c43108017246504fe004835d005e3bf4a4e85a5019e1a440a0852d0aa207dc09f88ab114216cc25a85351966158467a41f780e2019c00983410622085437b865f0ca6263ca0c413f8aa200cc038806700120d740178efd02ca52742d280cf0d2205041c6813f0f921f4417d879d00c504fe2d2802f019e00241ae8efd0d2208e42cb852b0afe03a4265891b0e3a00841da8b6481d312749af84a080c708e4067837128c6227435c82ac805f018c1e88cad005e12bc4e781710a860bfa017c06301d21694347800906ba00bc064814107a204fc9708cad018600940a880af03ee064c17782e907da01b42fe42e99dee01ec03e85430c4d07de9708757008e0e340fb83ef12e249c20fbc5a502d60dac17c875706da32b429382e91cfe131403d8257219e1adc0fb804287a303a4031800906ba00bc06180c9004a169434780d302ca01cc03385270a46160426a83d1008e4b843af84d90f5e18942298617015e175226cc2bd0f56155a1e8c02f01a602bc1e8446d854a43ba1e8c99b0ba903a6031800906ba00bc06180c9004a1694347814102a20e342ad83ed01d232b40b5836b06da04fc970875705d2064c9a0927085ff3a4c64c42e985f20d24045807b039207cc4b890ce81d303a401780d30a5a05440ac80af0d1e27dc17484b9095e294468742e98b6623a442b929901e503a601780d30a5a02bc4cd92ee80c700bc0a880630aa23e2c47a4063871a0024347802f02b205441ae80c30192009403185a5028203a40398527249a0bfa074c38d00121a3c017815902a20d7406180c9004a018c2d28141195a05ac1b580e903260684129934105d20fb429382ff8eda20b44f742e98b4a05046568ef702d60e4c1b68589293a009430b809500f60fbc8e282e9105a45bc3b686cf048a1a1a174c0950b4a050477b84d91916309c65c8b65010a468a074c30105f21f2c29383ed098a185c3ff4063a93a1d6c80186bd0d5625c412e86e107de0bfc2808526805f1a3c004835d0b4a03a403181a5005d093e41985b2834b0e340ae8577131a25240a0819521da067c4db939a805f03a4031898d13360e340ae85770ae61a3c004835d0b4a13dc174852d0ab616cc47188e7112e20d409f8165102e00bc264842f088e1114295876d07a2064c0d2822b048e093c98a8720834b4f141bb81a5100e0ac46458c2712062d921e8c76d0992205c1c6815d0aee26342c489ad06e207ec18080710e7a19d401087c304462d942f78ba6805f26344cd838d02ba15dc7c0899b1e3a14b42d988e521a6238c2ad82cb071a08cc0178ff507a2091c82443d1a78a0b9c361402f805e392c72483fb0b1227e484785f508fe21c445b83d109d6025c26f846d234215bc2cf8d4885d3169429185250eda04fc039880f01ce08a49e2413f995a271a031c0e9027e156c2d2868f00120d7408e814102aa04441c682e902ca27c403184c913ce14b44cd85b311ca234c2c4837106ea08ac11481fb08ca01c42c284cf0a120ce40d2880719c633941f2c74709e1018e296899b0b66239486988e30ab60fec2d2835d023a0504165823309ee3e9c78e89fb1fea00c426e843b213a018c4fc908f08fe21ac8ce83e493f3) (ReplayFast.packedGroup 6 0x89c02140638026026406080bf195a169411c80cf0b2e00241c6852d1376162492980e9027e040c348816110a214540248043044e0e3c04b81448087033c02186b91236018c24f871d0686074c6308ab4827f16940b583931d061db44d8852a81d3270459f40bf847232b42d28551286a3ef4067838d01d2040c3488161017d03a611c89bb0aa232b42d280cf071a04fc29183d50a3e51ca060c099002632b42d28239019e165c1c68efd02361a440a0816b06da2534958836b07b102660098cad0012162403b8543002632b40048b2b25ee2bd203bcb0f167e2cf43228afc80274d740098077013203a40b28073047203040c587fb071e06ac26589768183169411c815f019e165c0608799136214920c5c01300ee026407480730472033c004838d0a5a494c3fd914d227a025c010802e81d301cc0af83eb0aa203060b282390ff6030411380491282047a060c1650b4a08e4067838d0ff6089c13386bf0d5a147c46e8034813301dc009815f0182156c04c40c18182026604c823881830fec0b28239019e165c1c6842f08521fec24e82270c3a160c8a5407780ee00cc11c815f0026033c2cb838d0b4a05940748049027e03047b1811f065e0414399852b04b60ddc3cc87cd25ce089c12386fb0e4104fe2d2832f0a45010e45984cb213a3b148478403008503a603b823902be004c0678597071a03043fd85a5044e099c4d886bf0d5a1b8429540c180ee08e40af80130ab6026628d87fa80ef08e40af8013071a05944dd80c100ee0264001810506ee089c98040c18b4a08e4067838d0aa2149c9268523286a4aec26b832f017f51b411082c280ef004c11c816500ee0d2c04c810526020e341138e2706ed02661fd8239023e187440b40778472033c1c68077023e4c0404bc227053e097a03bc00b032a039a031c2a51235004e0b2802b26ba004a015c23902363bf41c68098802708e408d8efd0b4a057c0a08165019e165c004838d0026000c17b819303420b84176881504b60ba432489af03f6091c033845306e6155c21c85271276189489f845517fe2ae42538abd1556162431e40138472046c77e85a502be05040b280cf0b2e0e34009802b00c60f648e884610d7204fa031c00902be004ca4e823902363bf42d2814100ce01c40fb8ab5004205b43ec87cf0a4d00be55e8aaf0ac22aea015d49d0b4a08e408d8efd028215442938523249a1e642c082dc802708e408d8efd0b4a057c0a08165019e165c004838d00260f640fd91d108c2312412f86890d721afc3568035027e0ab40ee87610dee08cc27b83fb0caa00ac31b80e907a223ec2c28509130500ae0e381f323a60f1c5858b3b18364c3a009c23902363bf42d2815f02820594069838d00a2019c03880170026018c26a8c490a561e8c33a834924b1004e2d28efd00a2005c1fd8239019e0e3411984f70026312413380e90d7e1ab432a91c48027004c11c811b0ce207742d28efd00a2005c1fd8141019e165c004837106ea00ac87782630cc219542ab84d50a46121c2228051209250047858fcb00ee40ea015c1dd07f60b2c11984f704960a9437b802b0a4e148c26a83e8805707741fd84670a5a51042bf852b0cea4964104802b0b66025c0178f011e4a3bec8e38f18812f3a5c7668ebd1d1e3b442f48ef0805f4dac014883f10920302015c8e311de434445683b5161e2c2c7f08aee80130e342d2800906ba00bc06782391dfa1a440a0802b012e05ac1b692b107b2062405f806d07de0fb40d982ed031506ce2ad84670466099c12f86b90d7e47ec15685430cd6132c0ee9001212a06cc88e41898d8243fc8a48266817f00bc11c8009019e025c2d2835d1dfa1a440b5836d25620f64656802b02820e3405f81930312156c04a8ef700f50626017823900120e34067835d1dfa1a442d281410056025c0b5836d25620f6405f82ed0342064c6568597031207242a1818b1e96038422390508393095415684c30942127c2bf85230a5646ac73f807a831317342e984d503aa1bec291807b088e112c89f8f4b055a0386a039048817f16940b5836d04ce097c35c86bf0d5a0ab405f807b0116095c98188951fb502fe0e481f3238a3f6c26a872f0a55025e004802f1dfa0d741c68165012e026603982ef03f6312204bc00906ba00bc77e816501a616940678691028208e42cb846705960e3411984f7012e0f6407081fb01321184624881504be474435c86bf0d5a0ab401a81dd0c1a150c05f83fb027d02fe26f824f25de00a405f8847109a4674438932303123fca074c1dd042a0f4491a4097805e4d74038806700120d740178efd02ca00ac2d280cf0d2208e42cb838d012e0bdc0c981a105c20bb440a825b28da2fec12380e908a7156c7b194730a4503a61b991c50872149c3b6862517fe150c07444398a5a51042bf852b0eda18945ff80e886e713542fc85230eda14b40748bff087e0dca074c58916ca24345d48ba70c8a2d8204bc02b00e2019c028800906ba00bc77e816501a6169406786910282165c165838d046613dc00b83fb01d217342e987f109aa0b0462486fb0b0a148c295852d0f461cbc17d834903ba13ac13194950412025c21c84df213a406431084dc812f0fec22884d9094e093c9778029012e22ec229882b0c324082275c6b904962684824940101de3c2a074c5a5005e)) (q (ReplayFast.packedGroup 6 0x64c9328097244100be1ae80090756168c1c68597019e08e477e81110d224acc0a0802b00261ae4081949528da00bc02940718a56149c981857f288100be4738867005e05340418b6a80a7168c2d984a7096a32cc250849f0afe0f4c247852a805f239447388d310ce153ca6e8b6316da130c3a384f3093d004e1d587ef23123ed48c2879f0f4a4cec031822b113900262a180090026014c591802f21be2ce425685b311de22b41da8b0e80a7150c4ab8009160501360c3898c805f00240178093009a0e642cf802f00a60024009807116422c5c4e488ef115a02fa038c9d9009b0024017859f002633a4580805315fe12a42d888e521a60262017c053005e0024009804d161e2cfc5918b190a7e12a42d988ef115a01dc4a38afc809b014c009804d001201c409f84c501b504fe03880090026014c02684c5027d036e674854301b62c8458b83cb0952422a09fcce90a5a036c5908b17079612a484740db89024df2038c053002601340048aff16020f2c254807080ef0cf43d64071898a423a029c54300122cbc03b8cad005e00240098ce90b3e014c2d7876d11ca23bc86988ad00e202641cc9157017f478c5754099961a245c57040718aa201c40b0855100e200543f385a5071a13340ae85730aea14842a0873b05bd01c63f385a5071a05ac293824500e20db41f6818702ba02b41ec4077805e1544004801319d20e3403b80930b3e16bc47788ad01321e7498681370fce15cc9268073030e05743fd80db031502660048077012600bc2a8801319d2014c3b687e70b4a0e340b2815f0a4e01c429280730b0213540c382c902ba0ddc11387fa80ef00bc004801319d201dc3b6879d00a62cba03bc02f06ba16942a8838d02ca057c29380710a4a01cc2c0818702ba047421d832503f60a6c1bb82e50fbd014e741890d073a2bba017c02f0012004c02940718ae63b72029cce9195a150c03b859f0b5e23bc456805316162cec4a38af880a74bdc5778ec315f500be004854300a6156c05f80090026150c029855b02be16940178073071a0d740268187212a3c8c038800b023a2494073407199d2150c2ad815f006601cc19281fb098a44f404c93c5215e13a49a440538012150c0298071017f1b3404981b3218501c6009815f005e1694039835d030e01c408e81a5102d01c601780730012004c674854306ba061c029815f02ca39642d2838d064a07ec04c93c50eda02fc292843b2825014e0048543002633a402980930b3e16bc47788ad16060e648f18ae280a700bc039835d030e059401784350852014c0cf811d009d014e004801319d2150c1ae802f085e10cc28983eb0b4a01cc1c6814103f63124029815d0aee4f1403b80bf1606083460d871f0d9e3fda029c0090026150c1ae802f00e607ec2d28513028214441c688150876097c05f82ad06763caa017c02f00120e34029813e805f156c038802f001204fe2c485430d9a024c05e90c3026e46d429389f5161501c60178009071a014e02980c9001216242a180150a4e0d74192814480a716242d2815f06ba148c29385730eda057408e83250a860262017c009005e2cb44da8ae2805f002402980c302a2032400985890a5a16940b2815f06ba0c94012809900ce01c43b6852b0182135403b80bf16060e647fb86cf027e0d24017825d0d664fda017c13f0a5a00bc1298725088a1c8209fc66708d9014e0048589071a04fc0d5815d0ae615c40af809300a62c344da8ae081272bb408c8092836746d459d877115d106ae29680090026162409f81110126167c2d788ef115a0e340aa85a50356089c0d9899913ae0a84353800313e61b2a0d9c0090222024c009818b88de062a049cb3f01262bb20d5c13f0ff5062e5878b09161a2b84580859f119904fe00480130b1214b41c6813f02ba15cc2b8815f06ba14ac0d281458eda026209fc11b023a002400985890a5a0e340af85a502ca0c9404c876d0a56160426a813f03f648d41bb93c528c60b9408180bf054a03a438d871924960f7c228413f8b1202643b6811d00ce01c40608077017e04fc2e0864d07be18dc22886cf094e3fdc7a4878a827f0e3410694950692040c2ab81a1005f05b4017410386e24e92074c1a124b251a2060c2bd067102fe2c4809900ee16ac3bc8b2a813302645878b3f167a1d1c92e4099921a458456c4013a6ba004a031c6bf0d5a00d2021c66f0049004e0318043002632b40048099017e030411c89bb228a17342e0879905d5030600480bf0a86033c0098cad0086018c04c80e90b12169411c85130a2205ac1c983a70faa3fda05fc009019e004c656804300c6026411c89bb0b4a165c1c683eb0aa202fc08186910a32456401e80490e66166c37880c12272025c4d340c187f6150c7918f5b203a3b2c80090c103be3c9a05fc55107d608e44dd8cad0b4a033c2cb838d02d60db428f864f04ce145c3c78733006a088430381970789026636683450a8602f42ad851108660f1c59540638086004c65685a50472033c2cb8009071a3bf408d8691028205ac897836d07264ac41ec83ef07da018ca4e894d07ba00d435694730e65018e2a1858900ee156c7ad8e831fee4074274826f15ad010e11c80c1002632b42d2809900c650d47de80bf0066033c2cb8009071a26ec2c4854301d204fc081869102c24a448ac804906ee) (q (ReplayFast.packedGroup 6 0x1b8c0299495091e16141a481a128d205542c3404d8b46165c06784c30e66127c1e9848e80170024009801500563ed40c589492966025c959800b0a861bf41c6823323124074371848f0bc206848e89001277a01cc76590a110da21148578713217500ae005801d0012004c86f86cd005646d406d402b967626d457440138012004c026802b007b168c3f78fb52312142496e402b803a002400a92b3002601342ad854307560e340388599008e2634074802b007a4fc2015c009005626342cc84c90756002c2d187ef071a014c2c2850d09ae02949de84510c46487c081820a814b263408e811109920e340fd83770206487c228807d014a0532038c009002a4acc00e8013009a132400585a30fde46147da91890a12014c2c2815500e20d741a286cd20fe41cc8da89c480e31e941d585a30fde0e3403881a504164cec91083710b86225448340718f3e1fbc03882c928da123a026c015001201340a8801d1f6a1ea42a18fa9017a3e141ae8187027a4ef4765404d8012005400e8543025e0132074c0e90ff504be7da87a50f520eac2d187ef071a462405e811d06ba082c0a09221020501360048015003a3ed43d287a90a860eac2d187ef231202f41ae81a5041648849329076802b002409d801d0a860e340978015026e04d404b804d028a0a941a48fb50a2a41da0a2c26504c601240fd404d812e04dc00a812f009a15d40af8541029205143b44149833e5254620413b801204ec0a2c5151f6904ee09d8135026e04bc00483ab003a150c3f780bd023a07ec91a9076827704dc00a800b003a150c0048239131a13247da8515215e27145818b2d0c8a2bd2038c5c100e1029643388a7076a2c0a038c5c50b860b248c7404d871a00540ae400b801600765488008802f12e425a8cf28017150c00483ab002e007409d90df0b32168c3f7807113c627cc0528227009a4acc656850b002a002c4c680490405013607280e9009904ee3558f69131503a60af83ab044e0fdc2d1838d13660a244d58e7b257502962d988e710ce005c00480a52566048400a90e91319029600b801d01a61fec3b7898c80e3437c0678239096243fc3fd92f31ed24acc65686f50ba20d149f88a0b0a2a1e3200ec009002e00ac2a1801c80570d742d1802b019200540a0402b871a0eac1138c490fde4e342cc898d007a040c09d93f0803b002400b802b0756007405780c3019210b4069807109724bba038d0df084e03241d580c3085a034c3b7401d803a00240c594b3002e437c01584c906ba0eac2cc85a30fde0e344c68111023a00f49f88071024204d40af817d0a8225ec0fd8463055a205491a86f5276e085403e83b5299a229a038c99d0316437c651842725660e342cc83ab131a00f40c594b300e2405c856830d1f490076004801721be00ac264801c8127487c10a4071808e01c42ad401da1be024c2d988e710ce23a442b818b2966011c1d582cb0b4608cc052908b20de405c1a481dd03263fd423f886b0df20074057801502a23e944208f7e803b16641c6898d022200f40a4801d2159029686f8093008e0d740c583ab0b32168c3f7855b01d200540a88187277a0fb434f8451069208241de8655014a161426a855712e24d9a052c0c3014a11941158ab081d316cc4738867131a01c405fc11112324aca038c38d0b320eac4c6803d27e2168c3f780d300a614342c284d500e211441de921f0c46040c2ab407180fa093a029c681263d00f63cf87a512e20fd4081946c80570d741d585990b460e3406782390d8243fc77e869103121d7c959822b0056123c03840178a86005a017c0bf2185005e004918500123ed40048017068a00bc4ce805301d200f40d540e98d9a31fc6b0875101b5014e0049185005e005c0298009068a3ed401e81451f6d00f63d2879f07561fbc0678239071e04fc3fd8229256610b428a803d0f19014e0049185068a004c264814520e5004e7da87a50f3e46141d587ef0026089c09f4017805e2674004818b06ba0eac2d18053012e005c0d58597019e3bf4348949525660d24074802b00e103a61c68097019e08e408194951dfa25240c594b306ba0eac3f7879f0f4a22740fd8557277a06840748e9518c21cf42c48b5d0ec62e920d5c9cf1f6d062e1d585a3071a39ec3d48cad12de04dc13480c0802f00bc4ce801700a5051625780519a26191464c40178012025c4a4835d0b461fbc8c48fb5230a1b8c3b6848f002e01447b78159030e16149de850920ee0d24152865b12410146a4a834901d21cf4493401780123ed48c486e3091e06844a4918529661e7c373809706ba0eac2d187ef019e3bf444e891b0d2207ec38a8717256601449de807307e6005a029c00907561fbc8c48fb5230a1e7c3d2820b06e204fc2138052827f018c44e402f801200bc05f86cd01b746141a2907e817f02fc62c875119c102fe3a5874718b502663498706812712e42578cbe805f332401789d500a616cc473883510ce2394469858900120eac04980af018603242e3842c8127024c04bc3ab0d4e1acc25f40938756168c3f7838d292a024c2ba81551f6a52543b687a90f3e1f0c1a4873d113203a41b8848f0dc61a1a049c38d02ba044408194dd06ee51b45b682290e8e119487184f080a700241d585a30fde0e3426491891f6a461485790730f4a14241a4820b25ba) (ReplayFast.packedGroup 6 0x2ecc2cf8543025e04645a1824f29024c245e740f385d20a542c5859f0b62257c16e88e9191202e442b83c125ea1b3c5b68665054611bc1ae834107ea034c19280f30332526a237c43318b50ba60048bd917822f6c0048ac50b16167c2d888e911ce215c433839d1ff626d45d98389293a150c3b683a705d201f4041808516862f3c33282a306821544984927b0432386c3f082e301b90ba62a185a5074e052c0a682e910810cbe07e832e87eb0e9c14c92ff06e2521c216432f8b160b8214acce5161e02e414d41b395860cbc56740fd808632b409b80e508f211bc07e81ad872216640bd879d162a4b8437481b3039a310c3eb824b098a120a07ec043001201142c585b111d2215c47288d3111e16643f68cad01c6034c2d283a708fe03f415181bf00a6161426793d9161625fc570405380a60a5423240fd81a64f645858ae1155e04643a592c0808b0e4465680e501c604dc2d283a706ba0af41fa81ad07b203040a08e91008a1eac07e830088ff00245e844798b3e3332237c00905ba162c2d888e910ae32b406993d917a1106e2cf8399083511b68228b0c88c70e848df43ed8dd20fb2229c1cf052d0a5611782948877331c66588cd18a910e63758ccc886726d466543f58fda0e441d082bd06ee08b47488599039a072c1fa80fd035a0f6435785e4884f0cf47704273873606c413943158eda0c5220bc4b90e82056a207c4af00122b2214dc58b0535100e35993f2848f091c75543eb87d611921f7c62f28cd0fb6326872687d71a141bb422386fa0dfc5f5413b871a04ea056c1fb015902ee1c68222805300a405d4017802e22ca005c9e300150bce179881482070e1c08143e98a5e20321efc7f5062d008e299802287a300242ed406780ce48f21e7c2270a910dbe1d0836e86ab17ac1aa43cd8bce25ca121c537242d01361d388748087013402182430c2e2c6a1e5c009158d0bbe2fb838b078a03f42b988030d5e05e424794588087013402182ef0aa20f2c1218c2f1a262c6c1cb858d2302278c53a88a30cc62a4439e90d11a2a50ec7f542ef8796344461793d51a25010e026824305de010a0b8c171165d0bbe2a884a716360f344f14043809a00241e58c2f17c20e5c9bf88ab114207f4021404d809a090c25783cb00122b6c59682ef159101362c58243095e0f2c0268a91007a00245648b2f06fa2772026c58b048612bc1e5800915b62b24026839706fa461c2cf81fd165d0f36331817b008e4baa1e5c243078f275458143c5871603f440242dd80120b721bac3cf079a2582177c39707890b761ba8b00858732249378bc08537257c937869d0ace2322121c2c304860a6c16e8d151f7e344a16ec29b04862a4416e429b8586090c004829b05de2ebc61f8c3d0b3e257a177c58b05de0f1c2d8859f04b62cba177cd4909f22fda14dc00904860b0c14d8baf187a4f1c56d429b8012090c161839705360dfc1778a9117ea4b1c59543c791de22b48c0429b95220a6a1e2c69d261d0bbe2a69200858707f4121800905860bbc619890b17590bbe1cb82ef0b3e2f841be858922f90bbe1cb82ee858700240fe82430b160b0c5d784f9187d0b0e2c5800903fa090c1cb82c30b3e16c447788ad06d6478c5dc867b29562fd2161cbf9165e02e447689788487090c00482c316050e4e1618375961a257c5624243848632ea1b9c5431111090e00481fd0b160dcca5592710d1230845818ccd17a23154174859f043a150c1c08243224616b21b9c58b001207f458182e10d160ba42e38cac86db0e2c3af880286d70df4497432f8a9a167c2f64267861a099c27e88ef115a19ec8648bc884cf19ec5f4426584ca099c27c82df278e19ec6b1426784ce3efc186c67b18110bb6a55927125c22ed4344873d08f10b4e17685dd05a50bbe5f682ed8bba4dfa175cbab0172307a174ccbb01722f42161cccb05863082170ccc9199a320c34592f685bf19ec69442dd8cf63442169d0c917990b0e65d92c717a109962c6858b04c90a6e33d8d4484cf19ec60342658cf6349a12ecfcf165d096e6a48bf9278e34520d6c3d9131901260d68049008a263201dc03b141107de11381f68407168c73d87a90405095e0cb92dd04c509560f28fca84a71b4c7fb424b87d61944125424f90ca219c46988e7248e16b2125c7990c6d07be9b6822703de07044eb8fc1030e0b1c106413b8472033c09d41d583aa45cc3148720848f26e47d1422187aa1142070c0e11e89082e0a88cae83ef072c0fb8376836707340d9420385220cd20fbc2c5039a20020f9c571240d077e1b8810f03f507262d18e7a83671eac19a41ab8cc20f7a00dcc65136a34aa006c01b001a4c0421641a5a026415c0f08fca833f41e475581e32029062e0338ef4831347d43e0414990ce4f0a0a2c6e10fc504ee12f86df04ca180c12f4139839604e492740ad804a061c05641358cb62562097c1190a86264c2d640e98846105c75740db8a8604642d682d3107623ba063c4b5196502f625c8cc6814b11340208454812f168c96840738eba195c3f24071872a0e5c56b404d8a9a2caa021cd15163a344201ec399072e30fa015c1a10eba1974a2f401da0923d140768ea4802b103c85d40138086031c012400b965212b458d4009803a004c00a80090b461fbc95980970056062c7da800b0ab614240269189007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c277856f020201643c3845b08ba0dd20b8c1290ef6270a09cc58b0a6e16742d788e3112e2bbc094894921be2b64a598b0d078e11ac58583111f6a0c545574133870e1fbc3ad93690eea1aac350412d81e6162c0058b250b3a14dc2d788e710ce2bbc5708129131103ce01f800b164a03cc1e3846b279e2c2a079c1fd161900fe01f800b01e6176c2578fb326e503ce005803f164a03462c580758b3a14dc3d34051857a0e8c1fb8229070e51b40794045898e037a01fcccd008a162c581803f00a21fb4a55807505c20e2427e88e910ae12bc9e2822d17a24de45b280ad857a0ceca43834723ad01d6581803f00a252ac00585db09fa238c8688c21250e3322028c03f0712002c2ed8b0309fa238c8688fe511ca434c0228cd305860e8c15e8075067a04cc7489231064e206417e82fb00a2004203ac03f160612bc00585db0a6e011466984fd11c643447f288e521a60b0c15e838911d2215c03a8555250e396409693c5045a02b405c88e126f23c8c5b680d10676521a056c46b17b100fe00585db160613f447288d3008a162c05692e10e7a502462a400f867e0a8c0df803f001e3f4c34a8a84826712bc1c9412d895e0bac612829b175502b627e88e521a6010a03acbd711c23382022c00b0bb601140568b0309fa238c8688fe50266320c1c6833d057a465ca3583a328da06348ad8f2b00ea04b40c381fb278a0fdc001893c8267002c2ed8b0309fa238c8688fe51906002c2ed8537008a02b458184fd11ce219c4748857095e04cc61081a302e22d94041813929b905c6022800b19a605c20d1c195001e0f3a0b8c0ad087504ce2c581318cda331a056c00b0bb62c0c27e88e321a23f946418131071a0cf415e919728d60e8ca36818d01be04cc09681fb278a160c0af80ac812f025c46e86b3041a063c5cd4131960613f447290d321be27a204bc2a1044e0e8c1c6899906d2030c0fb8377052603942e740458016176c29b8b03095e01142aa8a96808b2c0c27e88e7106a23a442b84af0016176c29b858b008a252404b81310fda4b8405d873d239a2dac0418243027314a407c4097812e204c741413189fa238c8688949095e176c664928708d63092022cb03008a4b8439e800b0bb613f447388350a6e47346644045801601142ed40fd82524e6207ac78511b103ce19e875b28d620640c683471e55025e6688777190d011629b8cc9199631543bb89228087332c9378bd0803723740c740198ea61f6a005c043008a3fc40058019008a002400d80f52956025c07940f58016002400c8223003603ce2c480f313ba3452079c399072a327200dc009008a0064005804301e6006c07a8399164625b469240f581ea345200dc043008a03cc004801b0b320e44970817b0eb21ba432581cd195a04dc12781a7249e092c07281ad188614042a189148037002c00c80090086011407980970b12277c00d40f58b3e025c2c487ea81e71e741d08389067a0dbc15e949d084e04e4748803502620c9ca4281a3004a0bec028c22d05e5011602881fd01e615340058019008a00240b880f506fa3a4c5e240f5a9be228c8688fe1193103ce00580f500310146079800b0032011402840f380163442022c0090032002c0218cad01e603f40b880f50a9a06741be8097079601144ce8be681eb002407a417182e20b7a0cec589083503d658f8be91a52273c48540f380120064005918501e603d4591817104c903d62a6854a81e72c7c6938be91a52273c2c684f8812f0df41bd8bb6803332ec005c01901e6025c00540f38032010c7f880f501e606740d983590cf634fa0d9c67b165506760ce80f281fb057c1c885990fde0e9c3d481c9040626ac376828f05220eec06c88dd00760d2c03483bd01f90676004867b17e903ce00c81fd01ea132400486c9033a03cc05c90b305361a5c66e419d80122f648e78bd481fb067410940f58032025e04b804281e711b447b8b0a803300640b880f30032103c1be858b13bd0066079801901fa06cc12d81b306fa03d212dc3591a8506ce0048bf881fb03cc2c58e8c803303cc00481b300320b4c1ca8ca6803306cc07e801901e600240218cad026e034c07281ad061a02e442c41b381fa006407980090b16010c27e88e511de231c46988ad23c213e40d9825b295605ec17685430aa24c241a1907684b706cc2c580f3003213e400482668367162c079801909f213f447788ad23c203f40048043008a2ee207ec01901e600244a2825a803303cc004858b01fa097400c8ad315fa0df41ca85dd076100662cf85b111de22b48f08019036652ac560425d808603cc07e80090b1632b409b804501ca06b41178fcf0cf62cf2117c37d06f62b0207ec00910f603d62c5825c81e703cc0058ccd008603cc07e847f160602e42cc87ed0b4a0e9c2c584fd11ca23a4463885726f208bc663869708fa11ec07a80f912a211641e480d300fa1614a6c84c909aa46e45b2911b1965093e09b8854845f1fb40048043074e162c97092710bfe1b1c2e9822f1f8a0b8207ec0f300121b2407e824f01720a6c66e86970801093e587859f05b903f600486c917aa4f6c5ec40f3878e162c02180fd065e03cc0bd927125c252ac344873d049e0a5447285b10b3e10e214ac58b111e231c4698295017211f42b6837318a90a56577850f15c1093e0048bdb158a) (ReplayFast.packedGroup 6 0x29e39e84e480eb011403a80a6817f205c3da40a796562cb41cb858d130d01d6022807507a216741cb80a680eb0e5c03a83170b3a029e053858d06fe1faa053cd4500e31674038407580ea0e5c00580a70fd216341bf9181261e25f445188a511561a2439e88831142150c43b85b30ad6129c4c385970712351c5fa87ef0756087444d82b106ee50dc25080af02a219f2053c00b1dfa01d41c48d451a920eac3f7859708ce0e5c2a6867b094e12e41da8bf714ca228c45288a706fa08742c4888b11a6219c8c385650ad215ac44d82b106ee50dc051842d0462034c33b867f04ee09c4250849b0c361b6405783c9121e25e41aa84ec8147028c05380bf02b901d62cf85430ac23514038c58903ed01460c9838705f23d74088873d0485011601f80450b2a01d40288c4515a9014603a804500a200fc112935d072e08bc1d988a321a21eec0fe8aec808b01440a7858d00ea074456a8071157e0f4416e804315ae2394362804480e316348dd815b00e224dc03b88a100860c5a0e8c58d072e46048dd88ab1142010c1e88ac8829f01d4596410990ce43a203ac96d00a301d408483a3029e0b7c59b8ae715ba1fb419e82bd07161d6c028803f10122b34344837d06d64cc49ce414f80ea0424170803f029e31ac2ca87ed07460cf415e807707161d6c17f912d0bb64f1417d885305561a2435d86a90a6e086c4678231014e05fc0c6915b03e21b5c25385b311ca220c0e88bf2829f01d408482e1029e3202170c03f12d631bc0a7c077029e0c5a16fc1b51659042603a810918d63504112c995007d0426084803f044a25ac6084225807e265461e41b592d600fa084c03f021225ac63741098212053e7d983e8821326542ed83d11522053c47788ad219204220a7c9951352352203ac1b5029e30342c687f500ee01d418b41b5829e4f3c2c687f5230222ac450804313520c5c03b8c70829f0b7c65182df05c21fd416e831707a20aac175880b2966053c3ca86cf1872251c1ca930f0b1a1d8c2f582dd114a0dfc3f487b9036a0d044a388a311160b741e88bf304e62e420dacdff201e40c427d81b506121cac1b082250f110bae16e83d10556251c452839506fe1fa48198e13068213ec17582ed18950bae16e83d10556251c45588a113522ce45158ba285bf0b7c54887f5062e0ba62c6807485bf306c16f837f076222ac45089a9194d0b7e3fa82df05d20baa176c59f072a0dfc2c6930f28aa1d8c96c85eb114619e48688feb0e561e0c36e42eb928e22ac45089a9187d0ba6170858d128e22ac450804307a226a45fc8b2f0fea16344a388ab1142010c18b803f043a0f443b1873d072a4c3c34488a506fe1fa42a189a30b6615ac1b082b10a6a15448c18389054e02d41a0811102a21ef478842e1989a0b841bf9455115622844d48c7085c31fd416fca91062e0b762ce839506fe163458242d985660e0445282d9111e4bc216cc7e91146229444d90d312510b4e9578fd10e410b0e82b83131d490a5614a80e9858603a411442c38822107420f8eb285373b0465a840b1d6d0a567588ebe84b70a3483f42238a6625d2079c2230716462412d86e701e5092e1d681810232092a148c54710b9099e87b91e284cb48fc19c404987221664949804884bb06045ac425b8db60bba11fc399047d05d614692d282e705cc0ba889a84af13441f2424f904620847d7862b26761ecc2849306849743d416c404d858e0132114d08d2152106476042038696118c1a440d1a0d23c542399072814349c435790df0b3217dc1c887ef074a080c06880a081e73ed407987b2840717dc1e285c10405088e2fb91891f6a1b9c3d0831902f20db2101c6e7097907de2a687a681eb14dc2cf839d0f0a03d42af8e82820344240ad403f8b1200fa07acfe5025203d201fc03f001604020d9c53709a2010c47288d309de239c43388e311ae45843b687811e56236c09088c10c764c5c0a3403f807e32ea09cd4a5027106b646b935281e7462437193771f6a0eac3f7872f0e6e2a2c1bb823127f203ca0b8c3d902b9028625e86e7014205e446e84bb13da08c209cc38b0eb64da419e82bd0d5e1a8ca74818d111904b63a89408812f0a841d1838d044e025a022c38707460cf415e920f10320beca36946b05e60634022410986d62f2a05dc7ef0f2e02ec2dc889307de4fc2080c0750bb5010e2ce8828807f00fc0fe804281a317dc4de86af2255010e02180d100160c5a04cc3ab02124aca02cc39723c5010e01f858b0016016425780990bb6167429b85ad11ca434c0fe804281e71c249594099813207f401f4099807e01641e8859d0a6e162c25785ad11c6225c46b88e710ce03cc08085370b3a162c25785ad11d220dc9e68ccb0132331a080c5a707561fbc9bb8321231217042e186b323da1cd43b694b30202305409480fd0a0a2d2426782a504ad04060808b6519060c44094839b21ba3152079c0f300b1040607e8c8281e70f4466584af08d6332202cc059007e002c592853703fa162c592859d0b5e2394869846c80b300fc2c5800b01e604b42ed8aef0b3a14dc09485af11c6239447488e711de225c46b88d321a620dc4338139161212b40b88b0b03fa2c3434992bd0fee0d341a783530e7a016448e8aaf02960c3c0f1870a80b31fa446b81290a6e16744a9858b0222051c268863b26a6)) (q (ReplayFast.packedGroup 6 0x14dc83b41ad89860fb40bb807112d1064e374845282db07641b8822d0f360f6a0adc59d0b1216bc47290d30fee2e4a09ec06b0b5207649258586816b33d416e8c8c802b00fc1658009033a005413e80e501c6002c27b83a70aaa150c72c8efd09c1005600a803e815b067c4ae816c802b067400584f7059600241d3801523123ed413f86ef0712177a00ac19d001613dc165800927ca06b405687b10029005e00b90c5032613a45e18c93107a325201bc201040e3e52016cecd1d0a3b3c75a8ec50e0a00da014d0731e9641e40169068802b07749f28efd08ce13dc2aa85431eb600547d4815b032600a40a88f8520ee04f41038eca80533c8c1ed802900da3b2a00ace5927ca02b42cb838908ce00540a880b5090a12248578017109e41da05ac1631aae247c05a40159eb607741c4815d1e46046c8a994f11d96428483b8029041200520d6c389055e089c2aa85431cb2080c83b41a189ee15544c1407b8382022c03d419d801613dc0f6419387f612cc954415b89ee15542a1815a821348bc084829682b73ea485084ff218902661b882bd0131053e5568fe51579051e0e18655042d05161d387270e520a3c62481768263039407183a7043204c410b41338b5e4f74473413185160664273410985264434885862d0785040e1ab944880170b2c00485db01fe002a080c4b9165d03fe1d3835d1dfa0c949f2842c81fb17142e087b681bf51448644037806e2aca022c38b28f5002600480451841036639c82c8817714dc82840a38f3a3572004c009008a315200fc01f0b762ffa049c551028901de7cf904109fe418a03ac539236501ce32c944e80e3130c39f402b835a238a004c077008a00ac1c4807100e600241d591891f6a4cec315822b0bbd01ce03882ab0712169c1d591891f6a4cec31586830bbe036400585430b2e093c828407180ea01c42ce8cc9199601cc0ce407180ea0c5c03883d11992332c5e88c83043a0e141cd87e90ed63f747f4856b0eda24b449c889f27e2222c18493b480e714dc2ce8cc9199600fc2c682390b5e044407f40518b3a33240ce8cca805701dc02280df00560d040518b03198e332c01f84b90b1a01cc2ce804301e6238c4738193019e08e446b88670222014408180bb0a6e0c14a59812926a6051c3b6807d01264fc2039c3d100e5037e03b80450056028c06f80fd0b3a02ee0518c83017603ca07ec31700e2320a06fc04500ee037c07e859d0b1200fc29b81290b5e08e408488e681fb167401582ad0146027c0d883052966404a079cb03198e332c4e58bd081bf01dc022802b01462a4418b409f955e2d0c5b489cb16d901ce5818cc7199604cc5e8402ba79e52cc039802b190501ce1c483210eba195c2e193cf1522169c1a0809d033601cc3df82fb02aa084410a85531dd2355ca0e93b3263e4aca015ca9106421d7403a8317231200ac04f81a10d66082c201409f8d9e2c0c5b28bd10a6e03f4139888b10c500ae1908a9100ea22fc153831716062d9401f8537010600ac0798cb280ef0114666803f00ee26542a1809f029e176a04fc0090a860e7c2cf8cc917a208742c488c322c217c4471876d1906222c1d182bd195a04dc0698a29067101de01f8ccd02b6040406f8b030b1201dc004839f0b3e332c5038c8317a2150c4d1838522c23fdc47188e511ce027c3c1877f0daa222c86988670d121a6c82e89550e7a23fc3b68efd17a2087403b8c830366034c09881b906820a9c0ea898083731f74a678fda83671bf43dc85c916ca19041a0866520f104c677e85a50b2e0e240b5842d0242031423093990942128c9588b6509860dc41a08f6305f5037e18b8ccb01ea14dc01f85971dfa0e242c6804322c223943b688d3140e320c1d1833d01be0d1c09880c529224b7a098c39f0a6e16347fb86d522c21df439e874d241e04440d94101999a06e418b80090b1204c45868b0902022b120dcc39f0a6e06e45868b090b1a094a0dcc5890261056e0ad80091996167c664819d91e22f420adc3170ff2053e2c491610eee3322099c543082d040608087ba81ff49e412b40f387f612d404a85531d7d028e1c583ab0eb604cc401918905720c7203ac30701e501c61d58cad03920d7c3d4813701820cec1344045808a01c46064045808a01c456d404580e2011403a80ff1876028c079867b014f12e461c40a3975e0df40ce8c3e80eb01c40228c3b278230f2038c07100ea011463681fd076a22ac11e8c7080eb0114038839718da31bc2c6898718dd01c60538075008a03fc2a1814f1656028c03885da81470e2c2c4800b0b4e0eac2cc87ed072e07dc2b285690ad62b241be821d06d619ec45188a5114e129c051414f965616240fb81178b3e2cba053c0a700ea03fe9ae803e814f00fc2c4811700ea01140a78467071603fc2d383ab0b321fb41cb854d03ee19ec1da85650ad215ac2ce84a710fe228c45288a70bb60df410e80a39136234c43382b106ee50dc05182310b961aa42da80a7037103fe970873d06b603fa08bc075008a053c233838b0dfa03cca71873d0b1203fe07f81f70b3e2fe207fc39706fa08741b588a3114a229c45588d310ce20d44508543230e16cc2b285690ad612d427884ed1136249c3e280ff022e1cb430883cd268a4e64458830b0575053e5fa836b115622842c48543129e4df469f80f31a8d) (q (ReplayFast.packedGroup 6 0x3fc18b80370712165c77e801d00420a0c142922f04f64f9438f8451189205dc24c81cf02e100761d382e7257e481200ac00b002e0cf416580090026033400a80950cc6130c0d6918307da1fc43aa82c11a6e28b41c4802d0602054407081a515690056165800901fe176c00a85530175005677e82cb001203fc1c4800b002e0cf400980cd132a4ddc33184c323060fb40a292bf002a014200bc2cb0012004c066800b132a4ddc1d3801d01fe3bf42ed801700ea4f94021809522aa198c26180650e7a1d743aa81a9031e050c38f84a50051010e165800901fe010c2a9898280870b2c004800b0026033400e8efd00ea4f9400b80ff07124ddc1d38663098601943ae8755031e1c7c0218177033e389c13d81cf09cd010e1658009074e002c0099377019a03fc77e801700ea4f9433180650bb61294021406587121f7400880fd0352515c92c82c1031e529c3db4043932a130c331873d0eba1d540c7871f00531a240ad401d8596002400980cd00160e24032809500860b2c004800b002603341c480650aa63bf403a8017132a0c5c9bb8051015a4944014801d085600c2032c1ad23061d5416094e88053130c0144051862e16742c484a50b5e238c868814f20a2259400e4043859603fc00440378b3a162425285af11de22b41da8b5301ea2dba016cefd07120334028802d0d621c8a018caf101ea2c62015c573235100a62a985372051004e00580131f6a0b2c00483a722e246240348ceb0eba2a442d380290682066c04e87e5023a046c2a98141288e042a014c013059600248c486ef074e002c8b893cf0fde26541c48efd005a00a4157827f027d00a60058fb5059600241d39171231201a4675876d15224f3c3f7809900564e34014402d874e038c072828f09cd00ae7da92b3282a0cb41614029862e16742c484a5013e16bc47188d726a604a45a08b5f07722d6a009c2cb0012002c0098017857a0e9c1c489431d220c9a009c46700160b2c00483a700260d0477e8017055e08cc11380cf0472046c1789235064a26146de8db11ce6026c01885f30112064200bc2cb001203fc2ed800b002614dc00b87d920a1005e005899500260d04165800901fe176c015853700523bf41d3801729b60054161828b05cd00ae113813a802f004c00b82cb00124f9407f85db1dfa002c1a089950a6e00ac2348029002a4a5c036821f00ed00a62ce8589005216ba015c00b00260b2c00480ff0bb6005c77e838906820e9c16d864703524afc74885c50b8203f43ed8553005607cc0b581091a060fca015c42f0de20a5c7c88076805323bc456859d076a027a00bc2cb001203fc2ed800b0fae02ea00ad05704aa3a92009c2cb0012004c00a8227053e033c87c40158026002c4ca82cb00120e2407f8efd002a005c33486530cbe154c1ee87df0f6e0b044b1824905f9005e00982cb00123bf400a87bf064a4f9400881c1001603fc2ed85370b3a165c1c483a70fca1f742a9876d1e720a741b882fd02a201ec090802b00f1005600589950596002400980ff0bb614dc2ce859707120e9c3ae8755002a19a432987c70fa600cc01a80dd08be0afc172891f02ba0efc0e08016802b002c3ae82cb0012004c07f85db0a6e3bf41d38043002a038c072827d07b218d427040158eaa03fc1c481dd0f7200543f190bb1eb61edca4c863103864304850901d00ca24ac26083fb10f900569f287550eba3bf407f8389132a1f242a9802903860052014c389074e0f0c01a87f31d2213841719446802b154c23383a70b9651240148037088e110400a40298c1a0fec0ee83a7042a000c8a082f706ee09fc31b8429085e00a4016404380161d543ae82cb0012004c07f85db0a6e3bf41c483a70086038c072815f07b214e41ed863506ee0374098828f051648ec82887c900c710d431b404380161d54165800901fe010c3f187b729323c12021c2cb00120e9c005899502061d543ae859701fe154c02182110432070c22384410de5010e165800901fe154c29683a70016265408187550eba0e24001914101ba051c03e8447088207cc0b581210b12176c2ce81328027002c1658009074e0e2407f8efd0bb6010c11380cf0472312408882f302364e6c192868900c6004c0e780df02860a74252819d0d9e256c06040439dfa165c165800901fe0e240058995074e0abc03a8043027a1f740d981a1053104f607e945706e20b04a4c829880870b2c00480750bb6002c02187d3036101d61c480e301ca0f6403a404385960024005875d0352010c3aa873d055e176c1c483a702da05ac2be81b9027a073c06e82e5048d06e615782cb00120a4c0a18587033a04441214043855e176c1658009074e04840af8e770086161a0d9c37106ce3a54a2b41a18c460cac7ef8f390de21f7c222843f0b6906768d78b9081bf19447ef8629053903066518129018101ee1d3816b00f615ec21784290939030629b8ca301ea037c66f4043822214dc2c489eb0085014607180e5002211a41a081a8808b450406e401583e605aa005c03f0596002400a819d0546002c0d082cb001200540ce8efd008a002c27b85550a8639641c482a10dfa0e9c1358305057a118c140822d04fa09fc80e83471eb6430402e80c10c361db40de8879122201442c4890d0b7903067d484f7218a030427f922f214106861a481a08363) (ReplayFast.packedGroup 6 0x18e01d915500c502ae0558376802725ac4dd801283a7083c108803b145d074613581d3092d0676030819c801707440ea800b03ae3ae20fbc59324de22bc08e41f1829e49bc0a341ef870646543fe87490b2606420f6d0530e0241520f2c3a104c9078e08c853329b9073e0e7816a809b0e9c1c68195009a08320f0d23d27c5015e81480571ee105de82587652079033609f817125fa05da01ec03d01ba0e7c06641d98006489a02ac37d00aa0ec20ebc1d5080e3b1a0eac1d1001610742028eba8017108420f800a83a30a6c65a8423081a426a0e7c36328fd070e0e189d10826075a0e4d06720e211cc78941c393a2070c20a83fd1d75070e7598409210d070629885a10eee24fa0dec399259d06e626b811e836b008c09f405180a20dda0d8c043027e4d740b88239071e06c40d9c02307bd06c61d18cad001a27fa0d6c5fb0c021ca20d4c1f9004d000e001828c834f000c23a41a580063d020d1c0032471068600189a4833f000c5d8419d80062cc20cdc0031a4106660018b068327000c68641918006347a0c7c0031831061e0018c4e830b000c64d4177800632120bac003196105c60018cd882db000c65e415b8006276a0a7c0031779051e0018c62828b000c572413f8006315a09ec00318f104ee0018c7a8267000c63e413180062b2a097c003178d04b60018c02824f000c5f8412380062f92090c00317a504760018c008237000c5a8411780062d1a086c00316cd042e0018b9e8213000c5d0410380062e12080c003156d03fe0018b7681fb000c52940f580063282079c003171d03a60018b2681c3000c61840df800630da06ec0031845036e0018c6881b3000c69c40cd8006336a063c0031a4503060018b32817b000c60240bb800633c205ac00317bd02c63599390815b000c69d40a7800631f448b8d5e8147000c69d891718d1027e0018cc480db0a54036809f04521054848409f88423d1a04ec0030d9a096a04dce99204e03bc781409980062f4c18d8c568113000c439407f871a07ec0c3825e80eb000c0ba4061800601fa022c3950089016e0768e8a808b0e0c1d78a750ac60b62021c00300b500fe0018c9b258e2f1a018c2a512cd00b6001825d178d00a60018d3c8013022c10940038a86000c4ab8028800700b4004800318e100a60018c55001300a400489e1136a00b46a4402f874e0d1c0e6910712960ce2014c03f12d600244f08009107200b404d8028802f020c0c08e8e801326d400481b5199500260048b03002e0f44665854301122f4466388ed0702167c4d188e710ce23a441b88e5110602f438380b10e16183c36885891906281c1ce82b313123a0c0228127024600c200bc009011209d464140098112167c001803f001200bc1e885db01e632b407281370742165c1c880430f3a005c280930d249a1f9c12284d5077e26348ac9473093a1aec354861f0995010e1c883a10b2e4b849388f6925e61aec0308767058a0cc446e402f960602242cf8003001213dc29b807519ba00bc25c804316da068c0794089805a333203ac50300e9002604f80890b3e002446891e08113027404c8088813f00b404c8c3e813b06d404e809915b6026405380090b12175c610409d813200b46138c4b12da2b7a04cc5430132167c004809f0b1202742d7409f836a002404c859f1346238c47790d1115a1eec8f08cc6813b23bc45691e10865026600489b50131026e016885a813300b404c81b51a9101d608c807481330264004802d0a86350c01684b90b6623bc4568059199902660168009022e00b458783971201022600489b5184900b6016808926ee0022044c003005a31ac044802d12da2b8a044c02d18a901d62c483e909a214bc37f402d80ea07f40168a91279e3ed42ed876d05d20222016c02d152201d2016c5db03fa00b4665407583fa26d46a280751996461465282b3169e2294447812a80eb01d42ed4091867e04dc051408f91ba05e2044c84b194901ee0d390d505a501e61fc8fb480ef1e4c40f402f8d9a155401740758b3a268c2c4874b24f2502200fc1dd003d01ce1bd92f080e31ac4038406d8a5a03a2034c591025901960048c0e80a3043406c40458b12036a021c589025d00de1c681ee806724d482640318efe0612016c8b507d100a60808b38803b170403940178f224b5419a833304d207341b2885f006a1d64a4140158e3649c2009c5d91319004614181cb1039000e001803e8017102484f40038016004c4ca82cb00120e9c00a866506820a8c001803301fe3bf42a98011012203940c981c10422066c00b87e480233bf41a083a72772086410b81c30382004400bc75505ea0112001c2cb0012004c00a82a300160d04001808b011a00443aa81ac80231efc499801080070a8c1a08665074e2e749dc8147043207040018199071204c49f2853900221d5406e40158596002400980cd00164ddc00b833d002a00a404a88f30cc6130c07f8efd0bb63ba4a6d9155011e007401b853702820014036802d2176078480e402d8af2130c33187d70fa21104a2c81f30e2218dc0bb4029802a002c00b833d05960024009899526ee00a4019838901fe176c2a980370a6e3b2c01690bb0c961c741f8842b215e00c405a80c6805b078c0f2901d20020b6c1404029802a002c00b833d0596002400980cd132a4ddc1d386630986)))) (q (q (ReplayFast.packedGroup 6 0x23fc83e907b0c1e178c33c89550e8a0adc53a82d506c2164c11b8122801f130c0008ec3114643441cc80130cce08fc15983170aa2009439e87db0eda06f4408800f0aba1b3c1518a8d0ee5009653a80450b26048a007c1af01bd00360749377279e2a447da803f0bb61db4864884b114a434c0f840098092084c8f88032800f001c06c803d0bb607040144007874601242cc8cad026e169400680bf102e4e14012898d03720082000c043071a0a943338001044e0e9c8198037000e0a4a000c00102a205640048031001e00c43dc80db098600040ac815101860e3415282330cce077437e90571c2a3de48198125022a23fc8a788eb1f96125412682050e424ff48ba816102c601442c24031854a437c03a4009800203241c682a50cce1fbc52885a71f6a002439a80e32311002600186cd205e0d1419480090645000601882a50cce03a41c689bb059a000474f800701cd0006152803102aa29443338075059a26ec05880e90dfa10f42238431009a0624073833f000100c6018843d088e0a94a44404d809a0a943878263040a40ca026c3a726da089c152838d009a2662007c0390026003c01e809f06fe0ecc02ec8a521a6028a01cc013015900c615280e90062034c74f4031854a221c7a24007832a089c1d3832526da0b1c018820d13c90006045808d046607740d48205068a3f2c03f87b902de03ec00090111e8640fc81c805d269600e443580070df203547e440018bd2049447f88fd229e46749a5919b206a0004309813080130e8c128824d01d6071400440eba3a226440ef40e38e261c3c7da86e729660c845488197026a449c109843d0c150386021818680d3078c6ac806881bb038406e8f5501c63d4206ec0dd01da3d32070cf531e9e03ac7ac40c78dae03a2039c12302f205ec0c28043072a0dfc3f487b9028e1d2415983b10ec601cc45188a50aba158c0bf88971136434c1c683b7043607bc063868901d2098403082a51f6a0a84081876d121203820bdc179024603a41bf817b277e03820bdc09700c105e609180e900c2437c0cd405b9fea001402d8f2e82ef1b941da414587f618fa09cc3fb0c8504c61fd83e6824b0fec2db40bb884a02ea08bc4ab0175040625b80ba81ff14ec05d40ed881602ea075c4070175038e20280ba81bb107405d408fa286023a060c37d09c50076261801c81630a9405840b58e9e046a057c545017502a603080e8814b0fac2c24085810a02ea01fc03f031d021e82181ed20861c0c3829058810307a404080871db502467b4846480db01b422b80ba811f48bc9348292810303b40758e788017115400580ba80f7136c0b64053828e031c29e8749103500ce9bb87f50dfa04bc00980430fda16641c8896b00c6014c4c5803303760054151834b00f632b409b80e501c60a0c621833500323da4232851c80f703a42ed81a7012202e40e48f0d08e23c3a029c04300c625ac9bb8013014a069c029801505460d2c06840538d5e0e442cc87f50dfa04bc1d1801300861fb40748053010219cc03d837713a608b436b803b068d014e1c887f50dfa04bc1d1815f00a60a2c0e6808e814b1abc35185990fea1bf409780130fda32b42d280e308ca161426a876725c100ce4c6804300920e443fa86fd025e1fb40748033195a04dc029831f037e40b40fa93e3022d00ce021804926ee004c2ed85550122088c0194091829e047405e84910241014e04080e301ca1fd437e812f0746004c02187ed0b3225ac024898d00a6059c2c28107004a00ec970873125e61d9c0bc83bd1d12084c08b834b205902063fa86fd025e0e8c009804302d615c41c8807b03ca123414b407b81d2072c0df8c4306960202031c96b008d00862c280a902d5006622881c30175004e3fa86fd025e4b8439e92710d6e04e43868013003203040988145020206641cc83810495006693886b502721adc970873d02f61a24010807a802704e493886b7002605ec32580490d5e1a8c0c68019067e02440e387e303a60854031855280f704fc090816d0702163c05c807b110a49dc12080dd001e043203dc119112223549609409021a02442ed4021a4e21adc09c80890d6a004c970873d0b320e440bd80490d5e1a8c0c686890e1a01ec1cc8021029e048c8f181190b1e229445388d310ce5024a4085db016a154409b8faa80430e8c9bf88a5111e008405780b902ba051c08892c104ce040c15881c7275100869bf88a50c9625e445c8065001e07346218021023501ee09980bd018e02e446540198032192c0bd4019a4e21fd437e812f0e221adc35a80190272076c03d80470b320e44024801302f61404317862d03a6310c228407b8fea1bf409786af0d4606342a98599072205ec280862f026e0cd200cc7f50dfa04bc09c870d014a49c435786b50d6e1a8c38883d7003206343ed87e30ea607e419f83e300f602540928e8901fd02960ed8177014a1134740927082ef18b40bd40198fea1bf409786a30926063400c4125824a18cc0bb41f98eb2237a02ac39900a904961f0817707fe102c81c4113824a0ad408984d3104d075e07980db0302049a0eac37f070a0482021c04301d100b6016818680e701cc87a8b4e825f03a4056819d21be027c0ea819d03fa06948f188a512d649c497086890e7a075c09789050309075e970873d034a09b20eac04301b5) (ReplayFast.packedGroup 6 0x5c02790f102be05741b3836306ca26340128029089602a49bb80710e4e00c4134800f008e0d0c00f402980521132012c435011e015c98683428043057c0038597002e05741b2803b001a004ca6d8021093a15fc0878325054e009401f8461137d00fe0148018804300ec003801306a2005c4c6859702ba0d941b1800d0056057ca6d83d3004203a415782a70d4a0a0c020804706860a1a015d28f241a00ac24f83d500660a9c489803d81d205ac1a392970091009601e80e8802f02a4003800d002e26ec16681f507aa411c08f81530076004c074859712d600fc90684a10b06012c36b816501ce452c14780250cc600f2025c2a7074e452c13e816a807f0f5408f8107020a07d482383d301d21a94020803f0afa059c0b48997018e0a04023804986860202023c18d067100fe07484871c9a363c0778db0802f044400980e9000e127c01f86b103ea005c190941d0079005e003896b002600ec1a8800d0082005c331859b0aa23f2c00c922f013200c4744800e802f001c4b58041002600ec1a8800d01d21c64036852d0aa2176c0228047017a04cc00b8108808f02241cc83ad114e219ca6e800e808b0434026813e80830d2c04e403f800e004c01d8351055e008201ec34b013500ee0098007019e00ec24f86b9015100ee0038013001a08e406788bd07aa411c8ac80a9071e1ae44989301039d0036003803b047204440748085001a04040ce809f01b60e3c06f8059114e219c057814c801b001c01d80e9010a02540098ea706960d0c05483a30472033c074859712d60e3c35c8931279e06c401e928f093e003402588a9068e215ca1f403b800e03a404a801306a203cc06d8017024d00de009803386a200860eb8fca802703a40098085012a3a94074800700260254042802112d6129c45f8033007a0a9c11c8111013e003445488a710ae219c07b814d01a603fc2ed8cad06863aaa019c0e9000e004c042802112d60e3c019810d027e05c409081190ea202bc43492c0806703a40098095010a129c4308eab01a60d0c65685db01fe154c76540218996004e00080a8801f046c47c810a800f010c0c9803f000e32b406980e9001e01f487894db007602b4030809703aa00cc1da88a51152434c42b80f1298203da007c0a9007e001c007803700260d2c0748041008e389c09b85a5074601142cc806325c2006403685070a1a00840484045802602b42c980db013e011406c404781d201840dd809c80833a6404180f28027003c01b8029002500de00084c88053198c0544013800e003c2a8806d008e00da007c0e9010a045c2628336800f03a42ed80f30106003c1a580070026025407f85591d51001e007834b01d203cc04185db028e05b40038191018208cc0c080411d1601240144041801e001c11981910bb605b406081a7277a4794925898d0053014c056401381e6003c1a580a9000203a404182791d56004c2218041117a009c0a14013a0e641a4068847123ca096483d400f81d203cc04185db007e00a409f8147001e02a40ad87b90dfa004c9e7813b0266164c1bf8399256e3b0c02a877d0f02122c6238773115219e434c88810b7e255441888ff0a66051452282d103d5003e0a380e9010603fc08b80a900264f3c09d81330b260e6495b8ec30ee605dc45488a708ee231443380bb09fe003a014c0a9005203a407985db002601a40cd402981e6176c01f80290151013603481708053004c05680e900260174026809f076a22a44408857114a044c86993cf0106164c9e394c10ffa01440788679024e025c01480df04de03540f3818300d501761bd838302e101369e780130dfa020c02e809f076a05dc45280b921a601cc1358097025a068405e8593009a52bc34c868d256e1d143c086dc80e7004c9e783b5114a044c0418177016e02cc4308029015a164c026868d00d70ed445290d3295e1a643a292b70f0203f406f88db01ae20ba02ec09f00a3122c014404d8b261ff449c88ad076a027a022c3b521ca22ba01fc0a90dfa04bc3fa8037813e01741da40338242026403d4031817a04240c08132804b1c8c043819c8017113c0d5800a802b02ac2c2400f81fe02140a5400980021312003c16d00e60642000c0010086001c0078009012e0b3a004c00f000e000402184c301d20024009834b006617640f080f28013130c000809f000e4ddc004400f800e4ddc2618001013e001c15080150013129c421804301d2215c079808301f2002405c81928013053c09688f90179001e04f8007002a22fc004400da3c60eb41bf813a8013010c06d80ad11f200a2003c001008603a404f84a701b6037c0798059010622a4453885710ce03dc0698007195a078c2ed400781e60d0c07a81d11d3201ac24b40018002199c07484c3001a010c04f800700120a8c16b84c301d2000400680430cce027c0038009054609ac0ee86fd060a06fc05683b5001e2294091814f21a607da007c3b520ae404c9e388a50c2a06dc0a390d30df207bc47e869b0271002600480ad278e064a004c123023a053c096819f0b262732003c0430dfa1fd43f692e1002a04bc39e80a1000e1bf43fa812f037e0a8c938800913a50036021809f007200040098bbf09861ee433381dd0dfa1fa4006802907323b0c45188a5111e434c0f8800f01ea0cfc83c8e25206604940b987170e36)) (q (ReplayFast.packedGroup 5 0x88c83a800d027604647c18151209e3c84152941d03fe04b485e823b1ff900362ed85a700161cd4021800d036604f452c8437072e1db41d48064801b010c0da85da8017010c37e812f0fea003400880051f6a0c8467585c30b8a4ddca598079075601dc2ed80e900261cf400581350fca14b42a98001002a01f40ea809f03460eb44538867272a03d200ac019042a0fcc7c3400b800a3ed41908ceb00f20eac03b93770892002c04280ff002a3b2a009c0430dfa04bc3fa800d002200147da832119d601e41d5807726ee176c0748013224e112400b800b80025084226801d0016081c0d64017810a03fc764801583163e6c41292b28027010c37e812f0fea003400880051f6a0c8467585c326ee52cc03c83ab00ee176c09a907f14e601bc3e488bf00da21bc9de818b247603fc06e906f20d63c4402f906480230d142aa82230006482a006c04315220034007c0430dfa04bc3fa80cc801b1bf4097874f027a19140c34007802a0292002c043000e00ec00782af054e25ac37e8005018a032c0a8801306a200340748597002e198c00f85db008a006c008806705120a0c0728019226a18c40178343025e318405a40118036001c074803b001e0abc4b585970026003400281510196031415380170cc6007c2ed804526ee0e9c1a88023068e05ac2bc81f325160c0c3888011220d006e01d800701d2003c157896b0b2e004c006800502a2032c06282a7002e198c00f85db008a02249bb83a702ae0d441e9849909120084011871f04fe006a011c0890686016c018823f005900861e993770cc60e9c0b3827d05120a0c19293cb058e3cc401a83b5114a434c0539137037a1db431b802f08520d0c3f0401f874e16942a8842d02fa05040339427091201b200bc0070076003c157896b0081003e003803b006d00160038013000a00ec0194005801e004c0748005069608d2002c0070b2e005c0ae8363001e00ec1538367002600344c6836500560abc388829d0d4a1ac438c92b1003e32b49178005044200f4008834709e9001600380e9002e263401d82af001a003c2cb801302ba0d8c1b2802b0e321ac4352801f195a176c02282a706ce1c4414e81cd283a0de41a8807d000a009c018860928420e642bd852d075a05ac0a488a6803f03a41a180810312024c4798ee923560aa40b5400f800e165c009800d0076005c4c6815d06ca0d8c015837906a203a40af802107aa013c304807d21e2117c00782af283a1c6414186fd0d6201040238343025e0624049852d0bb601140d283ad114e219c0a5812900460382007c279000e00ec00983511f96026400680210c12117c2bf859707aa) (q (ReplayFast.packedGroup 2 0x2b42d283b5114e20d443388a5111e04643f6896b00c616641c8800901b204ac2a382910562053431c800700fa0064283806c8003001402180e9044615540a681d900fa02140318001223d000e00186fd025e003c00586fd25fa04ba005c8f902e9000e00591850b4e002c39a804303fa1b3400180050aaa) (ReplayFast.packedGroup 0 0xa90086036c04f874f00720ed4453886702321d3c00183a30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36174 : (runProg 6 (evenMask 217) (s36174,get4 s36174 0) p36174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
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
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h42 h64 h72 h76 h78 h79 h80 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3205 u128 128),(R (R Z7551 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1027,(R Z4516 u96 96),Z1027,Z1027⟩,⟨Z1821,(R Z5500 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R (R Z6452 u24 24) u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3512,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u12 Z152 12)⟩,⟨Z1179,(R Z4698 u112 112),Z1179,Z1179⟩,⟨Z1950,Z5648,Z1950,Z1950⟩,⟨(R u113 Z2719 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,Z3799,Z429,Z429⟩,⟨Z1358,(R (R Z4850 u72 72) u96 96),Z1358,Z1358⟩,⟨Z2210,(R Z5780 u112 112),Z2210,Z2210⟩,⟨Z2843,(R (R Z6970 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z894,Z4276,Z894,Z894⟩,⟨(R u29 Z1505 29),(R (R Z5382 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6004,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3016,(R (R Z7271 u64 64) u128 128),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3260 u128 128),(R (R Z7629 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u29 Z1051 29),(R Z4550 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1837,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z6520 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R (R Z7781 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1231,Z4726,Z1231,Z1231⟩,⟨Z1974,(R (R (R Z5682 u39 39) u103 103) u112 112),Z1974,Z1974⟩,⟨Z2757,(R Z6822 u24 24),Z2757,Z2757⟩⟩,⟨⟨Z512,Z3855,Z512,Z512⟩,⟨Z1392,(R Z4874 u72 72),Z1392,Z1392⟩,⟨Z2236,(R Z5809 u112 112),Z2236,Z2236⟩,⟨(R Z2888 u128 128),Z7019,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z927,(R (R Z4338 u39 39) u103 103),Z927,Z927⟩,⟨(R u93 Z1590 93),(R Z5411 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),Z6064,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3038,(R Z7345 u28 28),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),(R Z4604 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1859,(R Z5572 u112 112),Z1859,Z1859⟩,⟨Z2650,Z6596,Z2650,Z2650⟩⟩,⟨⟨(R Z273 u14 14),Z3649,(R (R Z7829 u64 64) u128 128),(R Z273 u14 14)⟩,⟨(R u93 Z1287 93),(R Z4800 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2055 u39 39),(R Z5724 u96 96),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2780,Z6857,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z574 12),Z3885,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1454,Z5315,Z1454,Z1454⟩,⟨(R u42 Z2254 42),(R (R Z5833 u39 39) u103 103),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u42 Z2949 42),(R Z7110 u24 24),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨Z968,Z4398,Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5443 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6180,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3066,(R Z7506 u24 24),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1143,(R (R Z4639 u39 39) u103 103),Z1143,Z1143⟩,⟨(R u109 Z1906 109),(R Z5612 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2670,Z6668,Z2670,Z2670⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3756,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1341,(R (R Z4827 u72 72) u96 96),Z1341,Z1341⟩,⟨(R u42 Z2147 42),(R Z5750 u96 96),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z2812 u39 39),Z6918,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R (R Z4020 u39 39) u72 72) u103 103),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1483 29),Z5362,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z5869,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2993 u106 106),(R Z7203 u24 24),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z993,(R Z4452 u112 112),Z993,Z993⟩,⟨Z1765,(R (R Z5473 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2522,Z6276,Z2522,Z2522⟩,⟨Z3102,Z7527,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,(R (R Z7556 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1033,(R (R (R Z4522 u39 39) u96 96) u103 103),Z1033,Z1033⟩,⟨Z1825,Z5507,Z1825,Z1825⟩,⟨(R u113 Z2558 113),(R Z6472 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z164,Z3534,(R (R Z7740 u64 64) u128 128),Z164⟩,⟨Z1184,(R Z4703 u112 112),Z1184,Z1184⟩,⟨Z1957,(R Z5661 u96 96),Z1957,Z1957⟩,⟨Z2734,(R Z6794 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z4855 u72 72) u96 96),Z1375,Z1375⟩,⟨Z2218,Z5788,Z2218,Z2218⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6979 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z904,(R (R Z4282 u39 39) u103 103),Z904,Z904⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5387,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6020,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3020,(R Z7309 u28 28),Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,(R (R Z7636 u24 24) u28 28),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R Z4570 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R (R Z5543 u39 39) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6533,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,Z7797,(R u65 Z233 65)⟩,⟨(R Z1250 u72 72),Z4732,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2041,Z5695,Z2041,Z2041⟩,⟨Z2768,(R Z6832 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z522 12),Z3866,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1396,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1396,Z1396⟩,⟨Z2240,Z5815,Z2240,Z2240⟩,⟨(R Z2892 u128 128),Z7054,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z932,(R Z4352 u112 112),Z932,Z932⟩,⟨(R u93 Z1594 93),Z5417,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2446,Z6080,Z2446,Z2446⟩,⟨Z3044,(R (R Z7382 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R (R (R Z7666 u24 24) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1124,Z4616,Z1124,Z1124⟩,⟨Z1863,(R Z5580 u112 112),Z1863,Z1863⟩,⟨Z2654,(R (R Z6625 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u78 Z290 78),Z3675,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1304,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1304,Z1304⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z5729 u39 39) u96 96) u103 103),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2784,Z6866,Z2784,Z2784⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z3986 u72 72),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5329 u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2259,(R (R Z5837 u39 39) u103 103),Z2259,Z2259⟩,⟨Z2959,(R Z7121 u28 28),Z2959,Z2959⟩⟩,⟨⟨Z972,(R Z4404 u112 112),Z972,Z972⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6196,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3081,(R Z7510 u24 24),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1147,(R (R Z4643 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1925,(R (R (R Z5627 u39 39) u103 103) u112 112),Z1925,Z1925⟩,⟨Z2674,(R (R Z6688 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z354,Z3761,Z354,Z354⟩,⟨Z1345,(R Z4835 u72 72),Z1345,Z1345⟩,⟨(R u42 Z2152 42),(R Z5756 u112 112),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2820,(R Z6948 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u79 Z760 79) 80),(R (R Z4031 u72 72) u112 112),(R u80 (R u79 Z760 79) 80),(R u80 (R u79 Z760 79) 80)⟩,⟨(R u93 Z1488 93),(R Z5369 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2304 45),Z5960,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2997 u106 106),Z7208,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4470 u96 96),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1789,Z5478,Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R Z6355 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7532,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3233 u64 64),(R Z7572 u24 24),(R u65 Z23 65)⟩,⟨Z1037,(R (R Z4535 u96 96) u112 112),Z1037,Z1037⟩,⟨Z1829,Z5519,Z1829,Z1829⟩,⟨(R u49 Z2577 49),(R Z6488 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3566,Z7748,(R (R Z189 u72 72) u76 76)⟩,⟨Z1193,(R Z4708 u112 112),Z1193,Z1193⟩,⟨Z1965,(R Z5667 u112 112),Z1965,Z1965⟩,⟨Z2746,(R Z6806 u24 24),Z2746,Z2746⟩⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,⟨(R Z1382 u28 28),(R Z4859 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2223,(R (R Z5793 u39 39) u103 103),Z2223,Z2223⟩,⟨Z2870,(R Z6985 u28 28),Z2870,Z2870⟩⟩,⟨⟨Z908,(R Z4296 u112 112),Z908,Z908⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5393 u39 39) u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6032,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3029,Z7314,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R (R Z7641 u24 24) u28 28),(R u1 Z41 1)⟩,⟨Z1091,Z4578,Z1091,Z1091⟩,⟨Z1851,(R Z5554 u112 112),Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z6548,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z250,Z3632,(R (R Z7807 u64 64) u128 128),Z250⟩,⟨Z1254,(R Z4789 u72 72),Z1254,Z1254⟩,⟨Z2046,(R Z5701 u112 112),Z2046,Z2046⟩,⟨Z2772,Z6841,Z2772,Z2772⟩⟩,⟨⟨Z554,Z3875,Z554,Z554⟩,⟨Z1408,(R (R Z4894 u72 72) u112 112),Z1408,Z1408⟩,⟨(R u42 Z2245 42),(R (R Z5825 u39 39) u103 103),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u113 Z2927 113),Z7085,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z941,Z4364,Z941,Z941⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5426 u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6100 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3048,Z7492,Z3048,Z3048⟩⟩⟩,⟨⟨⟨Z88,Z3382,(R (R (R Z7672 u24 24) u64 64) u128 128),Z88⟩,⟨Z1131,(R (R Z4628 u39 39) u103 103),Z1131,Z1131⟩,⟨Z1867,Z5596,Z1867,Z1867⟩,⟨Z2662,Z6636,Z2662,Z2662⟩⟩,⟨⟨(R Z296 u72 72),Z3691,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1327,(R Z4811 u72 72),Z1327,Z1327⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z5740 u96 96),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2789,(R (R Z6880 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4002 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1470 29),(R Z5347 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2276,(R Z5856 u112 112),Z2276,Z2276⟩,⟨(R u42 Z2965 42),Z7139,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z982,Z4418,Z982,Z982⟩,⟨Z1735,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6216,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3088,(R Z7516 u28 28),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R Z7707 u28 28),(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),(R (R Z4648 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,(R (R Z5631 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2678,Z6704,Z2678,Z2678⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3765,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1349,(R Z4839 u72 72),Z1349,Z1349⟩,⟨(R u42 Z2159 42),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z2834 u103 103),Z6953,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4042 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),Z5373,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z5984 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3002,(R (R Z7227 u24 24) u28 28),Z3002,Z3002⟩⟩,⟨⟨Z1018,(R Z4494 u112 112),Z1018,Z1018⟩,⟨(R Z1812 u103 103),(R (R (R Z5483 u39 39) u103 103) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z6412,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7537,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3254,(R (R Z7611 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1041,(R Z4542 u96 96),Z1041,Z1041⟩,⟨Z1833,(R Z5527 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R Z6500 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3575,Z7769,Z194⟩,⟨Z1198,Z4714,Z1198,Z1198⟩,⟨Z1969,(R (R Z5672 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2751,(R (R Z6818 u24 24) u28 28),Z2751,Z2751⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z3829,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1388,(R Z4867 u72 72),Z1388,Z1388⟩,⟨Z2230,Z5804,Z2230,Z2230⟩,⟨Z2879,(R (R Z7008 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z923,Z4322,Z923,Z923⟩,⟨(R u29 Z1557 29),Z5407,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6056 u24 24),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3033,(R (R Z7319 u64 64) u128 128),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R Z7646 u24 24),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z4590 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1855,(R (R Z5562 u39 39) u103 103),Z1855,Z1855⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨Z263,Z3642,(R (R Z7817 u64 64) u128 128),Z263⟩,⟨(R u29 Z1267 29),(R Z4795 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2050,(R Z5716 u96 96),Z2050,Z2050⟩,⟨Z2776,Z6849,Z2776,Z2776⟩⟩,⟨⟨Z558,Z3879,Z558,Z558⟩,⟨Z1412,(R Z4900 u72 72),Z1412,Z1412⟩,⟨Z2250,(R (R (R Z5829 u39 39) u103 103) u112 112),Z2250,Z2250⟩,⟨(R u113 Z2939 113),Z7091,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z959,Z4374,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5435 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z6160,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3052,(R (R Z7500 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3397,(R Z7678 u24 24),(R u1 Z92 1)⟩,⟨Z1137,(R (R (R Z4632 u39 39) u103 103) u112 112),Z1137,Z1137⟩,⟨Z1871,(R Z5605 u96 96),Z1871,Z1871⟩,⟨Z2666,(R (R Z6652 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3722,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R Z1333 u28 28),(R (R Z4815 u72 72) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2128 109),(R (R Z5745 u96 96) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2808 u39 39),(R Z6889 u24 24),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4014 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1474 29),(R Z5358 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5865 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2983,Z7152,Z2983,Z2983⟩⟩,⟨⟨Z986,Z4446,Z986,Z986⟩,⟨(R Z1760 u106 106),(R Z5462 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2518 113),(R Z6252 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3098,Z7522,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),(R Z4693 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,(R Z5644 u112 112),Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R Z6720 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3773,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,(R Z4846 u72 72),Z1354,Z1354⟩,⟨Z2197,Z5775,Z2197,Z2197⟩,⟨(R Z2838 u103 103),Z6957,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4254,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5378,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5993,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3006,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z1023,Z4502,Z1023,Z1023⟩,⟨(R Z1817 u103 103),(R (R Z5487 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z6432,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3180 u64 64),Z7547,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3206 u128 128),Z7552,(R u1 Z6 1)⟩,⟨Z1028,(R Z4518 u96 96),Z1028,Z1028⟩,⟨Z1822,(R Z5501 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R Z6456 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3528,Z7733,(R u12 Z158 12)⟩,⟨Z1180,(R Z4699 u112 112),Z1180,Z1180⟩,⟨Z1953,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1953,Z1953⟩,⟨(R u113 Z2720 113),Z6756,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),Z1359,Z1359⟩,⟨Z2211,(R Z5782 u112 112),Z2211,Z2211⟩,⟨Z2846,(R (R Z6971 u24 24) u28 28),Z2846,Z2846⟩⟩,⟨⟨Z897,Z4277,Z897,Z897⟩,⟨(R u29 Z1507 29),Z5384,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6008,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3017,Z7275,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3261 u128 128),(R (R Z7633 u24 24) u28 28),(R u65 Z32 65)⟩,⟨(R u29 Z1056 29),(R Z4551 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1838,(R (R Z5537 u96 96) u112 112),Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R Z6524 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R (R Z7786 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1234,Z4727,Z1234,Z1234⟩,⟨Z1975,(R (R Z5683 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2762,(R Z6823 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z515 12),Z3860,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1393,(R Z4875 u72 72),Z1393,Z1393⟩,⟨Z2237,(R Z5810 u112 112),Z2237,Z2237⟩,⟨Z2889,(R (R Z7021 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z929,Z4346,Z929,Z929⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5414,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2420 109),Z6068,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3041,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R Z7661 u24 24),(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),Z4606,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,(R Z5577 u112 112),Z1860,Z1860⟩,⟨Z2651,(R (R Z6600 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z281 78),Z3651,(R (R Z7831 u64 64) u128 128),(R u78 Z281 78)⟩,⟨(R u93 Z1292 93),(R Z4801 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,(R (R (R Z5726 u39 39) u96 96) u103 103),Z2068,Z2068⟩,⟨Z2781,Z6860,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z580 12),Z3886,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5316 u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R (R Z5834 u39 39) u103 103),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u42 Z2952 42),(R Z7112 u24 24),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z969,(R Z4401 u112 112),Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5444,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6184,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7507 u24 24),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1144,(R (R Z4640 u39 39) u103 103),Z1144,Z1144⟩,⟨(R u109 Z1917 109),(R Z5620 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2671,(R (R Z6672 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1342,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1342,Z1342⟩,⟨(R u42 Z2148 42),(R Z5751 u96 96),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z2815,(R Z6921 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z4026 u72 72),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 Z1484 93),(R Z5363 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),Z5872,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R Z7204 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z999,Z4462,Z999,Z999⟩,⟨(R Z1786 u39 39),Z5475,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2523 49),Z6284,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3103 u128 128),Z7528,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,(R (R Z7560 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1034,(R (R (R Z4523 u39 39) u96 96) u103 103),Z1034,Z1034⟩,⟨Z1826,Z5512,Z1826,Z1826⟩,⟨Z2574,(R Z6476 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z177,Z3536,Z7741,Z177⟩,⟨Z1186,(R Z4704 u112 112),Z1186,Z1186⟩,⟨Z1960,(R Z5662 u96 96),Z1960,Z1960⟩,⟨Z2736,(R Z6795 u28 28),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z447 65),Z3817,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z4856 u72 72) u96 96),Z1376,Z1376⟩,⟨Z2219,(R (R Z5790 u39 39) u103 103),Z2219,Z2219⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z6981 u24 24) u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z905,(R (R Z4284 u39 39) u103 103),Z905,Z905⟩,⟨(R u93 Z1533 93),Z5388,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6024,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,Z7310,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R (R Z7637 u24 24) u28 28),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z4571 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5546 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6536,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z7798,(R u65 Z239 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4785 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2043,(R Z5698 u112 112),Z2043,Z2043⟩,⟨Z2769,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z538 u15 15),Z3868,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1402,(R (R (R Z4880 u39 39) u72 72) u103 103),Z1402,Z1402⟩,⟨Z2241,Z5816,Z2241,Z2241⟩,⟨(R u49 Z2895 49),Z7082,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z933,Z4356,Z933,Z933⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5420 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2456 u64 64),Z6084,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3045,(R Z7489 u24 24),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R Z7667 u24 24),(R u65 Z70 65)⟩,⟨Z1125,Z4618,Z1125,Z1125⟩,⟨Z1864,Z5583,Z1864,Z1864⟩,⟨Z2659,(R (R Z6627 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z291 78),Z3679,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1307,(R (R Z4808 u72 72) u112 112),Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z5730 u39 39) u96 96) u103 103),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2785,(R (R Z6868 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z3990 u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5335 u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u12 Z2260 12),(R Z5853 u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u42 Z2962 42),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨Z979,Z4406,Z979,Z979⟩,⟨(R u42 Z1723 42),Z5452,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2511 113),Z6200,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3082,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R Z7698 u28 28),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z4644 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1930,(R (R Z5628 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2675,Z6692,Z2675,Z2675⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨Z1346,(R Z4836 u72 72),Z1346,Z1346⟩,⟨(R u42 Z2156 42),Z5757,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2822,Z6949,Z2822,Z2822⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4032 u72 72) u112 112),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1489 93),(R Z5370 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z5964,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2998 u106 106),Z7209,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4471 u96 96),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1799,Z5479,Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7533,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1038,(R (R Z4536 u96 96) u112 112),Z1038,Z1038⟩,⟨Z1830,Z5520,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3569,Z7749,(R Z191 u76 76)⟩,⟨Z1195,Z4709,Z1195,Z1195⟩,⟨Z1966,Z5668,Z1966,Z1966⟩,⟨Z2748,(R Z6807 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z462 12),Z3823,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1383 u28 28),(R (R (R Z4860 u39 39) u72 72) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2224,(R (R Z5794 u39 39) u103 103),Z2224,Z2224⟩,⟨Z2872,(R Z6987 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z920,Z4298,Z920,Z920⟩,⟨Z1553,(R (R Z5395 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6036,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3030,Z7315,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1095,Z4584,Z1095,Z1095⟩,⟨Z1852,Z5558,Z1852,Z1852⟩,⟨(R u113 Z2616 113),Z6552,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z251,Z3633,(R (R Z7811 u64 64) u128 128),Z251⟩,⟨(R u29 Z1255 29),(R Z4790 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,(R (R (R Z5709 u39 39) u96 96) u103 103),Z2047,Z2047⟩,⟨Z2773,Z6842,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z555 79),Z3876,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1409,(R (R Z4897 u72 72) u112 112),Z1409,Z1409⟩,⟨(R u42 (R u12 Z2246 12) 42),(R (R Z5826 u39 39) u103 103),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u113 Z2928 113),Z7086,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z945,Z4366,Z945,Z945⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5432 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6120,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3049,Z7494,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,(R Z7673 u24 24),(R u1 Z89 1)⟩,⟨Z1133,(R (R (R Z4629 u39 39) u103 103) u112 112),Z1133,Z1133⟩,⟨Z1868,(R Z5598 u96 96),Z1868,Z1868⟩,⟨Z2663,Z6640,Z2663,Z2663⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨(R Z1328 u28 28),(R Z4812 u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2096 45),(R Z5742 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2796,(R (R Z6882 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4005 u72 72) u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1471 29),(R Z5352 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5861,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2973,Z7145,Z2973,Z2973⟩⟩,⟨⟨Z983,(R Z4426 u96 96),Z983,Z983⟩,⟨Z1750,(R (R Z5459 u96 96) u112 112),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6220,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3092,(R Z7517 u28 28),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R (R (R Z7711 u28 28) u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R Z1170 u24 24),(R Z4674 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,(R Z5638 u112 112),Z1937,Z1937⟩,⟨Z2679,(R (R Z6708 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R Z375 u16 16),Z3767,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1350,(R Z4840 u72 72),Z1350,Z1350⟩,⟨(R u42 Z2160 42),(R (R Z5764 u39 39) u103 103),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2835,Z6954,Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4044 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1495 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R Z5988 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3003,(R Z7231 u24 24),Z3003,Z3003⟩⟩,⟨⟨Z1020,(R Z4496 u112 112),Z1020,Z1020⟩,⟨(R Z1813 u103 103),(R (R Z5484 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z6416,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3255,Z7612,(R u65 Z28 65)⟩,⟨Z1042,(R Z4543 u96 96),Z1042,Z1042⟩,⟨Z1834,Z5531,Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z6508 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z7770,(R u1 Z195 1)⟩,⟨Z1199,Z4716,Z1199,Z1199⟩,⟨Z1971,(R Z5675 u112 112),Z1971,Z1971⟩,⟨Z2752,(R Z6819 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R u78 Z491 78),Z3830,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1389,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1389,Z1389⟩,⟨Z2231,Z5806,Z2231,Z2231⟩,⟨Z2882,Z7009,Z2882,Z2882⟩⟩,⟨⟨Z924,(R Z4326 u96 96),Z924,Z924⟩,⟨(R u29 Z1564 29),(R Z5408 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R Z6057 u28 28),Z2382,Z2382⟩,⟨Z3034,(R Z7320 u24 24),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z4591 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1856,(R (R Z5563 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2645,(R (R Z6568 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R Z269 u14 14),Z3644,(R (R Z7822 u64 64) u128 128),(R Z269 u14 14)⟩,⟨Z1278,(R Z4797 u72 72),Z1278,Z1278⟩,⟨(R Z2051 u39 39),(R (R (R Z5717 u39 39) u96 96) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2777,Z6850,Z2777,Z2777⟩⟩,⟨⟨(R Z562 u76 76),Z3880,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1441,(R Z4901 u72 72),Z1441,Z1441⟩,⟨(R u12 Z2251 12),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2942,Z7092,Z2942,Z2942⟩⟩,⟨⟨Z960,(R Z4378 u96 96),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5437,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z6164,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3054,(R (R Z7501 u24 24) u28 28),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3399,(R Z7679 u24 24),(R u1 Z99 1)⟩,⟨Z1139,(R (R Z4634 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u45 Z1879 45),(R Z5606 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2667,Z6656,Z2667,Z2667⟩⟩,⟨⟨(R Z323 u39 39),Z3733,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1335,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1335,Z1335⟩,⟨(R Z2133 u106 106),(R (R Z5746 u96 96) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2809,(R Z6890 u28 28),Z2809,Z2809⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4016 u72 72),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1475 29),Z5359,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5866 u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2985,(R (R Z7157 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z988,(R Z4449 u112 112),Z988,Z988⟩,⟨Z1761,(R Z5463 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6256,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3099 u128 128),Z7524,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3503,(R (R (R Z7726 u28 28) u64 64) u128 128),Z139⟩,⟨Z1175,(R Z4694 u112 112),Z1175,Z1175⟩,⟨Z1947,(R Z5645 u112 112),Z1947,Z1947⟩,⟨(R u113 Z2708 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3774,Z406,Z406⟩,⟨Z1355,(R Z4847 u72 72),Z1355,Z1355⟩,⟨Z2198,Z5776,Z2198,Z2198⟩,⟨(R Z2839 u103 103),(R (R Z6958 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4270 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5379,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z5996,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3009,(R Z7240 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z1024,Z4506,Z1024,Z1024⟩,⟨Z1818,(R Z5494 u112 112),Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3181 u64 64),Z7548,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3207 u128 128),Z7554,(R u1 Z8 1)⟩,⟨Z1029,(R Z4520 u96 96),Z1029,Z1029⟩,⟨Z1823,(R Z5502 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2556 113),(R Z6460 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3530,Z7734,(R u12 Z159 12)⟩,⟨Z1181,(R Z4700 u112 112),Z1181,Z1181⟩,⟨Z1954,(R (R Z5658 u96 96) u112 112),Z1954,Z1954⟩,⟨(R u113 Z2726 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z4853 u72 72) u96 96),Z1360,Z1360⟩,⟨Z2212,Z5784,Z2212,Z2212⟩,⟨Z2852,(R Z6974 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z900,Z4278,Z900,Z900⟩,⟨(R u29 Z1509 29),(R Z5385 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6012,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3018,(R (R Z7277 u64 64) u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,(R (R Z7634 u24 24) u28 28),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),Z4556,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1840,(R Z5540 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2603 113),(R (R (R Z6529 u28 28) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R (R Z7790 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1240,Z4728,Z1240,Z1240⟩,⟨Z1976,(R (R Z5685 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2763,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z516 12),Z3861,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1394,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1394,Z1394⟩,⟨Z2238,Z5813,Z2238,Z2238⟩,⟨(R Z2890 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z930,(R Z4349 u112 112),Z930,Z930⟩,⟨(R u93 Z1592 93),Z5415,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6072,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3042,Z7370,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R Z7662 u24 24),(R u65 Z67 65)⟩,⟨(R Z1121 u24 24),Z4608,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1861,(R Z5578 u112 112),Z1861,Z1861⟩,⟨Z2652,Z6608,Z2652,Z2652⟩⟩,⟨⟨(R u78 Z282 78),Z3656,(R (R Z7832 u64 64) u128 128),(R u78 Z282 78)⟩,⟨(R u93 Z1293 93),(R (R Z4802 u72 72) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2782,(R (R Z6862 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3939,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5317,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z5835 u39 39) u103 103),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z2953,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z970,(R Z4402 u112 112),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5445,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6188 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7508 u24 24),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R Z7690 u28 28),(R u1 Z104 1)⟩,⟨Z1145,(R (R Z4641 u39 39) u103 103),Z1145,Z1145⟩,⟨(R Z1920 u103 103),Z5624,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2672,Z6676,Z2672,Z2672⟩⟩,⟨⟨(R u79 Z343 79),Z3759,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R (R Z4833 u72 72) u112 112),Z1343,Z1343⟩,⟨(R u42 Z2150 42),(R Z5752 u96 96),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2817,Z6946,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4028 u72 72),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z5365 u39 39) u96 96) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R (R Z5950 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2995 u106 106),Z7205,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z1005,Z4466,Z1005,Z1005⟩,⟨(R Z1787 u39 39),(R Z5476 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2524 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3104 u128 128),Z7529,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3228,(R (R Z7565 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1035,(R (R (R Z4524 u39 39) u96 96) u103 103),Z1035,Z1035⟩,⟨Z1827,(R (R Z5513 u39 39) u103 103),Z1827,Z1827⟩,⟨Z2575,(R Z6480 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z183,Z3553,Z7742,Z183⟩,⟨Z1187,(R Z4706 u112 112),Z1187,Z1187⟩,⟨Z1962,(R (R Z5664 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2742,Z6799,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z452 65),Z3818,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R (R Z4857 u72 72) u96 96),Z1380,Z1380⟩,⟨Z2220,(R (R (R Z5791 u39 39) u103 103) u112 112),Z2220,Z2220⟩,⟨Z2867,(R Z6982 u28 28),Z2867,Z2867⟩⟩,⟨⟨Z906,Z4290,Z906,Z906⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5389,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2332 45),(R (R Z6025 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,Z7311,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R (R Z7638 u24 24) u28 28),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R Z4572 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5549,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6541,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3619,Z7801,(R Z244 u77 77)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4787 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2044,(R Z5699 u112 112),Z2044,Z2044⟩,⟨Z2770,Z6839,Z2770,Z2770⟩⟩,⟨⟨(R u79 Z550 79),Z3873,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1406,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1406,Z1406⟩,⟨Z2242,(R (R (R Z5823 u39 39) u103 103) u112 112),Z2242,Z2242⟩,⟨(R u49 Z2908 49),(R Z7083 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z934,Z4358,Z934,Z934⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5422,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R Z2457 u16 16),Z6092,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3046,(R Z7490 u28 28),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,(R Z7668 u24 24),(R u65 Z71 65)⟩,⟨Z1127,Z4620,Z1127,Z1127⟩,⟨Z1865,(R (R Z5590 u39 39) u103 103),Z1865,Z1865⟩,⟨Z2660,(R (R Z6628 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z292,Z3689,Z292,Z292⟩,⟨Z1316,(R Z4809 u72 72),Z1316,Z1316⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R (R Z5731 u39 39) u96 96) u103 103),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2786,(R (R Z6873 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z3998 u72 72),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1468 29),(R Z5341 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2261 12),(R Z5854 u112 112),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u42 Z2963 42),Z7137,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z980,Z4410,Z980,Z980⟩,⟨(R u42 Z1729 42),Z5453,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2512 113),Z6208,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3086,(R Z7512 u28 28),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1161,(R (R Z4646 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1931,(R (R Z5629 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2676,Z6696,Z2676,Z2676⟩⟩,⟨⟨Z360,Z3763,Z360,Z360⟩,⟨Z1347,(R Z4837 u72 72),Z1347,Z1347⟩,⟨(R u42 Z2157 42),Z5759,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2828,Z6950,Z2828,Z2828⟩⟩,⟨⟨Z830,(R Z4034 u72 72),Z830,Z830⟩,⟨(R u93 Z1490 93),(R Z5371 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z5968,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,Z7210,Z2999,Z2999⟩⟩,⟨⟨Z1016,(R Z4472 u96 96),Z1016,Z1016⟩,⟨Z1800,Z5480,Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R Z6404 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7534,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1039,(R Z4538 u96 96),Z1039,Z1039⟩,⟨Z1831,(R Z5521 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3570,(R (R Z7753 u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨Z1196,Z4710,Z1196,Z1196⟩,⟨Z1967,Z5670,Z1967,Z1967⟩,⟨Z2749,Z6811,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z473 12),Z3826,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R Z1384 u28 28),(R Z4864 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2225,(R (R Z5795 u39 39) u103 103),Z2225,Z2225⟩,⟨Z2873,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z921,Z4303,Z921,Z921⟩,⟨(R u29 Z1554 29),(R Z5403 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6048,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3031,Z7317,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R Z7643 u24 24),(R u1 Z43 1)⟩,⟨Z1101,Z4588,Z1101,Z1101⟩,⟨Z1853,(R (R Z5560 u39 39) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6556,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z259,Z3635,(R (R Z7814 u64 64) u128 128),Z259⟩,⟨(R u29 Z1260 29),(R (R (R Z4791 u39 39) u72 72) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2048,(R (R Z5712 u96 96) u112 112),Z2048,Z2048⟩,⟨Z2774,(R (R Z6847 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z556 79),Z3877,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1410,(R Z4898 u72 72),Z1410,Z1410⟩,⟨Z2248,(R (R Z5827 u39 39) u103 103),Z2248,Z2248⟩,⟨(R u113 Z2933 113),Z7088,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z954,Z4369,Z954,Z954⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5433,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6132,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3050,Z7495,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,(R Z7674 u24 24),(R u1 Z90 1)⟩,⟨Z1134,(R (R (R Z4630 u39 39) u103 103) u112 112),Z1134,Z1134⟩,⟨Z1869,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1869,Z1869⟩,⟨Z2664,Z6644,Z2664,Z2664⟩⟩,⟨⟨Z303,Z3710,Z303,Z303⟩,⟨(R Z1329 u28 28),(R Z4813 u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2121 109),(R (R Z5743 u96 96) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2802,(R (R Z6883 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4006 u72 72) u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1472 29),Z5353,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5863 u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2976,Z7146,Z2976,Z2976⟩⟩,⟨⟨Z984,(R Z4427 u96 96),Z984,Z984⟩,⟨Z1751,(R Z5460 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6224,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3093,(R Z7520 u28 28),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R Z7715 u28 28),(R u65 Z128 65)⟩,⟨(R Z1171 u24 24),(R Z4676 u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5642,Z1940,Z1940⟩,⟨Z2680,(R (R Z6712 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3769,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1351,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1351,Z1351⟩,⟨(R u42 Z2162 42),(R (R Z5766 u39 39) u103 103),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R Z2836 u103 103),Z6955,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4046 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),Z5376,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z5989,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3004,(R Z7233 u24 24),Z3004,Z3004⟩⟩,⟨⟨Z1021,Z4498,Z1021,Z1021⟩,⟨(R Z1814 u103 103),(R (R Z5485 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z6424,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3158,(R (R Z7545 u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3258 u128 128),(R (R Z7617 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z4546 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,(R Z5532 u96 96),Z1835,Z1835⟩,⟨(R u49 Z2589 49),(R Z6512 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R (R Z7775 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1200,Z4718,Z1200,Z1200⟩,⟨Z1972,Z5679,Z1972,Z1972⟩,⟨Z2754,(R Z6820 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z502 78),Z3852,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1390,(R Z4872 u72 72),Z1390,Z1390⟩,⟨Z2232,(R Z5807 u112 112),Z2232,Z2232⟩,⟨Z2885,(R (R Z7015 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z925,(R Z4328 u96 96),Z925,Z925⟩,⟨(R u29 Z1566 29),(R Z5409 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),(R Z6059 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3035,(R (R Z7332 u24 24) u28 28),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R Z7653 u24 24),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),(R (R Z4592 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,(R (R Z5564 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2646,Z6573,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3645,Z7824,Z270⟩,⟨(R u93 Z1281 93),(R Z4798 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2052 u39 39),(R (R Z5720 u96 96) u112 112),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2778,(R (R Z6855 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z567 12),Z3881,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1443,(R Z4902 u72 72),Z1443,Z1443⟩,⟨(R u12 Z2252 12),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2946,(R (R Z7094 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z962,Z4386,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5438 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3055,(R Z7503 u24 24),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3403,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1140,(R (R Z4636 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u45 Z1880 45),(R Z5607 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2668,Z6660,Z2668,Z2668⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3735,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1336,(R Z4822 u72 72),Z1336,Z1336⟩,⟨(R u42 Z2144 42),(R Z5748 u96 96),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z2810 u39 39),Z6903,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4017 u39 39) u72 72) u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1476 29),Z5360,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),(R Z5867 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,Z7174,Z2987,Z2987⟩⟩,⟨⟨Z989,(R Z4450 u112 112),Z989,Z989⟩,⟨(R Z1762 u106 106),Z5464,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2520 113),Z6268,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3100 u128 128),Z7525,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3505,(R (R (R Z7729 u28 28) u64 64) u128 128),Z141⟩,⟨Z1177,(R Z4695 u112 112),Z1177,Z1177⟩,⟨Z1948,(R Z5646 u112 112),Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z6736 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R Z4848 u72 72),Z1356,Z1356⟩,⟨Z2199,Z5777,Z2199,Z2199⟩,⟨Z2840,(R Z6959 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4272 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5380,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6000,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z1025,Z4510,Z1025,Z1025⟩,⟨Z1819,Z5498,Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3182 u64 64),Z7549,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3208 u128 128),Z7555,(R u1 Z18 1)⟩,⟨Z1032,(R (R (R Z4521 u39 39) u96 96) u103 103),Z1032,Z1032⟩,⟨Z1824,Z5506,Z1824,Z1824⟩,⟨(R u113 Z2557 113),(R Z6468 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z160,Z3531,Z7735,Z160⟩,⟨Z1183,(R Z4702 u112 112),Z1183,Z1183⟩,⟨Z1956,(R Z5660 u96 96),Z1956,Z1956⟩,⟨Z2731,(R (R Z6778 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z441 65),Z3811,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1374,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1374,Z1374⟩,⟨Z2217,Z5785,Z2217,Z2217⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6975 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z901,Z4280,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5386,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨Z3019,Z7307,Z3019,Z3019⟩⟩⟩,⟨⟨⟨Z35,Z3317,(R (R Z7635 u24 24) u28 28),Z35⟩,⟨(R u93 Z1070 93),Z4568,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z5541 u96 96),Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R (R Z7793 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R (R Z1248 u72 72) u96 96),Z4730,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2030,(R (R Z5686 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2764,(R Z6831 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z520 12),Z3864,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1395,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),Z1395,Z1395⟩,⟨Z2239,Z5814,Z2239,Z2239⟩,⟨(R Z2891 u128 128),Z7039,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z931,(R Z4350 u112 112),Z931,Z931⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5416,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6076,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3043,(R (R Z7376 u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R Z7663 u24 24),(R u65 Z68 65)⟩,⟨Z1122,Z4614,Z1122,Z1122⟩,⟨Z1862,(R Z5579 u112 112),Z1862,Z1862⟩,⟨Z2653,Z6620,Z2653,Z2653⟩⟩,⟨⟨Z283,Z3672,(R (R Z7848 u64 64) u128 128),Z283⟩,⟨(R u93 Z1299 93),(R Z4804 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z5728 u39 39) u96 96) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2783,Z6863,Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3958,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1463 u76 76),(R Z5322 u112 112),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u42 (R u12 Z2258 12) 42),(R (R Z5836 u39 39) u103 103),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R u42 Z2958 42),(R Z7120 u28 28),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z971,(R Z4403 u112 112),Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5449 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6192 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3080,(R Z7509 u24 24),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R Z7692 u28 28),(R u65 Z115 65)⟩,⟨Z1146,(R (R Z4642 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1924,(R (R Z5626 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2673,Z6680,Z2673,Z2673⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3760,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1344,(R Z4834 u72 72),Z1344,Z1344⟩,⟨(R u42 Z2151 42),(R (R Z5753 u39 39) u103 103),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2818,(R Z6947 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z4030 u72 72) u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1486 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z5956,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2996 u106 106),Z7206,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4467,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1788 u39 39),Z5477,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2525 49),(R Z6353 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3105,(R (R Z7530 u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),(R (R Z7567 u24 24) u28 28),(R u65 Z22 65)⟩,⟨Z1036,(R (R Z4534 u96 96) u112 112),Z1036,Z1036⟩,⟨Z1828,(R Z5516 u112 112),Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z6484 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3564,(R (R Z7747 u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨Z1190,(R Z4707 u112 112),Z1190,Z1190⟩,⟨Z1963,Z5666,Z1963,Z1963⟩,⟨Z2743,(R (R Z6805 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),Z3820,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1381 u28 28),(R (R Z4858 u72 72) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2222,(R (R Z5792 u39 39) u103 103),Z2222,Z2222⟩,⟨Z2869,(R Z6984 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z907,(R Z4294 u112 112),Z907,Z907⟩,⟨(R u93 Z1535 93),(R (R (R Z5392 u39 39) u103 103) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z6028 u64 64) u128 128),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3028,Z7313,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R (R Z7640 u24 24) u28 28),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z4576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,(R (R Z5551 u39 39) u103 103),Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z6544,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3620,(R (R Z7802 u64 64) u128 128),Z247⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z4788 u72 72) u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2045,(R Z5700 u112 112),Z2045,Z2045⟩,⟨Z2771,Z6840,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z551 79),Z3874,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1407,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1407,Z1407⟩,⟨(R u42 Z2243 42),(R (R Z5824 u39 39) u103 103),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u113 Z2921 113),(R Z7084 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,Z4362,Z936,Z936⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5423 u39 39) u103 103),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6096,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3047,Z7491,Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z87,Z3380,(R Z7670 u24 24),Z87⟩,⟨Z1128,(R (R Z4627 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1866,(R Z5593 u112 112),Z1866,Z1866⟩,⟨Z2661,Z6632,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z293 78),Z3690,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1317,(R Z4810 u72 72),Z1317,Z1317⟩,⟨Z2083,(R (R Z5738 u96 96) u112 112),Z2083,Z2083⟩,⟨Z2787,(R (R Z6877 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4000 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),Z5342,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2262 12),(R Z5855 u112 112),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2964,Z7138,Z2964,Z2964⟩⟩,⟨⟨Z981,Z4414,Z981,Z981⟩,⟨(R u42 Z1730 42),(R Z5454 u96 96),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2513 113),Z6212,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3087,(R Z7513 u28 28),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R Z7705 u28 28),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z4647 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1935,(R (R Z5630 u39 39) u103 103),Z1935,Z1935⟩,⟨Z2677,(R (R Z6700 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z366,Z3764,Z366,Z366⟩,⟨Z1348,(R (R Z4838 u72 72) u96 96),Z1348,Z1348⟩,⟨(R u42 Z2158 42),(R (R Z5762 u39 39) u103 103),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2831,Z6952,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4038 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5372 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z5980,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3000,(R (R Z7214 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z1017,Z4478,Z1017,Z1017⟩,⟨Z1811,(R (R Z5482 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2529 49),(R Z6408 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7536,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3237,Z7605,(R u65 Z26 65)⟩,⟨Z1040,(R Z4540 u96 96),Z1040,Z1040⟩,⟨Z1832,(R (R Z5524 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u49 Z2586 49),(R Z6496 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3572,(R (R Z7758 u64 64) u128 128),(R (R Z193 u72 72) u76 76)⟩,⟨Z1197,Z4712,Z1197,Z1197⟩,⟨Z1968,Z5671,Z1968,Z1968⟩,⟨Z2750,(R (R Z6817 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z3827,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R Z1385 u28 28),(R Z4866 u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2229,(R Z5802 u112 112),Z2229,Z2229⟩,⟨Z2876,Z6994,Z2876,Z2876⟩⟩,⟨⟨Z922,Z4310,Z922,Z922⟩,⟨(R u29 Z1555 29),Z5405,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6052,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3032,Z7318,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R Z7645 u24 24),(R u1 Z44 1)⟩,⟨Z1102,(R (R Z4589 u39 39) u103 103),Z1102,Z1102⟩,⟨Z1854,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1854,Z1854⟩,⟨Z2626,Z6560,Z2626,Z2626⟩⟩,⟨⟨Z260,Z3639,(R (R Z7816 u64 64) u128 128),Z260⟩,⟨(R u29 Z1261 29),(R (R Z4794 u72 72) u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2049,(R Z5715 u96 96),Z2049,Z2049⟩,⟨Z2775,Z6848,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z557 79),Z3878,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,(R Z4899 u72 72),Z1411,Z1411⟩,⟨(R u12 Z2249 12),(R (R (R Z5828 u39 39) u103 103) u112 112),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2934 113),Z7089,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z958,Z4373,Z958,Z958⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5434,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2490 49),Z6152,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3051,Z7496,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1135,(R (R (R Z4631 u39 39) u103 103) u112 112),Z1135,Z1135⟩,⟨Z1870,(R (R Z5603 u96 96) u112 112),Z1870,Z1870⟩,⟨Z2665,Z6648,Z2665,Z2665⟩⟩,⟨⟨Z306,Z3716,Z306,Z306⟩,⟨(R Z1330 u28 28),(R Z4814 u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2122 109),(R (R Z5744 u96 96) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2805,Z6887,Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4008 u72 72) u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1473 29),Z5357,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5864 u112 112),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2979,(R (R Z7151 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z985,(R (R Z4438 u39 39) u103 103),Z985,Z985⟩,⟨(R Z1759 u106 106),(R Z5461 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2517 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3094,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R (R (R Z7717 u28 28) u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R Z1172 u24 24),Z4680,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R Z5643 u112 112),Z1943,Z1943⟩,⟨Z2681,(R Z6719 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3771,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,(R Z4845 u72 72),Z1353,Z1353⟩,⟨Z2189,(R (R Z5767 u39 39) u103 103),Z2189,Z2189⟩,⟨(R Z2837 u103 103),Z6956,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4048 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5377 u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2316 109),Z5992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3005,(R Z7235 u24 24),Z3005,Z3005⟩⟩,⟨⟨Z1022,Z4500,Z1022,Z1022⟩,⟨Z1815,(R (R Z5486 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3179 u64 64),Z7546,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3259 u128 128),(R (R Z7622 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u29 Z1050 29),(R Z4547 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1836,(R Z5533 u96 96),Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R Z6516 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3596,Z7776,(R u1 Z207 1)⟩,⟨Z1228,Z4720,Z1228,Z1228⟩,⟨Z1973,(R (R Z5681 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2755,(R Z6821 u24 24),Z2755,Z2755⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3854,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1391,(R Z4873 u72 72),Z1391,Z1391⟩,⟨Z2235,(R Z5808 u112 112),Z2235,Z2235⟩,⟨(R Z2887 u128 128),Z7017,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z926,Z4336,Z926,Z926⟩,⟨(R u29 Z1568 29),(R Z5410 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),(R Z6060 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3037,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R Z7654 u24 24),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),(R Z4602 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1858,(R (R Z5565 u39 39) u103 103),Z1858,Z1858⟩,⟨Z2649,Z6592,Z2649,Z2649⟩⟩,⟨⟨(R Z272 u14 14),Z3647,(R (R Z7826 u64 64) u128 128),(R Z272 u14 14)⟩,⟨(R u93 Z1286 93),(R Z4799 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2053 u39 39),(R Z5721 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2779,Z6856,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z569 12),Z3883,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1448,(R Z4903 u72 72),Z1448,Z1448⟩,⟨(R u42 Z2253 42),(R (R Z5832 u39 39) u103 103),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2947,(R (R Z7107 u24 24) u28 28),Z2947,Z2947⟩⟩,⟨⟨Z967,(R (R Z4390 u39 39) u103 103),Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5441,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6172,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3060,(R Z7505 u24 24),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3410,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1142,(R (R Z4638 u39 39) u103 103),Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z5611,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2669,Z6664,Z2669,Z2669⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3739,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1337,(R Z4825 u72 72),Z1337,Z1337⟩,⟨(R u42 Z2145 42),(R Z5749 u96 96),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2811 u39 39),(R Z6905 u24 24),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R (R Z4018 u39 39) u72 72) u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1477 29),Z5361,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R Z5868 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,Z7202,Z2990,Z2990⟩⟩,⟨⟨Z992,(R Z4451 u112 112),Z992,Z992⟩,⟨(R Z1763 u106 106),(R Z5468 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2521 113),Z6272,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3101 u128 128),Z7526,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3506,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1178,(R Z4696 u112 112),Z1178,Z1178⟩,⟨Z1949,Z5647,Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R Z6737 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,(R (R Z4849 u72 72) u96 96),Z1357,Z1357⟩,⟨Z2209,(R Z5779 u112 112),Z2209,Z2209⟩,⟨Z2841,(R Z6960 u28 28),Z2841,Z2841⟩⟩,⟨⟨Z883,Z4275,Z883,Z883⟩,⟨(R u29 Z1504 29),Z5381,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6001,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3012,Z7265,Z3012,Z3012⟩⟩,⟨⟨Z1026,Z4511,Z1026,Z1026⟩,⟨Z1820,(R Z5499 u112 112),Z1820,Z1820⟩,⟨(R u113 Z2553 113),(R (R Z6449 u24 24) u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3202,Z7550,Z3202,Z3202⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36174 ok36174)
