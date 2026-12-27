import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8560226090190170095654) (lf 57349)) (node (lf 1433647) (lf 1008906383028650038) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 1135039055815114780) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712081641) (lf 138552827412566) (lf 16712081641) (lf 16712081641))) (node (node (lf 109960357789828) (lf 3391835) (lf 9076770969544670511172) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 15033983072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482329) (lf 8855446056262632734764) (lf 16443482329) (lf 16443482329)) (node (lf 1144046262788374758) (lf 7674476113383164837896) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5838659591) (lf 98960543219728) (lf 5838659591) (lf 5838659591)) (node (lf 8389107765) (lf 11677319184) (lf 8389107765) (lf 8389107765)) (node (lf 778315) (lf 9298023803242437673012) (lf 778315) (lf 778315)) (node (lf 9298276040563618513076) (lf 101166882062348) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745419399) (lf 864785697394393132) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504384708614) (lf 819750793317302300) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925315) (lf 7896107289032050409536) (lf 1925315) (lf 1925315)) (node (lf 2089211) (lf 114359142055956) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1044942877501489220) (lf 7158066364012550996100)) (node (lf 8781505959783715651726) (lf 963875879145463872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 7379508371979579588652) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712109) (lf 9372062999808240975958) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 42334217707533) (lf 3342691) (lf 135253218738246) (lf 42334217707533)) (node (lf 135802102669479) (lf 1135024766928781398) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 7527091332868290822190) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 8707610875103090622472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 153937533632520) (lf 117653516083216) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341879) (lf 1080963973643681808) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 131953475846196) (lf 1810525) (lf 1810525)) (node (lf 136905775538359) (lf 108861046964236) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416589989) (lf 1135014320024813612) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745223) (lf 1008905279020367900) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 9371909865326282195008) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 11812388886) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 15570698344) (lf 13221601413)) (node (lf 3557187603) (lf 1080973874818842696) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 9297978762848117375020) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 1130517865075179532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 3252619) (lf 130856380121176) (lf 11745222795)) (node (lf 136902151184567) (lf 1144050657881211000) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 8265060175009817395246) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 9076680864566774104072) (lf 7986913395) (lf 7986913395))) (node (node (lf 303139) (lf 107214463729692) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 13690830864) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 105565330604086) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968232630) (lf 12349194254) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1400875) (lf 878307492533633076) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1080969471201902620) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 9150548940839411433544) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 118757322850326) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 15570763880) (lf 13355786375)) (node (lf 11363716799950764785700) (lf 1080976073842098252) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1728595) (lf 112161729380396) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 16845946950) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 783720896249823248) (lf 1548459) (lf 1548459)) (node (lf 15101272279) (lf 9371954891426951331886) (lf 15101272279) (lf 15101272279)) (node (lf 13724918087124272316468) (lf 8707908112678497615880) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11611185285) (lf 131948912074780) (lf 11611185285) (lf 11611185285)) (node (lf 1728707) (lf 1144050653250650128) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 123157516910646) (lf 15101321425) (lf 15101321425)) (node (lf 136905775456441) (lf 7305658332095684329492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11068532865973856059404) (lf 1116991674574110772) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013001) (lf 1144026463994478620) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642341) (lf 9150548943038434689100) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457297) (lf 8560181053094384680996) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 9076770953051996094502) (lf 1204357)) (node (lf 11142328850567594852366) (lf 1135007172595253302) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 1144052852273938460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 138553498501216) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3375457) (lf 129755526299716) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 16643981379) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449493) (lf 9372026947921477763116) (lf 16443449493) (lf 16443449493)) (node (lf 1144046262788341934) (lf 8707502788712033533960) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782145171) (lf 105557613084688) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 1144009971319816208) (lf 12953559221) (lf 12953559221)) (node (lf 104576584825608356753915930) (lf 8855337974269622157364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511255) (lf 972874285931233292) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100617059360903) (lf 918841537910636588) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 963865983540641820) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 7896125303430559924288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 68727329366109) (lf 8707908119275567382548) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 1044943977013116998) (lf 4630585349)) (node (lf 106114751783085) (lf 1116999922857476160) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 8264952087519248678956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 9372063005305799114848) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 3342697) (lf 118761215164496) (lf 112711552835717)) (node (lf 135802505322663) (lf 1080987066810892384) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 9150404811357684154414) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 891809492369981448) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164980977407000588) (lf 136350381572112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 900825483422728208) (lf 1581247) (lf 1581247)) (node (lf 8389369933) (lf 8855401024664405458996) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440087) (lf 114358605185036) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15637880997) (lf 878300895061114926) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874309) (lf 1144013269854748700) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 7896125307828606435400) (lf 15906676933) (lf 15906676933)) (node (lf 115457101795695841518534718) (lf 1107986673470193686) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1107993272821661764) (lf 1105927)) (node (lf 12282405043) (lf 1135017070347386952) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 105564659515436) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 96766956363796) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898509) (lf 3408249) (lf 134155988795496) (lf 44531361898509)) (node (lf 16711622837) (lf 95660598853648) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 123156980039726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896691) (lf 8560181037701221892104) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 107215269134364) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 1135019264605519888) (lf 12953575601) (lf 12953575601)) (node (lf 17114587351) (lf 109963377180726) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 9076734911060837531662) (lf 2039929) (lf 2039929))) (node (node (lf 11745468587) (lf 918833290969448500) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 918844280247222300) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 9298239987019668127816) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 130851950936086) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 16510287990) (lf 11208417415)) (node (lf 101716973740181) (lf 1135019264605519939) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761491) (lf 9150503889449974857772) (lf 1761491) (lf 1761491)) (node (lf 69826572574823) (lf 14496522328) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1946329107) (lf 3441023) (lf 1946329107) (lf 1946329107)) (node (lf 2056383) (lf 900814488306286608) (lf 2056383) (lf 2056383)) (node (lf 136904298930391) (lf 9372080992216517935150) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549875) (lf 129751499767816) (lf 16980549875) (lf 16980549875))) (node (node (lf 99517413499013) (lf 136352529055772) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512599404548) (lf 819749693805658140) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976714764496) (lf 139650191573046) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136905641107641) (lf 11812372500) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 130303739125925) (lf 1135014320561684532) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 16643981340) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757368004680) (lf 9150593979034708475980) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391763) (lf 118758262374436) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 108864000622662) (lf 1204359)) (node (lf 131403519221927) (lf 1144021519950659638) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 7895990184446622285868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 139654083887216) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3490145) (lf 114362497499206) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 16913031292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269854691524) (lf 7379508373079091216430) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129856946257) (lf 7674512142180183867400) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870385950048390) (lf 109964249595920) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 918833285130780688) (lf 16980091061) (lf 16980091061)) (node (lf 2056413) (lf 7896125296833490157620) (lf 2056413) (lf 2056413)) (node (lf 69826975260759) (lf 12349177868) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11208532105) (lf 963864889196724268) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 1135002771930857500) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 9371864829330008408128) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050138345532) (lf 7305649325995941199894) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 1071971072335528016) (lf 4630683653)) (node (lf 132504104607919) (lf 918844280247222339) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 9371756731943835041836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 9372081028500401651824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112161729912970) (lf 3285391) (lf 130855843250256) (lf 112161729912970)) (node (lf 9076653869361651925142) (lf 1117024662070427760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 105564793733166) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057660081) (lf 936849886690279432) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237135) (lf 138551552344080) (lf 1237135) (lf 1237135)) (node (lf 17114325175) (lf 1080969471201902608) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 9371954894725486215220) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 9076770938758344933388) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637815433) (lf 11678277678) (lf 15637815433) (lf 15637815433)) (node (lf 57729259970569) (lf 963870381587218460) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 9371864833728054919240) (lf 15369543845) (lf 15369543845)) (node (lf 1148555360443547838) (lf 8560172038198548529174) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 13289062470) (lf 2617368583)) (node (lf 16308953267) (lf 13690830915) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 9371810775139363586092) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590573) (lf 16845684774) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250851340) (lf 3187075) (lf 135255903092846) (lf 1225023080250851340)) (node (lf 499763) (lf 109955994845200) (lf 499763) (lf 499763)) (node (lf 66526963769431) (lf 139649654702126) (lf 66526963769431) (lf 66526963769431)) (node (lf 16309182643) (lf 8560226073697495678984) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351717) (lf 112163272884252) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 16107044880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332690018385) (lf 112162400469046) (lf 53332690018385) (lf 53332690018385)) (node (lf 66528306077785) (lf 118756785979406) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15772016811) (lf 12080930868) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 1117002666804314140) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 117661435084876) (lf 16577847527) (lf 16577847527)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1140924423) (lf 3211601) (lf 9076689904751377694788) (lf 1140924423)) (node (lf 103916265447589) (lf 1144026463994478659) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 123156845821996) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 16846258284) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3557007381) (lf 136350381572163) (lf 3557007381) (lf 3557007381)) (node (lf 1126004373065187498) (lf 1080958476085461008) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16711885001) (lf 8264961099116549947444) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028021) (lf 792711609138135052) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1368103) (lf 139648916504604) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 11543085084) (lf 13490495621) (lf 13490495621)) (node (lf 1990885) (lf 8855446061760190873654) (lf 1990885) (lf 1990885)) (node (lf 9187586568371679461560) (lf 7305793440084505690132) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 130304812884133) (lf 900819985864613942) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 1080981565829988380) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016103) (lf 9298239989218691383372) (lf 16712016103) (lf 16712016103)) (node (lf 3490073) (lf 12349390886) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335435) (lf 3375405) (lf 1507504) (lf 1335435)) (node (lf 131403384938639) (lf 918841539252813888) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 9297942734051098345516) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 8855446079352376918102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 3195235) (lf 9003056051943247773766) (lf 24740957888523)) (node (lf 101717107957927) (lf 1117010366271782998) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269451923604) (lf 8264952088618760306734) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13577312605488510992464) (lf 7674521149379438624776) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972860937) (lf 1335312) (lf 5972860937) (lf 5972860937)) (node (lf 4362592311) (lf 1135006070465789968) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 9298077846437966217268) (lf 1728715) (lf 1728715)) (node (lf 69826975031351) (lf 107761535320076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637815463) (lf 1080971124496269356) (lf 15637815463) (lf 15637815463)) (node (lf 40136939708425) (lf 900818886352863260) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 136352327729216) (lf 7852564549) (lf 7852564549)) (node (lf 1139548161054572732) (lf 7305658333195195957270) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 1044953872617767000) (lf 11074084997)) (node (lf 16174817457) (lf 13423370312) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418185) (lf 7896026213243641315372) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 16845438984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25839664226315) (lf 3482023) (lf 8781713147352444665944) (lf 25839664226315)) (node (lf 106115288719541) (lf 1135043456478969976) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 9150485876150976970798) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 7674728314962298044424) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 122058542596238) (lf 107213926793244) (lf 122058542596238) (lf 122058542596238)) (node (lf 1581121) (lf 1080973869248479248) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 9298276004821570879540) (lf 16980353229) (lf 16980353229)) (node (lf 140204310192311) (lf 135249326424076) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1044931881714614408) (lf 1135014320159031342) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333745161) (lf 1144014369366392860) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 136352864600136) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 7969930271034297679894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 1044953873154637912) (lf 4765048839)) (node (lf 29140480991253) (lf 1008918477656555596) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 8855337969871575646252) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298240007368016167084) (lf 2056376) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417835) (lf 131948911755280) (lf 417835) (lf 417835)) (node (lf 8120901719) (lf 9371909855430677545006) (lf 8120901719) (lf 8120901719)) (node (lf 66528306159669) (lf 8560262102494514708488) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10773348923200854310916) (lf 117658683621404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 1117024657037197328) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 9150503894947532996662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267224) (lf 8559964871516177481748) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 59926403915789) (lf 963877534721294388) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 1008918473160097820) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 138552156323916) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 12349374500) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899086345) (lf 3359063) (lf 8707800059272789360708) (lf 4899086345)) (node (lf 103915996881045) (lf 14362001475) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564352149) (lf 139649520484396) (lf 14564352149) (lf 14564352149)) (node (lf 132507192058031) (lf 792710509358055432) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 98966046916740) (lf 94562496643088) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575901) (lf 810743593928343568) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 7379562419573154644020) (lf 761939) (lf 761939)) (node (lf 16980549861) (lf 81373255860236) (lf 16980549861) (lf 16980549861))) (node (node (lf 10847144907794593103878) (lf 810742495423397932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1116987273641295900) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 9150666024534118629430) (lf 1990887) (lf 1990887)) (node (lf 1040507) (lf 8560181044298291658772) (lf 1040507) (lf 1040507))) (node (node (lf 8707655931444491223180) (lf 12214362166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 1117015860944044060) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 9372081008709192351820) (lf 16175145189) (lf 16175145189)) (node (lf 3473693) (lf 107763280150566) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 114360350015526) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 1080963977066709046) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 1144046255204073500) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 139652339056726) (lf 16175145161) (lf 16175145161))) (node (node (lf 1006739467) (lf 3490139) (lf 118760409858116) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 16107044931) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832836757) (lf 9150593961442522431532) (lf 14832836757) (lf 14832836757)) (node (lf 9372026984762366017710) (lf 7969624018563054534664) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838921751) (lf 107214463729680) (lf 5838921751) (lf 5838921751)) (node (lf 4094009373) (lf 1080959575597105168) (lf 4094009373) (lf 4094009373)) (node (lf 778267) (lf 9371810779537410097204) (lf 778267) (lf 778267)) (node (lf 2023543) (lf 882802293383659532) (lf 2023543) (lf 2023543))) (node (node (lf 15503581351) (lf 900827139401121836) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 900815587817930780) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 9298059838636526469184) (lf 1925283) (lf 1925283)) (node (lf 2056435) (lf 8707836061681529323540) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3408175) (lf 13154779204) (lf 1089541)) (node (lf 8781505959783715618958) (lf 1080969474624847936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 7527082324569524437036) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792478765) (lf 9150666047623862812768) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217805837) (lf 3178857) (lf 8560262142076933308496) (lf 42334217805837)) (node (lf 135802102669463) (lf 1144031964036055126) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 100067235512366) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 91268592222216) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 237595) (lf 123156241842192) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 1116992771199516688) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 136351522422836) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672231) (lf 7969930265536739541004) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11879620745) (lf 1144008874291871788) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 1080962874132037660) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 9372062987713613070400) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529086) (lf 891813891356016662) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 15839133804) (lf 11074183301)) (node (lf 7717953587) (lf 1117002666804314179) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192777) (lf 9371765739143089799212) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 1130533258238197772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3277175) (lf 134154915053656) (lf 11745222791)) (node (lf 16711622839) (lf 1144052854756982908) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 8855355985369596788782) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852679219) (lf 107761266884616) (lf 7852679219) (lf 7852679219))) (node (node (lf 319523) (lf 100066497314844) (lf 319523) (lf 319523)) (node (lf 21475369022) (lf 1008918473160097808) (lf 21475369022) (lf 21475369022)) (node (lf 15101321431) (lf 7896071254737473241142) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 7674737325460087685134) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154485291) (lf 900818886352986164) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 1116998268757737500) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 9371909869724328706120) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 8707908120375079010326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3244363) (lf 15839199340) (lf 10134610055)) (node (lf 11363716799950764785684) (lf 1117004868713644108) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7718232147) (lf 7896125292435443646508) (lf 7718232147) (lf 7718232147)) (node (lf 1957999) (lf 1130533262801600592) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 810742494416699408) (lf 2056381) (lf 2056381)) (node (lf 14564384969) (lf 9298239972726016966702) (lf 14564384969) (lf 14564384969)) (node (lf 13724936101522781798452) (lf 127552476479496) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15369347237) (lf 131954482479132) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1144052852273938448) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 131953610063926) (lf 15101305049) (lf 15101305049)) (node (lf 136905775325369) (lf 8560036929110215540756) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11068532865973856010252) (lf 1116999922052169780) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 14362001436) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 9298122895628379537484) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 114360215797796) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 118758396592166) (lf 1335429)) (node (lf 97318524510351) (lf 1135007169977540662) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 6715398563727063498796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 109412288176133265261412394) (lf 139653010145376) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624254603) (lf 3408225) (lf 7969930297422576746566) (lf 13624254603)) (node (lf 1499191) (lf 16644595832) (lf 1499191) (lf 1499191)) (node (lf 16443482309) (lf 9298276000423524368428) (lf 16443482309) (lf 16443482309)) (node (lf 1144045712696983726) (lf 828743704423596040) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282159239) (lf 107215269134352) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 819754091852234768) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 9298059832039456702516) (lf 1827037) (lf 1827037)) (node (lf 69827109511223) (lf 1107982274752593932) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005875364007) (lf 11544059948) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 1008901980485435420) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 8855355995265201438784) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675347548) (lf 127553281785876) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 13288996934) (lf 1409392645)) (node (lf 132503030849709) (lf 1135012670153392192) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 8855247897879028072492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 9372081019704308629600) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94567463469188) (lf 3359083) (lf 8707908152260916215888) (lf 94567463469188)) (node (lf 135801968320663) (lf 1080987068958376032) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 9297978763947629002798) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507191877809) (lf 936845488643768328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10478164998020038606868) (lf 136347495456784) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 918839882200645648) (lf 17114341567) (lf 17114341567)) (node (lf 6241755165) (lf 9150548929844295155764) (lf 6241755165) (lf 6241755165)) (node (lf 136905775440055) (lf 8560262104693537964044) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15637717129) (lf 819750800632234030) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 864791188308672540) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8265060189303468556360) (lf 15906676901) (lf 15906676901)) (node (lf 140204310388927) (lf 12349259798) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 13154844740) (lf 1006706695)) (node (lf 12148170899) (lf 1144024264971190339) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 8855301941074556616748) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 16845537300) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898505) (lf 3424633) (lf 135255500439656) (lf 44531361898505)) (node (lf 16711688377) (lf 98959536390160) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571222) (lf 131953073193006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 9076689871766028861448) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368227) (lf 109964249595932) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 1144026463994478608) (lf 12953559225) (lf 12953559225)) (node (lf 1827031) (lf 7896107283534492270646) (lf 1827031) (lf 1827031)) (node (lf 66528440393833) (lf 114358739402766) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11611234443) (lf 918833285130903604) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 13422362652) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9372026963314640552008) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 134150485868566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 134702591025331) (lf 1135019269370642508) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990867) (lf 9298077842039919706156) (lf 1990867) (lf 1990867)) (node (lf 62129856897071) (lf 16846094424) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3556941843) (lf 3473791) (lf 3556941843) (lf 3556941843)) (node (lf 1466539) (lf 918828887084204048) (lf 1466539) (lf 1466539)) (node (lf 136903762043081) (lf 7527091336166825705524) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576181) (lf 130851011411976) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229502117) (lf 138549404860444) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758963909) (lf 864785690750451740) (lf 13758963909) (lf 13758963909)) (node (lf 106994141370981130044981282) (lf 8855401025763917086774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933528) (lf 972878684514615316) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 130303739125901) (lf 1144013272338382900) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 16912449564) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 9298167931624653324364) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375385) (lf 101166882275366) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 114361558761552) (lf 1335431)) (node (lf 131403519221903) (lf 900825483422752832) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 8264925065921484406828) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 138555109113976) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820592747806859) (lf 3514795) (lf 8560262136579375169606) (lf 909820592747806859)) (node (lf 11437512784544503578646) (lf 17046683715) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679371776148) (lf 7527082325669036064814) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 62129856913489) (lf 8707529810309797806088) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675913) (lf 112155286855696) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 12080021520) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 8265060178308352278580) (lf 1827027) (lf 1827027)) (node (lf 69826975260727) (lf 7305793435686459179020) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15637733541) (lf 1008900885470511148) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453701) (lf 1144009971319816220) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 117660629778496) (lf 7047258149) (lf 7047258149)) (node (lf 114852565098911132447113276) (lf 90170020102166) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1098992670099800144) (lf 4630814725)) (node (lf 12953460909) (lf 918844288233209928) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 7084369473998944649260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623630630988) (lf 9372081032898448162936) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918828891447050372) (lf 3375473) (lf 135253889826896) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 1135039060579942512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 109962840309806) (lf 135804250415315) (lf 135804250415315)) (node (lf 132506789224625) (lf 972878683709308936) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1564823) (lf 139648916504592) (lf 1564823) (lf 1564823)) (node (lf 1564847) (lf 1144019866924613648) (lf 1564847) (lf 1564847)) (node (lf 16980386013) (lf 9150666023434607001652) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 118756651761676) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15637880969) (lf 13087653934) (lf 15637880969) (lf 15637880969)) (node (lf 57730333810761) (lf 1008906378532012060) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 117661166649416) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1148555359906676926) (lf 107762206408726) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 972891881070067792) (lf 4764852231)) (node (lf 16308920467) (lf 13691805772) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 7527172396562072010796) (lf 132505178579145) (lf 132505178579145)) (node (lf 130307497500845) (lf 138003206242392) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080250851336) (lf 3219847) (lf 135256305746036) (lf 1225023080250851336)) (node (lf 499755) (lf 112155286536208) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 8265105211006091182126) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 8707800026287440527368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29140078338053) (lf 1335324) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 16643981328) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 7896125297933001785398) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264583272) (lf 130851414065166) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8633859947400709554314) (lf 12080144436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 1135017065582231580) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 123158993305676) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 101166882258980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899020807) (lf 3244369) (lf 108864805060676) (lf 4899020807)) (node (lf 103916265447573) (lf 1144026468625399884) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 131952938975276) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 16846274670) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465157) (lf 10938974224) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548349) (lf 1116987273641295888) (lf 1548349) (lf 1548349)) (node (lf 136904298930377) (lf 9150404814656219037748) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114405) (lf 828740406157099020) (lf 16712114405) (lf 16712114405))) (node (node (lf 56628540203047) (lf 139646432993308) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609413) (lf 963864884028997660) (lf 15369609413) (lf 15369609413)) (node (lf 1876163) (lf 9150593966940080570422) (lf 1876163) (lf 1876163)) (node (lf 1121531562716496056) (lf 7674728321559367811092) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 130303739076749) (lf 900827140072210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 1117010363385823260) (lf 7181279307) (lf 7181279307)) (node (lf 15638257865) (lf 9372026965513663807564) (lf 15638257865) (lf 15638257865)) (node (lf 3375389) (lf 7305793449980110340134) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597579) (lf 3391789) (lf 891820490170613828) (lf 1597579)) (node (lf 7010555477762724118670) (lf 12886237248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 9371729710346070769708) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 9150666042126304673878) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559941) (lf 3228003) (lf 127556637229126) (lf 15944059559941)) (node (lf 135802102669491) (lf 1117010368419266646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854576788) (lf 9150395804158429397038) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1657386792662171728) (lf 8707538817509052563464) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 153933104447496) (lf 548880) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362592303) (lf 1144013269854748688) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 9371864822732938641460) (lf 2056403) (lf 2056403)) (node (lf 113038991888536552793096246) (lf 7674737324360576057356) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12416508041) (lf 1116987276527599660) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 918833285130780700) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 138551351017536) (lf 7852564517) (lf 7852564517)) (node (lf 1139548160517701820) (lf 8560036930209727168534) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 1062968271127281752) (lf 13221568645)) (node (lf 1080969475564880044) (lf 963880277192015939) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535388905489) (lf 8264961094718503436332) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873069) (lf 96766418706444) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25839664226311) (lf 3391859) (lf 9003074076237361938520) (lf 25839664226311)) (node (lf 12416639157) (lf 1135043458626453624) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 9298059828740921819182) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 7969876220142187741192) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1843393) (lf 95668450738204) (lf 1843393) (lf 1843393)) (node (lf 175926223028284) (lf 1117002666804314128) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826911) (lf 9372062981116543303732) (lf 1826911) (lf 1826911)) (node (lf 135805189939383) (lf 82472901722126) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1044936279761125512) (lf 819754099167117364) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 99135164195684672269221896) (lf 900825483422728220) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 138551887888456) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 114359276273686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 1062968271664152664) (lf 9597689991)) (node (lf 64324987412517) (lf 1008918479804039244) (lf 64324987412517) (lf 64324987412517)) (node (lf 131955422757064) (lf 9150485875051465343020) (lf 131955422757064) (lf 131955422757064)) (node (lf 8855504637150434525356) (lf 1130533261996294212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 136347495137296) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 8855446057362144362542) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867109) (lf 8707836055084459556872) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10773348927598900822020) (lf 117653516083228) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 1135039055815114768) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 9298077847537477845046) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775554793) (lf 82473304375316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11068316684945203691532) (lf 1008913530995081268) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502109321) (lf 1080976068271767580) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 139651667968076) (lf 15503777959) (lf 15503777959)) (node (lf 3211535) (lf 7305793448880598712356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3408215) (lf 114362363281476) (lf 9740205138888510980100)) (node (lf 134702859460757) (lf 14362894422) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443400389) (lf 8855401020266358947884) (lf 16443400389) (lf 16443400389)) (node (lf 140203907735727) (lf 828739306377019400) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 107213926793232) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 819750793317302288) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 7527136372163099492404) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 82472767504396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10847144912192639614982) (lf 878300894926897196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736550504451858498) (lf 1135001672419213340) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892547) (lf 9298239977124063477814) (lf 1892547) (lf 1892547)) (node (lf 1007731) (lf 9076689878363098628116) (lf 1007731) (lf 1007731))) (node (node (lf 8707709976289488486540) (lf 13087719478) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1135030259721961500) (lf 13758980235) (lf 13758980235)) (node (lf 16712016101) (lf 123159664394326) (lf 16712016101) (lf 16712016101)) (node (lf 3490077) (lf 7674737338654227218470) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 1106053) (lf 3260709) (lf 8560262118987189125158) (lf 1106053)) (node (lf 61026049777679) (lf 1116992774085738550) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1135043453861691420) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712016073) (lf 131956428636256) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885787659) (lf 3539291) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 9002839869819446395028) (lf 16107724912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449541) (lf 9150666019036560490540) (lf 16443449541) (lf 16443449541)) (node (lf 1080995317913796782) (lf 9076428662987640897544) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282159251) (lf 100066497314832) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 1116988373152940048) (lf 8389107757) (lf 8389107757)) (node (lf 680011) (lf 7527172400960118521908) (lf 680011) (lf 680011)) (node (lf 66528440377431) (lf 891809492638416908) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12282290311) (lf 918828887084204067) (lf 12282290311) (lf 12282290311)) (node (lf 118210990497927) (lf 918829986595848220) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 9371846814931498893376) (lf 1990851) (lf 1990851)) (node (lf 2056427) (lf 9076770943156391444500) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3457327) (lf 936857585956028486) (lf 872488965)) (node (lf 8781505959233624260750) (lf 1116998271643877440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 98967589650476) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930661) (lf 9298240000213807661152) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 8707836094666878156880) (lf 81000834017446539126980612)) (node (lf 135801968418983) (lf 1144031961552699459) (lf 135801968418983) (lf 135801968418983)) (node (lf 65427317907479) (lf 7896026214343152943150) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507192107185) (lf 101166882029576) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 221203) (lf 123158389325840) (lf 221203) (lf 221203)) (node (lf 12953575607) (lf 1135007169977434128) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 138550545711156) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672215) (lf 8560226075896518934540) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15637815461) (lf 1144021519279570988) (lf 15637815461) (lf 15637815461)) (node (lf 57729259986953) (lf 1116991671687872540) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 9372081002112122585152) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 936849887629803542) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 15973351534) (lf 13221666949)) (node (lf 7717969971) (lf 1117002671837872200) (lf 7717969971) (lf 7717969971)) (node (lf 53331750363153) (lf 7379562415175108132908) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 16845471756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95667109314694) (lf 3342711) (lf 135254426697816) (lf 95667109314694)) (node (lf 12953526453) (lf 1144052856904466556) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 9298077843139431333934) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896947) (lf 7674737322161552801800) (lf 7986896947) (lf 7986896947))) (node (node (lf 352291) (lf 107214597963804) (lf 352291) (lf 352291)) (node (lf 21475369020) (lf 1080976068271767568) (lf 21475369020) (lf 21475369020)) (node (lf 17114603743) (lf 9150449851752004452406) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 108861181181966) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7181033515) (lf 900827139937992756) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 1135012667535654940) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 9371954905720602493000) (lf 7986798631) (lf 7986798631)) (node (lf 3416479) (lf 127553416003606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 15973417070) (lf 11208351879)) (node (lf 11363716799950764670996) (lf 1117004865827602499) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5839151123) (lf 8265060173910305767468) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574827) (lf 16846028880) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 945853788350218387) (lf 3383707) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564851) (lf 819749693805658128) (lf 1564851) (lf 1564851)) (node (lf 16711885015) (lf 9372026949020989390894) (lf 16711885015) (lf 16711885015)) (node (lf 16712114419) (lf 8781713103371979554824) (lf 16712114419) (lf 16712114419))) (node (node (lf 12148056197) (lf 136350381572124) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 783720896249823260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 136351656640566) (lf 15101305041) (lf 15101305041)) (node (lf 136905641238745) (lf 101166882127892) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 130304007577771) (lf 1135006073083625524) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 15033171996) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196226605860044900) (lf 9371909871923351961676) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522833) (lf 8560262117887677497380) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 8707908129171172032550) (lf 1597573)) (node (lf 131403519221931) (lf 1135014320695902262) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827885064449117683724) (lf 7379481350381815316524) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 136355548954736) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3440993) (lf 8560226107782356140102) (lf 11476787339)) (node (lf 65424633258023) (lf 16912769148) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832672917) (lf 9372062976718496792620) (lf 14832672917) (lf 14832672917)) (node (lf 1974385) (lf 7231790284410349322248) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 109955994902544) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 864790088797028368) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 9371846808334429126708) (lf 1810643) (lf 1810643)) (node (lf 66528440279127) (lf 11812306956) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 8486322024707295297670) (lf 11543273516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1080959575597105180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 9150503900445091135552) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675347516) (lf 6125057705276382412822) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 972891880533196880) (lf 2483134469)) (node (lf 12953460911) (lf 1144019869408149568) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 9150395803058917769260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722466349) (lf 9298276037806919712880) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112159649513604) (lf 3178861) (lf 127557308317776) (lf 112159649513604)) (node (lf 7010591510958326464662) (lf 1117015865977405536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 7379562416274619760686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 11812274184) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478164998020038606860) (lf 138549404860432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 12885426192) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 9371909858729212428340) (lf 8389369885) (lf 8389369885)) (node (lf 136905775308983) (lf 8707836057283482812428) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416589961) (lf 864786796906020910) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745221) (lf 918834384642424860) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 9150503904843137646664) (lf 16443547845) (lf 16443547845)) (node (lf 1148555360443678942) (lf 7305793441184017317910) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 972886383511928902) (lf 2617319431)) (node (lf 16308936883) (lf 1144024269602144328) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632368042000) (lf 9150449846254446313516) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057627309) (lf 16845553686) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361882121) (lf 3449251) (lf 130857722298476) (lf 44531361882121)) (node (lf 1116998273120780468) (lf 100059182235664) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798001593970114710) (lf 136351119769646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 108860778528776) (lf 16577880275) (lf 16577880275))) (node (node (lf 1400995) (lf 112161125400604) (lf 1400995) (lf 1400995)) (node (lf 12953559217) (lf 14362001424) (lf 12953559217) (lf 12953559217)) (node (lf 2089183) (lf 9298059833138968330294) (lf 2089183) (lf 2089183)) (node (lf 66528440393817) (lf 8707836058382994440206) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15772000427) (lf 918841538447507508) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 963880277192015900) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 9372062992111659581512) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 135249997512726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3539277) (lf 7969885260326791331908) (lf 13356032135)) (node (lf 99517816152213) (lf 1144026463994478627) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 9371864818334892130348) (lf 1728659) (lf 1728659)) (node (lf 69826572574767) (lf 1130533264412213352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056371) (lf 11543085072) (lf 2056371) (lf 2056371)) (node (lf 15101272265) (lf 100067638165556) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 134149546344456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125905692565637) (lf 138551552344092) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 900814488306286620) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 9150548930943806783542) (lf 1892581) (lf 1892581)) (node (lf 1121531563521933496) (lf 1044936278552674324) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 130304007577741) (lf 1144021519816441908) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 17046683676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 9371954907919625748556) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408153) (lf 936845490657034278) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 118759605272664) (lf 1597575)) (node (lf 96218744414351) (lf 918839882200645667) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 8855220876281263800364) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 139654620758136) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3539297) (lf 9076770970644182138950) (lf 1155085)) (node (lf 11437512780695877238806) (lf 17047249022) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269854691476) (lf 98967723868206) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129722695761) (lf 81372987424776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972877333) (lf 112163272884240) (lf 5972877333) (lf 5972877333)) (node (lf 1135012671898681516) (lf 1080962874132037648) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827019) (lf 8855355988668131672116) (lf 1827019) (lf 1827019)) (node (lf 69826975162455) (lf 7969876222341210996748) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12416589991) (lf 1008913530458210348) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 819754091852234780) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 123158187999296) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054703836) (lf 828753600967917590) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 1107999869354557520) (lf 9463472261)) (node (lf 16174686381) (lf 13423108168) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 7527091331768779194412) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 138000521560072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112161729912964) (lf 3408241) (lf 8707908156658962727000) (lf 112161729912964)) (node (lf 9076653869361651826838) (lf 1144046257687216240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 7896107279136445759534) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 12349145096) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1564815) (lf 139646432993296) (lf 1564815) (lf 1564815)) (node (lf 17114325167) (lf 918844280247222288) (lf 17114325167) (lf 17114325167)) (node (lf 1810637) (lf 9298239976024551850036) (lf 1810637) (lf 1810637)) (node (lf 140204310323415) (lf 129751768203276) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 828759099600830600) (lf 1116999921649516590) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 1116992771199516700) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 123158724870216) (lf 7449944167) (lf 7449944167)) (node (lf 9408965512754617893054) (lf 7674737329858134196246) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 1062963873617641552) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 963882476215304227) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 109962706092076) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 2056368) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023080250834952) (lf 3375485) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516147) (lf 229392) (lf 516147) (lf 516147)) (node (lf 66526426882121) (lf 8855401021365870575662) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007157) (lf 9076734907762302648328) (lf 2007157) (lf 2007157))) (node (node (lf 55528894341157) (lf 548892) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 16912449552) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 8265060179407863906358) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264583256) (lf 828744804740546580) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1417261) (lf 13087703092) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 13690830876) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 131955086458956) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 972874287541846052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1140924421) (lf 3162451) (lf 7969930296323065118788) (lf 1140924421)) (node (lf 134702859493557) (lf 14362001443) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564352197) (lf 136350985551916) (lf 14564352197) (lf 14564352197)) (node (lf 132507192090799) (lf 16846323828) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147925139) (lf 13086457872) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 1135001672419213328) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454570696) (lf 9297978767246163886132) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641205941) (lf 7969633027961332547596) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10846928735012479320070) (lf 139651063988252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758931077) (lf 1008900880973791260) (lf 13758931077) (lf 13758931077)) (node (lf 1876131) (lf 9298167919530025418806) (lf 1876131) (lf 1876131)) (node (lf 1121530463204868280) (lf 107762072190996) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6936768500368374268044) (lf 918834390481076278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996939) (lf 1144031961552699420) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803301) (lf 9298276018015710412876) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 7674728331454972461094) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 936856486444400708) (lf 1335443)) (node (lf 8781505959783715651750) (lf 12885450816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 6715425585324827770924) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930667) (lf 9372026971011221946454) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957921293) (lf 3260771) (lf 129755660517446) (lf 24740957921293)) (node (lf 135802505339063) (lf 1135024764781297750) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 9297969756748374245422) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 82472499068936) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 153937533648916) (lf 1597456) (lf 153937533648916) (lf 153937533648916)) (node (lf 8523358271) (lf 918834384642424848) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 117659824472116) (lf 2056395) (lf 2056395)) (node (lf 140204444672243) (lf 7969885229540465754124) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15637880999) (lf 1116999921515298860) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874311) (lf 12080021532) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 139650862661696) (lf 6778560549) (lf 6778560549)) (node (lf 9335178535360133824700) (lf 91269531746326) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 1108004267401068632) (lf 10000375941)) (node (lf 1466419) (lf 963880284506996808) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 8855256905078282829868) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 96766419492876) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448974183116652550) (lf 3178869) (lf 129756868477016) (lf 9961448974183116652550)) (node (lf 136901614297269) (lf 1144050655733727352) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804250415255) (lf 9371846805035894243374) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367650955440) (lf 8560172030501967134728) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1835200) (lf 107214061027356) (lf 1835200) (lf 1835200)) (node (lf 175926223028284) (lf 1135017065582231568) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338135) (lf 9372080995515052818484) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968363734) (lf 936845489046421518) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1044936280432230536) (lf 864790095440904244) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 99135754527527676485877768) (lf 918839882200645660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986864231) (lf 139651399532616) (lf 7986864231) (lf 7986864231)) (node (lf 3219847) (lf 8707836062781040951318) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 1108004267937939544) (lf 10134560903)) (node (lf 64324987297813) (lf 1080976071694614604) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430988) (lf 9298059827641410191404) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368015970476) (lf 13154345028) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 138546786828304) (lf 1564861) (lf 1564861)) (node (lf 8120967257) (lf 9150593962542034059310) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867061) (lf 9076770936559321677832) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88255274414894044026257412) (lf 117660831105052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 1144046255204073488) (lf 1630403) (lf 1630403)) (node (lf 1585320401323098192) (lf 9371864823832450269238) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775554745) (lf 792723704303091732) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11068532865973856059428) (lf 1080962874132160564) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 1117004865827602460) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8265105227498765598796) (lf 1908841) (lf 1908841)) (node (lf 3244303) (lf 8560172045895129923620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490004103) (lf 3490135) (lf 8560262135479863541828) (lf 13490004103)) (node (lf 134702322458773) (lf 15033720928) (lf 134702322458773) (lf 134702322458773)) (node (lf 14161584277) (lf 9150548925446248644652) (lf 14161584277) (lf 14161584277)) (node (lf 140203773485231) (lf 7231754255613330292744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691175955) (lf 95668450738192) (lf 3691175955) (lf 3691175955)) (node (lf 4094074925) (lf 900815587817930768) (lf 4094074925) (lf 4094074925)) (node (lf 1007709) (lf 105565196386356) (lf 1007709) (lf 1007709)) (node (lf 16980549813) (lf 828753600296828940) (lf 16980549813) (lf 16980549813))) (node (node (lf 88859811120685952352403462) (lf 819749701120606252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 1144008871808172060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892515) (lf 9298276005921082507318) (lf 1892515) (lf 1892515)) (node (lf 1007723) (lf 108861583835156) (lf 1007723) (lf 1007723))) (node (node (lf 8707709974640019669132) (lf 963870386754863158) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 1144037459110920220) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241481) (lf 131955757547606) (lf 15638241481) (lf 15638241481)) (node (lf 3522845) (lf 7969885243834116915238) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 1138821) (lf 3309861) (lf 8707836071577133973542) (lf 1138821)) (node (lf 11142328850567594852390) (lf 1116999922186387510) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 1144050653250650140) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 136354475212896) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3318163) (lf 127556503011396) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 16643981347) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564237461) (lf 9298239971626505338924) (lf 14564237461) (lf 14564237461)) (node (lf 1144046262788374702) (lf 792711608869699592) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429642899) (lf 105564055535632) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 1135002771930857488) (lf 8389107741) (lf 8389107741)) (node (lf 1007699) (lf 109963242962996) (lf 1007699) (lf 1007699)) (node (lf 66528440377399) (lf 936845488912203788) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15503646887) (lf 918828892922937388) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 11677319196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 112163071557696) (lf 1990819) (lf 1990819)) (node (lf 2072701) (lf 118757188632596) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 972886382975057990) (lf 2483101701)) (node (lf 11879702701) (lf 1116998268757762112) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 7896017206044386557996) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722662989) (lf 9372026976508780085344) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112711552835723) (lf 3309929) (lf 9076770976141740277840) (lf 112711552835723)) (node (lf 135801968418967) (lf 1144031966183538774) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 8264961095818015064110) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 882802293115224072) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478020865789331144716) (lf 131948912074768) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 1144014369366392848) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 139650057355316) (lf 6510321693) (lf 6510321693)) (node (lf 140204444672183) (lf 8707800028486463782924) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416491657) (lf 810743601377476654) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 1135006070465789980) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 112163608428616) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 972878684648833046) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 16376004724) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 1135017065582231619) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 7527136367765052981292) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 16845488142) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 3375481) (lf 9003074085033454960744) (lf 9346855575561)) (node (lf 136902151184565) (lf 94560953008144) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798002144061571270) (lf 117659421818926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111830139851395719213236274) (lf 7969885227341442498568) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 417827) (lf 105564055535644) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 1117004865827602448) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 9371810780636921724982) (lf 1843423) (lf 1843423)) (node (lf 9372058511608756486326) (lf 7969930266636251168782) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 90068884478223274941366282) (lf 918833285130780707) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 1144019866924613660) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 9150666034429723279432) (lf 6912794663) (lf 6912794663)) (node (lf 3449251) (lf 129752439291926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 16376070260) (lf 13355835527)) (node (lf 101716973740197) (lf 1117004870861127756) (lf 101716973740197) (lf 101716973740197)) (node (lf 12470512451469747699730) (lf 8855355984270085161004) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 62129856929839) (lf 1130533263338471512) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 864785690750451728) (lf 1564843) (lf 1564843)) (node (lf 123709622509769) (lf 9298276001523035996206) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641320629) (lf 9003074032256896827400) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15369412773) (lf 136347495456796) (lf 15369412773) (lf 15369412773)) (node (lf 11953940559313576148996) (lf 810742494416699420) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101272273) (lf 138550679928886) (lf 15101272273) (lf 15101272273)) (node (lf 136905641238713) (lf 1098975076034707476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 95119232770189) (lf 1135006070465912884) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 16107044892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 8855446073854818779212) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3358995) (lf 9002983975657512042532) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 107764488994884) (lf 1138823)) (node (lf 97318524477583) (lf 1144014371850010678) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 95669054717996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 138554572243056) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3473761) (lf 8707800060372300988486) (lf 13624270987)) (node (lf 65424633159703) (lf 16912449603) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443285653) (lf 9372080991117006307372) (lf 16443285653) (lf 16443285653)) (node (lf 62129856946281) (lf 7305577260705321746440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429905047) (lf 109955995164688) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 900818886352863248) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 112162266251316) (lf 1810635) (lf 1810635)) (node (lf 66528440148023) (lf 972878683977744396) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416508069) (lf 13087637548) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575395639430) (lf 1116988373152940060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 9298077853035035983936) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675216444) (lf 828752501456273430) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 1062963873080770640) (lf 2483200005)) (node (lf 16174686383) (lf 1144021520621748288) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 9297969755648862617644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429613) (lf 9372063014101892137072) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891447050372) (lf 3244397) (lf 129756331606096) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 1117024659922944112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 7527136368864564609070) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057856689) (lf 891813890416492552) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85837127663780156267462668) (lf 138546787147792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 1008911876090232848) (lf 1564855) (lf 1564855)) (node (lf 1843421) (lf 8855446060660679245876) (lf 1843421) (lf 1843421)) (node (lf 140204310421719) (lf 8781623033578455236620) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15637881009) (lf 918829992434565166) (lf 15637881009) (lf 15637881009)) (node (lf 48933166948361) (lf 12214255644) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 9298077857433082495048) (lf 16443547813) (lf 16443547813)) (node (lf 1148555360443678910) (lf 7674728322658879438870) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 1107994372333289542) (lf 4764803079)) (node (lf 12282388627) (lf 13690830883) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078722576) (lf 9298023798844391161900) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104127590605) (lf 16845668388) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 135255768875116) (lf 10035389073414974177288)) (node (lf 516157) (lf 105557411463184) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 138550143057966) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 7969930263337716285448) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 112155286855708) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 15033171984) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 9371846809433940754486) (lf 1843297) (lf 1843297)) (node (lf 66528440295513) (lf 9076770939857856561166) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11745452171) (lf 12080021539) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 1080973869248479260) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 9372081006510169096264) (lf 15638257831) (lf 15638257831)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3178833) (lf 8560181070686570725444) (lf 1122313)) (node (lf 134702322573461) (lf 1144026466477916236) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 117659287601196) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324271) (lf 16846225512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1946329093) (lf 3539327) (lf 1946329093) (lf 1946329093)) (node (lf 2056363) (lf 1008900880973791248) (lf 2056363) (lf 2056363)) (node (lf 16711950553) (lf 7896026217641687826484) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 135249057988616) (lf 16980582645) (lf 16980582645))) (node (node (lf 8412526040113556504708) (lf 139646432731164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576645) (lf 918828887084204060) (lf 15369576645) (lf 15369576645)) (node (lf 1925349) (lf 9371909859828724056118) (lf 1925349) (lf 1925349)) (node (lf 1121531563521802424) (lf 12349243412) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 103915460010125) (lf 864791194952532022) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769480) (lf 1008923970718318620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145191) (lf 9150666036628746534988) (lf 16175145191) (lf 16175145191)) (node (lf 3424537) (lf 11812519974) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 129754721550444) (lf 1204363)) (node (lf 131403384971407) (lf 918839882200670272) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 9150368781461153497132) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 139654889193596) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3162467) (lf 118760544075846) (lf 15944059559947)) (node (lf 11437512784544503480342) (lf 1080981565829988419) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098997070428668052) (lf 7896017207143898185774) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13577312605488510992464) (lf 828744803935240200) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972877321) (lf 286736) (lf 5972877321) (lf 5972877321)) (node (lf 1564735) (lf 1116991671687872528) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 9150503893848021368884) (lf 2056415) (lf 2056415)) (node (lf 69826975162423) (lf 8560172032700990390284) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11879637129) (lf 1080958476085461027) (lf 11879637129) (lf 11879637129)) (node (lf 57729259987013) (lf 864790088797028380) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 131954281152576) (lf 7315693605) (lf 7315693605)) (node (lf 1139548161054703804) (lf 7231871356900223533078) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 13960085584) (lf 10000343173)) (node (lf 132504104607917) (lf 13422362691) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 100067101294636) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 1130533257969762312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3457393) (lf 127557845188696) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1144046259834699888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 8855337970971087274030) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 7305793433487435923464) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1826959) (lf 94568939094044) (lf 1826959) (lf 1826959)) (node (lf 2089151) (lf 13422362640) (lf 2089151) (lf 2089151)) (node (lf 2072797) (lf 9372026952319524274228) (lf 2072797) (lf 2072797)) (node (lf 140204310323383) (lf 130851279847436) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1044936280432230564) (lf 1135002774548742190) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874249) (lf 1135007169977434140) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 131954818023496) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 108861718052886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 13960151120) (lf 4764917767)) (node (lf 1482805) (lf 963882476215304259) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 7896107278036934131756) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167116) (lf 138004548485228) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 516139) (lf 123151744991248) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 9150548926545760272430) (lf 5973401673) (lf 5973401673)) (node (lf 68727597867123) (lf 114358336749576) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10773348927599370608674) (lf 1597468) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 17046683664) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 8855355989767643299894) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1693419988264484952) (lf 7674521155976508391444) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 24741897609229) (lf 963869287243235380) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 963882476215304220) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 136353133035596) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 11812503588) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899020805) (lf 3277139) (lf 8560226106682844512324) (lf 4899020805)) (node (lf 134702591025301) (lf 14362632278) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449555) (lf 138550008840236) (lf 16443449555) (lf 16443449555)) (node (lf 140203907735783) (lf 16846340214) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925125) (lf 94568939094032) (lf 12147925125) (lf 12147925125)) (node (lf 4362575917) (lf 1144008871808172048) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 9371765743541136310324) (lf 778333) (lf 778333)) (node (lf 16712114357) (lf 792714907673067532) (lf 16712114357) (lf 16712114357))) (node (node (lf 10847144912193109418018) (lf 810742501865848876) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 1080958476085461020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 9371954895824997842998) (lf 1925351) (lf 1925351)) (node (lf 1024123) (lf 7674737328758622568468) (lf 1024123) (lf 1024123))) (node (node (lf 8707709976289488486564) (lf 918834384642531382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175328511995280900106) (lf 1080987063388209180) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789388489) (lf 9372062994310682837068) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440925) (lf 8560172046994641551398) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597587) (lf 3506477) (lf 972885283463430212) (lf 1597587)) (node (lf 8781442908838841073806) (lf 13087801408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 7084360466799689891884) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712141) (lf 9298276023513268551766) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42333143965709) (lf 3309923) (lf 134153707094086) (lf 42333143965709)) (node (lf 101717107859607) (lf 1135024762163740739) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 7379517380278345973806) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792527921232) (lf 8707601867903835865096) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 153937533648904) (lf 117658683621392) (lf 153937533648904) (lf 153937533648904)) (node (lf 4228309039) (lf 12214255632) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967398977738) (lf 123157382692916) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905775538391) (lf 8560181039900245147660) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15637733513) (lf 1135001675037114412) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453641) (lf 963869282075574300) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 9150548936441364922432) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 936845489583292438) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 14496956504) (lf 11074117765)) (node (lf 3691421747) (lf 1080973869248479299) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 9150404810258172526636) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639725) (lf 1130511268005314572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448974183116652550) (lf 3277173) (lf 9076870059731589120088) (lf 9961448974183116652550)) (node (lf 12953526455) (lf 1144050653250650179) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 7896125293534955274286) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085497268139327664) (lf 8707745983091911983112) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1335331) (lf 98966985670684) (lf 1335331) (lf 1335331)) (node (lf 175926223028284) (lf 1144024264971190288) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 7527136373262611120182) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 11812323342) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1044936280432214152) (lf 864790088998453300) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 99135754527527676485861384) (lf 12885426204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 8855401035659521736776) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 9076770944255903072278) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 14497022040) (lf 11208302727)) (node (lf 11363464594523139899412) (lf 1080976068271767619) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 131956429430984) (lf 9371846803936382615596) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298226494919463764140) (lf 16845930564) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 139646432673808) (lf 1548467) (lf 1548467)) (node (lf 8120901705) (lf 9298167915131978907694) (lf 8120901705) (lf 8120901705)) (node (lf 66528306044981) (lf 118756383326216) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12148121765) (lf 131952334995484) (lf 12148121765) (lf 12148121765)) (node (lf 1663171) (lf 1135043453861691408) (lf 1663171) (lf 1663171)) (node (lf 15101321433) (lf 117659958689846) (lf 15101321433) (lf 15101321433)) (node (lf 136905775456473) (lf 7969732111551181389844) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11068532857727317475340) (lf 1080971125033140276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668971721) (lf 1135019264605519900) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642343) (lf 8855401037858544992332) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408145) (lf 107763145932836) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13490004101) (lf 3359067) (lf 8707836088069808390212) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 15033172035) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443400341) (lf 9371909854331165917228) (lf 16443400341) (lf 16443400341)) (node (lf 140203773452463) (lf 7305541231908302716936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838659603) (lf 98966985670672) (lf 5838659603) (lf 5838659603)) (node (lf 4094074909) (lf 918829986595848208) (lf 4094074909) (lf 4094074909)) (node (lf 778323) (lf 9150449850652492824628) (lf 778323) (lf 778323)) (node (lf 16443547829) (lf 8707610877302113878028) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282355879) (lf 819749694678155308) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 810743593928343580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 109964048269376) (lf 1990891) (lf 1990891)) (node (lf 2072827) (lf 7969930269934786052116) (lf 2072827) (lf 2072827))) (node (node (lf 8707709976289488437388) (lf 963877534855512118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1117024657037197340) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 136353804124246) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178789) (lf 108862791794726) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p33542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492e01d8080906b239441a82daa46f173491b52498d921cf2923c5bf06f949162bf8684918b00dc040438b86ba17341e9838a89371c6c4628814892f125c286849aa48715bc34252418a321454263523f806a0202134c27304d20bc291ec6090c69483e2e6835d079e483a912d22510b5109e213841b0a3d48de2d19236a47712fc28f48d3807a02b2154c71d0b110a9615282a905e1231641e88c49133234c44c856aa473021c0625237878a181a91ac60d0d091a8635085c90d0948ce24e828b022148c6350916c909f074417847d38fa6213a917c029243948b60a185c5051e05ea915c1430b8e05ea914c85b244a05e22e1c3550b86127c1bf5227a29e2162912c8871025488e28a8428896f15fc34544b5896e12d428f52218bd2487e8e488a2a43b0d4c2cc8366a4371cfc33e8588a2d301b48b4521988d2132a90bc6c90b5a162290ac03d23c5484e147920c8fab170c253837e856b221c3ea42b385660b9415a520d82864832908c7b10d15203e05e87dd901e23043ee520f89760e32906c5bb00aa05ea905c6c90eba1d0a1c3c35d070d4826033838a8513059407b828585120b7c142520789720e1a330c0db01f11976330856f0cb9481617182dd0f65480e2288531086548063bb8529014246bc31881e111ba207645c881ca3ff16e42f451fd838608222d8c5b102dd47ee15582a3036d47e623e851ea3ef021c05551f58d921c028f9c5ad0e0147c614e829b05e13c9e0508f26a3df0cb415648a9889211046e9474581422f620acc83d115100b60a0802d03b205623a0c7410af21d128f6c14b031b17640c64411864e104241dc2db109620ea8f5c29323d323a4419c8cd1065479e0fb81ff039602b28f2c73f0e7a0aac26451e3810e02b28f0c46b0da5477e0a681cb004147761008684a3b7004c2c451d98b8e0df61aa837ca3af0d5402c837e900b201445fc8b1117d475612482f08fa7234c3e951d38d12228a437d1c910dd47460e4821aa39f0f6430348d786360cf23e2c8d70f8a473644585569197236c3aa87c78f8e232a1b2c35306c9472e3ff91c991a2215a8e3c14102b11e363bb878ca38b017404051c38b92181a8e0c68503920bc28dfc591075a17a28dec6fd0f3102d62a683370f6502c60588007016946b68d68556a37714d41b5842aa3731e042a487390f6146de2ff84530d7d46d619587810e3a1ec28c6c31b231946ce37c86e90b1146c63bc87090f4146be18286310f2146b61a091ab9122224c423479b8f020cac2a287b10ba20c34299879b0c1a469227dc545235110460e482290441103620684fb082143be294862921dd46a63c0832b0f65469e29c879aa34b1dfc3cc879b0d92169c2c447bd84621ada3ddc0030f7a1eea8d1c61307f90e3e035838ea3431e0438e87b10a261b4a8cfc5590f4e467687588888fdf23343f7438f86ba13142eb838ea3370cd43da51998b2605628cbc3310f5d122e23d848b0a3d465612882f0a32714d421751918dee1dc28c7c249055d463617d8340a31723444515189868a2f740508b78a30f036c08847b58f021ed21c4c35d07114616234851ea307130428f5181900222928bfc5b1008e0dda429c88710a520064698800871312ec1e48388a2fb0f2c8bdc5cd22e5202606e82f08f871f0c4045179813e02845bb517786ba0e228bad15d07d945ce1ae838aa2d30d748b4517182c200828b7c5ab0cb51e2e3bb878aa2db1834340516b8f0206342ea85d90f6945a62ed838aa2cf052c0c651658d9e1d0a8b1c57f0e01458629a8492a2bf175c8aec35d071d456e8a58558a2b30d742ed838ea2af052c2ed818ca2ab14c4228842aa2a7186c34d48af918222ba8a8c77f0f35453e469884e90f3239443c514d8fea222a40dc8d91035452e876888a90fb224c43e5149845a0d428a3c853110e201a8a2c30b223d450e30d869ea28320b446687f6a27f0b2c30287728f5f1e043d7513d909e234c452513b8dba0c043c751398c1a1962893d1270d35238e47188e5105144de0e4821ca26b172c30351338392194c0b181f6a26315e42bf8680a25f15b42b78680a25b437446f512b812a186c88f51298ba21cfa893c8e311ca22ca45bc69b0f931f2445b51018606440288bc2ff222d449615b912385d60892890c14d029e0bc288fc1c903f544761fd851ea2370b8410e51198efe0c4c32a879c912f1ddc44b51178eee14b436e878ea22b0c6487a511390821fd646c87f4a22343dc19e47e3908e03443e5c7cb0fc5443e0af830f03e94436420882b91b220aa885c35f06c2147a884c4170a3d441e054816903f9441607386d50929440e31581e0a20314b43158790a1ff092487d50fd85f60be45e950fb83920c3c17850f9824614b409550f7a1da21023e7c7cf10f212b264fc31b0632327a87ac23f0525225e296878e90931ffc344c8d110151a1e34385770d111f363e688488f731ee444b856a904b22e4412482191ca2082879c469092943c60b281baa1df1a6c3c888b5916a43b646c88d6a1d7239447150e9812a07ea873c30f03ed43961a090e391c6239441f50e18636437e17c812306820274423812d21bb1f2c3fd50db81a243663fa88d90fbd0d161a28c69013e2bca1a2c09d01462d1a1a1c345059e0d0a86bc1230a4e0be4095455d87f210a22adc55d09ee156a86ac3190685) (ReplayFast.packedGroup 6 0x2540fc412f812a04ba868c70b21a14c063188c00a5ff1f1c47452fd88ee147a97dc7190f494be60818292a5ef0c8497ac70b0f494bce12d8834a5e308fc41a52ef881621a43fc52ed90fa23b2975c5d724e54ba638187a4a5cf20f446f52e587fa147a971c8dd25c321a420752df8fea1fb296ec49509224b6e02290eea5a3010c96852d982fe086a96bc06b22ed23361e988cca5ab171c0bc52d381ba095294dc06525354b4606f80f8a59f0cdc3d848138882204a966c5450f614b2e033926ea50720d440c81e0a48b15e49224813a5060d9215ac81307220ad403d52c98b3a4a72963c2f10d971b2c12a408b8116468a962c841067d4b0e30a81d28557009402582aa82b3056403d52c18826147a884c423221149962da869324c922762d183d50082227295fc03d015545ee035917aa57b16741b252b58b9a4ad295dc3f90c314ae612482b0a56f0e4495252b587964822934d26901014ace24e856709e94996932837ca5630d9489e85e6a55f00cc1cb815b230247fa956c50b09954aae187911ea55321543e1815aa54f00e404052a58b3a471c8a38366871701841c552a39002056a950c3cd01014a7e10980c4a473084c91c529d80660d9a219c5bb02f110b6216850f08654a6e10c92998baa459a94bc32f056111ce23986cf01c9120e2dc88a323920df223cc48308f1496602b9258a52b0c941a852938aae20dc4455291849209fa947c25123c14a360e885888e37128c38d528b8aee195a944c615011302240e9528589ba4a12472c5d111c94a1e37b8490a50b134c70d5283909a4a068e491d8a4ff151c2b4527d86620bc293dc5330f2949e62d48656a4eb174c8ae52338b2248ca938c52f09254976297851ea4933f5c0d68fd8a45314c4214522781ea039290dc10306fd485e16e82b6a40300ec8f2c5a306ed473e1248280a38700ec0308080a37b00c490e51b18b961d6c92451afa44e0dfa8ccc4930a3210aa8b5c06122ed233603088cca277153409c513387f6024a892c32d22493f763df88129fb73f747f083a91fb544be2dc837c889f21bc2275103a44a48aa880c7750d921dca7eec39d07263f7242ec85d23b143be2d483768ecb17ec3af87650da61622472d1310e79236689791c290bb217440a817891a3176c1c648cd8b9a0e32461c5d1243523062ec91e491771ddc87748b9807a49c2458c5bf245122ae18292009143052c8b5489f860a440a44ec35b24e9226e1d0925c91270d6c90b47d586aa1f52448c1412331221e3bb91ae8f371dfc8de44fb8f3613ea442c5412361220e2d191ce8257048c09547938eee1e4a0abc14102ad05760a0815c82b705040ad412d824604b2097c123025d049e09181268253048c094436986a60da20bec14302f905d60a1817486ff0d541bf4179828605e20bbc14302ed1e8e3bc87a28f531de43d447a58ef21e923d0c7790f412206113913290ff1ddc880484b8eee44ea3c7c7770f1d0e061aa83808f231ddc3c847a78ef21e9a3fec84b0ff91f9642587e49073224c41c486b9126224241ec89310d51fc644987f08f8320f43e047d7907a1f5a3f4c8870fd11efe44387be90b7221c42d47d9910e1f62434c8b910d1217e45c885e8fc322e43f0482d919a20b2363c8d90d8d20de46c88368fcf23643f347b791b21eda433c8d910cd182e472860a90c3239443040d991ca0362417c8e5105d209e4588826848f22c412348779162230a1fbc8c107ed21ce460887288cf2344233481791a2205a001c8d100051b1e45d86c68c1722ac305456b914215aa43ac89f0ad5219644e856a90c7226c2b54509910a1422430c87f0a1120e64418508906f2204284446790ea119a413c87708cd0fde43183f6902f21841fb47e990ca0fda16dc83905b51f9e41b82da848f209c12341c7902e071a06cc7e701b11ede3f480d880071edc00147bf8f7e000a3e0c7c1000549de2e98386a48f014c923522b80b248aa904c35d241116c60a485b0a3c31e0c8f0402d8b2e00b28ecc05923b148162a29204a3470d7c8d151a78efe469a1c4c06b07111b4e3c186d283a705340e947ad8f021eb23d8c7810f611ece3c087b287fb0d7c1fe416f829205ba30cc7850c311e663bf87988f2f1dfc3cb47958efe1e521c6c35d071909560a782548f3b1dfc3ce4897860e225a1bbc35b06ed49462eb9250a3730cc48dc40b58f0202d28abc06d22ad45fe1ad917ea23314e488c527588420dda910c2eb05ce0aba1bdc5b906aa48841bd526788d2131a905c2a3241505ee2dd814324ce05ea0ffc26f05e107e60fc82e103fd49ce0309172a4e303e400b80aaa4df174c8b952338b6e499c909518b8c1a195a405c5b91016462c8ff4857865a43fa3fdc7fb05b6224c41c4815907a2052405c14306aa202c42b817b24660dfa936c3fb085d49ae02d8080a4d3001c0625267a3a617a2932d21f0bcd481e2eb9206a4c7444c19d525986aa49628fcc5d90542482a246c48d23f149860a1820502f10d9e1a98366a4bf050c0bd52298286491c10292288557031c03d418d80d2052c155818ca4bb163c3a891fea4b714bc2b4525989420dfa92bc06722b94956307851ea2b301b48ac41598fae05642f3525382b21f5a91dc4c32475483e035920e88f311e428f525186ba01ac262838ca49f14d424a519f8a7e467a926c3910101)) (q (ReplayFast.packedGroup 6 0xf9c030915ca8df016c212546d81923c32a35c36b085151a604681d2a8cf4b3c9ee80b4a8cb05a40fc5463861e07dc133c26705e151862a687aca8bf1b8445f8864a8bb19fc2c4545b8e561e42a2cc7310b11515e2358490a8ab073495d543989e250e2a29c31922215126a24869aa8a3225c07386d5092d513e3fa93f8a89b19f495d544b8e4e4b3aa24c6630169511ea1d94458fea5102a21c32f05e151064208342a87f0c3c0af823528060a1aa1ec51908514d4e3149352a87714b49be436d86da16caa1cc36b092d50de302943589e21dd2a19c87f0a5a44b49be54318b121c840c582aea85f0bac0fe542d84da07f2395c8e10f9a0d0a390c7210e561622a15c43500de035294bc249252d50a60af81bea84f0c3c115816b284b07240fb54238cea19e42c44813888e204aa02c3930905467e3bc919ea7eb14e4a11511b864e446a932c39d24c94f5e2dd93d6a7530bec9d452af8b3a4aba999c3232665060e1158182a7e7163c9fa53db8b364fca9c3c04f27b54c5e29c9386a60f0bfc98352a5861e4c5a092c033254900c6018836681b3049406c460b8efa182a233c35908cd209e1ac88268d8f1dec36347b7824a1eda123c147048d071e0a281c687ef0d5c1fb47e986ae1fa240bc357102d500618193b0a5f70c8497d52d58622501295ec307280148be01992bca40f016496a5201875e48ba3eac35d240d09be02b87d481bb09bc06e48d187ba48022d8c06d11a1011e02385b0a8471dfc96054218a4610f42ac53b18a564ec2a0fc52705fe13742ab914d273906160c2805b03714c4e183852d0fea43b40959313112d50760bf91eea5f7150497d541b8a820c74384935d068550662a283310f61505e29884550ad1505617b833aa7f314ac9fc54138a7e155aa08c6f70929060e0c18679226d503e29e85270aad503633d80b4a81743ac3d387a30a060a3441a540989a6156a88dc23122360d42a03c557233a1e9296cc32d25b14b3e2a692cea80b1bc43cb540385d60b7c0af81f6a80314b409653ff888203429fec06523d94fee32a91a6a7f3027c09642a98e460aa289dc3370a9a02d43d886770551109619b913a852f1064212851e852b0a5c16a829481bb03743654433809a10ca9fbd14f2591461e02e9186a7eb16dc3a585e8a7e709740ad526580b249929f2d14f27c94fc60029172a7df0dac1f853e78b3a4f9a9f6c59d00664fb242ec05910b94f9e01993e69163016445853eda43a097495451dd8b8e016434491dd02f14fae019859d238d4fa632680aca3b700548ed53e786ca451c8e3485d8b8e217290dc6892392486c91553e58b220d929e2c3c127894f8e8ad8790a7c3452c3c842118d4a08429efc739056d08462ea821124691abe357859f0cb54f762e88684a7b70e641be53d9806a02b29ebc58d0bcd4f5629683070f214f4e2968790a7a30d1456d53cf8ffa23843c853cd8e4a131a9e0c5a900760f5c9e046a18c1a1a829e5cb3515a2028c5745163a2c619629c8c04327214f260228660a78f013c1bf53c58b524f029e1c5b70e9e17a29e0c41f06ed4efe3778798a77b15dc32f53bb95d22db404f8c52a7731a9c22d53b786ca1f4c03d4159874a05629dac09f11f54ece0e1877903c24a0c40c90eb10421ea414682068f3714dc188879aa763028c09653af8c7219142c453ad86c20d7426453ab8b52169c24853a98a4a4c9a9d3c54b0e5a043c26553a5867e4e8e4198842a7431e149cfc6130a3d4e762939306a7371bdc24b5399820e0434010539788a6192429c846909c60dac0f184910aba46ca41bc53f0ef2048c2938836a72b11a4266539388d2138c249539184fa4dba9c7c1cf04414e361ad835f08514e2e32186370b111bae37586fb0b114e2629f92f5233a155a9c3c64908614e16293937ca5eb0c8497a53838a4e4df48a68556a703149c9be937fa29a15623f2c55b01a20b4e3f2889483c717b41c183e683bf078c16981dea6eb08bc9ba537d86060274096537ba0ee3b441cc908ca6f30eac1d48ee2a6ef41ec76183b7210d4dd60bf821ea6e7183c1fe537185ee4d229b7c5af02dd4db619a936b8e4a088e2a487b0843f088c173821e910f148c9858886a6d3186c8a8536782fe0aca9b2c67b26c10a9615281baa6c715149b0c3350f654d7e19e935da1c61e929adc525109522ae0e188aaa6b311c40725357861a45429aac54923514c4e0739312a6a714a43c852d38d9e4b4a9a8c8cb112d4d3e39387b0a69b103c2808552a69719b43d152f58a7e4bd29a4c1c303c14d1e2948886a68b0b5413153438c0206fa9a0c6f10f314cfe0c491eea67b1cc439b933b8c8e18ec2c4531b8a824c6a99cc31d0f494cde97684aca63f14cc1898545066245443d887b30c7e4c7a986c31326194cd60af827ea66719b43d3533184920a0a997c6ef26454cb628a842ea65744443c75329830a0ab2993c33d21ee1e42992c519085d4c8e18992e78a661e62204d2e7081147a614991e90f494c36299930ca64316b41bb531f8ba2469298ed0eb0f4d4c0e0a89302919f1f34467531b8e121e9298cc3070a5a186c3c8531782be0a0298ac46909914c4e36a8282a6230b94141530f81ce0a12893c66d224d22ee22088baa61b192c8a8530b91be21ac2a95127a24e1e9a984c5d7070d4c1e078812aa60b239c876884aa607) (ReplayFast.packedGroup 6 0x566e11f852d01e24c1caccd14104c5565e6788bb3112e14b4acac8df21ba4c1aac9c6f30b111e4e29683070f264af2ac8c019001602b2ac7c36106b61242ac6c03f007a09faa2ec67d28b9562e17b81e09e473d1c79180c71d9d010e14180430501562622e88a91e0d561e235851e915322a470254cb9e22532c7a0558580360034055558386221bf43cb48b38f3622caac0c37501ee4582abfc5350862146424c522f872248baabed11328294c3e22080a101a922ce459813c9b2b1b5498748b39c1222ccabe82311c0a3654a198be4aafb55dc09e557b867e438c97b55798afe15dc3a15577858a4062aadcbf91c46556ca1d949f113d55d627184692ae70dac8b0533f82164cfaab8c5a70cb154ae2f5952aaadf43943d3556d829a052c10e5017a02e3f4c0ec8f00aad7198c3d0484f8f0a213aab4c46909c614d41b58490aacf042c0828020aacb0c9c1848350a6eb04c49ba55638a6a552aab0c5fd08bd51fe3c1947eaabf00f401f8284aabb2fe45d9870b17f9556e641809d17f14b0e1889340a30b14d48c24e878e8a2dd404f8c64811b02349614e799cf23a1c06380cb1e0d556629c91a70c7a548a3a2c09d0e89555e07d949caaab51bc04055538fea4df2459c8b3058a04f297cc70f25f14bb697684a8aaa311c428f554f8c0a0202aa6c7ef0239537619794dc94b3296452d8020a69f0cc49a7553f84fe16bc141553d865e0aba994c32f2651510e1249442aa7305440e081dca81706dc0df805f22cd23aea4082f091671e6ca9c4825a93e0782411cb7517f62fdc315830503862ff4191866d065222cc1048823104a43b4475953d0f2122ce3368777060a070c05b88b321d6502ca718bb32a762fba459c62b103222cca9f540b86462084a055539aa722f92aa4c31d068154e609e8e0919920c24a9c83071b2a02740e1943b0ff220740ed815105020924aa447a3863e43ac41787a31069552e27290f2aa93048c3bb83071b2a02740e1943b0fe61fe440e81db02a20a0411e8835063e3582609ccdf182650cc66d54a999be52a466d5547a1ee225aa9cc6fd2a71551629a8428aa87111c06a55418bc61a7aa9fc89f01921a6aa9cd53917c954f627b87a6aa77152c0878138aa73365436a94a31c1154de2eb873e9b2b36546385535863e0c8c6bb55338bb21cfaa51d4a3287554c619583508f271ff43c9552f82461fea31cc6730c7154b62a6910aaa0f1724a83552b8bb21db2a94c1c9044e07daa93d0d901a94b7e96f8120aa4b016c02f821aaa471dfc96780b50a9a1744a6155218466547e16294eeaa3b0c7c9a5551b864e08a41a855198af6160434055178c961adaa8ac09f0251544e18393f8a9f70c1c87c4d95a9f60ca46ca55118a924d82a87c5d90ee553961cb8ec4a95f0c1ca574ef180f2137c08f4d95a9ca3bc46ca546f80ba51baa6cc30729b153f604a94fcaa1b3ab47b481131f413bc61628ef0a9630c1c29694b0aa17045474a550982063e823c9c8e10f255346a688eaca9f34fa40fa4ef1a9f653e418783509d0f3a1c77880cd1e7939e67438e7901923aaaa83c5cb0f69541617581f4aa070c8c98d426d84da0bc2a80c44701a553fe278905ea9fb437495e54fba9ca3652a7cd4e504663652a7bc4d920bd450e2ee9142a9eb017408854f3855e1c0c3d454f1864e0d42a77c32906a153b61c885e8a9d706fc0db805f23d94a660df81b700be4a62a74c4cf0dee1dd2994c10b2651539e2ce80331025539619c813ca9c7150499954e1899e0482a6fc33321f5509e3239426a9bb1cb408782b0a9b714a42028790a8630924a5588570f0650c2a6cd0f9112e535e0739482900b201437048a18a9a0cdc45054d585f61e3aa69c7390f69534678680c71e7d533e9318126a6971c2c9a547a384061e8aa18c24910ae0cb43c294308c7318e495d54cd8ba21d1aa65c0c71d6953260af94c7846a07e28cdc67f233544ee05a8673227553162d582869bbb11046ee4ded83c2186c31691a71bd9530e88591a4a9830cd433f821d0bb25182a5fd26327f14a6e04a81fc9143228494d9460a1b7027c86d54bd838a199c10454bb8c92469aa5cc2f927f137a65fc93f91bd152de3028774a96b143428c8430a967180435b5489829e5222a58c791225a4af2a57d0ed0fea14b495e8791012a186c95554ad8f0a073417854ab861e05ac37a8280a817502c10346b98cc61ae23e5c7cb01a552a660994331715526e38192ce8523526c61d420385b2080c14854a7849643eaa52c52d060e528c095548d81865232a51d12d112d528604e943b26e34dc4a4fc81d0ff1527605b8424a93750ec5d94d5597664fe46aa549997164fe46605497818a1092a4ac36b0859524e30681f69143063445080650849490e2b69242a5374a6c450806902715246081811ca86b1bdca1a528d85d60b84946548f85d60b84140548d81820082555c24d0da5265618c83409327264c4ca85888fe31fc44234aa995522aac2c4548b8a5214b45ec548984960082a43c30f21f644841268588a90b14d41b5943d09214f3e182852d279e50eaa41c6d5050d516639b94588f971f2c423548187f20fec0e9528da2424a34178547f849a0bc2a3ec35b06ba0f9aa3dc5710ada1d0aa17d42f050d51e61789121039a1622a3bc069114151d600b8110a8e71b342c4547187e2))) (q (q (ReplayFast.packedGroup 6 0x140c3c787a311a9080e07682330616330419483510596048c17f8d770406381c6ba8cdf047e38ac3f9882911aa4fe488b8deb0c9a03c4093930304bd080e6bb877905fe048c67088b30d0e388c7128d7519be239c474823f0e161f9c41982032089388e66e8e230cda41126bbc0f11aed38ae3bc870b0f45337ead78cde9aeb4a646ba4d7785fe38ac6bb914121f1389617f8ce11c4a56ecad7852d0dba212cacb88db269620b46bb4e259c56337c6ba951d1c493a1e324879481db03b46384c2986aa30a23f1c7e3068538f667882a89c770d6c1af9585262d33c629c8cf09c5311747944ded88a6180c35f42a5836e35c40de40ed827a03b45f242918d921cfa076c291061a03b4a5d80b1054a22cc68f830d013a0c0cada8ded05ae4eca6f6c30d0462027418187f7105a37b416c80f129c137b63fc881d0fe638f4181812326d2096441a40ed85220a946f680b1013a08b4ac440d981da03626f6c8b31a3e027418195b5061a14e43cc86d5234e186c04e83030ff21fdc40e882d03c20b64adf4d31864e08b4697c2cb06a1344e186879899e3193c376879499b70cc4a694cc1864a0afc1a846d98db21b7c2b54ca78b9a162264cc0070cc12e863778794916f001406242a5854a04f240cc0b70e8b0cbca9d42a598e20a443a282a5061a1dfc1949121016a4b3c2e8854d0ce614dca6142a585220c343a2877f06524484aac8e87016a198c4598ba105fa0a9466d949919821fe43168441116d0a964598291061a1d143bf8329224255647438ba1054a0bf49678703016a198c0e18c9917ee34c415f93491766206411f831f104220bc8b182929933070c459830d1d0e4ecc5d0cba11a5e3264a978d1306061a669a4949f27610a961948291061a1d143bf91212ab23a1c05a8663259e0bf46788b8b19b652646608e270ff218b42208ca70fc220743e481df261e078434c815100de07042ee82a499e30a443a28be503860ca4186877f2242556474393b28e8b31c4148830d065222cc67894bb0e8a02c46f68ba117162ff411c82fd03861de419183511c760afc5d9823f1c524a0a6f6c291061a33c4a5d88b3060637b47ee8c9929320afc3fb80f1194e20b411f94e0a8571b54a544fdd86061d1418688b3038650ac6898fdd276150ae186874503864ece07893698606049c7eec7f9103a14dc9b481e09bdb0a441868cf1065208e41a84cf199e22f92698c61b0c5a469c5ec4cf1852237b46788ce1aa6a329c1908ce099e33f7418688b31a5e34c464c8cf10cda54bc0e1809d0606048c0f093b3103e13dc86e937c9fbb0274181942b194e389e11f830d01e2049c3fb882d29c137b6148809d11663f746f68d31064632626f6c2d706060c346f6832319b603c409387f9103a078430d862d234e33026f6c3031bda389a7eec2bf013a0c0c091830d065222cc7ee8d2f1a6232643368779038654bc0f092831032207c11e90eb10424374103937d02e213dca79552f8c3618b48d38d129bdb03c409387f9103a37b27eec30d013a0c0c07881270fee3f7441682d929c352a436a8262a95314dc3cc542b813a0c0c0e195b51fbb1fe440e81e11c53186c669c53726ad096612c81da985301647ee920697df2fbc96c4c138daa552a5f7c2eb2839227eaa687f685230a4409e4823842608ea10bc46d08d60952046c21701190a467048291113e304c6388c2919a62e2cacf88b317422fe436e830510462fdc8dc92cf0c562fbc381878d09b2232a609cc711852334c6098239116638a468f4c13a8761ff44708c130386556c88b95b8a2c703eca4e820896eb08b45ba489f8522512c6148cd3113e2e2cacf88229ae300e49b74cd3865235c244fc29118e250ec3fc881d0fc20274a25830518520ca444f82390c020d4416f94dd22c63384669854128761fcc87593cf2946186c36a942b0d6d458e0e181db22c6078244fcc7128761fe440e809d2952070c44f8e04a53356c4ad44b7582fe48845ba93669ae308b41a88c8385be0b84a0e8b7582624b62148cc711166347c5ba94e11852320c1828ca717660a440e1809d0ff2207444f81e103b635c430d81510c0208e494c86b699072f9411f8b7529c230a4a9794a90c0208e4641559f84724062a70cc2929c147ae190871923d64beaa70c22d203103ce07680f30f8150ae3b686630e061e828b1c61b02a21afca1581be9c53027445995ac990750ec3fb882d0fde0c14078959f04c6054436a81bf0eea01bca704b7597ca2dd4a1d87f7105a0c1470386dd01e2098c11f8d609877169c8b14c2985960afc7148b7591662dd461d8c2919060bfcad480f1047e1b74acc4e299166347cade8be49aef35dc714823f0dba56fe0788262ab7b50ec3fe88e1222e381aaddc52d2b2a388aadcc8b3174230a4a198d2eab6f16940fc55b581e2049aa4ac453292956ceab98519237556c63fe88e1222d56be2968cdd2b2b565488b55ad81e23c0445c8f648fb30dcc2d941c78fb2071a9d2d3a5222956ae37986e528b956a62969306a2570c1c29687f521da44aaad3c23f11ce23a441588330f8e098c14981150ea9569601b80f8ab474c1c3fb87fd105a238412f879102a2186c0fb55a1aa2644b49a9512ba57a44ac3c8559f860250ec07887f7105a097aa78c23129e154be0e1830528760c7c3bb952eab3b0becaa3d5470675) (ReplayFast.packedGroup 6 0x15a2b28c30d0f2d43ce29784e121e5593e187815f285d593629685532296225a92ad3ab0cae1e1492a48d5847e2352b25c8cb29a9585e3789616ac931a6c3e4888eac8f19245d04e3d97424b3c31e8e3cac8b13742ad5641ac820cfab21c30d29755906ae88846ac7f0ce4aeb563d8b9a0e1ab1dd1ab2a9158e62938ad48f3b193c37c879cac6f0bd419f56358a7a13442ab56338646501a5bac2bf16e9545e11b9516aa2b14aca8a560d85f25832ad6c3132b5951360e8944ca9171494a4553db805e4f6a9cec2ff2739202e02c880a8ecb17c43b253e38a4a4f8a931c2f924c558c639684c6a63b14fc98e8556ac3f12ecb0f562f9d760ea476c562d89ba134c63e562b860a1e3ab14c5250a4e25b2b13c30302595836181960cac4b50046195263a4c604b2b11d12d268d43a698992bd05d643a2b10cc8f2a262df2b0fc06b0719587600780050155586e26e84db1b9905ae37a816b0b6557f6afd8ebb2bfa3b62b0cc5190a1e1252b0bc3110f394c7698e8888ac2b14fc99c56138ab658468d58342abff0524aff560f863a467ab06c307189d2cee26d8b3aa44f11b49134b3b89ba2ceab05c079023d58261d89074ac0f192cac14437922a10dc488560586c216142bd873f098d580e989888aac030be409655fbabf641f41cc9092abff05340fb55fd872e3b1aafdc3a5076241b2afcc2fb2a9157de9c48b1c82cb059402282849b3f1c2c38c8d9e96672f1c6c8809f166557d618e932aabe7452c3c755f18e162ec2af7d3891599501e29f9406abdb063426355e38292578aaf5c37700161622913c24b244d4ef62b693bcab1b563405655e98a4a149c2918bdeabcf14942918b48a5fb137426984db1b81120624092fca8f30c3ca3c55e58fea04b2626cd8d189a50045e155e3829606d2af0c7f52801577e84590a3074a3b3aaeec037050d576e1988731234d09c6a2c87b484cf09c4133527d8f02092493e55d985d60b8414355d78a9e04f2aeac09f16d5574e29285231b1d4cae17d932a9fab3c240ec8fd4aba321ac2ad55cf89ba1d5a7b2d0151d4a04647b255cd89b601e422283ba8f971f2c1a15475801e51d2ae5c5850af61d0aac9c6e52b25550621c9540ab9355f4a0055c7863a5716872931a974314dc5d04699814618b434c55bdab7a04e29e9c53723661e62978c3070fea43b495e93d3012a4bc2a4cc6d529310a6617882990435570e15f82c504a94886161817f24424b62ae0c5ab02dd56f607082f0ab771d8c81f55b98d2a40daad8c33728964dac08840e1854e03829d2c319274956be01a91e2916f001c45b5473a21651cc28f55ad8ca21bb43cb40e181c2569e3678254ab4714dc24855a1a1ca4bea97fd2ff0ead567e29693beaa4f027ca9393f8ab2f152c90c5595861a337e1928cdeab130c345c5556f9e7e55761028feeaab70b3480c555985ea098aa61c24f2985553e9e081b8aa6b1c7ca9a554d8daa1daaa9dc71f0e524ceaa9ac729275d35de2b68d76aa5f137c09054f383860bf43f354e18ada16aca0554d38af212daa61c2c3283952660738262a27f13ac89f41dd90361f9c12d81dca92306c480c53fb86264fea9dfd445260d4ece4ca93a305294a0e0b09282a7630c4c178536985860aba9a5c16303f1080e29a8431040610ba98bc1f50c1a16ac32b466b8cd6177c34e4bfb811e0ff2454c3370f0244845fd91508a07005c00880c481db03b409e420386d6117a076c20301da22cc281822903920cac185878121f2448417888a90392530405a92cf0cfa1b3c2c482551102058c00b8009015a07d2281c503040603b429b830b06561e04890935717f718fca914503840603b45fd850317c9106e29a851f08361262978c61b03f1337618f92f08a0722cc68f8e09061608cc705852d0eee33741198502a2831364a484d73a2824c1a66ec1c125320bfc0918cdd1ae64c1c18f823f0ff5140e195830b0f0203c4281530f860e5682981c03d01f14a0e05481f48a070bc411e85029c170cac69746d18da211c412a42038406382a8f5c31d1c09469e12882ae9bd3089c0bf832d226d355618e956e9993553c0da4203840604f2471ced71f02044c7dd42538f06094c17848a98b0a007c12a47a3802e0024056420397ca22cc68f80ed04061e8c185832703921dfc17890f9199208f41138d2f05fe22a46f495b51aaa1c2c04a832101e24c1c0fa84f702a21e94471825e915303b410187a306160c9c0e4877f05e2338487c8cc9047a089c69788a89ba7192c8b148a98fee20b43fc88690fe643ac18582ff1ac222a46e9809f01e2469c12f861b02a254a28d3c3211ba6381c295870b081e14043d251638a6e454287cc30b044e33023d1c8b31a3e0c2c19382271a5e1e8c7044fdd85ea5522715c7090ea9389617c94be9c47180c35b4c13a1f2225c0738c129c0b498c9834deb8292052c0db4d778ade1a2a101c2030279337e1608350971714dc9df420381da080c66f8b8b1c1535d636a879697172e2c670c64b19a52e2e34388a908ba2e2c8584cdf81da332618593fa97fb058405481f897f703b45fcc30b176708cc6604b8b999219b470242039166080c68f48d5820647aa3d1c52d2b2a381a281c2ff0a5a568a101c0ed04660ca4185835119820b2c670820317f62e2c5fe8bb317f255743bb83010dba08fcad387a509ee)) (q (ReplayFast.packedGroup 6 0x1d7e3af885506ba39ac1ca8e608ebf0d741af835b06c21d7c492c5650ac2147a42ac35d06b6514421a875f06b6157c2b18e5f22151e4e53d835d06b61e4c42a84cf0ebd215653d835d14b221541d5839313b63b3242aca590f2621543c98a7b07220054492923f14b62aa61cc8ed694b71e4c1ae909093270ec4a7249258f2629ec18385810af615cc1ae858514b624943fe88e127aa4d1c9a9861b080e264c5548f1b046a0e641cb81f91d0206ac79249258f26296c183892490ab0d6c2ad888b0fea43b4b5494fb257a225c9ea802b012a166430d842d06d221543e1802d1fc656a44e6815f131250ec48a4a598f260d6c83d835d06b641cc53d839106b60e7cb5e8ec28f2729649e687932d6a2ab27bad6a729f53a56124830f2669296653d89db87225af23c9d3cd13b61e4c53d835d003e00341ad825701f23a547be83991ee9276e9e68a590dee03c44ed4a5981ce16042bd8573003e0054006858506b60d8400d84990a6a296407889db05920a140af89932c47588ca0053cd886a0d6cb60969f27995b0e18582331c154f362ad84cf27995b0653d839108b15afe9779512ad7b00540068080ad77222c2ad47e7828a051c3f352ab84564aaab39c3092ce51026296840927a91a5e3e48696ad73159c2af85631cca442ab5bc54722155ad694c8792ad470c24a3ec24905724c4a9e6c35b06c24584b5293cc94f7154453d96a3150129ee2a88a3909da2a022a8c551147214b453d947d14a60d6cb4fc88b0fea43b4a7d92bd112e4f5407380952d3b1b54b4f547da8fa5a7444596a98fea43b495e840727a95a762a88a390a5a29ee2ad855914f65ab2b02d605154d29ee29d8a7aa5df027c97753cd8a6a563a53dc35d06c214f429f8a7b152a13ac9e6547d86b61544a28904b027a0d3c8115451a8a21594a3e545186b641ea9d6c0e729f5154651c94510aa24eb4278969d086a296ab4ec551275a5a7418384ed2d52237c86e8925a7f22492b54c52d10961e4ab4ec4ed15594eb62a884cf0a5a5a74b58888b27595a762a8852d2d52222cb4e56a9886a43b49ea835b0fea4af404a861b085a294ab4ec4cf275b138c9d6545189da154252dca5b0a6a5a729d6d6b50aad15462a8835b0f0e15cc00f800d0b0a4eb4b51892511661c0407c8496a75b10d41ad835d0c0a0f9a3c9c9251166276a2a8c35b0aa25aa43c94551886a0d6c1ae83e90a761544b5a93ad01f601bc1ad811f28a21fb2b02d3ad06ba043cb0256b58a7a29eab59c4dd09a62a6ab58c3072d5f1fd487694db25791e4e2968557086a0d6c1ae83e70f265aac2ff96ad89ba2a2ab55ca53087a2a12b54c88b28a31fd4876945129f55a9e89693d4ad470d6c1b0852f2d46124cb52c6d501ce5292b51c35b06c2597ab50c7810a8a442ab4fc61b2afd5a761af835b271a10ac30d9545812a52c2a3ec35b1cbe1584885479386be0d6c1b085350922551421586d50c3602543c947d388a651f21b2c5d10d4a48d2025c3b70b2200a41b287d300955a6e2b685770cb5012e02580cb076e01ea2f3c5930bcd5a66182862b0a4a1e42b4bc49326421252b4ac729098d5a162508e4ca2230c1c88893d4a3230af48c85679842659e2219c20108655a068b49680a43b487489e9684ad27100c529405380a644bab48c5ff28f95a3e3c187810bb20a8439f568d9cde1d2c73a4c29828630a2b45c6090d1e18d2b44c1430d820a3c2b5881502f95a063c287810ba65a04355868089731e0c3c0876309715a1e3c187812a6d12e62eb84b90e795a163a891bead0739640d08e54ad031e1417782e90f02174c965821b0d1559fe3c187810e7a1cfc24e828b194d02fe02680c7017d59f63848e76a207291438589f2994f440c8eb4a118f0a1e0c1ae8ca68b1b163434785e4940f397c1cc8e3893ff28444ff8709140d59ee45f8810897712ec96b56798f0a1e042e9868aacef115405886ab1e1959d62d690f2ace70b1ca785671887a18a49f1566facde2d6c3188b44acdf18b43158b48acd717242ea81b8acd316ec2f4475b8eb647d2b30c66d233d4d0632686baa5030c1431593e2a4030c2c8954271865a09c287dc3110a664d0245cc32b0f611f5e18790fb295a1a123e8c7d10fae3b32261c4c326111d7e3af909120e60e9c84b47d7a0e60ebc84b47d18fa23b7c1cc90828fa30e541d18ec28ebf1d7c841839321511d7e1bc839b2cd106663b0875f20be066415583910746414492888b883331d840cc82aba9223ad20ccc75f0ec2417c0cc88b8817f020c10280be83331f5c3b0819920a20f1492841998ec206641558ff083331d840cc901885571f5c3b082ab25021f42155c04f02623d0480c82ab20ae032c90081a51fb14806013807a855722741558f108faf1d843eb90189173045c7d547d78ec2412c3af905f0eb6419cb358eb5240221543e187d7005259842cc81a503323f6409293db02b63fc40ea8f6f04ae013403d81171f5622e409894caacdb04647b7566b8ec252428ebc5c723ad59863b0904b0ebe417c2e583912cc159a683d839521210576019815ca6bb0c742a0935d2bf1599e3fa94faaccb14d42185663863a15049af5115867a20fc4178103222959861ca83af1d6a49cc828565f8a5e1242b2ec5190a1e1242b2dc52f092259662898568acaf14d4248565588be415ab29c5312446) (q (ReplayFast.packedGroup 6 0x38ec54286ab14c215444d28ac48aa3154471d8a852da610d429f855911161fd44a08a6712d22aeca008dd3133925063318e3b086a270454286ab0d465b4c8cf853f0ab2222487587a1110a1c0c44587f506420c8c1ae800d06c2006c70580ad228a2504a0f894512ba152c08784cc9383154471d8a85086a298433189c1140d2696539800d0036374c0598975134a028c7864a0794ce28a44f48ac093832a1421a8e3b14c2198c26e855b11161fd44e08a071ba65b4c4a093072c1e25d24e0ca2f138214fca0f894894b314fc3d04551950a1a8c2a88ba1140f2a1421a8e3b14c2198cb74960f152927a6291960e8aa338ecb7996e9150a1a9c21a8a610cc627a42678e8109a615444b68e3b2dd22a14353843514c2198c562853f233e15641678889111643ac87687a10f1e1c0caa64551803e00341ad83610aa203e4562919f1542124c190850b14b228324f4d6f3086a281c4ec879313d1281e71d96f3150a1aac5308663140d5be6190919e940f5ba421a89751292281c8cf830b0642337c4a256f3950a5b863518ba093b327649ce5605950a29842c0857b0d1554b62a784589c772a1471d89cc93433b0c4d08eccaa33438cafc4a85ade62a04a8c8a852c0a5464b7084cf2de62a04a9685352a5a14dc50356f3aa325be4b7049a1872e3b8a4ccc999156626843168a6aad432a0429796a0accb0d7c1ad9664ad7300341af835b003602ac2185429846650a2b02d6e12d7254642c0857b0d0a581400d800d015a04f40e483350f0216042b9801f0b0a0c2c11481fb05e2195cae196f2adf3158ca965649ac92156aaf2d5e511152a9e4ff870b0e1e2a9a8ecd68303ed281e50391d882ef59a48e98176adef41ec848839721594de69bc9376ad77039c04a812889030d7c1ad836108f21204b5d56f1a6fe5002b70d6f12c0b5b84a8c4f1b94b62a0429f853d1e365812a27d44f11151a661818698ade3296c22e96f0958b2b143c98974adeb5a0c17782e3045207dab78ca5b15020d741ad96f107d20f9c0d989b920ad5bce1868350ade3276c51c51d184524742b77d5d72b122732b76c2fb26a55b7629396e4ad570c24b6e442986be0d6c21a84292d552a1653089b9950a112448e493d927a1e4c4dc56e786ba0d6cb73937b072e5bae1d28eb8adcf0d741ad906b13264232af0c931270a26828fdd5e11115374e1898dd29c774fec71d511b86264542530d63f14c12aee4b48793157527364ab8793152125ee19b936a928327344bd94011281382e49e939d135129865308239143d2986aeb8573002a003400d8e0b06160c240b796e7223603148fd944b14c147ee30192cf23f61092530ce0b061a5bac4ed8a60add7153cb7391b909e9446e15f867b02fe446ab73ce0b061200342b9830b02de0b84195857b2dce0b2c300940b26ca19ec09b8220adcf00542bd95cb0cf6459c70583090ae60c2c006816f0696005400681b7036a5b2e30180809c17382ca988cc12b9619ec16296e7002a006c06296caadd314942918a6aab970cac8d487af0a92572ab65c5730b0a1c041ad96cb259e1094ae584bd092d5b9e29b952cadcb1554b71d14d27395b8629a952cadbf14d424c56dd858e0d42b6dc00d06be0d6c00d80ab2db314d421556d7adae294a792c2b91e495b5e21f891cadab03c408e56d38a4e148c4a8552d8f0254b2b68c6b308bd5b3e189864b0f2d55f6abe943aad9b2104a0a54258c965092b65c01f001a03e2ae2c31d2b894a5615c9294ab1f0c24ac756c98a724b0ab63c31105055b161ad83610dfa5aee29b8498ab8b0bd4ae2567da8064a92889d113025558ee83d84071e51563e12482b9050547664a8896d0b0215cc006835b003602cc32f8939268e18c446f90891e6a21ac201855a9e330bec4ca4a4584920ae451ec3250559281e3c98a6b0b0215cc006835b003602cc32f89a10146500478c8f350fea1004b5d49f38592057c14249e3a80227668a6855a9297252c51980a313052716b1d94128b330c8c98e426f84de442a14fc31d280d09beac789f306b6397cb418e4f0066166417182ed04de095c140829f07224aa494e429f8efe29841ae8e6106b6397c1cb8a07036639ba137c26f053e138cb6389c4853f1e044f689e30af6161439e967d13b109beb418e4f06b6397c2cc835d1cc21e042bd801f002a161472c8a3d0722138c94e873d109a39dc8e4826f1c9a044414f91d91ca128f63bf96c714921b7452249f38f0213c427296c52d8e293451e89c51cb2235416189f2ad8f0d74730835b002a00340408a06ad8b5a0c17182ed05920a02b60c35f06c239d428f56b78d5602d2b5ac43f0ab15aa607d8113027202dc06756a7a33a154ab4fc96d261a24e28f5c2ff23d529ee299877f2d6d296e53d8a5b14f614cc93f56318a6657ee2a28568ab4708a48a24a7b93b62a4453d895694b71dfc52d4a6194921e4c4a54999ab4629843188998ab4718a43158988a3a30c9c8e84e8186b63a041ca83a1210d3a061ae835b20e60eb484d49db93b63a02a72d5d111bd5146afd83a307720ebc83753cd8a92147a99ac39507423af278dc6ef1e353c9618495309e370d6c1b095a29d030d6c1ae87d0955b0eb47644a5b86be0d844924a5986ba0d84b1848558a624e323c9ca7b0f261d7e42a835d06be0d843af96b90abe158c1c98e610a3d) (ReplayFast.packedGroup 6 0x576ca2e4793863a50523afc2f9132900360068a810ebe28e40068a8109da296a357c4492c25157e293941323560d6a006c54f001a04f22a8d14d282512062a287ac86b70be4aa440b386621eca006c91d0aa2003400dc54d23510036006835b027626e4540400d801a006c56095891589006e006801b0902157c9fd8abb120602ca2afc35b0036258c3c993fb15651206006835b09022ac44b1835b0f2656245594481801a12042af866d136a5624059455f86b604ec2a8845d216112064818a8a86bb0c8c89340b382762a042249629158a007c49e400d82762a041ad835d001a26e44e6877f02762a04059801b152a255c26e85272dca58cc9c489d51366215c4fd43618caa560a1aec5510169005619286ae801b04ec540800d002a1544381946106521d241ae8361128a15ec2af87d30a96131c3bf84808af70ae48c7401580360c2c2bd80151766459a4a2c13b1502251422496451112222c87587f512ba382c4a5895112e925764d489ed12a314fc999494b89ba27624a2c13b15020d6c4b18ab713be24e629f941e801b1c0c3a4855128c2006c0e48551082208a4193830b02762a046f487d3001a1dfc17845858892007e1919660801b007c006858504aa443ca01865523c524c679f955d208924461938229226d240e00d88fb861634c21adc35b139923d629f96b491635a9c97a47d3957658a456284dd271225143c98a0c86b7374c00d40af8472330200dc95702762a0405785270036222c3fa939d06b6240c47d83030256039cb62435b82762a04293801b11161fd49be898e803704ec54080af003610d42a885590ab614ec26791a91e3502be00d843502762a040578a910f2624e44b1969911be21acb2296ef157502be09d8a8114c2561400d8435158a14fc1ad893912da14942ac888b21da02bc9a3861b2cca2542357c2b92571160611c82cb268515ce1168cc08ac7554c44544b58bfe1dca21bc4d1270510a61868d2e86bf212c268930a86b7149c3c9937f2bc102be3fa90ed015e57844b6426f8a4a4c2cb4c40b38a7e2a52057c79127aa0c1449c401badb604ec5408563086e0d6c458801b20f20d7484780af0ac615442bd8585016606cc16582bf1da6572c39f8399149a440c86740b39162415400dc5810ae6003432f801b01661e6c0b7401b827616042b9865b0cbe02bc30085630036276c137801f001a0d7c0d982c509ea03e429b84b511c502ce2c085730cb615ec32f830d015e1abc6608563002a1f4c8b396bd0369006e006801b0166252c79440af8b0215cc05784290cb502be458856306ba0d6c847907921560e5c5198983001a006c0578f27122122c62b185510c3622c435a896911e922c630d855111621aec2b1857b0ae62664303830d134922c630d81a511623f8a47ac983146618b452048b1801a0d6c00d90af016658ec4988f288ac716042b988b10cb6158c66988f4922b0c9c8a448f58b0215cc32d8999215d22c63018429847210a23e9c2310aa216042b986bb29e20c3432f456382765b5c54044298aa21af2137c13b150216042b9877f04de276c2b184290fa6197c45888f5140e399a47ac7d312b922c62c0877f0ae6197c21b8983149228cc3188e628fa7158c47a44298a221dfc2c085730cb24e3421445638efe158c2c085730cb21444b5c813b08ba158e13789db1472158c137877f0b0215cc3e9865f122a39c22b1c5631162067472c48b184de276c2a8835d1c8e398473988b11ca1158e288877f0b0215cc2b186591ce25ae44cc45638ac609bc28b813b15020d741b086b30bfe04c426496b31ca5158e21a826f13b61dfc3c08983149229342b186b31ca9158e09d8a810a7e4a04520426f8a2e158c21a84cf0a221dfc3c0813b15022a54548898f0a7e14942a9888b21da58ac36a826e91eb0d6c28888f48ac714441ad835f0ac626224e0c7c50f2126263bf85810ae600341ad801b0cbe02bc4ae8e5b1cc65a4c721495d8efe2452498c1d9131124565488a530c62263a214c5810efe15cc32f851108522664731490b85de476242ac39d076e3ada2afcaa713fe2b0438c8a9a84df09bcb6045518aa22a042af8531150a115442a864d06b623d61af8563ab0a10aa2afc93112ba23d449889150aa22a0452d8a850b0215cc006801b0ac6157c05689c10cbe442c48580a32769242e1ad890b1c86100471f48f5926224542a88a8114b62a14006801b0ac6157c05688f513d2270611b89c093d325b42c085730cbe24e431880a11c86442a48ac91513d22544296893114d527a648a85290a5624c44b64915922a287a4e0d10b05c60bbcb4181f492bb25443c98a6a922b24544ae8931158925762a896a09263154453d8a80922b1544540891511ea1e4c53d8930922b255c4a487931229252618e9262922b15445408a85122a2544535809d261a262248ac55115022a1404f80a12d3d242e52d856714b639042b1855f221515463318e3b12ba2704b69960f0cc638ec4ae89c10aa2242cb698a19129214fc8cf8559059e513a485c91513d2242a2a8d605138215445428231206d281e26796912d59270648e8e3b087e294a21bc437087e111451949a5859653ba4ced07b155242424b4d6bd2dcd25765428a61152915465428a61152a154471d96d3086a198cb078a1e8aa3154454286ab2aed250618492948aa3))))) (q (q (q (ReplayFast.packedGroup 6 0x287e17a852d1c09286629985430ad22e8437790f3127a4c5402293c4941b1fd487694fb220a1e3a503c3110f3127fe2a285330f6212e43d949fb8dba592a0f4c1e903e20bc24f6c5cb0c0e1d840da49e981da248a4efc7990a161ec489082a893b70e74225886f225d275601483ab009a4eda4e6d44526f912e62e891510c1a12e2393c727283127060789445024d26e60339176936b18342e9848893672e2c5d082df05ba46843d786770dd526a687b8f18934b150c93349998e8649f439e400d801a38f2138c00d04e1263e00695ea93130034a3c4983801a52224bac00d27a525b6006959292c70034ab3495d801a54d24abc00d2a752336006945c91870034ad548c1801a5232453c00d290d2266006928c90b7003489d4813801a50c2405c00d28b1200e006933c855300341544769801a4cea3b2c00d28451c8600687208e0f00349cc46eb801a4e2a32fc00d272d17a600693ae8bcf003437545c3801a4c7a2c6c00d0ec9162600688c28a2f00348ef4511801a46ca27dc00d09f512e600691a4891300342c44021801a0082241c6070d6606d2227d1730aee0ff2029c39d089e014a215c2bd231d10062e38059102650142f343898a4a14fca038557059e57ca1bfc5250a7e27021bdc37b06fe308c3148c2a86ff18c43158d1486f73464617862d1a6905ee296926281b7380c663866d1bf9018e2e5873c8097012c4ae8e6e8097012c73096831c9e164c1c48e6b0742018c73b849f0e9e0dea031c17b1ce6012c73083891cd60e8472c878100c65a3c728967f0ada036c3a0828b05465a1465340db809639840bd8e73071239ac1d096831c9e39542dc8e59093a475c0d68401004e38e2031c3a10b725a0c72785930e921d742f48e75114a228c40091c927b649649238e4b1c9a391c06d82a300c6202c0888e51093a066c9e38e3882f7012c73083891cd60e842dc8e590f06145c3c0851b02f639442ea837f11820a840cd875d0e8e38e473a849d278e487c44d437f801a1e140258e61071239ac0bd8e510baa052c1d085dd0a2e146c73b84c7093e1d3c6e095930ed505ee1d096831c9e164c02c817b1cee4f0c90f85c282f70164b418e4f074216e42c985d12cfe1d24b34817b11460a2c8e4837e87130e244b18e38871339641c487632d1e39440258e610b725a0c7278593004e0e94b3f856d0ba239cc9328e6508024acc9e34401ad06393c3c2877f10b2216c40088a71122179c0ea868d0d1e19647384389809639844b18e39074a5a0c72780271cee16e42c985dd06aa05043bf87810712394424191ff0bce5a34215868d051610049158ca71ce2203440a87090e0a20042b58dcf0c462242241c3a5009e120a215c04b1cc20e94b418e4f004e16e42c98781085612e43878489278e472c8e344b9994e1c246a7448983aa1774b468749074a5a0c72780270b72164c1aa81410efe1c3c38393c710b2216c4008899114e056c31185e704ae39c43468c3a88571dfc3c08dcf0e163532200d6831c9e1e143bf957103aa12140928e5e871325d472c404b9cb22334735804b071239bc90784871c9a392c0d981131c710e2672c8401071239941db896c871339644668e6b00965a0c72785930712392c2158801114a200c45784b91cee5a0473985110842122472245118b6e5a0c72785930bba1e143bf84852d1a17942c6868d24f239c2244d6831c9e164c1ff841f1ce20764b45442bad06393c01787830efe056c9ed82571cea1da48f94401919a39ac02584b91cee5a0c7278485090e39d472593f323024f6a1c4c04b119a121c735404b919a39ac25c8e771cb2397c4c189631c72012c4ab8e6f08020e2472644018226392cb418e4f0b3a122473a929d227a4fca025ce551cca258c71c8983085639144b18e3913065a0c7278e5f0b3a00cc25c8e771cb206540d78e511cde171420083ff00964ac472386932cf239ca200c4b91cee39640ca8e510b8a06bc73789831cbe233473587850efe14442008e7103da4ef432f961f0b4e3934b4692328a235a0c727859d00661dfc9f38daf25620754346862b0cba39c2215ce651cbe14742888095019a100c2158b3492c7258c72c49839cbe39644ae8e6f076225b671c8963835a39524aece5912af06bc72a48cd897239dc28b82e905da146c26789571cbe257472684cb094616c472882b7051e352c1d683af1cde233471c495d92ae12e473b895d22f639ba4aed6831c9e397c2db874f075a46fc9fb88a492af12e44ae85db0b9a39bc4ab8963077238e44b4c03b2389258e25c895d0bb617344b489579cee39bc3a78e51099e145c17482ed0a36393426582b709460a3c6b6811512ae1daa4aec4cf097239dcb418e4f0a2e146c4ae8e6f0b26258c9e188a30d1225b472684cb242616c4728496d897225744b1896992d225b471c4975832a39524b6d6831c9e39dc737859327862294400802702b6095c08c93c91c9525a6035924a92c712e473b895d1cde1d3c2db8e5907720ecc71c8e6500c249bc9e092091ce639c4723858d0336228c7288689040a01440bc495d8f0a1e0c2d191db22e512e62eb84b924e638e225cd2511c9a396425c81171cd5255e2478e4a86ff17443c1878122521d1c24e837f0742066473749458ada1cf249ec46909c2124248ec00d03f607dc043917092073f6c7f147d3801a) (ReplayFast.packedGroup 6 0x1ea43318205044a26da496c09d1259247e18e82f90a5a247a146c13f127e0b2414648f1863a23c24c8c3192af923c617c814f029214b4aa394d714910a3600e8013027e24fc478811112a60be40a48e3b061e0a3454e89fd154614b418c891faa8e3654524428d85f2052c0a4891f1586283c4d187770a5a0c640818fa91f1e3e54146833b024620fc42088350fea075cb13491f863a0be40a4833f107e210487587f525f628244be9111257a07647ec48f182960af44c8413f92a60be409f8a0513d60c7448f88f115722a642a08a2906b64444aa3883f0b2a43ac3d393390c121c54388945e93232794159491f93d60c7448f8a611539247e4f5831d05f2053c0a4852d14ce551c52486d50dba039c4eb8287061e26444e6891e93d7161c2be873d15862af4296814d02923d744d18f770fea43b495e93d51096025430d8e4913d53dde17c814b029e210419f8317055e4a6415d89ea9ebb14b453bc9cd126528164a982f9029e05245028ac3141e2af418c875f2a8e210436a86dd0fea27aca7d80e7050e0c3c4d1943b1265281618e835b107e43ac502931b14ed281654c92fb14093bde2a294169d1b15149b24e49861e07f254dc54724b525de17d94530f1d248e8a59634920b13749c448fd89b21c3c3aa48f79dbe3f040898f8687a723f46f583d30696241c47b8923057624144798e8d0dfa24b2491cdeb11e6002c47f801d01f203c47b448fd9bd60f4c1a5857d00160534009801d00323f6c82a9105222a25dc49180ab11e623fc07882cd01f20cbc724831d063624cc47e910b15664b6448f915d0cf604c454d84ed1eed392609188f702920cec77b8f5d1c923d9c41f81d725e544566f5905507a60aec47b88f3120a3a343cd892c9d1b0c640a491110a5a3a34931510b865e052c0a7810f27bd44161a595d69d0f14e474351038a8613842b4508f81ce43ca82acdeb0696241a80ac2051fd925de17a82f712ed404e875900f8a7e1e9a7edc3d3059224fc7ed4feb813a049a7edc34b02793f4e22a86be9eef15f42ba814b0016004c0a480810c0e06e27b9c781066e44827b8c01300324b3c15194969bd7262c005801901563c34557c09d12a525ae17b809d13810f4e4b58f712bc637ac0a5800b002605240408f770c060f741e983e312523dcc5574f77abc637ac0a5800b0026052404083e507ba0f4c80790111fa63fac80a859d0b8e016426c91af25393dce80790111fa63faca7390129ee3578c00580132499233e19f88cf0ead0d2e194834a9e4f11d42134f1b88a651aa1a5ce55029a053c1a5830d05e10d2e1a5898a9cdf1e9c348855886970d2c7378f0d02923a360ec8fd69cdf002c00c80aa8cb30ea4958434ba242410c32c834b2bc519661a585830aea196400580132d9637aa731c14d029e0c2c1784e438caa0c4caff4cc986520c348904a3d8616002c0a68149003208dca7c95fe93cb052c009801d029e54f408849bbab160b5c19e493f827624fa4b5c14b0016004c0a48cc91bd5250e0a5814f147924fe7378943137a390c4f282fb0a5e398c49f89bb0632290496249439cde390c005801d1d1a0bd473180f912f614bcaa586d5128625c4561959b141d250e297954b0daa0bd42748543128625ac50480f1047e098c4158e3d90820d6a4a1c31d08d20bd42be80131452250c19f823f108243b4a6a84f70a5238f44a6957322e53a3e2be801308ae45ca746ce6f08d214bc7218a2b060213a4005801d1cc603e44a389ef092a03c411f86d52b3253ea740c71921e939be7218e6f151939d604081b89cdf39d47408959128e0c040a5814f1d1a25c418e85412c6e235441f894321d60cbc73787a49d1b512c96789430e060c6488a4e819cea567c50d4e7780260064a0680c49ceb00740098019137a275c73a81111376040c73b89eb084a02d494f8fa09cef1c649ae4e758296053c197944b13d64d74737c70326d1399697888e69cc7052c0a7832f021e1cb415b4771858618143b84e618a5e13bc2b44e5f9cbe39847bb83ab1ee139861cc839f1ee5397e7478e8d07263a42721c4ef1c8524de49b80a11299390e00e800b01f2390a729c4510ad1390e72985330aea002c37784951c86125c28983771cb3115c2b44e538a66151c2b48ba10dde107c24b4e4f8016006405593fb2b21390e2c1857517162e84189865a9c8314cca0b84550c924cb271fce592241381617f8e049c7b131c264870301f647a271dc14f02921bdc1404e39845650920bbc5bb02ed29ae53583429c1701e4a974dc192ee03c449b4d6d8e461c743758ba08c3318dc6b687b30a1614548a882e10c3135b616e82e722a2143c30c4d4d9016465a517c735145d352e2e6925688872cdc222844316a1334e0bf918e987711246394bb38142027c5be4ac5acde2bac578862915e92b0616795e4957714946004ab7a66a3ada559c2212ada2302558c00f000a02b2554c89f29f52a9e297836b22aa13b428c849295430c6cae44a9b9eb63e1c2508f7c952b11142ad4a9188c21262545c63114992a162698556950312e43d84a7b8e6a1cbc2444a7389a6503a535d1ab0aad299e18e8a61a636438c1ad4a5ba9ea00248e24a53813a20949c24a4d85f64c9a1dec4a70779292617c911306b529063fa90ed182528e60739666946712549e48490945f15243d64a29863a)) (q (ReplayFast.packedGroup 6 0x28aa0a5c13d069a053a029c053069a3dcc0a5405380a604f20a5c5830afa2abc3418919069e0d241a68943029604c4890899f1ce608144d840539bd61ea4029834f057639160098a2b144a26f494c894680a71ea448c8deb0276004c4a38a2b144a014c94c89bc8f5324643d4893e9c7f4a645124aaf846a246253ec52f155d267e7239120923324644c5c34f1c7d246648c8a1a855b002c00c80ab003a04f41a78349069a0ab489080f91c8a267c72548ff80160074483834f06920d34156912101f223fc0788e4a923324644d8895314fa149c870898a94fb37ac0098a7c9c7f0d241a68e3e9c9f11249404e49861e49f2720c7ef10860d0a71dc6290a520c745264e3988d213842654deb827e24626e0d3f9270a31aa6cac6bd0c1a1afa4c1c7092636136497f416982d2260a6b6c0c3018200844b194c29a5f18041178cd3837a00e40db4cc9849e4d6216dc1c305b5304e036926e958715b41bb45eb8a6e1bbc5d086430c6e1e643b582df0bd647842444abd88d24e9a55cc22b223d232e29286dd1196212a55ac5370b42167c3ca4aaf89da396220ec41d082611d428f47dd8012001408840bf840a02fc3ee920695470c14a2d427384e64e724d9cd6d0dde26ca54ecf6b02263aca54ccf732a452a0629a8f1a83d35a0c0f44a7787464cd24c9c3a9132529be2979102934b13844d24a638616546a2bdc3250af524f6297893c8f3b14e43ce415d8b3a05723adc5a10eb52266173889892170b8c4854a618c8251520eec2fd03b929761838c1285330cb414c4a3985ea4e9251ac59f29c1204e15e881284cf5a0c1334a05847234ba454c31311512266177889893fb152453d87b093eb15244f5c30d0656279654091a893c30cac9b5414f829a053c3c0832b05e1275e3bf93b093ab027ca5849d1aade467a4e4c0952962251a4d7c33505e126b62ce89d4934f14ac931434b9cc60d2a4c3c23f2ab125f629f937e92b30c4c71c435d8a7e0d7249dc31d1c4904fe09f893b0279253617f93f8926f14cc2b449338e123ce23e8c62d25c104fe09d8a1b1c9e24cc98687d11e22253409f8936929b14cc324845512b239023e8c9331c9e14cc3e88567129a19244acc42d090a1e524a6c7d10ace24cc4be930d1bd608bc1a188410fea14cc3cd8339059a3dc44ac894d130e25ac4e44959867252e488189588fa3151c0058e4f12664c346f581ad0a6615d472085691d1e115c1bb87d11469268e188944292e3436ca5c493392660c4c1888953131625ac4e849339c9e05340a4893303ea0f4a499c5830afa3dcc0a6877f029e0bc41998683026a25c4727833912fa14cc0d689331e6e3d4c0638eea92e30ce44be85330efe160c2be814d029e25c47b982f106661a0c80c893320c925c6727800b003a0c4c18880f91ede3c445578dc092cb5114a5c4959928e25944b8941b12b1267e04e8dc093370be44e0498f944626b43368a2c92fb43ec49f493b8efe3322499c2dd062e0ccc1979151047624cc32a82f9068220fc42090eb0fea52e44d78a5d14c627d4a8e8a6e926724ec4af866d12e124a617c852b0255052e0a5830b06923944890491f81e22aa2478c053055a0c244c047a9861e0af471d42738fea222c539401380261384009895304e62a3449988f10296053c0a4891f055a1ea416e82af0e723d744d147a98292247c3d4897d141e588c4db89f51dee280a3d4c2f9063226543d4954691e323c44948012926723c40098575001600742c3898f151a09cc0298952925315d4005801d0b0e263a478ca8d12a624fc1398e3b061e0b74009814926d623c448f89a291e3254c0098273127e38ec16e830f127e150c0a4936b123e23c4a0b8ab5286624ca392c10f2b2d09ce4a98013151a1c9418b82730a8611a426587b106320c740878a0e8e4b0be419f954710821b543fa908f29f51aae36a908e84e7004c4a98929127e0af4392875d151a150c13994170d5523c65379623134509ce296814d029209cc55a8a0f136e0c644d18a4d24c60c3c30d929a84e723c413990f29253004c2ba800b003a161c494898f8e0203e48794929931e24a47b9498f8afa161c15d873e925309cc13a90f28d57160c2be85750b0e14bc49e910308ae263a354c1fd0d6207d209fc09d013e261a029c30f0559004e09f8953151a3dcc4948013061e4a644e8401392a604fc546899f12524a640298f730a5a0be419c857d002600742c38149062a0d0c42087f521da53ec3c780e70daa0a141e9823b05761d0c088946104261092029c54f0afa004c2c38e8d259e45743a1899b016a1a34005801300323dc405580c520a23c4480c8f410d521aac83090570192014a4cdcf730a5a052418789a70636498c88880950c36531a494c953027e2a344cf8f730a5a24a44cd830f277e2782494c52d139a24a24dbc72b10fd267e09f899f0a8a4d3c009801d1cee0444212499f827e0cdc2c38339127e1e042ba857d029e262405a8013003a56c4212882307a524b615d8cd28f531b544208a3905090ab60a78149051b0a04b52827e827f04fc49f89530afa052c2c3814f051a1c0c3a382bd1c760b7415687a9158614b449f8e3b061e29dc4d147a9927e38ec18789530292247c54e8541133e05244a9893f123e0c7471d830f05ba052c005814d003224b40558efd282a04c441f8ef321d6) (q (ReplayFast.packedGroup 6 0x2944ab48a3681a7034c09e44bda59e12f4262909692471494491884a920f1124541467b8a6e241a1eec54d12310f6e33d8de887b3284c51f8a312c86291a1e2c3d907860f1c1e28ed887b30f6c76383d91d910f6e1ed83dd2125256e0698a7e929f08a44a0492f81e2397a069c0d313e924ae3819596924f0d4c1ab96be90fb0fe409f46ab83760d3c0dc4405aa0e181a1ddd0ed0fea53ec355889681a7280451b80d31402246c26f80790776034c48d8079080a2944500835306aa138453c887d15264b3c98490731d9a244e1ba95548817150c71c40d381a613bc54440d381a610142a3840b282e2992205c547080a505c4a7840b14ae25ec5388913124229a2489c52f08d243ec423ca190dde28ca205c4050a8e505c4898a01146201e426b83bb86a60d5420540d392362a0c5008927108e24ac18e8a3712aa27e403c82f9068221143f0885f01a60eec05b84d70e8a29e2495ca8915261c9c4fc484792560c64500835906aa28dc5448a9312aa25ec17c92cf14f20cec38184d70206211a495ca01124e101451b8a8914a22554298807921aa20fc420884521d61fd487687e125f6035453c809d14ba26349fd8a8e924f111c51b49218a5a280a487c38722ee15b4002837691f30ddc49e4481870e4c2424045138a5e15a428986ef1742596c96d849490db14ac702440b9dbe420c8e19096880b14bc2028547123615a421a8a228813175c9044405880a102c4b9840b080a2804525886d1269101629784090a8a1e041ff8a0106a60d5405a88f90ce641cc2b384752122147c1fe808b000e3c848778405213923e63ea92ce881310245008a3f12c2249c436c43b13dd211e42384ae890319dc24043bb86a60d5403c83ba881713bc270840b063a21f44ad8e251241102e5008a43125610ec4f78966881325545088a0110da102c204892f142214ac487892b126a23e45338a49124225fe07389fc921f43ec47cc93523d62402205ca1108162804436c439121d102e19b8409142214ac1a98357125e2304512831312fe21b420580a311f125fe17c87cd0ffa50044ca897e88130d4c1ab8408944b28442958a2494575114a004a25866223041888a24925f28444974a25a77e2402507c335118121f626c8a0e908f21f44234a0192362804228843513ea2944511c9ef12a928763818a1b820628e2507c31d141d284622089ee941f0d641aa85410e124bb498d4a098c361ad215bc24929b9086610c82b693030dac4c086d5290a597430d95452375280e18e82fb14921aacaa34a0189da2a6a4ffc6d50f22186ca4249fd8dfa43ca4fac13b143927be1a98357297214ac97749eb8a62394a4f4c62927a91026314840893cb152c98a49c98612475213fc6eb0271079e0f3827e937b1374b0949b583920b7c12781f7157200fc01049b39366421c1cc909a93670ec41d2907293630924b6349ab92ae45344a648f58a5223d24cfc30b1409263e17a80f1299d262e18393e2930314d4a52889701ce237ca7e919892eb17fc22983f092db089c96c49638a4a4c1497a40538066014a4afc325045a50749b3817f05d61c0cab5821c92bb1934ad149578a4623d248cc32b061a14e448c49538946127c7d1494785ca448a46ec84710d620fc875831d0a7e149473793a88d2f1a5c46e414f8c52053a4a1c449270120167d18fa9093e3e9a12ec25d10091c6e360874d0e352016402815a927f169c307813e8017002c6b645eb801617aa48ec00b1365246600589e4920f002c4f548ff801627d2479c00b13f923c60058d4c919b002c4da48c3801629ea25cc00b0971230600589fe9127002c48e47d380161f4a006c00b001909c6005827090b7002c5084813801651ca405c00b12e9200e005896c8f53002c4b14769801625723b2c00b12ad1c8600588cc8e0f002c46146eb8016230235cc00b10b51a0e00588128cbf002c40545e98016200a154c00b0551179e00587688b87002c3b2458d80161c822c4c00b0e0d161e00586ea8aeb002c32f4511801617a227dc00b0bcd122600585c287a7002c2c6434b801616220a6c00b1125052e00585108293002c27d413f80161222010c00b0041014e964859d2551007602a922c8033186c35c400b8016014c1e9830b1caa0d2c1a394ee801704f40298149029a0f4c005831303ea390cac840138a864572005c05307a604fc51e85750b0e006449f8701002628ac4de814b00a6002c00e895301f203c47b34019827e014c1e9800b029a052400c90e727d2443a09fc013027604fa0a5ca250dba26f209fc907027e251c3418907027e28ac029814d0292052c88790e70c362722341ca2b127e38fc4de458389ba46b22bec6ef2ad10d36051937128010ab69bb9379215a0ec476b414f8a522932029c053045e053c6f58a8c829f053c2be854f00a6160c1a68a2304520ab44af458391fe23ca1a6c14f069a15f40298227045a2604516853f1c9d0d362be8f73069a286a2bed63f029d0d26ad88424829f27a402982271bd6262c0a5c013128e26045118907286628aa029c98b0296014c5578deb029e27bc5078a091356280c8c68013107e28048758950829f04f46f58aaf0296160c2be868300a624640ea85870026263c516814f128e0d2447882c9144a1cfc868414b829624646f5813b1ee60c3c1a4c93f1c89053e48c8deb0466) (ReplayFast.packedGroup 6 0x754292853f0ab2222c87687f5111243ac34687770646467c3d2866f17c6048ca8992bd29f6225c9ea809701d216543608635115a205c233886093e314fc5f1938118dd096e5a689f104b6288251dc449087e377a513c3012ce128865048a17886a112421f844517e2377c6df84f11301282629289d317ea34b4b7189f693a714fc2ac888b0fea282400f89d2941334a49ce8bf084b7096c4f7c329133d274e5c4939d192d096e5a6852504b614ec311c9ef089231ea29dc9d30a7e2fd4a198e1c84b72d344f887490eee380c29f8a09086a10fc2228be302460c1c29d943b29464f3c04e93830fe61fe436a85950c36188c267881d04b632fca428cb484b7034c8758323038620d43d387a503b6051c362867104b6517a29dcc11064614ea504c53f169a14942ac888b0fea2f8ca1d939d184d27c619489f1089228244f38dfc941327c42248a091c3a31ec29f89d2941327c4222843f086a0b1c5048cd91712304465a853f294617fc9c186d5099e1dd2504ca171c0614fc191853b2876528c9c187f30daa133c87592e90edd14ee29f83070a4a318c62b85ff141214ec2ab4a178a4a2fd45e68b730a7e0c8c2ff8305141253a42ab4a099112222c87590ed0f4e1e443318a0893e30ca45f189f113ee284e44587f521da4af4a7d889727aa282e04a80e713ff1b5430d964e93ef14942ac853f1c0527c61848525140a27bc4e994330a7e38724f7cc7f1822007c63d49e7846e5aaa4efc9ff0f1d277689591cc93a7393c5f8938129464f3cb119383086a111436a861b1bbe133ca428dbe9397212c5cf49c3a256222a4dfc249262526d62248dfc92f317fc6d4495b81ce50e24aac87f21ee505249ac5e71369249e18988c0869b18c41a6491b858e1bdc9888350922b0b5ca4f958a851b0c3c0af82490519242618e90e52665241e4208f18920313bca0b40198a4a0dfc00c931c82231f14425406980d2044246ec2c72ac9233629b88a88a77133c4c04509812a186c8c944c58612092415c9602897b0b1448a43d985f64bdc871899486b32374afc4357a3f650821aac23719bd0b962eb82e486a7025493140d381a60f644ad89550a122a3c1a984cf06aa134c26d8aa5149611a41ab8a712ad25a94ab9435786aa0f642848a8f119a24d21aac35312b613744f7435387b22a4c2848a8f1236256c4aa852706b20d5c3bb81232526240429e853b06a60d545288a79097a241c2ad888b111e43b442f88972b9a1b5426244bd8a6a1e04234851f07f60fe4195835306aa4d9425e88f302720dcc062806720e513164ad853d098a29e2480c91b119b25544ad8527087e249a284c95512b6149c091835906ae233448085090cf614ec949490187b22a4a466c3d912b6562441c84dd157d20e62a6867a897312e446684c6906f152416e87b3274223ca348c54908d214dc3bf879522a21be416e88f3273e1eca284c53706a6344c72e84851cd10f664ad853f12aa149c1ac83570ef2048c94984dd1512256c4aa852706b20d5c3bc81230a7e4a4c26d85090ffa4c1c41b888b14e6133c1ec83210d2225544ad85270a121ff4167812d012a04ac07389090a7e0d641ab88371116156421a877902464a4c267883911be5624ad989010da6279ca6d89ca920325544ad85270a121ff4167812d064214fc1ac8357106e222c2ac81230ef220e446f8a0b29b627da348ca3b157a27c21ecc95b12aa149c1ac83570ef2048c29f929309b6242441b888b0ab220e446f88e70f4e0f644808a3f2b121a449ea8a4692030f644e1835906ae256c4aa883711ce14fc3d385270ef2048c28487fd260e222c53989090ab220e446f89010d224f544bc9589153d25e64aa895b0a4e048c1ac83570a121ff498387790a7e4a4c4e184db098a1bdc4e94901952e277452f84b58dee55a21ecc9c306b20d5c4ad8955106e239c29f87a70cc61e9438185270ef2048c94984db0a121ff498389090672222c2ac8435099e20e446f868d137e1b5444b83d9096a17fc48082c70d7a4e1411b897893870d641ab895b12aa20dc473853f0f4a1c0c293877902464a4c26d85090ffa4c1c484883911be222c4ab89c3137e1b5444b89012b12291a480c90906b20d5c4ad8955106e239c29f87a50e06149c3bc81232526133c25a82c71201270e4ad853f12aa0d641ab88371116508454149bf92b62554293835906ae1de4091853f2526136c28487fd260e2424267876f0ed60b1c2ff89c29213256c29f89550a4e0d641ab8837111615643bc8123252614243fe89df14e6137498384db1442289c4df8a130dee55a44848a1693bf256c4aa835906ae20dc71e45f78bee1afa3d6c53702961e52369c6f72b1d14264aa895b0a4e048c1ac83570ef214fc28442e5a2ba0e3c033842485531dfc96192d506221bc4286850b0c8618dc4ef82a905ca1b4c3d686770b0d28f65d084e50bd6190c31b8a378e521c7c09f4a31839e1ea2516c2b92ac9289629b87990f2a0b7c327863d0cbe23c48f087208c3319cc30c4967a8c211a42a689670849288e18d8e24943315046aa4a118a96162409c4a0383fa280617781cd03964b924fec6ef1742450c3b54987a21a261a4fcc5ff0ee61da48db49f58c562a8a4f7ca8909a6278453c498d89c6565a484c43f121125ce33b8a2e92cf565c26684e32595258618c91ac898b)))) (q (q (ReplayFast.packedGroup 6 0x148c5eb46518ca218fc09f4abf85ea2422313c5e10c4e1a7a3a3cda11b3e350a2ecc5d90e8d22be2ca88ae91eb544c8a688f4957b18b434d4ab38c3652d2557c09f1bc122be457923c86bb10fc314835c8fd31fa443a4aa58f7e21d2546c5250ab2452c9a34a718fea43a2528cc7d0e1630e250bcbf32be22fd2505c44527011e263c480a1013e2dca3c4cc63013a2f5a29dc4491bb901a60348e0082d718043b6406980d229945a68c6f068621043fa943b17c501a600c8a650a7629c40348be30a5a4efc50b804b10ae3472034c0190a7629c4532816b141601a452b8be30a5a381468e406994ca006429d8a7102d6282c5a680690cc644c45f194cd1bfa1e2450582fb0682210487688970daa21143e48a1709de2a4c528869c80d3006429d8a7114ca05ac0348a0b863a0c646b74069803214ec5388a65039201a43c4c2fb0682210487687f517c614b495e94fb112e4f54505878880d30bec0348340917f1654383c6e1117e2192034c84121da1fd4199854717c64af4a7d889727aa039c36a80950c3655fc2778375249e11b4375813900d20892233c783232905ae0b587070632357c0e48e49068621048768be30a5a119a383c16b0392089c38382fb0682210419c8be322560c3caad47079c921c1c3c4c2fb0682210487684668e0f14b45f1416b866a151439392cd26c21c7439085fb0ca61c1c18c8bb10a5a4efc677837302d51c1e19a92cd0e3a15149b087210ca617ec746822720862a343c48707208d2a3617d8b4d0682210499586d502c6194c97881f90b6610845464a718a7629945a6801914e208ac7468be30a5a4efc552831d12ca3792552c2fb1c4a0d0468894af108129c629d8a65155e2d345528a71063a38946e84aaf969a0724557852d277e2acc18c834310821fd4a5c8d111c92354a559c52d277e0bec1a08e2510823444187822722552abe17d8bd717e21cac9a94aa597ae2fc471d8bf48a7729945a6853b154a3044a238b88954b2d345f1852d21c231ba551c54512012a7e27b8908915f22bc4314a9b80061ffa29dc53b14c92a5e6d98e0b1bfd14ee6638be30a5a0c6c8c68a4d2656210430d853a9527111c6d94a8f8cbe4b3a29dc6d50fea5804a7d809501ce593c29d4a8d8a62292cafd92cf0ec62fc45e6844720ad034e06996888db3034c36c40f381a603ca3e0c0d30f81000e069800290c7034c431487581a621d22b5c0d30ad5219606988648f73034c3dc47bf81a61efa3ddc0d30f752a260e587a895071c2c6af4a6594ca364a53fc2310616193453181c90d7e06a40fb4a7bac3a48fa53cc5e30ead29d603c950086ab0c2c1aa4a719c3a4c3c6f24a69846e54c2532c13b0031297e199813894af0ccc326830f039208aca1392ab28fe242c05485c3294e2aca525c53108a2292a528c5dd0ed5292e27995fa948701e4aa14a1788a213b44c04a1387ce175ca3849f78ace3b7a4bac56721051f161b584f112e918d618f90f48033006409e453b998e3474141c31b1c0900666fd8e0100320a0ca068a43169a5b0ca068a1317c50a0e00c8e01169a1f14141853b045218d229dc53b0a4a31ec5b98c7f18fa58b4224964525324e244458c272d4630e2141ca17050608a41858be32256222c4fb48dd84522372141c53b0a4a0ca463d8b7318fe1124987853f13ee318c4c5888b0c361fd4876939d257a53ec44b8c27012a039c36a8309058e1b4cabf828318720dd4175824b2df208b43318ab28f8b00647008231169a1f1431a49dd98fa588c6f046358a4a18d47018dff149614fc26e830b13b9292e7018dff18de28b629f89ca8c6b14945fa8bf30a7e137431a9389145a2ec23e2cb4d1c0608c4525843f088a37446d985ff09e21f12525c53f2ce608c4292855911161fd45f19381273a480461347c588a60dac35e867928e1006670087c50031291e1b180790bc60efa4dad14b2c891f163e289b514872f8c5a68dfd1bfe1124b22930f1116374451fc7f521da28d695e94fb112e4f5404a80e70daa186cabf820314430dac27a9618942737f4a198c6e94130b14a1449b58f8a4b3c38189b5141237fc94c8d1c94132fcc5cf88cb89ba232a4dad2cf0a9a46a433b87c506520c244cc89b5046e0b14a9849b58a9a46a4339808d03a61094a3a82391e492666a3f8998902f52b4ade850304a91f161528dfd169a2f8ca1996c318dd188e04a8202854b0ca4a2588a104b61ae42fa854d11721c8c502830b059608e40de940b054a28d401c87750d7e0f84aaa425b8612281200cce01169a096c00c85250a76188c3e28bf51c3a38842249645142628223e2c9b50a7e149429d8623061628242ac888b0f8a13749c48817003e32944f8c2331281205e5f8947d1ad51f1670d801f19ad119e6ff884b1a3900667018467086a10fc2228019102d18d62928bf30c6a13743e2401997c6331c1838237064627c46f08da909ba180c00c49f193e2133c4c092fc93e3034c191830703aa14fc34685252c66155c98e837f111619c433790ed0f1e1654360923d115a29d43dc48178a7e2f8c40b8c631bc2272e26e9382902f14fc63794a3279e4e0c36a861b099e521497e44678a7e14942ac888b0fea43b42338635273a347231ac9cb17e5119e292853f0ab2222c87687f513e2119c5c48cd729f6225c26e938901ce1b54ac78ca488cf) (ReplayFast.packedGroup 6 0xe062fc813e82db171c1c040e59e8207e40b680e484473f6caeb830b198239a42e486a11fb6575c2a782230d4e23cc34581cd2bae0c2c0fb81ab1c7d23ce19586730bf223ca111c90b06161a1c342832b044607341a89463220939a63a28e68a11f1a8c71f4e699fb6575c18594ef211e088c73486a30c1a191c88394d32bae0c2ca778e6906520024ae1825103d639541785107865623ca847d5d70a9e0c2ca908fdb29de441471d94d30616152c19480090272570c086908f2d06058449c4e3b865619cc71d88f2a20b0c2c343845d0a920cac3d88e790f463802111c30b0d0e0cac1a88223034e398a25bd1290ba212da731c1cd292538ee4508e3a9adb00d47314ca7864a119a128cd6d1e7d088e34393dd044506260c4825105e124d611481c90616329a0c0d1d1030231ba128c251031624d279bc18923a10a6e14d8f36a2071e049e64ca39946333287bc59f2b6d142e285922281cb0bac072851699b7152466d50e7811e4dca651ccd12712328a872c46921ce439404050e99bf2253469e50e3a1c62e3a873c03b006e124a872c05d00c24c52871cb9110962dfa86dc733027d33262a58cc8a1a306342644cc9820e145cade851b098d04260848cc89cdf058c7374e43837a390c0da508f837259ac8b34e69834e39a40fc4e63834e479a71dc1630371329ead18e3b03ed1dae18582cb046653ba3b2c4690bfe0c2c66f89e10a960ca40048e630eca1daa004c0170012140c5084a3783960ff23b5c90b0d6e1a2c653856f146d1d9631d876510061daa832d5d706163f6ca7782cb2bad41563c1864112151b462a795d7046e1b4422e8d6b20ad3fbe75a966d20bd3f6e11995d69f7345ec2634e778c8239da7d4d3d50f223e8e1808ba280cb019402d81bc9f2b225c3c58be10c52300a7c7c56d25153dde17581cb2b193dce0af948f221d3dc609895969ecf2ac491f4f5d80b649a26cac6bd1b2a1a2a7a9cf7f1d9e044c7dc4f4183f616ac0fa46d1869e575a28dc51b0da20bc2237c46f0da23cdea56813e946f28dcad394ac9c4708d47114f21847e56fa78dc3b9075a3ae277ec46909ca4a1a779c4dd1b453a3e2a493649cef0c3c8834e73abde2b6a37ac50d287917d637a85f50ee939be0e6813e9cd300d48f34e6387065a5272ec31d0636334272cc4491c1d394e18c831b1945394660489511721392eab496a52ae9391e23484e5274d325e27295970e5313943948c969c8b0dd4054842c9c8716943034e3fa06e3cfc0658eac9c7700fc8f14e3986e20fb2710c2fb05f22b72637cc6f014e008270ecb51087a2d0270dd3dd246a07340fd49af8f0207244d74e018e5e1e047008255295a230a700c56d0ae215bc12a91c0994f380465392109c3311242228db69c0315e42bf92109bf7184c5fd4deb89ba2d1a15bc2bd056d377626e8b529b8714349564db38cc64c72329c2eb285919063298641027d31be63780209b5313944f24d6f8392089c0fa4d6da8da40da6b5c449087e37526afced71a9b40dc0d6905684db5a0c1364d438a2e275a695d37b13265bac8354d2982263b5a68ec4451b79344e21f8dda84ff0ccc13f4cf1a0be3eac08b8eb499df11bc2654cb588923842169c55b05a60352653c255295926ce227851e934326cc4d04415882a079473c4a61a742298264bc469100628dc1b9965698df145c8994bf1888a10fc6d34b89a2d24b2c89b41fd839a07f2238c01708e24b9255cc64b15712a4e03092a09273145c178453b80d214ec67081548a7701a40aa830d127208a46608a3b152601a49fd854f169a1e6c29d4939969a2a4c0348a3b0f3624e254bd1f122c92a4e4668068947701a44e9d58902a926ee3818b74927326ec4e984491c3a34a449c8e1a93772fcc5fa8bf117122544224919d2c8914ee29d8b73152628ec64b8889137643ac6f092f51aa52a4e5f98bb1120a2fd24e9c52713a628ee710894b1a5927062ad84dd1c4126ee444888b21d61fd44a68cb51a590d1e1a382c5258d18e60898f6e8a7714ec51d8e188b3b08cc214447b8b861aea23bc6e90b850556034813d02aa33bc0a5853308aa151c2b486490f2a52ec18882f31b261214216809517c6380c18e833b10821fd409380f11a39052ea5d85330c921e5417092050c7219dc0a544018066167420041559bfa364c5a68cef027a01a423b815517c611ec637809d05f227043cd8d1c88f70be488c86550dfa11ec18e83411a3a210c3f782f901e2270454b809519e111ee88c86fd0caa3884696834310861fbc17c80f11382382c04a8cf11b8505565a68069027a33bc6c9853321f613bc3778ba127f6055493f861b17c631bc20f809d092e039c09387f90fea207442089ba88ef2d34034813d08f6364c677800d259e02d42e8866305ca14cc454834308ee211433e87c922a61eb223dc435152613b4b184477827a17442a380690a6608ec9ee9235205640649d095790f2a47e423d847705163fbc811903f072a329a678c36b240533be6c98b4d1ba225945f14cd986262e2a521c4410bc6137caa080791486101c1df4cc7813a263a65acd2b25ea33ba652c4dd0abd325e4ab855b09ba378212cc81b05ea0c6c0e1825929e5055617c82f5173d054e0a98155154931f605a92cf19e21c7262bd5ad187302d438e92ce979b0c7429390de8e3b1c743904b738a4e)) (q (ReplayFast.packedGroup 6 0x2aac0508c8895d72b7c57b869916b92ae65c39401181d2aae3368bed0d3231e230bc61705e12746aeb85490cf5034e02a80d280af015c4e844439c32110a532c2ff1e4109e66b58e1c84db09e41364653861e194a529c78714c9272619289c892b30c844ac4a4186262ae229dc0e50a750f1e1e391c292db07244b6492d865a24b251bc2292ac927561838a408cb3164432c40d38b8a034a4e8c5c7243525660818e8091f70c0c52948b1875a4872440c0e515d51e5e30c83110da213ec28687970c86161c4618aaa8ed70bec17c8bde8ecb344c5ab4733860e5abc44546fb89ba4c72368c31109f61e62345c15f25e1146e5708aff0a362c22318ca8d268e18c428092e28c77574c6c78da5178a313c29f96f08c73149c2ad8889111643ac3fa8c4d0c7236449c48d3e8c73500431c92f518a118e6b128baa8a3714fc546450398ea384cb118be886970d2c5e344cd86221bec3cb434b97562f0c193c4dd053714fc45842539be65a646fc41f596a22c043368b56831f19b46cb4181836e4a9c0de40e5abae0394114830b1982575c20b95d701ca08a4185832706a2063c47d8181026222040e492830a364fec2a586eb04a60d2c38084cd2ad22e220c7d5d701ca08a41858cc12bae105caeb80e503ea08a4185832706a2140c7479065031e04c40c181c90a36152c060863a831f10448e88663031e256414d4503abae03942a7822903ea1daa265c22906160c9c1a887b10c7226ba0c4c1c9031111be3858acc8537579c14d8a36870b2c948958acc8537377498e8321163d094627192188447398c34540e5abae105caeb8223046e0c2c19483510a9611a40048bf109c6094408787450996279445b87330e760a6c1c280f908de478c2f380e484a3575c5f88223046e138c3b281f50a9658e4185832919c211a4368813904a2180c4ea8a370a06274421a8ddd1b661af24e8c53f0ab2274444590ed14fd2fc60fa95d72c72088c67089ef167633248dc8a370a7e155c44590ed16aa2fc45a94cc983ea575c11189ef167658e46708251146e2c7c9c48b5298df57dc5a34599a1da16625f8d35b162529fe5828b0726b62be2538c4dd16c11b460048131116e1b4251bcb6116c62c6c94c8ade8d57173426345038642140a25bc32913cd094611b8549235212dc323816303f217e420b91b9061654c471d8d6d04a21aaa4aed0911dae0e948564939920a2c223b5c45d1c3a40da2ccd31914e1140e1918afa884719b42cc4223abae0c2c1198cc1044622dc2818329082e04c43b586d109c6108a368c9e52b2e019cb4395a71271088eaeb895d0d0e08cc18594ef082e41942118cc103ea152c1948139001211a427189d50da24fec11149d5a2ae57b24aec417061608cc660854906561ec43d980091c011b464988ac9160a2be494c8b06884707d42a795d70886117c1199036882f08cc185951e84470c2c1198cc10efe14dc28f93570f32183c51b834683eb088caeb81f514c60c9c11481c90616060c368895d2506060482a8a7f0dd6152c20b84232aa11b46aeb830b03ea298c162822919820724193851b0446060c832854b13aa0304098863b926a18ec2f383fd0f060bc428f86391b861b4426649d58616298c114841123a2066c0c7908f2a51088e11195d703ea298c11481c920ca0c2c4408cc125060b140c0830b03920c9c28d82290a9604c437582530696133426586d189c62e221a5c34b12225444a994181861608a40e4928311020c9c20891d1030217540c782531cc604fa31cc2c50452072418586cf2b4e1e8c6b78f41031e0d2c48844b78ce6441a237d5692aea09dc07c44158c723eaa12ac34f20ad09463268dec83eb07d4aeb830b04660ca4004952104a2095445b82ef81f255d212ac54b02720434637928317fa02a403f82ef082a4612128d5d7061608cc66081f520ca152c19483512a420954128864d12161adc35d85f90bde06a4237910903f10946aeb854f03ea0c2ca9083290012152c22f8e1904a204c445b80f900963e047dd918507f6008402d8d2884a307d4aeb82330a9e117c19480090a9604e40868c6f0152094212ac30b2a420ca4004854b046633043558687096e534c326825512162ff4a5682f10d16072c2e9858927291aae119830b065200242a58cc10f621cbc39a88a12b4e380432094ad17fa441caaa85f902c61aaa354cdf71c66544c60341f59992088caeb830b0da20ca41a881f513aa06cc0d386bd2a5a016c03f800923c6145c35449d5abae0c2ca908cc90262088c1948009116e03e4aeb830b2a421b440fa935520ca2fc43018e230d7a545c30d84352bd238fc26e89d50a7e384c691855906024f8271fc4e311ed27567198c0713aa37da5f8c54f17e1386e69d89d9180d3326aeb83290a9604e4086874504460c2c36881f52a42386c3018e230d7a38fc1e683e100fe39546644e3f8c060ca42a581390e8a0c2ca6881f303d61aac28d9157031a138c2634e1b8a9e1b445f8cbf108b240da65cc4db09ba32e2479c4dd180d10264f284091ee10a6e399873b0535088e368854f08ba35ac81b41f5abae088c19488b70a060c2c119835123c623cc02d81a70a2e07d2479c223116e575c11991e306160ca409883510a96140c83288f3259e534cae194ad0d16174c9ca48f3861608cc66085d1096e386c3978e3b0ce6) (q (ReplayFast.packedGroup 6 0x4a6b1f834b04f2153c1ab8129027a095405080e5016208b4786429b8142148c9c094010a021fe43fa88691116103c2ad862d1c5d04a61ab85490a9e04f4ac480e50a960954199852305362ae46468b7d12965914618888b111e22343fa87e10fde04a407396a908d214dc37e84951de2138c62f429b81ca09542918957111243ac193853f1c7e154414d432792ae223c3f080e50a46027c06880b70e8a31d41938c3686af15241a5851b0c622b3c5988fdb06ad18c612a958901ca148c4f1853f0ab2222444590eb0fea500431c8551821e257a10ac745021e272410a8a448a930d2c072865d0a4602c42a48551014218c431d93812802140429f87f90fa238c231dc0a11c763cd22a8c0e5069615242a887e50c762dac47a8c508fcb039429187e512ae222c3fa88671486370c5bd8eff013e545420680e706c613949cd4dc381ca23d45b84a4381ca3cf22a4cac50a92290c29f8ab90c622d8a521ca8d16b60d5c56e4549958e2bd42a48af68aa30d2c2a780e5016215445218d6d814238a2521c9e31ada14fc26e8db28aa30394058854f0cba154422e85ffa15e3ca48bc809f0c522dea2a8cac513c62b1c57a85498a7e262a1a5c34b0aa228f42a4843f14850d2e2ff8a3d0bfe03947d185231c460d2a31ccadb064e2b322ffc0e501623e8c29182551b863c1c11885ff0c72222c77985588c731fd48769401268e2b740508f0c8bff09546e180e50c7259cc11880e50a46153c29f855911161fd4876901520aa2da45bd8b672df20c0433187910c36116635d87bd0bfe116282ad5131dfd4056563930715c5370e0728dc31de714fc31c4dc38a46156444587f51b862a34a008c05176e0c9c6044dc39b8658844f14dc39de6370c26e8e3f2a26322a779c52315ca0c9c6b64ded8fea148c6f6883d16f937b66f68ef31ada2bd494c8ac69e4337ec79083fc9fb714fc6ce4fa39f46153c09e8e238efe152c29b8e2326ae18dc2384fa38a9e04f412a810f01ca18e4291853f0ab22224875895f857e257a779cded15c525f6307865a8c733e8c63c434b869618e426e8ef312fa31327d1cbed2c46385a7c0c53f063a160a412c2f72b920b5c4124f7182fe06ea79ecc770c5231ca33ccacd01422da22f6c6790bd93c860e8821c83135a0c0c44f0798922efc51e96231b3538be26e8e2e9dff4c1ca008c2e9d034c1ca008c2c9cd31fd444596449cc713745f44e559806289c5d4483da60e5004618481f887a20f440f9348907b148c435883d26991e8629f96a70f4138ee316930092374e74a7d8d1b01ce246a412d401014620923fdc1230ff64df2711c30d0efe152c19484690f3614dc8a887990a3e18dc1fe808f01221d1496348ff8a4e1484af488ff17c1387622494e52d3132169838c2297571c0c0878014898b2d1c6f58b4b15a614fc63792990aae13145884aeb81ca29c613c8b4118c2375c5ea85632c890956aeb8255168203940588a70957b08e416281bc94e331845ea809d14e12746649930717091a666eb89051aa1095634c8255087e2744521cb552c462b5234cc2550a9310fc28dc0e515d909564e8854904aa146c0508ccf0c63148c318451b84aa152407289d12bae2c1c28d89e11c7509562a4825501ca27445708c1518324c3c5b2454984aa2744aeb8e1d15d615244f087e5115638c434c8c088fcb27840728c89191e4c3c5be4549abae274412a8aeb148622ac70e80e50cba02c42a484dd1c5a1a646024549814222ac291855b0fca222c44780b70fea1f249be8c091802152419584250e8a2af43169477040a3bfa521caeb01ca19746428c871916591426e888f0fc2217c3e48a4318ba02c45bd809f175532167118e3f261e13746424e3f89ba2de2711c55b1116223c3fa8ddd0f92544c5bc8b770c5255045b682c509c6416a575ce1d01ca388c4f08aea9c4703947118e3b16b61a6456e4e3ba68e237c43596451ad9388e0728af515e22bccb22888b21da27a45634e1d81ca148c29f801f0ab2222c8768e1d1c4622ac9c08c009c47321c47a8b769c3b2d6c9a38af09c3313746664bb396ca23d460c451b8a362c1a12ac9d104aa575c4f08e1901ca02c45d94e1996ae039429f8aed151a2d526d9c55b11161fd46d94e0195ca221c5924ded9bba2dec4d58c2e9bbb43b43fa951316f24d6c5b34dc38a460a6c47a8c412712322a14dcb7905362da26d9d401110e2b726b6caf316be588c56d425584aa039405889d11ada156c072888b0fea2e246d2caff1e65095626780e52bae138c2ad80b10a9e116412a888b0fea2e2457f8f069adb13742814d6b89ba38525bfc9e9144e2dfa694c4db1b79344e1838fa299a34d1c281935b184933265f58e131296349264ec9d91939313e20a8eb4988740c480a8f3c8c2f185c1fe4bf1977250046214bc7a1a2131a2f6c5ed0d792d7656c940115e12746aeb958916ba27442a847659b2a175435e4551887e148c0728ddd0eca15445c44b5d81ca2744aeb80b115562d74291853f0ab2222c3fa80e501622e245d9caff04723c325d5c4e31e652e2656a940115d92d7655c8a719e1a0d3c78849e395be2bdc53889e295ff027c0508b7095732ecc56f80a315ed2aae05885230a9e1a1c22e90b11e522aac29f855911162bfc3fa8ab8955733445558aea95ff222c3fa8523003e2f9ca008c729557) (ReplayFast.packedGroup 6 0x4163fa96b128022bd2061c7890a4614fc2698557111243ac97d8053016204a4061810513ba05a432e835d151a2dc21aec63b16f505a63c48053016205a4118835d19be0b046414411846211621aec2310a7e134c2918557111243ac194835d06120ae42088c05110a198c9ba895e8823092499f85230a7e155c44490eb151a2de438488850712198c36a9331008603d4375938f00410d7629f84d30a46155c44490eb25f6030c4458ded01420afc78041698a7e134c2918557111243ac97d80c302d22fac4558b7082d314fc5d9888717210416291853f09a6155c44490eb25f6222c3fa905527f2545447a9381059e039c620931b0da61cca061c5230aae222c3fa8e011b66405456396a315e9014e3c4852310120414029843d087e2b645398889111643ac3fa92fb260e2c8458a894f06b9014e3c4853f09a6148c2a9888921d64bec08288090652145c3e881c913ae014c5d7822903920c2c65395950186198c4428be881871044488893503161942029c53f09a6148c2a9888f0fc2222c43387f5111221e4875854f013e4fe4a8a89ab059e03a407787a70f4a198c2de841108ba02dc06080c3126a033c30d807900e2044c207840d0a0a0fd402984ab1fc60df40b48859139e1eea3e8c7891012041428b853f09a6148c2a9888921d64bec44587f50fa21dc49fc82cf2636242c00f95891951242eac48d788fa31e2440481050a2e148c31887d1003e2e1a3e8c53f09a6154c44490eb171a540cac48bfe8c6314fc26985230aa6222c3fa888921d64fe4a8a89ab059e039c98d87d10c62007cac48c9a8c63562469945178a7e134c2918553111243ac97d8517163e14fc269894f16265b7456a45178a7e134c2a9888921d64bec44587f50a2e31a4b6e835d003e2be415c8385059e4c6cac48b04870b04ac07386fd13610d761948b032a0616745ac410590121e24082843d087e2d6c3188ad8820b1e2429f84d30a46154c44490eb25f6222c404830b020a242c114838506ba2edc63788dd19090d76114853f0a46154c44490eb25f6222c19488f50442358c5da862911ba0d72485c5230a2e1dc447a8d7b003e32aa3b8cd63003e2e0228bcb21003e2bea082d0f902090d76876853f0a463ea45138b9c821724d44b641058f12202450b853f09a6148c2a9888921d60d7462681050ee23944600410585820c2c1948249295652b42c68657252e042c08282331216510c7bb94650a2d1dc629f84d30a46154c44590ed0ee22dfc5c64771858214fc2698553111e1f8444590ed06160ca42c296331a263ea4381878f0c361b543b8823305622f3c04a807901a91dc62788770989b14fc291855311161fd4a8a88f51356039c3698c9d0b0a34d21aec53f09a6148c2a9888b21da22248758c4d1a8a1614a81835d1c593516185952121c50d761ae950317fd313644587f5111243ac29f93f911ea0b3c98d87a71c5a19b46734a178a7e134c291855311160c2c50b8229129e29466268ad915ba289c5654a178a7e134c2918553111243ac4458c692dba285c1608a5116b6007c5834a51a1da27a44df8b14942f43b4528947d142d31a656c801f1591202667088090f12134c29f85230aae222c21f8ad52d622d52404cce10f1214fc26985230aa6222487592fb111608dc185832902522dac404838518d22edc110899f176908860e4931b110a0b3c331837f0442186c49a4c69911243ac97d8c6f13ce3212404c53f09a6148c2a9888921d631a44cf8808990b23d44d58cf49013222487592fb0a4631bc4048bb498df222487592fb11161fd49fc88f5059e4c6c6be4c69a5f6134c29f8afb159a540cb6e8b2313ce2c2a626d6dd22562c625b5c30b015d2d1e36a92a4856307ec0fc82eb039605843d482b094a32c1ca818b5e942f134c29f8a7f2a062b6cb6e8b168f1304a42a78b4d087e14ec05887891e5211745a6853b00d210fc5a395890a7e1d0479c8a17270229425a3c069168b0c34057428582be3dccb5d828496630af437894ab008616343d492b895d71b5447e4a719b3e1c246a24a4582063efa4eecbb7151a2da247fc7150e0d22065d085eb0c8618dc2c64809a7122e04a818bb08e67148c3998a7311161fd4a008e81189a5a8c645473393ba387a318c73314e5154626c87092c65131641f9414825304a4aeb4255901203e210ad30719f504a610a89e104aa03943188129098a2d2c6f98c6d17c250cc6fc830d1a61131610a86310252131413c853f0aa20394630938117a9154644092812b122d22262c6310252375210ac1290c62085407288ff14e1085612a86310252085452284490a7e2bac2938bdd2c8a222487592f50aa22eb210ac12904aa2d1c6f5853f0f3e2b4cb1c84c5283e31bc5a48b110efe0852522c53f01ca278a521cb4526fa319a4f1cbdb168a37bc4e58c6692af452cb4c47e581ce1f4637e958e8c732f544a58d0e8c630954118812917aa03940588129168231842b1c09d1e19152656993071621146e2b1855a8a072f749838d168a0332145b7434ba1da31ac5b78c6926b626fc61143278a6e4eac348412982520d2c1938278869704a412a936d01ca0d2c2a781290a9604f433d83578162153c22e865d06ae140c26e855b11161fd48769401268e18ec56e435786ae17fc563435795da31dc9878c72869704a4193ce8f04a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c444f41d3816a19cca0692cf066e1e0436486cf2d9e0bc40e9946906b910fe1858a68887b1bc496a82bd0c8618dc2c6816a86af1b545324105861e0cbc15e82492662010c14094ad295609b42c6810484ff1ea413f420d8a7a2a120f3c313049252b42824159861e510a001d63f2bae000c2a6812902b2079c106867b00d214f4269843d016210fc2a7845d0cba0d5c2ff443d8a4610fc2aa888b21da1fd4058843d16e24d1c5f5443d866e027c82a8f292d6e5aaa1abc43f270218ea106d5d70006153433d800302b215340f38631066e04a41068357281a46a433b8673259e10f418484ab9332023604681d306bb51d4212435783ce056421f8356841b148c00181590a9a079c31884d3087e14f42aa888b0f0218d4255835d1392185433c820d128119e69ee86850baa15ea255c4d30a9a10fc3c0940d0ce64b3c32f843d06123c9415c89c9049254fcb5b81d32152024423c443d8a46134c21f853d0aaa222c87687f508790d7632e80b121da1fd421f852309560d745468ddc8c6b02d40014631825219ec03441e783ce575a313c1030c69079e001883903cd154e119967c8997040c387863485a70c2c16941e782b2153c2a9845d0a76134c21f80030a9a079c45c90a90ec6415a169c15f05724a4214dc30b02be0ae48e741e78616148c29d84d3087e14f42aa888b21da1fd4444882f0f020a6c16782d103ce2fac5f484cb17ce18a497c878b175e1b54162815f291e510a0f3c53b0a7a148c269843f0aaa222c3fa829b05a20b3c44787e1111220bc04f95152a26039c6648e131c1e4be49ff82d31ace02dc037823303ce39e22a9c30b02b214ec2698003046e29a496795bb259e1c0c11b85230a76134c21f853d0aaa223c3f0888b21da1fd4444882f0a9a0cdc2a9809f27f25454a8996a9059e0b4466482931e4a359a2a9c41709972fac5f4935b1739079e18582490572079c724429ba7f2132a0acc1590a460a6c269853d0aae222c3fa8b8889972f9cb388bea89573bfc983837b27a910f62918cd11dfe2faa0acc159082e2cb20acc12902b2055456782731619056625581590536134c29e82290616000ca06854d04f210f462b84ca887b148c2ab8a5111150566094800309562d3441c852309a614f42ab888b21da1fd40ac85532d8610f22a9cb19162a27a456541598a460c2c269853d0aae22343e387ef111643b43fa888910f220bc34682372a624b3c38195bb09a614f421e8a7f16162c6458b8acb02060a549a891412b9e03bc08f84b1009a05cc36d8158895712acaeb450584920cc415d85048a2f43b43fa94d88a0b4a9427d8737030e463a255c9f10006148c0948b4d0a7a134c2ab888b0fea12ac5679307161912ae2a6867b2896148c29e84d30aae222c3fa8b13087b4e7456d892315b9000e0018129067210f40aa843f2c22502221ec12900062d3429184298a7a134c535440f84920cbc4eb81cb061e52b459843f59462510a123c24710c90a6e0948b4c82b7057c6b7410595124a5a03ac4d31389014e161822f02fe34bc00592d914622fba001d5d700a604a4082843f085202c4001807502b60c246988aaa82b704a40828429016201d40018ab902b6300c5fa8ba916fa14f42698a2705fa18b4604881f061a34c45c9415b8252041421480b10006148c41e87f5111629ccac4806880eb000c55c832900ea0b1c7884075887e01d45fa8b7d0a7a2a34604830d140901d6291883d0fea222c5398e0280072ae421f85230a0a10f412b829b18062fd44b78c0716fa14f426996350c5a0b4cb2488891116223c03a807110f2206c43387c903be103c20686270d3e056c1f983f50b6a1ffc8e487b900064e1c38280ff09610a6e21f829b18fe32246468a73261e22244458c8f105e1fd437e93f92a2a0b3c16880e725f2563c5f8443d887e10f46018bf517522df426984ab05fa18b440f8b93057e08b478045059572141418482392a3d141621f843d17ea301c5d4892318120c340578bb90e821c3c79c443d8a4620f43fa888b14e62702214c105087e148c29d853d09a6155444587f5087a14142148bed058e08cc37b82848853222c3fa83290b3a10a472a8c088a0b041429d8bf9082e12ae29184d3087e14f42aa888d0fde222c3fa888910f220bc70d84ab17522ee411f81030e1e0a5497c960b09620c7c42e44aba7f2253416782d125f233da21ec30b065228146708523020a14ec269843f0a7a155444587f50d52105c2148c0912462ea2214d51321d10416291812915be2d34539888b0fea500457b8129169a2b7c539888b0fea4c1c20b8b1a81871c6499b40538186014c3c484d30a7e148c2ab888b0fea041421f8b88820b1e24291853f09a6155c44490eb25f6014c05883290252041421e84ab0cf214143b8822d08521d045da87091e1514161868a050e8224cc5da44ab820a02c42a78b451ada2dc222cc30d0a7e134c2ab888d0f8e1c24a158754887b148c29f84d30aae222487592fb11161fd49fc9381059e4c6c21e9589187d10f619484d30a4614fc2ab888921d64bec9c0888b0fea4fe4167931b087a1e943818b750c6110f61868239140a330461f41058a4614fc26985571116041456a4169ab122b6a082c7f509a614fcb6e94010f362b8a061c0530f12134c29f85230aae222c87680c3087e0414563934715b9) (ReplayFast.packedGroup 6 0x222c87680af06120924a2181cf03d22f7cb4c8b6f05360b4ca5681cb01ee1bfc3d4865f002907a6184824905721fd4989835506120924198829b295a1bfc54741cf84920ae4af48bd506121fd49898df1087e0d52057c075289657a4094800300d2083444590ed0fea0cc42818637260e346495e93d5012a186c057837b06160afc11982b103f64bc439887371cdd02be3fa80af184650ec58840af857e10fa03ac0af000604a46f281cf1b2201d46f984d30d5e2d2a0e7c003015e2f840f48129000602bc6f281cf1aba134c29e852714e6222c44683290fea1f1c9838d1b16964e0c63682c50b3a08cc6fb822195d60a120f4c129000602bc6f281cf1aba01d46fc8525041a222c876825318da1fd408184d317c23e54a7d92bd27aa247c36a80e7012a186cb278d1a839f000c0578be1015e000c0948075039e0c343bf83251bca149c539888b0fea4c1c14f8d1a839f04a400180af1bca01d46fc8525041a222c3fa90ed17c23e54a7d93070daa039cac78d1a815f01d40e780af000604a40aa84d302d6355c69f86af163905ae269853f06421c6406184f9280d042e3578b10815f08840b581cf02161dfc03a832f015e0c441249443057a07a2057c003015e083444588950fea1f3410a8fdd1a1d05ae0e7810b000604a43cd816b0a4e2ef45ee95c5173505ae106816b229a0852110c003025237420e7c10b2b1204a4001810b039e0884269853f050e13e429380c317590a1e00186988443354c5b98905044109b604e81e0839f073c08580752b12000c057800304da0ca4186877f050e0a7e15c8249288607a6ac186fd0c220a040f4916e850f083444587f50a061524224863884db2f6c2938a7311161fd49838d1504da103c521426d97b629cc44490eb0a7e278c6f7894f2a06330a0e7c12900ea000c6ef810b039e0886ac48de0839f2f5c5b9853f09ba507c2ab8d11111243ac4a88cbf129e2d349c18c62821757a4094800300ea01a4106888921d64bec44a87cd1116134c0858221039e34fc1ac8d5684430d0c6c741cfa1da1fd40e789512d320d645de8215195e311c1248857061e5a0c28b41cf9b161dac4e2410b8252000c03a8069041a222487592fb111643b43fa810b175a356c6ab92bd10fe4f544a88095186a186cad18ca08217000c03a812900d2083444587f5111243ac0858bdf1be24c1c1aa89511a32253c662410b8652000c106888b21da2224875853f039e2544b4c822102160c242918b6f0d062e12085d0ed0006073cb4c87f50a021524185844913a208a4085912b0c362e6c18093e284430834445822106120ae4124834b146e4c4c5c24221841a222c3fa888921d6134c29f85030a0218dca0f8c93045208820e7c7f517b6290c983830b28fa3452061d2fb0206030a0b5c16b09a6083414f88950e121f347ee8d1682d734446f082f51f01044626e811080eb000c03a80af8a4e2f5203ac0af000604a403a816b17ae2f84269820d063a0a7c44a87090e321f345ee8bad2c6e10f45cd416b8252000c05780750efe0be40b584d3041a222c44a87f510361f3486b9307132a039c2af8d1b1aba0c44ac196070dfa0924a21861b18da54e4143416b9bca0c74702879b1a2101d63b5816b17ae01d45f0416b8ed610a40b541938dee04120b5ca551bca378c29f831d194a28a40b58d531e3225dc6aa9111107e165430490eb2c2a1c4c38b870682d732946f08a291a221bdc18e810518c6131487596150e06271426784db12f24642057c003025205ac2938b732bd22ef45f0830d0f362e6c46a80af175905ae0e785ff0006083444587f502d61e6cac4821482d717fc106888b21da1fd444490eb039e000c0b581931b222ef46c792fb112e34fc36a810504d9091e3bc83232c6620ec3888715048d064e106888b21da222487584d306520c24163967313ce10445f08bdf170a2dbc97d96332c562eb438186d5049215ec3b6819305011046184820d11161fd444490eb06aa148c95e841125f61552208cb1d013a30d21aacc6b26fa2d220b5c5ff041a222c87687f5111243ac0e784d30006153c10a835517c22f7c5cd92fb06022eb41bf878f0582186c36a816b0e0658cc52c8b850cc610421aad3071a36346497d8ceb06aa18c20e7c0030bfe11643cd8459041a222444590eb0fea43b40e78d91177a36346c79503257a4f5465780950c364aac136cc4728762caa0e7c20d111243ac2698329061214145f08bdd17be4bec384950307122eb45c286d504920ae4ac78281267e010c07a826d039e0082282c20d111a1f1c3f7888b21da1fd4444882f21d6134c2828df71bf253ec44b80e70daa563c6ae81030e1e047c14a875700de05c42ee8abc8a0b43b43fa92fb0a0a4c6ca8182cf025604b407380950c6a356c662894f1b822d2231ac37f112e186c36a958f19424aac61a943b163914161848df528fa356222cc635041a222c3fa8503042a11642824215842a2ef231ac20d1112222c87587f521da140c31b93071a363464a8183070c6a33ea31bcbdf12462e6a31ad307025a3464649809527aa186cad186318a0250ec2a445ff800604a46f28d890252000c2a785ff1bc2562400c45ff97ae14fc26e9389283e155c6a98d111116092415c830926261e6c6f14555923608dc636943b1695148e15e89be8a0b2f849838d1a86bb)) (q (ReplayFast.packedGroup 6 0x209c1fb9292896f14fc2938557111643b43fa938309f60c1c3c786c10bfd035e2938323263a19c433796330d1a1c243888719096e2d5406b85fe896f14fc293855711161a349c184fd0bfe366c25b8e128bff14fc2938557111643b498e877902460c1c1bf878f0fce22ba27ec7f509f613f46248c370612148a123cb571b3a590c70b85ff09a6091a2ffd6431c2e2d5c2a7853b003231e49c285e98fea222c2628e4b1b79091e184853d14e64e0c4458c79046e0b142cc40db8f36091c191854f01b617a426984dd09b6006429385ff0b0a2cdc25a8b528bff383c7258db68bd314fc293931d270607d206dc2470a9e036c26984db0a76006463b85ab9c96315206dc3230a7e149c98e85570cda22246cb8e0f18e643ac18480e50a76540c06d424796ae384422482471c2e14e41b08c7903864e1447d87f50c36222cb0b859d9ad6156a123cb5708920c1ca198c790a7614f42698a7327c65934445861b0daa1fd495e855529f5035e191877903860c0c2938123281e4c74b19837f1112222c44a866f0e3218bc41a87f50fce091c06b812a8b37000c68c458789b6155a154c477259d074e15481d28397072c89940db8a4e036c706820d02d6222c2918d628b0713c44ef457b8892332a2afc6492b05155607380952c9d15262928527174d145e29f8b568a0b1c24a03450388922f9a280d3fb002913f663a943b17d113ee63b938517d5135664593851809133637b9562898b136c54a44b38d86051c29f87a70ce21c1a23bc7370e62144422c4463a46a15b489c4459885a464c1b9887c882310f4208443f85be485a18ac31505e110f621e8f1b04a510f61d383b3076a3af2214ced12bbe0e847624411ac5e3b3a207c04506ed0fce29489f48703174409f4261800a03e212eca9b238d07ee17a825d067d074e0fd8311016a098433b81d286f71ee445e86e286bb192430c94bb0f5a0b7433b87af0b961ad20bcc5370f2a1aec37c8476823b03c40bc811c81e703cc1324359acf61b8a1aac469220505e60e781790fd509c6169813e83af0c6417b833b03ae210212cc259144a18f432786e90e4223c20ebc12303ad098e138865f06a9075e078823f03ad097e26a8a7884b3513451287ad0df219fc47841dd8fea589c09384fd04b1075e41587f50256049c12f826309fa07640eb81dc86ab4a3c390426192e61e5a079c0f30ad61b64121826086970c74ad04347847a520a193c469064d0d1618986910c7e202a0e2c3f30cce187c0e2860a828b05140a38834864b1ecc3d892450ba24f743a184b327410bae18888c085a70cb40bf82c30b1a469a15ec52f09290ac61838a0c853f0cc4a0c87b30bd21cc439b867307021afa14cc65f28310a1e279845724fd0a160e4823706161dfc3258a412d9e53c449a87a305320d1a0f4c52903d10976886826484a741dc85183af1da10886afe9451156d066e2f8819b2a1d08561f885cd07d107a618d8a8a83cf1b74ace415b861e056a0e9d2cf03a61d0a0e7c35d260d05e627c87ce802b02bc3cd80152bad03de36a964e802b153c0948019015e005403a80032bd20834445888d0fea1f1c6a880f717be0d54b6182c5046608846fa40f7800601d4057854f02520064184832b0a7a03dc0bc8ad32d8628140e78b6e82f3153c0948019000601d400a80af1aa2040c29e84d32bd2083444488790a9a03dc45c8703095a118c25882c70e9222343f7888b21da20bc184825727aa225c98985950dc208f445e86890e06047c14a8293009e171c18f817881ef153c0948019000600540578d51020657a4106888d0f8e1fbc444882f09a614f407b8ad317ba1c3cae78295023e1774162817100de28240de8b6f0472073e7278bda81ef000c00a80af0a9e04a400c8d5101ee57a4106888b21da225c36a93d50b2a186c3fa94fb01d2039c95e802b012a040c44687c70fde222441784d30a7a047cb278345158a278c38786d72b9e4e0c04b80710c3a0a542dd8985154903de2a78129003257a4106888b00ea02bc2a68309065646a433b92cf13320bac1629312815f005403a8003025202bc0aa949b01ed02be0e780750a9a02ba0e7c003002a01d4094854f003257a4106888b0fea152409e95e9041a222c3fa81cf0a06134c29e81e717364e0cb61850083cf57a4106888d0fde134c1398bad0206582c5e482cb29fd073eaf4820d111a1f1c3f7888b21da1fd44448879105e2084269853d0c6e507c67589c71a32040c387914111fa4f5495e960b023e0a5425895cf01d203bc2ca86d7012e031c03885c70f761efc61488a510ea0c7ca5e93d681ef134c29e80f719d62e6c67d852705f2258207bc273175a286c5de401b8b36097200ac075000604a400a80f7003607ec0f38bdb17ae2ef426981ce83cf07a453988950f9a0d0c44587f50a4e07ec00d87810622510c12481e7188e0c0c09580e72b061bf430894c50cb5079e19881e683f7186405a92cf0cee1cc432f8587099907a60aa801b8f020c44a21801b05724b3c30a87370cbe13ec26685ab291d03de00a80750a9a000c09480af01ee2f5c5de84d302162f6c0e7c6af15a5042e30c80b5259e197c33b86430f5903dea2585271ba214f4269820d11161fd410a8503260e0be42c1831b192650340858d14815f19ec03a4015abae57a403a83310f02000c0948069041a) (q (ReplayFast.packedGroup 6 0x2e0430d82492b1e0fdc0738a811c162e0a12dd643039a0ca42a580e504b62c1c6748b9119ce28b460c425b8a4a0394184825b1c9632e402591852902272465142ef9836305c4828c0a855b2c1449c8afa84b714945b28b93171e0c1426e890506fe2e0430d82490a6a11a41fb851f1502012a0e6c32904b506ee00f819bac7e32c20c3c1870855000e0018d14832f152c8c2419189ba30b206bc7090e3233ca057c53d1a6610dc615401f815e035c00f8191032e06ec29d801527f6066c44590ed0fea349400a80e50a9e28d45ce41bb861615349a791b51172153419b81b78f02519c0e68816832f035c00f80af0a7600540c893fb0336039411b92cf0e065b0c0cb8d22833708345398525174d065e00a864d09a6153c44687c70eae177435f845309ea134c81f40af81ae2c4c00f80150a9a035caeb80af12322e7461293851a4a1fd444584c51c96341a0c8c0d72c7e33f206dcba716ce393c5d140af8a9e02bc48c80190a7a134c5ce8035a706309200fc0d72c7e007c01a853b01b62c6cb1c8551162d036e29d80db1a4e0c8c0c8844912a21614476852710d659145d241919a6606445d140db8a76349c191819706461a3403a84d32c86036c0c885fe81b734e406d8ba4832f33fc5cb81918a4e12ca0b7c4491cd24e1201ac01f01ae2c4c693853f0069024e5d39383185d00d65ce8c251396348a00fc0d7006a024c00f93fb00e9007e29d8d250a4a083444490eb02de0634693801f1a4106362248d20812758fc06b8cfd2b12024a0c0c1bd19a647120b7cb1b12a22c52049c0d72c7e33f416580d7006a349404985250d0e01d4b1f8cfd06521d242a7818d29de0b7c0b781bf03760604278807f0ee60ab438194eb08b2537426980188303017c2a7844308be341c8b4808100765bda0b7c04702de13c43ba8d71030105be343816f032206da0c6c0d7006a024c2a7819b0376065c17784f10ee6063482f84d300321cb48ab8da885df153c221845f1a0e45a44ae41bb81ae00d469280930a4a1a1c03a963f19fa0ca43a4854f037606dc03f84f10ee61c0c156845909a6006400482ee88b3430485490b72c661a4c69b42ad81ae153c1eb83cd055a134c29a80192726002407c42ada10642dc7f492af212d06de2a7844308be400c85882051eba3d2a0cdc047034605bc27881818ee61dd41f69391071e313a0b7c54f08be0ab46834093806a153c30284432ca900d6b1f80d719fa27bcb1f80d719fa00d4b21807480cb2c4c2228d06806b58fc06b8cfd0652153c04980190a7a134c0328d250a4a155c44590ed059634942928075140a08e430082f319a645640b78037006a00ec3c7969d0f2105be3008581008e2684683845307d5019604980d700ea58fc67e82cb02de08e430080650302020422991b71b2a1af4ae085d5036d05be06b8075012658fc67e82390c0206040b7805f0102114c3b2416f836e24c46bb816e8303180411c8581037a011cae09159134246dc6834093ac7e035c67e8093059622dc3a280052c7e035c67e82390c02116403f80390302502c272819a88b3180411c80050b0206f4023803f23da455c4d094d1227e2c3a049d63f01ae33f404982cb025258fc06b8cfd0652281411c860100ca0b7ca6e845909320202049d63f01ae33f416581292c7e035c67e832914220fec2a58139021a1d14502823905c2024c22c923f093313ac4fc44598c0208e42c081bd26de54ac8b3426f96e209bc5f542038a32080a1a8c1030e1e12b21a4d2bd27aa025455942038a6a288424c40d781ae575c20b820300290a2696780b50ce6230c32285d10612153419b87810c160d241a84203a59e15341018781016a116414493dd0c264614abc4459a59e02d42a6820306120cdc3c0867308b212ae05a87811392250494496b70551116622c88c3095653bc305c535230a11a437f8373290209a424c45f788a617da255c30904064b3c05a867308b217442a6834f06ca0d26b5b834888b3174419b84aa86931e048c2872f11860fec22c86ff2abe02aa144c6790c2a2722125cc3b2706140a101c417002a153c2a688b9016a0cdcb558365058e0c243c085ab27ba185430982f104961bdc10182892c3a47dc1a445ab866e096a282ca710e8d13463878b268967134428240db8646149ca03931d0e221c5433780da81af035cb1f84b28b2f1c3c6b444b38f362efc2d58bed0b2e2b5400a83090652281425984db096a2f2a2cbcad517da0c241948a0500d2134c259c53f0b2e12ca2d5cbed0c1616ac03445ff8e1217fcb1946198e121c64591460b9cc62fac5f48525120a58cc5d58bae8b570c8c2d5820d0bff14945f545ab911243ac98d8be8896712cc2ad4597911243ac28ec95117cd13f656c8add2d322b1a259c4491576155a1fbc51d11d5091e269854f257a0254a4a84f5207d035e06b807481b714fc293855711161fd49c195130bfd035eb1f80db0abe091c1ff854f01ae134c29d801907ee12cc5aa84db096f392c59b44b383860c0c191853f0ef21a342939385013a1fec3f987f911f6051c875881d0f4a403c0ed85bd0d8a19bc2cb87b9115a18cca51874d09650fde63b84db0b55035e191853f0ef21a342938123263a58cc2ab866f0ce2222c3fa90ed01ae14ec25b891716aa2bb4183837f257a53ec3c7862f013203a4360886510c6) (ReplayFast.packedGroup 6 0x8b45e9853506d60d445db82bf20310d4647e914106a21b540738a9085df153433d80b905de2784034827315a90bbe5a982ef25322b52177c2ef16b50f76600892317fd06de0db82a587ba00520dbc0150172006415284eb036e14ec03489e105b712cc282844905b62fa2282cbff09ba4d6c46f85032ba112ce9ce92990fea1ff444588e1098a12cc43f8e4b18b512ce7258dc6836f006415284eb0a4a153425980b909a609cc491820d111220bc5f4944b11721c0c2828e1d036e5b0c5b241b786561534a2588b90e0646d431381b716d114165c686271ac513ae1528019017213ac03489e117d64e743fa888b1c1e1124b228e1289d700641398bea854b00642a684b301720cac15289e1289622e48da806909d61c0c1398acd063e040c87a883121da13f40dbc30b036d0a9628280b90032141c29d82a515aa4e7494c87fd15e62384b4c450784e6248c56d4505803202e45ad82ef16be2784034827315b90bbe56e82ef12950ef626e8d3284bf01e477885e3077a097a16dc9b526b50a9656c929916b106de2a681b681730a9400f940d00324b3c38180b917d2232c5f540b9a81a006405a8663259e1c0c09182ff04e601a429d91b902524e743fa90dd111602e46b2823f05b61314268cdb91c96384a16dcb0516be2bcc18f877705b502e600c88cb1ace2d5463b80b9199d0db6aea8c46840f13941658601040d096e12d86e52ad1081e3ba877322021bcc3b485c30f79076e2688b6082a708e4a5940d988ba117c320836c81773d247a3849f1e8502e618f823f05fe048c9c2809d03861fcc3fc8cdd10422074283877b0efa47f410381db016e02e405d814302e610940a980fb01b10a96a0682a489d72bec2758ac889eb08ac89b44eb8a4e134c27544b98972368c3878d4689d7040c0e742e585ca4b3a1a7c91d069d0d4626c8350899b1e7c28244bd8636081a061c541018512e624e8a70805f591c017443d899e10f2169c57105a50a16b2182848967095c00c41cb814e072a255c4b922a100be2778512803700bc00d4499886a156444587f521da0d241584279886a260413c447b9596212c56d44759a12393c68544639faa40ea06dc0db159511664c38994870b0e145f64437a3124f42215cb99161e4e14610441788a6277a1afd6390a7a2b2c56d835f15b90fde55c8b4a87132b7c5658acf2b8a2b6a1c2d5c517d106360c68b12869f02d4a33860d17410c2656e8acd12c62b6a137c2492839092e125826f17cd0c162248e0c84f711d414b41ff84f607fa177c44916a90b1e44c85110b864aea110d5fd0442514453b8aac85730c445c542ada1523eec250909085370e7c84942898a1a4c9201cc0392bb9096e22985ed0a2217dc23d416782ce1f62123c5f30bfa04fa11bd5d704ae006418484bc82fb203c0be423388d25602101ce1108922d5a0e6cfa1069e3eaa0ddc5270b0905be8ab8bc6811b13745f9401fac86005200cc01f192a06ec046801f040601d40b796c90612153c0e68b0916062c1c292823315c2039400c8ac9041a05ac445852315f508ceb648b070a4a5a6418288df21ba21ac564812b041a039c2668b4c839b05bcb6482c706120734072853b09a608dc445824704b608cc2cc425b99d205ac0c98caa848f2e4c0b58193170107362a781cd09a6136c00c84b5196507360e68527048e156c2ab84490a7e3392123c88b0fea4e1460741cd839a2e42101c0150376023400f854f02de27842a689190032134c29e88b90e461c0c8d4934f04062c0c5648afb160e29cc0818889111621e48768535095a5a642308ae114c21a12101c16f2d86153c0b789e10a9a246400c84d3046e222c3fa88b90e4646a466784630d0a073495e83f90c4505be0b7807502de080c1448417048e096a144c4dd09a6335a12dc20306122b845a68ac92c7229cc18182ad1116092415c87f5262604ac3f28b06848f080c18482371112222c87587f5048e096c293938518360bbc608824905724c6c98982cf070a306212dc1cd0f362e42123cb8f270a305a11bc55b08922e345398cd484071e6c11b416f802a15342a78919046e006429e84d302de096c292820d1112222c44688790fea43b43f787c7146a15343c0830906522e3c10182471701096e269853d0a9a24643c083090652153c6738b9114e6222444688790fde1f1c1018cab048f092414d94ad0dfe19e447842038a6a0d448a088fd08c2039c36a82030a3d05be2a7801902de2c0c5828b0715c258e44ab963482df153c00c84d302de14940e6820d147e222a11bc0e51c322c040b7857b0ab6222c44787f521da217c0e69385257a53ec9ea8897182e305404a80e70c361b54725957f148e30320e6cb8d1c3a2d920b7cce319ce30640b78b90811b073400f81bb192a00542d583090a9a46a433b92cf066e08dc4cc84170a9a46a433984ab011908de0728288839b007c0dd8c9500ea153cb2181cd04b6006429e8237160e33a467384d31722149c53993830966222c60c82cf0fea19340968095299108de292854f2c86096c00c81cd041a222c3fa83f70c9a08dc12384d317262e3c0b5870917020e2412482b9168d0fde292820d111643b43fa84d30a7a0fdca7d889701ce1b54ac782ad27060bba1fbc525041a22343f7888b21da134c184832916ca2b245c98b8f060a58ac0b5837f0daa)))) (q (q (ReplayFast.packedGroup 6 0x626234810f0a96147c90c83f90e76436a0b7c017025302e46b540e189a6005e094853f031204a429f820301c20024aeb8beb0a4a0c041bf85570c36222c876878f0daa05bc29d8069002a11a429a81bb09ca552cb2b8a33008e011407c801701560874190892b280d08765b4822d08c506ee0dd830882df080c070812917d6149429f8557111243ac1414129840602e4aeb833904f2149c0c0821d04e601a409484691c96139429a82b11116156c68e82ee81c3080c070816f04e6092a0e8c0090a7608a418589c3281d05be29381d102de087605c827300d204a472589d925322d842228dcc83a3149c0c0816f8a7e05ba0c0c0b91c2d038610182a5030203841254181abae08b400440e1abae093c152830104f2149429f8557111643b405c80750a6a1e3c36a888910f243ac160853f00120cb40bf8b7512be1c0c07d80e114b212b43318461043a28cc0e884f107a60602152c24f0a4a080c13c853f0aae222c87681bb08f5093e1018bea831707241858ca703161904054424b9c8e01a2054d6f50151083622496408407080c29f824b2bae0624ac4853f049e0a9400f82bf041a0b6e87592f517d10afe0048d631762112426a42a591aa2eba141d2fb175d093eb1c8e72841b2224106424babae0c34115c5730011080e13c80b92bae276400f8202833702e403a853b15d644620c7c77f0caa02a619681c90616568c17880a9014e093c3758f3700410626293816fadc6155a0b4c95f1839054eaba94992ad1039608486ea8033072419684670b8608ac0e4832d08ce13d40c581890bce07da004c0b90032002403a80e502a605a4139939d00d21fd4667888b098a0a0a0b4c009170d054e0b4852702a614fc00c939d0fea222c2ab84db04e6039405c807500122c1c5a68e4b15f905a60048ac882a702e40048b0881cb0394ac482a50a7e002400c8b87283e3332072c19b0013006412b80b9054a14fc191807502d20394194818f003e054c26784d309b614ec034800902de14d4234824b11ce1e94381959714661b5415f8bcb1b76528c62a42bfaae656943e2424b817201d43fa90ed273a13ec5e5852506020caa0b7c4d300d2136c26e80b900ea1344088415381ca063c00f8329054a05a405c8075064600640dd815300d2152c23484e51cd64e9c8c2816f07f2402c64b87290262092c7a882052181054e00f81bb04e62fac292830106fe4c7430d866302a506ee29f811104e6507c9c1853b18e904465f5811117d1063e07282a502d214fc00c818f041a133c26e81bb2b120afc29285850ab206dc5f341bb97d206ec706420d8aae156c2938502831f222444590eb0fea4e7428e40e5854a05a405c80750a7e00640c78351098a0b6c26784d309ba055429d835f01ca0bd47ee8a3d10821fd4876939d09f608345e542db8172155c2938525177e2f2c5f596470aea0e145f1420d8a4a105a0c7c2a50a7e00640c78bbf157e2f9a0b4c2a5003205a416d801f017201d429f963907ba08342ab8b4d09b62b5425b8b5487bb222c3fa939d15a90d7e6c98bbf1b3235fc51e8e4b1b350d4644588950fea1f349ce8fdd177d0b6e15280192c720c8c5968e0515a905a61a882a50646006405c963905b607d437d853b201e239c3fa90ed273a05a427e418f8646149c9ce8e050fe6063c809435181720a94191801903ea403c47787cd1fba2cb216dd63904e6134c2118ad8857f383c0dd8bea854b006405c8075057e1e1c15282db00d209e42f4939c8657114c2c142ef8a4a02e403a851715be09cc9ce8a530fea392c4458587167d0afe05c80752bae0afcb218e16857f0a94aeb80b900320bbc6048e310892252c15f42ef854a575c00c80b92b120bbc2ce80b911161fd49ce8bec85b702e416d42ef817232d216dc27317d90afe05c82bf2b12385a15fc0b91c290a9605c8b568507392c65941118a4a14fc088427f93a64a1213cc0b917d9097e58c8d1929722e9a12ac9bd1749092e8c284e507f249042e99210836f09e4221418d8c365122072cbe9199a149c14140b9abae06dc12a80e5031a02e446e82a4831b315c15240b984aa5b0c0db824b04aa0394034853d0172063418582290a9209fc2ac888b111e223442f87ef0f8e0054269825f22562e7212fc30b135e34d469c90f9042e33d48a088fd04be039c36a8d0b06d65b7a152c30b135e072411494c10f024b3c54b8a6284ff0394034853d0a9215644458b1922560d7a12ac2a5046e092c05c82bf04aa09fc612943317390afe11b824b162509fe11b8d2084ab08dc692424b8a9a092c48c801484970bbc2a68257036e02e43c0801504aa2784a2588b9236a02d4034872104960c2c11481c9135e298c7a0821725a61d7420d424b84e6134c29e824a84ab00540db82ef0a9a095c05c832b0f020afc185853b039226bc13984d30a06156c44590ed05b61494180878f0f221b5430d95a30152029c13f821704aa106a13fc24f04fd0b6e00a81b7017209cc28184d30ab622343e387ef111e217c444887907ba14f4602825f17a614d41b5835121f22eda15fc1b7002a0bbc05c82bf00d20b6c70982bf00d21374259850309ab08b42a79037207e138c22f44b39cb2276215fc53d04e60f7415f89231c9e2de215fc2730a06134c2ad888d0f8e1fbc447885f11161fd4444887907ba14f400a84d504be) (ReplayFast.packedGroup 6 0x4bc4a2040ada88a02b2043c095016e021c5ef8add180211043f1408785e6198c0438bff15b622ec5ee40878006198c179816b05c637ec36e808702de2f6c5fb852929aa236c3e385470a5e1d6428f84d908d201a20b7c62917a905ae5658b9b11762e8a043c2f30f1a236c3e387590ea613643818069021e10fa00ac2c30bba198c00a8bc517822ef45678b97178614a431484410d2e212a00ac2c3002a478c01e804105c637ec043860702d613b424b91310e0105ae2a287210a5e561a043d1e3007a0104ad785fd2596116c0bd8d7e807f00640f7822702fe25b4ad781b90bf237a433a832d03060f6c00c81ef061e0c2c179896d010e0254113817f04e2478c9ec8041007a06e43538603259600fc0b5816f1b3205ec94c8cf882f7397c0788cfc82df34044978d8282d705ac5dd403f807e2f2c0b5c99d17aa05a621d8ad4807f00fc0b580f102d244b4093416b9a1a346c58d843b133905a60788e5f1b9a445c6e7403f807e02b43fa8e3c815b56d412f403f863a05ea00cc96d010e089c0e48169003207dc01f80ac8033191c00c4169844e37a44b6817f0392021c55887a323c64f6444981610253462c2cf81b881db072498b911e81cb1cd48cd40e18b3e462a06dc7830f0a04fa06bc199259d02e608b8fa0815f02bc19a92cc815f1c749b140a980063822049c33519b61ce410c408d882210f40468253075641f2046c3b72c1101d617a845880cb000c0764035800622ca00fc61903b5005e7088b57088e36f200ac00301da2cba004ce2b118e2324875882b268a1e92001c237002e002405c80032bae08c4046853f0152007c0c08075002a4e0c9c093cf09ba186c69191b700c9005600f95d7067200d452980a9011a14fc05c807503020c1c2938015002e002429a8e4b1842136c262844506fe222cb26861b0fea275436a812b257a30b40738095120a55fc0498c1c806b02a4046853f0302005400b84d30069024e1ba80e50e89007e046853f002a575c19c8003002e002405c80af00ea007c04984d309b613740348d0b037634e2057d5d70006005c00f8b188153005c5ce408d802e02e46934015abae005404680af002e575c0018009050a14ec2cd816b0c9a02a467a40af802a575c0018009050a005c05c808d1a79005600b95d70006002429d80b9175201d40b5864d01522e52001c017002a1e1c057853f01ae060406d80e1000630ac9c18a0b08ea133c0f140e181b602bc06b8015030223d429f95d70a4a005c0048449286615644c58c231116223c30d87f521da1f8442f94fb257a225c07380950daa55fc1b1836b0856136c03c83bf0d1e178c1168a750f425be461680b70e06488460e40db81ae005404695d681af02bc29f95d7002a14943c38017001202e45658ba301b6112429d807509a605ac0708b94815f575c00a801701722c6c5d48d37286630c4046c53b09a6074200ac0171a4a05bc29f95d70252005cac48181002a02340c8894307790236094816f2bae56240c08015015e14fc293801700124e0c2ab808d185a222448290eb183a043c0b440af8a7e005c057894318490056aeb830d2b1205bc29f81290a4e005c004853b045200540c7865509a6035c88f8557280e02545604181802e2c4a0b7d5d70252149c00b800901722c6c69b8d3d02de1124ac480750ab6146c69d888d18621f1c0c7819b19ed05be05c8d3d00ea136c26984dd1a1a34b42be8d3a8253005c5d381292b122e9426e8017025256245d2830d15962e8c22480b91752156c44490eb25ea08ac5ca4129802e2b2c5d1844901722e5c094825500ea136c26986ef173255a45cf41298172005c5d48b97063a2b2c5d1820d05ee14045b340e18316244433189bb0f4102365a69383184d005e0468017001203843a481290a7e00540b78527030206dc269853b00d2062429a8e4b13aa222c2ac844518aa2f34103835e8313023400b80e1025200540b7818109a601a4293853f099e14d44ea818883c714d4293836b093226020dbc16f002e02340708129002a0604293853f099e00242698069036e136c9ce80f114521fd43fe94a51116238436a855927aa10d430d8e4b165214d4234823114661aec33a8c96836f149c9ce87f50313222c0db8558830314fc004818109a601a40c484db273a1fd44208fdd1b7606ee6cd823104b50626293939d0fea222c72c85588303133c26984db273a01a459e87f708d255a441686d514ca4e9c592416f802a04a429f80e1011a005c5f5830115aa134c29d806902de060426d8bca8303133c004845306d655a40f186f30dca0b1c401416f82de136c5b68e4f179d05be29295690daa140c8ad878e8253023400b80b9002a09e40c084d300d2392c6944111a4ea0f9a070c08d002e133c0708527022214fc00a84dd09a601a429a84691c26392c1588b3b111615642228db88223038405c961b09a600540348e4b09ba38ca070c11102dd0236aeb95892bae005c070801f011a149c094853f09a614ec00a8203273a13743fb87f5105a222c2ac830516762c8c1ab9568811b05bc269853b002a023471f82fd09ba136c5e88bb5047e0b6c414815282df02e447940e1abae007caeb830d0efe005c267816f0a7e038429d81bb002a14e4101879d0311080e5a6827f128658b20ddc0e12bae0c343bf8017099e14dc00a879d011a)) (q (ReplayFast.packedGroup 6 0xe6c764424b876e0ed414d42378852577c1dc83a3211908c61cf816e845b1ecc3d8872306ca194c3eb422992a6413a10ec21d1a56264c42a421d9a5608741d583931d91087675e839f20dd07f6189863f03f9036610e8d8b0276036210ecbdb023b036408e821d1be208a46f7822ba1f613a42998469108d08a610e8df101b204741148df3063a0d6c41f90eb04564ce427b8e05149225fc690422b81b21c0c385840b021e355a114c21d1be2047406c80318a6613842348691064e00c4881421d823a03641dd884106b63c646f991b91aad047610e8df3063a08a46f88a291a422d4418e852d21be319c187811d1bde377c17c834126ba210438c85231aad08a608e8def16a2036487d8d2119b2331c633421d823a37bc6ef80d90e4e0cdc05a92cf1aae17443818103043a28e4690421d85f22d4408e8def01b21c9c6ab8ddf02060c643c082b91be2264463387d7047a0a4c9d18994823b377c5338df3066e13643a48b51016a4b3c2e88703043a0474690879b1be214b45549351139a039c36a8c67061e26640af95d8843b299c6f992cf016a174406c83370a8a1e0407d81030272355c10e84891be24a6469082490fad08765a8833918ce02c4411856284330cdc175420d864a197c9664207863a4d7a0e7c4690dde24dc9fa893c823b047427b81ce840716f438341f789b204720f8c533140d061e37b90f280d74ad4212925100d649bca30410585760924197830f020a52b4a5586e70b1a061c4c441efa08656e482041e3899a12e46d041db9b3a4c6c6c941d18e122a0a0dec4f308a224da0b4c169120e05a487692cf16e2225c36a819909de0b243ba41bb837605a60b490fb18ed05a601a816883770ce40dd815526ba1c6461b41bb826e546419c815529c6150499c8703125a303a09bcc7b037606f409b81d11896076c5b88727191243ec6438257132e1d240bac2fb063a15048888d552b3a05d49ae41db826e07446258d210e4e32245b88a2901e2321c5788b8b0dde0b7c1619329296e316426b80791ed6231475941d1827604da0decb71026e06f409d8c4a837b06f43fa88410ebe30f20decc3d026e31ec0de8c8721f634840e88a1a837b53ec0de80f11a4106f6a7d80e7187a31ec0de8c670dee50e462c8af10206135cb0587ef10861d7a0e8c7030e324b3c64441bdaa262d720ddc4ef026d06de2708724836b0aec137419b85da1dfc3c28e572ae20a020c8c03501bd063e06a90d9024d062e220952683133a5c7d381191ea9061655c809d17c1060e5b7862b17bd06065bb8e3b17b505ee16f950482ef1dfc18894430c22560a0bac6090d82165447f40038006276a0b7c003089905ae0018b4282d3000c5774163800631c20b0c00318c904de0018c808253000c5ec412580062b5a084c003089503b60018be481c3000c6b040df80062d3a06cc0031bcd03060018d1e815b000c70340938006371202bc0031b6901560018daa807f0c0c7f54031906e183c54c401989da125a00ac1d502fe25b46f48227002a00640768055072202b408480df01c200fc0fc81b91f1e462c2d383e107ae0f342b880d90182462c2c58f8f22da169c30682df04020a2c04980690062015c09291dd02ee1ffc42684d912ea4fac7af91bd1fcd049680584a11f2e04947c6405780ae05dc7fe8f61022a3e6202bc4d9212d00c602b803102d241ba018d1dd0ffe213409484a100623d62094d07d27d63f92018c4a100623ec202bcf631f360454802403f844e015406f896d1bd205fc00a8019015a03b402b8163018210fc01f86ea818303043d440e19bd205fc113801500320154076805705be0cb487b80e103f206a48f782af0fa6043c47240df92da37a46fd8227002a006407682e302fe015405681090dd6117406f8924821305fc6f48227002a006402a80ad01da015c18582e312da37ec06086eb0f5210fc094810902c600fc06f813724ba04f2094cde9002a089c00c80ed02fe0154056896d01821ea421f85d105be507418581b3034e07e48c5916d0b52024c50984ed027902b60b0807f0211015e113896d02fe0b0c3028cd30015015600a8de9044e00644b6805500ae172487b800b0c0d015e00a80191bd2089c076805512da05fc02b81f1030a39d202bc227002a07e48bf8163003237a4076805506160724887896d065a015ca92808080af0b8c6fd817f037a0b0c09e813701821bac3d4843f23ea00fc06f84792cbd0156056896d1bd20054113801903aa05840fc817f2316167c0dc80370b52162c2d3860d1f1e008c9658201051604c402b812902d63f7c8e387ff0d123fe40ba920700aa3eb20b5c12506ce2134344816b23ba3f420b5c1691f9e48347c841699ef242649f68fe08253240c8e387ff100e1a24429812907260ea41b484031e3d04a6094906f1f5a48347f94129873a48ac7fb40579fc6471c3ff868900ae05a491581291fe905a67da908d241a3fea094d22b072e400202bc1251f5e3fd402b906a821304a40fc40ad8032116a01fc5d108e60424390873c8033089c00a81c91bd225b40bf832d030619d400c85c308ce0c2c01f4087810e2b440b48ad2810f2f5421d8bca807f37ec06d8131027a04dc21f852f10250066323934a802b25b46f4801906160c3c0f7822702fe56bc0dc81b52cd600fc00a82c30bba0bcc04a8087015a) (q (ReplayFast.packedGroup 6 0x15c1dd8dae8427537c1268e7683bf012c68394df047a4be20c7cd4906724db405a8155031e109407d80570666151c3d8870303920be49d98171044e086a0c7cd490262084ca84411d943e4a6418c8db90e4e352202ac0570666249c9df852d1b75014e0298047966e011c62a8055063a505442087f528762f2a02ac11d1b75011e08e8dbb17960d6c42080570672011c6a4883f21d64bec1124047863a015c19c80471b7209c41ad404783be011c17d8055031e0c7402b8e250682341413f8547120236e2143c64d1fa509fe18e8057067209c641f884121d64c6c112c3bb02a9011e11280471b7109b615d828c808f0bec08e804700ae0d0cae3809381262102112c055008e34840efc30f05f60c7429192c480ab077c5e5831d2c6e20fc08e80471b92015c2a382f5067238144c7886d0a4213dc02a8095040e115432689010e0649b47228db92b8e05542c4840a831f047459e818f03bf28a45e5418f831e047459e805712422f2a0c7cb0f023a2cf417d833902aa1504ae38db917960c3c08e8b3d121a03046a485232881058e62c8d2110ae32da08ec31d1796058c08e827f06b6252441f89a700a9047602b8bcb008e0c749868b391c4a04720b1cbcb00ae0ce40b1802f08aa36e45378a6702a9058e6db8047863a058c0c78bcb05f20d0442087f5107e43ac9fd8046831f43f45e5831d068220fc87588411b76012c19c852d031e077c0aa92fb29c635246598857277e341a0efc3bb00ad058e0b18b36808f0be4025831d00ae0ce459b8c5526fa027427b81270f4a039c38181df02aa1c240238db883bf151c8c2846909c2102c1fd916103730dd42c4418f863a36ec4aa8c5482c704141a140c1863a0bec50f91112b3a0f6410380c11aa904de0b190c9026e434a0b1c1630e961d448624163a1961d3485b41378e9e430a049cdbf0776372202ac05521d62f2c19c84f70a5a36bc09b8db101264ce46d687030e121c2c0aa81b71a9104de5e5852d1b5e14843cd8d05115209fc4c7410590821fd45e594b91b4d024e19c8047a1f6341c997853321f62e8437784ef179602bc1158053008e024c6228d8117160b8417982dd0c36151c5948937013a10d4093818f0fe61fe4037882f0fc220744ac80d103be4d246a480b702a232b41618f7102fe08943b785fb0c1a1632049c4ef015e08ac0298bcb265e00bc18e8093026e331c5a8409389de02bc0298b8b05e62f2c52484f7040e1c0c18e833f108a1f244fe84350549011e07380f1092a125c6108cf9008e107c5158d0480a72f2c0dc80531b9e024c87d8d0d05fe03c4ac4932f1742361462f861b167e02740938915131d014e049805302763612029c1b9167e14b402982b321be058c62f4053967e567c686804b0a5a041462f943321c2372c0298cbc82c7510429693bf1a1a0c3c29182b302c506e66e68bcb037236141368dcf2532343459f852d139a317c0af830f04e2039c1378d49056625dc88892630daa186c04a942e84e314b417c8f7504e2186ca948cbc84db2f2c0dc8d85050e0be41368929024e36c49fd8b3f013a317a136c79b1a1a0a1c049853305f21fe43fb87f5103a20b44208b3f067e0b5c16a95590daa1e543cc861b062609b462f428781e21e6c68641b98276024a023c50d2cb100be3c3868d058202a498690fb0a660b1c30086ef1d0e49ec3cc9205050e08ac01784ef0bd64b74358846b08da1764023849725a203e401b81b8808f011caa742878f0e1a3416080a90a660a1a160c2c12b1204f2163cba10f0e1a3416380a90d4a565409e42c7adc214cc277927e84ff09fc9dd4267aca249ec09e42178a8a05a410b422da7f22cf40a78b50842f116c73041699dee14c42a280af21fa1c9c6a48201179625ec05a92cf28ce01a492187030c1a185430993a102d2085c50d8d06842f0804a33860d259e1c8c19b831f0f021f5c37b940313e6039c1168095299d05a62988339016a198c100872711420cdc4bd8ef721fa352418f87810476085c0b4833b107e20848fe80b7084a51d43ee80e329ea02ac218847d058e099c7b242c793da06e210bc217062902be0578201069d02be0a48d7f2c6243ec299872717960b1c4548c9115fa02bc60642c79d1a31f422d42c189de2202057c0f105ea0274093898f0ff20b5c64f82b3103a0784057861b0dda49ea15fd67506ed0ace18c831d1a9d0a962a38e60848316b40a6848b07f20dda075c0ff048203ac23287b680cb019406f429b91fa0d1c97c4253861a52a2097c2f929aa4f5436a861b13e64a94073812f0ca5058e29682f906824cac42086d50fea4eb44f940c18d82182438b88be80cf019c93a4035806a0302054c0a90279058604882f081432bfc0508160815302a43cd8162849f35cc532416382d6338407680e102c60304181816b2c860284713423782460bd411b424b865e0acc1578131128d08de04e81dc82d701945a84129846e093c12582531d8d04962b88944814302840b580a302490286050809d025106160ea818507ed09fe0ea827f279602745e44293850223e2142c5c124c10a0e57f836d013a2ef2140c93d008a43ca13fcaff279506fe0dc81bf05424ff213ccfa1207e04547b4427385f209c688988d684df0aec74a425b9f8a3b8c0898f8a84ab3e94758811720a5094e127839d1db1093e11b824b0766) (ReplayFast.packedGroup 6 0x11a14fc3b1008d0a361d68046851310ec023428589be011a13fc447008d09d61d5804684e30ea4023407380e6011a131c3b5008d098626b804684b30e94023424d8746011a120c3a1008d08f61cf8046846f0e7402342318736011a116c399008d08961cb804684430e54023421d8726011a10dc3b9008d08661db8046842f0ecc02342138bc6011a0b1cab902c500061ce8000810b08d404241cf89c2073a106c39d08010826065823082b314dc0ac41f180a20a12035c3cb00d507be2bf82d282130424368419183e206420f4c2eb0321079e29682b083c3023c79041df81b6204a0eec0db114d076616e92e683af168c2074011802209820e5c52f0a86102c23490f30bae124c8b98005048105260aa814900d107261d38046838f48642348fb8838705549ab806883831c7c677418f8c2e147a0c6c2c9286901e624783ec80db01e402340138bb601b40094163830a31b207cd17725ae004400280f902c506263368bec82d3136408f416383122a7408a81171d150566374945682973d4c0a5811502323a620a5cf7f1eae045c748408d811a0fc402341458872011a084c53303210006084800310e200049f2412d89b25b5200fc01f169902aea3a87dd015504a698380f125bd04761f78129008d041614b90ee81e70fac10e804681cb088402340af93525bb2052c4b109fe12ba04cc5350a5a0c1c3fa90ed056204b49ea85190a11024e95f841a80af043c20487448013136438485410011011e0238d7f0276015a02ac7a32605014e2349254808f011c6de80991b76014c02a80930636026487e8341108a1f240528db9108243b45e5887f112e1fd495e809529f6039c9ea861b00ae02bc36a802b107e048c3bb81450d1a039430e861b0b2a1b5436b924f051210d433580b50ad6198c3e1869d238e1d447f4905f034240fa072c3370a6215143c0957f06e6107421783f9041902be049831b00a6026487e8341108243b45e593d50c36225c36a87f529f6039c95e8095014a36e488b887f0d1a08b4629964f1a09029602b809300a61a3427782168133015c29988a900ae014c02a80990d1a0ce411d84ef1b72024c18d8bcb05f20d0442187c70ace133c96780b50e0617443ab85dd246a07ba04cc0930636014c02a868d06722f2c17c83410132029411d93fb02090296052833900ae0154029809306362f2c17c8341108a1f240579631086a40640c685330f2a454413a82cc815f58c421a85330a8a1a348dc94190166122439b81550cc608ec34d903f0c361e5480c920b1f42128493b902a8133014c0528db900aa015cb18843501260c6c5e582f9068221143e4866b108220ac41f8821024615143468339121a02bc6a4833101661224175866304762ba4587869d0d3640fc0e191fd03ba02640ec85e10c421d4425e805101e502be02b80af04322c3a057c0a51b722f2c049831b05f20d0441f882f00ae0ce401884cb02a90296057805681272f2c02a8afd00a6024c65d8343108243b43fa887f257a53ecad4889727aa303404a80e713fe3242049c33700aa015c29988a905d62f2c606896b1921014e02980e500ae0474052809302963722049c159014a127408e8bcb00ae058c049918c82c7029402980e50296015a0acc0a500a6039402a8057196e052e2708ef6814b04745e58055029632ec072805700a6015465b8ef7099e14b40528db915fa4b3c38189fb19222734606864d0a5a015413694c9193e0d4a0a5cb3701ca015c029833902aa36dc77b84cf08aa0c6c08e8bcb05f21e040528db9259e02d433188d7107e210441787f50296070416c81c302d2058c97c8d4908ee056404a898f1a15058e029805701ca115418d80a502c636e20b4cc5d02c74af497c809508ee35220a5c31b023a2f2c029883f108620843f78209016e10946dd80fb257a031c08f411d979603949fd814b0636047459c8c5902c65b320a5c05301ca015402b814b196d058e07293fb18b208dc3cd8d20823b015c029814b01cb2f2c072811d167a015457e8b35014a36e40f48ae90636079c587852b16a2269c52680950c36532208ec05501ca2bf418d805716a22cd498695c915d103964b28da6814b015c2778053014a1ae407282c90be90396683805300ae4b3c381833912f605543938a1b1a9102960528bcb05f2015402b80530e4e327c59c94bf01b1029602b805300aa029465b84ef02d102965518056810b151414f405580a62f2c04280571d1a01540528b51288e3722052c08500aa0294a198dba814b26dc59e408580ae015419a854505d61ecc3d88bcb0ba219f41a188410fea206ca008085166a2c3c0eb82591a9102165e582f7013a1eb430d81e105ae263c68340558402011c02b833300aa2ba459f87811d1a2d444938bcb21fa2cf4091877701ca2c3c42b94df1a9208f418c8f19107e210441a87f521da4af4a7d96ed27aa00ac042861d038e0292072c047167e047402b40558666015c2a382011796315402580531d1a249c02a80e510ae058c685930f0686341442087f521da4af4a7d93d5112e0254073861b0daa55fca26837304c503965e5805300aa35240c78db9063238943af8841107e20bc02b8333124e012c2a3833903be05540728213294e07243758a110396086a0e4cbcb0426012c0e4821a8427015c1dd8d0a83930724109421b9796))))) (q (q (q (ReplayFast.packedGroup 6 0xc403241bd837a01920e7c1cf00c90f7649b80648033006403243db924e01921ecc97500c90f4e52580648787120403243bf941e01921ddc3bb00c90ef653e806487734b3403243b7954e01921dac9a500c90ece49e8064876358c403243afacee01921d6d0f300c90eaeb29806487534c8c03243a78a8601921d2c4e100c90e8e2778064874313b4032439f89d201921cec4e700c90e6e29780648733151403243978a8e019209dc13b00c90e5622a80648727114403243918ad201921c6c56500c90e162b08064870314cc032437f8a6201921a3c34700c9087e92b9159043d0df6537806486e7019429885c90d42157434240a381462b3a1b6c8f706da542c74e436d8232045c7ad40b98ace0192049c0b901262d02072c3ed01c900ce01992b686d345d41c680e486cf019408e8435015905c60b8806486cb005c303435f9dd242bc11e909c85b71bfc16d4357aaae1f2a1a9c06d04fe03521a8c06d04c204820b7c16f0561049e1798126828b0c4c97391510ca21b246774093828a024a1a7d0c3213e0904864434786120cfc4ba829f216d0cfe10d82a5210d0c261848ede8677098c11881c91d6d0cd600b913480470c8c011433396a61c245ab432d802e10120f4c33703d10c2e57f8c61013a2f52017d30d005e10da180cb4915ba028c57a40df80ba037a155d061049f412c11290508403420c82f9097044a06cc85b41578b26055a00ac00b0029063e185908304023b7a0b0cf5d2aaa1f74212414182c2063a09ec7810a9a147a06fc52f01021f7427090e4817309fc14480d8804704f483d4017804602e400b90568047008c06f8567028217f42b692730362168c811902b044240fa0a0c02301be159c2fe814122d2168c0cfc30b049d050605c85fd0b46050482582a51d6905062fc856d017217ec2fe8e4302e25b42011c5a30bf217f4011814108be067c8b4830b05f9067e7518ff9054a0aaa0a0c5f90bfa117c01185a30ada067c93981410557159c80541419ff208847ff40238ada17f401192090172168c155904b045a4142011c5fb0bfa17e401180b9028201b475a41718ace417a0a0c8d90b3e16842d285a30b1606c47eb8171043e3cfc8219023208e24c4822803302823332011c06b0bf217f401185a306020c2e185824d054a41ca180c45f05fb159c127c9f712ea08061169096804717e42fe856f0ada49cca3385fd017206c42d2859f0b1608047eb946f2aaa48fc011824f0ffe1a249039010849f405c8e3416d8b8a0bf202cc05902d9034e06990751d72093483540d381a60a94116908a81a73b141108ece8173168c0d781b30bfa02e41808017205a17ec80e85a12066093c9078f9f0b1617e42cf819d205e15b43ea92092c7a40d4069896711b102e60d7832d036617f405c903e865b159c2fc956081a73fb462180d320610b1691d9308849f3aac1169024812703641448b50802f17e400b85a30bfa15b45a88093049e49cc0368ec2849f024c2d185fd204606c4191416b8206093a049c5fd043a09d42d185f9002e16842b6809302d624f41c34093812606bc0d88eae81273aa40d99010807b09d477440178bfa051413f8b410bfa09fc19684350b46167c2d085f90bf61bd42168093165a09fc5a982fb04fe037c3c3893d2dbe58f4034803d2b8e0c8caaa8016812717f413f85fb0b3e168c21a80df16a648a41fd842d0dea142c196804b0b422b5494c8b13058a154c049432d8bfa09fc06f85fd04fe167c2d0927b16a907662a282130686210c3e387570eb21c0c36a81d90f610cae207848d030715b40c1800f22e50ca616395c685b3193c1b982d90df22ad42d94325a61249dc96b912483b7076c6cc43238646087411e8ec286473b3413a9072864349dc98487b4863f0c7c83f821b21090c7e14f82a5216905860b0851e830715bc1b983fc830306045b8862d03050c561e18487057e0e32163c2f905ee2dc2160d0b7043242a2127c26103df01b408f40ad860a02b41268259216d04f676b822d212103b6209848c815b3b34848909b0ace086c84b400b844e002a021c249125a05fc1fa804300fe46c4878400b858625b40f7817f00162ff466985f10c8102a616382c1044a0a3481340a18c7a49ea01ac457027a115c01a8453016208e406f80a11e1900d60768b6b01da0ca44cf845308ae037c01a868d0152522c05640ed88ae04f2070c673151d02b607080ad01da1b74127430da5be00fa185cec304423b32184cee3051a3b0a183ce7d1cfe088474143059dbe3b8c1208ecc85330a647958f1f04423c5a14cc2991e2a089478e429984820a3478940b3853219cc0594041808210848f141f19d963b741108ec0817307c48bd80b91d590c06180826303923a9a180ceab054a40720f8d02b049a3ab20a0c1410b8207c4304880d102a1b6495142fd803a0a3c24d416f90de05ba177c5df0e1a1d5a114c80504524134253905c8453128411442ed8276037a175c4f313d50b8615d948e85bf0514109869e829b49c40a682bc85b71b241c0414d8ba2053216cc64f0b5e1e520c5c2f90315034e30480d285af385c7468cce85ab2f545f3814f17d50b4e29796968397150c0e59314858f4084814822120710b0680f8241203501ee1c8807a82df0e440b742b387220d9a158c39106f9011e1df804680ef01dc02342a5875e) (ReplayFast.packedGroup 6 0x100685090b3047a3bba1d8c52d0a5637620edcd990f3e05540ed92fb2a060c5c6a090ff196106de09d83b105da048c6c381b705110bb61768b2c87630ec421a8401072e10bc1f08b52885f299c1be8b4c880310d4200842d872e0f82200c3b1086a24ec19c8dd714ce0df40aa43b18246021c0dbc3970779048e0db8be7036e10d4049812307020ec41128dfc876306dc21a809302460ec4708839702760f742008a671c19108e1c08224836f06dc2208123086a04ec200842d08460e5c1ee8b53085e2c4c56a8a670a562d3452486fd01ce0eb2217c31d10da2b52216c43502460ec404941b78246024c21a81b71bb60ec61d083b0836f048c09d8401086a0e5c1ee8dd701260c74a0d8155073a10b417c8469036e3544abd84f71c0a292468780e70dfa0af20dbc381072e1dfc234851f05f20c743a281b717f61c0c30782072b0613dc7028d0e87bb0e8c1ee442d95aa11045ea442396ae11046ed412388462d4409d8401024625945f3442382761004091844116aa2b54b5894408247048c09d8400824710d41cb83e101b22d040498dd917aa10141d0852d02462d0419c8777149e0d0c41f884110861fd487687ef0f8e0e6c1dd92bd27aa225c0f38155019a025c34a86250c3a1b5c23084d905de05a43ab87e9094a21821fcc46b0d920af200ec5b70bca474c00e43f1817242b21cfc39702710d7e7618219210d0cae7dd82711f890c966ed828916ad0c7e82b9061046e414218ac5c924610b162118fb6857f0e940468393074a0c22111c5c904450576917914702b908961d3839d0721045608a8225043a09c484d4115a0f6045485642a585461d02149c2a5085a0a4c11e8ee2854b42b484882591dad0a4e11b842c844b41ec8398237210d045611290908037006c1af80738172006c774909d049a42f201ec0ed03ad006e00d8ee9007a0a94039403d807a42ba039c0b92179006e149801b022a01cc84482bf058a12ec7e1848702263e22162d169201a0dfc85a82632156104c11690cf058a4b5c0e184a31f850b162e283a70a3e13047e1828f003a204443b81130e363e2424790c6857f4224149801b022a58f40cb81c188260df209fc39f074e07041fc85fb027d0a4e00d8115211205f648783a706560afc003800522e6113c2b6848b052504567368e5b0b46216a03bc84927b501ce00d8ebf1dc2168c2e6807327e20dda039c37f1c6e58f41d383a5032e104c1c8401b80e63afc71b80771db6085c769801b1dce123c74982c506fe104c11690cf02fa0e9c28f84c1022a3a6a162c5ad06ee001c002890f089e0fc200dc0771db6085c7698e370036433c118c4c3045a175c984832b22e6001415f422d86fe104c162401b80ee3b6c10b8ed31c6e1b0400d837f082645a4750817d093a0e9c28f84c1017a3a6a0bec1c325ae128c74d401b80ee3b6c3a88e3722fe3a7c00d8e93121e0e9c1954077874a01da05ec74b02f901de2d88ea10746121477389b91d1212ec3ea92771d36433c772828f0e9608146b28325199901ce0398219017242ba039c22d043601b403980770432429405e83a71cce45a4803823106560afc7c18007000a044c227838d23063ef2118c3a7093a086c10c90a51cce01b41bf8413072a147c91d8b510982433c1098fbd02da044c3608f83091e42ea05ec5b1200e16ec96b890f137249dc7de84211e9a42e47968205010602f2116c2190bba0c7c05c907880c3018401d831483e33da40d881ad1ed9067609d8154817f02fc1308285033a08b4126823103e23b5444e83b514763a145a68aaf17e508b67658119054a3dec0eb9070833b23440d990490442413a05fc0bf1dba06c481e40bfa12a08b411e908120ba429c44e81d727723cc47c290bf02263efc0ce8131201202fc7a7442da1360864766442b885642a476f823d212d10ae2158263049a4242215cecd04623b5a0bec6c102d903f61cd8efc817b02f407e817c817b050c3dd87db017910a62e48364867f02e41a3430986120cfc85b829f210507460e8859688473ecc10e8fba883b0c744c1425b80de238c10c825a862b2b0c18a440f8cb6195c0f289d6829704c40a542d388c607e46304183921e012c23483a70736147c0c18377081e001416941c9874e0e6c87241458392051219dc3970721034e069833b01a6107475d821d1d8d1076069823d04ea41b2205c3a70a1e0e42204cf6f022a3eaa0e4c1c9042e10220e4c40b04620724837440b881641da20dc28d2135105e1128221216d10461209086881708848464409828a0904146906a85a70e6c1698007136510166eb8e131c1a4c3c5f4440386fe4472200cd87165a11046cb4053874e014a1fbc3a706ca0cd435543f5863a053c5aa40538736014a190c39906410fc61d3848a87df101c06c4145828a41d4836823720f905160a2908b044a428a0a2c21d04e2424a032c14500c906de0db8064805f00bc03241d983b2019218ac31500c9037e06f8064833f067c03242fd85fa01920a6c14d00c90bae1758064816702cc03240a181420192169c2d300c902b6056806487db49c403243eb93ee019216bc2d700c9004e00980648397072c0324187830e019215ec2bd00c90f9e4f58064850f0a1c032414982920192042c08500c90a061408064857f0afc0324293852601921f0ce6100c908ae11580648063)) (q (ReplayFast.packedGroup 6 0x10a4a3040878b9a0d92042cbe703122e1a001c13b010e0dfc05f8163099e03843a4802f000636745968399077a01b41be835d1b260f0c6cd8bbf016a4b3c29685d10ce604a467e82db010a3504a3d8743020605ac0ef846b15521fb407387f52dbe50ec20c943f189102161de8399005e02cc23b8085002e29ec1494003810e047c017835d02c6047c1de8087259e1f5438180e1281a133c0178003170e2fac18d82fb119e177408a89130525000e0b1811f077a4b3c3ea870301c25034267802f05f2000c5808b5506364a649a89111119e2c4c36a861b0bba1afc08a8293035a0594aaa400385f200bc1be815502c6047c967870301c2021c1de83ff099e1a34092816100da0d0c6af89cd107e210c27b84f910f21f1c25684a90eae0404001416185f200bc1be8163077a4b3c3ea8703281a133c0708c0f18ee0c6c2969263119e02542ee82a902c20a4a092c0e1281a058c267802f010a08d41438e530bba233a08fc087017e03840178b5717da047c70b852d253227346938c79061e295c11a815f2682088c143411f817e00bc6e9855f0c9231e4693809d131e39741178178810f047c05f8bed077a00bc56a808700da357a08fc11f024a14b40ba9623139a2d020bac17501c2049494c8749033a31840db8d0e833b05d4a0680e1023e049494c819d281a03843a4802f010a394c0db8e25162506de18792cf016a174419b802f07360df44cc808505ce1d0a0bac0e1024a4a6405f81630e9200bc6ed8d272c460df41d08c791c0609b43a081d1036e42ca092c11f017e04946ed8e170a56374c63c89cd16ad049608f80bf024a0b5c6ec8a2316a90496a06811f1ba6074c0ba8125033b2bb45118c0e82eb2d04687830b133504962958aa1139a2c0208fc0bf005e36745df8d87077a047c6cd8dd318922cb4058809d05123ca208fc0bf1b3a0ef46c38163099e0384017837d1b264a64b118cfd1892021411a8d410d161c3c08187ed10f62324052811f04b21d5a05fc1250276055405f8175177d02fe07095c7017e374c163417582c60e84070815514ce2cb403684cf009605d4624819d1b361e6c67e80f1061906760708a67165a00bca1d93cf0fe6186c87588852a06198c658822f0d7505d6070815514ce1d246e982351b364a6467e81db02be39920b1c39702c5059e11b90b682c700bc0abc39b07210496017837c81c30384085c02f08590386070813b1b31038601781251c2a0ef45f482f906fa37fc5a980e11aca26543f8816a81c3049470a940d199a2d4c01780b50ce62fa4967831b01c2042c04280171c2631d450f834d2942348c6eb861b05b6059a092c1251c26374c63a831d16a62fa404e898f0f36348a092c12517d104e66cc8125863a287c54395f902ea21041dd8dfe817f571c53382fb17d502a61cb83e6814733c40e4806384c2067201ac45b005f028c3008125072a00d405193b9016a04ec05c802f00da012c03180a90759018e0aa963d00c60ccc05f40a9872e071c0e585cb015104961ca803501464ee405a80b9005e01b41cb81d7024a04e41308b4d0bde071c1d98057052104e601a839501461acc35680b9005e01b409c8dd304ce02c49c88410827300d41ca80a303ae049405c802f00de0e5c21d82fd038e0ecc8b485cd0b421d6c13b827d0905049630080a3817200d4017806f068e00d41ca802f009602e4037843502fa02b2017c395006a00bc35996b70472028c0d680b902c6049401a81390402055a092c3c7039200ec0aa91c506ee04941144163806a0e543b9877525d608041fc8157806a0a0a051c0b9006a00bc3598395009610fc184406b86020b4c57f809d17bd00be01783eb006a01ac01780b9082e0e5401a93b9016a04ec1308155050a00bc03580b9072e18042f780a3016210dc18391e5076a4c540548280814700d4051889d033d02a6087829081470e5401a86ad03f245fc0cf402f80d602e409d802f040200d41ca8f67006a0e5405181f90d5a0882051d17f03560a0a017c035072a01ac05c813b005e06ac8bf8201050500be03580b902760e5401a802f05321a9c35183af014608041638f670d1a118c5b882d302ae058caaa803b0151055e51490b7212e3fa40ab85b90b2607244008155114a571c2f242d386022bfc6354299827602e40358035072a3d9c10082990d5a0b4c6d28410853300d435b8221a7820a0a100c03505d100be01a83951ece00bc14c91c5007608047828f0904423c0a100c035072a0802174c26103920552017c395006a1a8c1d7802f050a0b4c57f8410853300d41ca8f67016a0ba40aa833f0d5a4f0414c802f01460ca40b1433f8d6e099c0d991b104510ba601a81c8840300bc142820080d700d40358139839245aa035c035072a01ac71a817c80d70e3405c8397072a00d419f806b22fa45ec95a963d0b9a003c09c874505d2071c91d83fd0afe1cfc3b08ea4867f00d419f443f82fa0c1221ec3a30edd07261d281c8830702340c1811c887702e41a38439ac7a063a218c469057f0fdc15f43b9a2f6063a173c39905ce280436683b8877b0e641de442f84d6213a20dc39b0675079e1cd81e6882307e420842838506425a20bc43501590fe601d9320864b0a0c84b841b20e50a0e20b832481470a0c5a080a315cd018e1fc80628823118c57643258822420a0dbc1b70649) (q (ReplayFast.packedGroup 6 0x2e4024c40920bd011601580b9000a06cc051905e8057001401581b3003a415c1c5802da0a20874825402b800a353400e8005005609c482581ad204500ae0029061035a410200ec01d000a0f1c01581ad036640ac8208237206d00ae00e837d005a001401d808100be0f1c015801d00024924022848502f2415c08180491efa08dc0f84049a0a2419c03b8ff0808b018c82f402d800a00ec04083c7003a00b40e491e5090e4144034826102ce0ab2016c37f003a121c19d402b800a069c00281ab078e0c7c00ec0b9000a4f0401d8001078e0204007805f071a00740e491e522fe0ddc0e18261020616b485e909720163fa4915834f101a200401693db1e66234c7c3401d800a0f1c05c89e5071a0e14002803b0102017c024926b078e02e49e0800103860074210804b04c2040c07f909720163ccc9158143010620343dd80ed00563e1a00ecf5109423d12002c0050172013c00e85dd05260df41c3401d809e17740028001003a0a7c10c804520f500762ee82930bae176c2e98ed71dd63a8c77782710d263b0c2428eed0b1e1d2c00e404f80020144771804f0b9e17342e58ea31d9a1004253828f00b1013e0288ee3000a3b5c02780610645013e028804f1dc501460028051215a01cc24388e280c30e8c001888280a301440308073809e008a030c005090e10540d7950c80a309d41af8005008b121c12d4005800a0096215804f004a011485682631dc5011610d82171dad0096215804f05823b7a002c0050612012c000836d091e01140128261022e05e418283a704624862012c309005e012c76f90c3216e0964036909716a24f14039868f2182304c22d9277201608b424e80bd21890016017800506f2063c1b68cf1091e27940bc8261038e43143b08334800b00040308051004a00148be4025804a018684b963d093a00bc0438749000233c43b08767218a430c360916902da402a012c02f004a063c0438439074e33c43b09218804b00040128051822e3b32012d1e50826012c0cb963c800339340008fbb005e00941c980611f8a01447db85cd010e58f41d3813f230901460008fbb004a0e4c0288e9d049a076a030c0011f76076c0008fbb004a0e4c146824104363ecc7db83c71d3900960128e9d00a33eac0d68fa0804b0184037836d00a23f140008fbb00de00947db806101ca3f04017848f1f9601ec7c98027113633c445288a310021a2444881d51f4207340ca823b08663e7203dc2011f5501460008fbb005e01441f1845a80c3000405c8fba80a300047dd802f08b60f7c7d08029835e33c2000c43500020e8420d4001805200047d980511f8a086411b82171d3a3edc0308fc080a300a40008fb31c9a23440be8e9d047a3eda014c013005201447db823d1d3a06cc7d540518052004c21a804f86fa58f2014c01300023ecc7e28219046e3a748e18fb680270e840544001802600041b1843504ea0b141c58e9c802700a474e800100260f3c7db80511f92013c02a83ff00020d8c21a800306e601ec7c9922f109a21448e48873056208242e38f3b1f3a083c7d0407b800206947d0405180aa0ffc00085bf270e21647d0914f034a48bc7c9401380523a7402a816307fe00041b1843507ce034c1d582150732004c6a583151f3a3cec7e4820501962c044d6821f034a3e4a014c05500020f94054400180aa10d41958fc506c600a40008efb2db20334064851507f63a747d08f3b07ce068c1e8805b018a3e4c7db820f041a3e72000c4350656058c7e2836300021a543498fc71f423f240f684352c3a0e84088402980a200a40004051886a0cac1b196d90a2a0e841f340299f8a3e843498fc90d2a3f1c21a832b03da02c41ff81632c3a084493a92391f3a3edc79d85c700a205ba000c00100062d42000c43506563f141b1805507fe058c0008e9d01e600a40658f3b00ce3f242da8658800310d41958055015201541ff8fc5086a0cac1e880011f6d01560018122804b3a740ef83c91d3a3f0408c8f5b1d3a02e47e0821b03a63f342eb83c11f660e4c02a8efb004a39346788385071a01ec7ce85bb11623f2c364808d08fe147a046c1cb127e023c7e38f3b080e031c5a0407b832a3e8202ac07b03ae3e7402a83c922d1015603d81d71f3a456474e8fc104360e4c1e081d31f9a12fc02a838d092101ee0f785dd011a3a747dd821902ae3e741b58fc11d3a086490a848f19e23cec7e580cb0ea2163c03d80271f2608060d08fa082af004c0ab41ef9d3a3eec1d0821883af3a740eb81df8436076e05c8fc083af3a742dd839307920f047e08fb3005222c47e5805599e209dc02a41d387963f141e08fb30b220f3474e802907923f042db874f29da22948a782b283a348ec8af41cb805e468c9b98fc91f8e1a3c1f741c7894e127c7e041b78b520e5c28f829712f9067601d9554822b04540c4c0b9064901a6034879b002105fe23683ec82f30554129806880b348ac912805880ef01dc91541759daa3b3c24f8ec482cb09840aa416387260dfc1124161872e0a5a0a4c3970a3d04f614281ee824b198c0bf824a81a70fa4069411f873617443d5802f02921d0ca3d95790d9a1b240928491023e0f048c58fc7213a128485e41258d9a0e6ca3a91a30279047e13383db0cb5038632b8cd90cb501ee2dd804d29da494c03d40bf97d253ec70940b3866a) (ReplayFast.packedGroup 6 0xfc201ec003004e0e945a68b510742084c267801f16820d0c0ec8845108602bc3e487c715da0b7c3ac83130c3635d2013c00300be2d4401e8b4d09b20184054905f216e06b410985df1dbe06540d0900b1fd2013492f8027056902be00f8b4105ee28acae38ade815300f45a684d9207d018601e8b4d09b2056c01e94f7169900f61cb80a908d2007c01e84c70e76018201ec003070617340e4803c815301841cb8003003e02a40298469073646e4057851f01a639c2057c003003e2d045a880af01e607d46f48aed07ea0fcc5b140d38006007c5a080d316a103ce001801f16a22d0406990cc815f000c05740d38c522d52057c6130d0102a61cd8061021e0e5c00f8b4100ca034c5764061963e017e00f874906722d04145831900c2055405480af01e6051c0b7814f0e7e194486795830e16017c4368b1a829f0e5c3a4828b067201840aa80af01e6051c00f83a508d2053c0b78173070228043bf851f062615dc1c18bfb098e0e5c3bf81330f3656f20b9c39708d20e941289537099105be07980af062615e42bf880a829f000c3a48b5104260a140d24147872e0c4c23483a507020d140b78579095628ba079caed003e2d04069ca2b15a902be001801f16a22d040578b548153000c00f8b4116a218b4576861b0152046c001801f16822d443148319163221b456e40a98006007c5a08b510c52186c19c806102aa0c64ac1839b08d22b744d3809500060e5c00f8b4116a218b4576830f0c36057c50140618152000c18c8b5101a603cc387801f020628e426c8b4125f20a541688147048a05cc46b883f108607143e388fd00c21d5a079c003003e2d440a78b4081a7000c00f81030e1e0c645a88b411472053c00181030e1e136418c8b5101a60cf441f8843105e21e43e392f9052a029447e8757048a481c2f0835881a70c6416892f9015320cc42190d480c317841bd4023800611a40e482be803f007c96780a8803f000c01180a900c2007c19a944b01e501860119309071e066a00fc023003e01841b3402187260b9401080d282b706bc81f40a981522d5a079c0170096007c02c40a980060bb4054831d16a2245c5aa8ad512aa2bb45148b13018209b458f40c186721d7c06088410a820eec0aa404786c6011a054c003072e2d4417693fb15da1e4c42287c9003e02a415c8ba1045606f41ee801701e6186c20f8435049e1a7a054c00316a20bb49fd877f003e0ce41bf8b53065205542348163039210c40db81a700ae01a6ac182cc805b0e5c0544023872e0f9c00fc15b074a0e840dc81c3090a007c1978069022a02e401181b3005a415a00fc3a3003d070e176815b03720e945a683a107460ce42678191000a0e2407d834310861fbcb6a8b1728362c6a0dcc003072e0e841d2877f07460b940598115090a09ec133415b95aa0bb40dc8aed02b62d5417d83a5169a571c94c8b5700060e5c1d0804b074a0e8c19b82e5065a04545898487090a3c9c13d964e82b70e8c5af81b915da2b6c29682ed074a2d340ad861b03864efc58b41c38a5a0e8c267826d16460c64081897724c62aa436a855482b752c49ea8f75012a238407887cd162e46340ad8b0483730bb40018b5116aa26dc56a41a981f60012088c0172c7a4c2408841a78006084c14283f720b106961fb90b682f30e840bc419f802e037e0258059872e0dfc1c8800501be3fbc07680588337058c002418f8efe268a0c4c39714bd01ce197839e80b7016c02e839e803f1d0400f807280870aec02140e1859203820c1c3a306d105f61d189fc81b70e4c06d417987262602085c39b146500be234802e80a70e9402940c5ad060312015c10b0055015e1d2805682eb0e8471c416f874a0c9a031c13b00c505b61cd835482cf0e6c16c4165874a08ca0abc00318e505160018d628287000c665413f80062f9a097c0031c1d048e0018e0c82370e0488d41178b4e103a088c3a30ee503e61d1877481e745ac07c40e18a5a04ba06dc3a113bd03261cd8a5c818b0b8c0cd40bd8006024a056c3ad07660e941b883c10cc22792054c3e70009028e0018e10811f09dc0c8408d816a4b3c3c08397073610941b68dfb002212340e880e4810f0d5c08d408386221dfc17094428103199433486d90ad6090c363407d863a38946a8407b8702064403bc491003211b4ad24073817242cc00287dd238a3bbc2008219241e432a034d2d713720e7a02fc46f15bd00be1cb8403037100ae1cb85a901c21e14307848c802f0e8c00b802f00be04740a2803b01020174015406392f6059202fc3a3002e00bc02f8061864a25a4002405f886a00bc00b83a3015900be01792d7000900be0e48017074600bc01e83a706fe0e440258005068e1304960403d88b6060a017c3a3005e009200bc05f002e17c406d81b30ece0ecc1d183a7004a00f41d6405f87461d840d981a90586180416581552c7a005c2f880db035e0e5c967826100c201b41f0845b00be0dfc2108413083e147c0fc846308c22bdc0618ae480c30184091845b02e901861bf83eb0721017e002917b033d01661a383b90009008603f807d0041014623483a500da0a1410981c907ee3b62027c39b07425042022c3a127dd00760018d96800b0114015801d000a013c0d68051017209e2028c03715260622027c04500560074002804f006e2a4c155404f8056)))) (q (q (ReplayFast.packedGroup 6 0x27c77c8cd9016100be00e8bbf02c6361c0cc822b1b3500960bc8017074643b404c88970daa044403580f8803f015c02c401ba88a069200ad6ed17c1003603f81cc8003013409d8001001a00545d7831903e20ae45ce801b0456055200dc2f50696286ca4d8bec802b512c5f6831d03e2083401a82c30dde50da006c13f027600b45f6800d002a0ae415b8beb02aa0bec2a0966312121c0c4968b86802b0034161802d17da0c745ce9637107e43ac17a800d027e04ec723815529c6598c50c8b870e060492006c02d17da0e8c09d8baf21aa20fc42090eb10564bec0aa800d173a08fc0cf82f502a5003609f82b917d60b240068b710c5603142348165096a03f408281c90035003616486f708d2061c25a80fd254a012c0d381610ca5000602683a302760be40068001003e4fec00a8025007a04bc6b3834b02aa12d40c380fd0392012c00b81df01da00bc12a403d86b6210487687f501c1009600680251452273c0608cec804b4fec1bf82f90746359c692834b01e2055403a84690daa075c0858c96802b04ec00693fb00020be401295491082064c02480f1145200f400a8cce809343b43fa83a31a4a53ec0bc809903ce039c00b83491fde021c0244025825e28a413680f2803f0134000831d027600340ea801f0516009405481cb10da017c079402582760134000801f063a003417c81c32a92293c41f90eb19b2391c1d88dd902aa3814afa91110a82598c38885950c3a080c3d3401f863a0be40e1807d2a920d2c42081550fea43b4064822b1bb1000600080a3289600b40a280a90632070a000c13b001a336400f80011c2e349c0cc8ddb004a09b46b440259e32210442187ef02f20eec0b58154800304ec4bd944b02aa00b402a8025084a000405b810304123542012c3a312f6512c016802500c201bca7a91870316038c0278d0e80c3512c4bd83a3004a035c17280e506de30e472981c3031a343a012c035000a296c012402da89625ec1d183d3005a01b4031401f81e24efc1a1852d0762210c70b83d30fde077c036801e801b018405f80ab057203dc4cd8d271456003468740f79336309205fc3a3013a080463c83d312f6512c036800500c7296c0318ede81570e8c05f815718f231dc0cc897b289602ac63040bf817e05bc29680a30372512c18c8144817f0e8c70b8a2b12f6512c6ec80ab83ea00b4055801700da296c73d4061863a018405f80f7013a06e4a0a852d07622104422812f1a4a1fd43f086f7007e256c0fc40f7863a02fc63b8c252bf206ec1dd8840817f263c50f809d18ed018618e806101e2263cb1b8201108606f43f781cf040e0552030c2b9063a03cc61281c3013a1e4c6878845037a1f840fc404d82462fa417c804d017e018463a809d1336348c0f48e152a92210442286fd0fea1f8401f81f901ce0dac00c40bf809a2fa40918117017e385407b8e13062644641b086d51a4603c44c781fb007a02540a88d6f199903de05f8e1517d204ec09c40bf97d20be408b834110821fd4876833707b6384c05f8a1f22224af444b80e71a46186c04a80f6822f2fa418b831d06360c6470a8ccd1aca1e041ed88571c26567c691404d97d2375c10781c3039628ac18e8ccd18ea013470a408787ae25a2001c003022d007e043801e80fb01f400f4051803e000c0284105872e041209ec13d003d062e0c5801e81db0e5c07640538006014a108c0030851083e0018405003d08361cb83dc80cb0e5c032420992e2007a059c0030165081e1a8801e82d705ac00f420580060d92100c30b003d07e61a9801e83eb0e5c17541f180060b520f7c003072e0cb201fc03f003d05061cb814083bf09fc00f406d80da007a0edc003066906060018180837b0e5c0de41cf872e073a062c0030189021600180848377000c0dd41d98fc6007a0ebc39714c1074e1cb847083a33c8c00f41cda9a2007a0e5ca23003d071e0018822838b273400f41c39c4a007a0dcd0df003d06de001969a834f0e5c21341a5a972007a0d0d4cb003d066e3e5801e83334c3c00f41959cf2007a0bed3f9003d05bea19801e82b7000c9ee414f872e4e820a3c003246d025e04b801e8137026c00f409d813a007a04fc09f003d050e220801e81ab035400f40cf819e007a068c0d1003d04ae001865a818f031c00f407180e2007a065c0cb003d0336066801e81e7000c69040d980062f02069c003047502be00186868153000c06c409380663fa2035c1710332414424f906880c3007c7098be9286631d202fc143028a1a0c0ab403d85f22a7c139402782be1bf4041401f82762cb400f806b004e00f402f8b410a564c1c3fa884100c22e2c1798ba10c3633644ca882515ee512c572406b80c2009c01e822b169a017c56f944b259e2874566406180060e5c013803d00be08ac5a68b8b05e60f7421a8b51063a1504b1b8207108a1c0c3e4817c80bf00f401382b91625009e0138b52809b0c4c1df403d80062d4400f8b41007a2b740138b5f009a2c94a258b63063a007c5a0886d14562c640c98af4809b009c5af801f16820c647108add0a56269c436875f00d62c6442086f70fea04ac07389f2807b1cacb764027872e000c02f801f16a21d2401383a1074a084c5a6841d007a01845b18b2506620cb402640618006009c1d08b51003e2d0431496ed116a0b7a026c0030126) (ReplayFast.packedGroup 6 0xea436a86fd0eb2346c2f080f1025a03ac132810104b900ce4cd879b1a350086058803d004100a6011804100190046011800d0082004404f8d86802300040028029004e0034001815509b2006c6c3814302fa00443fc886900860c4c0ea9163005a186c7f480330819010e1d0800c804300447958e83086a1a4c08e802100ce3cba014c0010006055426c8029016200f402a801080830e4c022402980260032013c005004e4fec000800d004e0e4c18182f905fe0bcc16882cf006a000c0aa80050efe307c628931b11d220cc97c8c33031e00a40bb808901a651a40ca403f81620042013c00106060be417f82f305a20b3c01a800302aa00143bf8381004e31846c88cfb2636057c474883325f234fc197824904de020c23f8140804f0004007800302aa136402a82f905fe00d4011800d000a027c00880b115621e8c1d08027218a1d048af832f01ca05d408e80411a860a9c1cf40278002003c0aa870903c6009c681403580020014001800d0026055426c88cd007a02c41d08f3280470004006802307aa0f7c1c9800302aa13640028159006a046c31f8246806b02c401e8f328053010c0da4023801a00141c083a1067500860e880cb019a3bd2006c0010006055426c801b03be01b400b80010036000c0aa84d9003e06cca4840038002003c00d8051001e000c0108029004604cc098810d021e041c166800506221dfc0c8958304d6169c17886110256350c0f5800c80470e7401a836d006a00a40018021000a008c007839d13ca0e0c3bf83810796019404782cd015a11a44c68073053a0a849c8814903c206fa01ac39d13ca0f341be402d816207cc08d4029a032000e1ce8003005a06c4014402d805a000c1ce800508460f344f2402d873a00143bf8381005a11a42058148805b00140168191015900b60168021073a000c002836d001e04d405b839d00aa1dfc1c080e700f20e0c03280d3007a071c10580d1016a07fc3ef800b0fea049c8b1402d80060e74002838103120e7c06982dd00ca52a41c1807906d9008e2118004800700142118023000600b4069800f004200f40028035036e3c44099810f059a0c44084842f032100f604f809d18c100d601a8131034100d60078005021e01a2016c0050236000c1ce8021000a1dfc1c0863f03ca074c0028313295204cc08789d70d9603741358fee8007008c1ce8021000a0f5c0d18133035a043c083807b1e22027c04e8c6103fa046c001904b0d963f6412b815c8047008400280b103da046a010c1630002003c028801a803b40fc05c9036800b00140098023068621043fa801d29f606946ec401d800a0e84016801d01ce00d41b59575076e05fc0538020806b03c40738005005a008c1a188410fea069442187c7107e20bc00e803504be00940aa8001061e09bc0af8d5b06320a6a01ac001001e03a407780e7000a0e84011801b068621043fa81a510861f1c876883f0a5a4af4a6a83bb012e1b540aa801909b20bbc01a806f00e2033408980c7007a1d5c85b8703028e0f540a580ba807b000443c874b014a0ac442c8a4f0f7500d6000801b00460d0c42080050a5a43b4a6a86d500320eec0aa84d905f21e4401688430f8e1fbc0b480fb006a1a54a4e819a806b00043ab84a7078900b600080230686210c3f7802d005f06a409e402d8026008c1a188410fea06948768dd90a5a535436a8001001e1fd4a7d80e707360e841dd801906760f541eb813706da0a947f740238046366a015c16d08d20e6c1ce80b5259e058c0a78dfb004a468c0a68c99084900961d0846900a605b43c08337061e0e6c0a080b5259e022c0a786530299008e00d81991b0e05e4002c00f0002006c00e81df050a007c028800100da0a1400782050b9e076c002801714b601740d881b303560cbc157923f02f5007600d801d004605bc62440239b36007600d834310821fd400e803f108a1f8404e81f90742004c0588023086a035408c8f328047006c1a188450fc2007404e81f907420714290833a803b583463b800100360d0c42087f502fa211442f90ed0a5a05bca7d92bd27aa535463080e7012a186c36a80db2afe077c109828500da011a00dc01d0046006c05440238026000400e806d004602f4054852b013e06944a487f90fee1f843f780cf027a02dc07d84250145008e000800f003a0be401181552b8e00ac05c80a3066e0b940598025033a0a4a015c001003a0be401181552b8e00b4017843b005500be007916b022a08440ed9461014500b6000801d05f2008c0aa95c706ea00b4aaa80a2805b0004036828507d600ae00780a3066e0b940f7811c8047012c0cb81c1001e0e940114025801e07bc1908114803f00040ef821307e242da00bc3eb1dad004679980b91e51003e3a4800080171ba437c83810efe11a40a4860f21ce4dcc09581d30e8a001c00781730d9604cc6a14001827600046cc800102760e8c5df80110096005c012801f0015009600e8d87006a06641068d9a8017004409d801700960e8c0058d9b02ce1bbc02c843d01421632005c13b02aa00440168d9d002e00745df83a302de312406f800b1962009447394e2802304ec5df8011037a05e46cd4011827600bc00e8bbf0746361c0cc8d9b07020ae4302803d002233643778ba1036e00ac03b8182807b2efc00e8d870332366c15c8cfd01e2)) (q (ReplayFast.packedGroup 4 0x2f40368285002e007c0d8801c8017000400680058022000c0028bbf027e0d0c42090ed00160054604400b863a07c2002c00100220154001800b02aa13645df83a12836007400c8b71044e001200cc1d5030a00fa005c00f074200441cd800306761e6c056800b02362efc007801101621e6c02a82011e22076440c82cc8023004c004c00900020036720802e8013000c5df4005815e02148604003801a004c0008005007a02c4008800d0006055426c83a11e1e06b478440058002001400683a100120754008800302aa13641c0833b1e660f5c016809307b10026000809b012e027c008806f0006055426c80050036008450a88cd16661504384801919f603c40fb81290242040407f84f90fd61fb43e090eb110a0bfc00486df01010066000800f000605543848005119a008400683a10022136400c803701ea008c3a09187148a34fa00cc001000a1bf4010800d07420044001815509b20af400c846108da00ec0618d3f00470cbc124805b1a850086000801100de000c0aa84d9000a0be4ae3834310861fbc090816901e203ec08188cd000a0c4c0088d1b1aba1bf4913832f0492016c01c8d4280230004006800302aa1364002801b004600d401380112b8e0d0c42088430fea20ac3f787c702fa00a453683a10042075401980970136) (q (ReplayFast.packedGroup 2 0x1982006c00f259e02d42e8839b07420cec009833702e20b343cd800d2af251ec08f815b03ba0602006c79b00260e840128053030242f2005c001000a00241d091b902aa136482f8001000a46e40aa84d900124b3c009805505460aec00e800900260e8400281af035a0232002c0010006002c06c8011000a) (ReplayFast.packedGroup 1 0x9d800100120e8400283370f020e6c0018013259e02d4005800d09b20554018846902da014c015814f1bf6468c0c0814d084a001c048906304d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33542 : (runProg 6 (evenMask 217) (s33542,get4 s33542 0) p33542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7606,(R u1 Z3 1)⟩,⟨Z1148,Z4494,Z1148,Z1148⟩,⟨Z1936,(R Z5188 u78 78),Z1936,Z1936⟩,⟨(R u84 Z2672 84),(R (R Z5826 u39 39) u103 103),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3735,Z7752,(R (R Z189 u72 72) u76 76)⟩,⟨Z1355,(R (R Z4632 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u106 Z2174 106),Z5499,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2834 u103 103),Z6723,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z521 12),(R Z3999 u72 72),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1507 29),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2303 45),Z5606,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2994,(R (R Z6971 u24 24) u28 28),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z968 84),Z4326,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1791 u39 39),(R Z5103 u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2516 113),Z5711,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7271 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7646 u24 24),(R u65 Z34 65)⟩,⟨Z1198,Z4531,Z1198,Z1198⟩,⟨Z1963,Z5433,Z1963,Z1963⟩,⟨Z2738,Z5861,Z2738,Z2738⟩⟩,⟨⟨Z263,Z3774,(R (R Z7796 u64 64) u128 128),Z263⟩,⟨Z1395,Z4688,Z1395,Z1395⟩,⟨Z2198,Z5523,Z2198,Z2198⟩,⟨Z2867,Z6813,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4027 u72 72),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),(R Z4845 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2329,(R (R Z5628 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3029,(R (R Z7008 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1026 84),Z4364,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1826,(R Z5122 u78 78),Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z5742,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),(R (R (R Z7342 u24 24) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u29 Z1260 29),Z4576,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2046,Z5452,Z2046,Z2046⟩,⟨Z2770,Z6072,Z2770,Z2770⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R (R Z7829 u64 64) u128 128),(R u79 Z340 79)⟩,⟨Z1446,Z4728,Z1446,Z1446⟩,⟨Z2230,Z5554,Z2230,Z2230⟩,⟨(R u49 Z2895 49),Z6846,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4140 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z4868 u39 39) u72 72) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3048,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z1042,Z4428,Z1042,Z1042⟩,⟨Z1845,(R Z5144 u78 78),Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z5776,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3327,(R (R Z7382 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R Z1329 u28 28),Z4608,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2083,(R (R Z5473 u39 39) u103 103),Z2083,Z2083⟩,⟨Z2786,(R (R Z6600 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),(R Z4799 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2269 106),Z5580,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z2970 u42 42),Z6869,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4175 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4902 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2470 80),(R (R Z5682 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3087,Z7218,Z3087,Z3087⟩⟩,⟨⟨(R Z1119 u24 24),Z4458,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1862,(R Z5164 u78 78),Z1862,Z1862⟩,⟨Z2639,Z5804,Z2639,Z2639⟩,⟨Z3395,Z7533,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7616,(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),Z4506,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,(R Z5192 u78 78),Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R (R Z7762 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1359,(R (R Z4639 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u106 Z2178 106),Z5505,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2838 u103 103),Z6743,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z554,(R Z4007 u72 72),Z554,Z554⟩,⟨(R u93 Z1527 93),(R Z4825 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2312 45),Z5613,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3005,(R Z6975 u24 24),Z3005,Z3005⟩⟩,⟨⟨Z979,Z4336,Z979,Z979⟩,⟨(R Z1813 u103 103),(R Z5109 u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),Z5719,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3175,Z7278,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R Z7654 u24 24),(R u1 Z39 1)⟩,⟨Z1229,Z4544,Z1229,Z1229⟩,⟨Z1971,Z5438,Z1971,Z1971⟩,⟨Z2748,Z5867,Z2748,Z2748⟩⟩,⟨⟨Z292,Z3800,(R (R Z7802 u64 64) u128 128),Z292⟩,⟨Z1404,Z4694,Z1404,Z1404⟩,⟨Z2210,Z5529,Z2210,Z2210⟩,⟨Z2873,(R Z6820 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R Z693 u16 16),(R Z4038 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z4849 u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2337 45),Z5639,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3033,(R (R Z7015 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1030 84),Z4372,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1830,(R Z5126 u78 78),Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z5755,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3237,(R Z7351 u28 28),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7695 u28 28),Z88⟩,⟨(R u93 Z1281 93),Z4584,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,(R (R Z5456 u39 39) u103 103),Z2050,Z2050⟩,⟨Z2774,(R Z6187 u24 24),Z2774,Z2774⟩⟩,⟨⟨Z357,Z3859,(R (R Z7841 u64 64) u128 128),Z357⟩,⟨(R u84 Z1454 84),(R (R Z4754 u72 72) u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2237,(R (R Z5561 u39 39) u103 103),Z2237,Z2237⟩,⟨(R u113 Z2921 113),Z6850,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4148 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1640 80),(R Z4874 u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2420 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,Z7150,Z3052,Z3052⟩⟩,⟨⟨(R u93 Z1070 93),Z4434,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,(R Z5148 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z5784,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3335,(R (R Z7394 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1336,Z4615,Z1336,Z1336⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5478,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2792,(R (R Z6651 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u12 Z460 12),Z3883,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1492 93),(R Z4803 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2274,Z5586,Z2274,Z2274⟩,⟨(R u106 Z2978 106),(R (R Z6877 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z926,(R Z4180 u78 78),Z926,Z926⟩,⟨(R Z1737 u42 42),(R Z5090 u78 78),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2482 u128 128),(R (R Z5686 u39 39) u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3094,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z1128,Z4464,Z1128,Z1128⟩,⟨Z1866,(R (R (R Z5169 u39 39) u78 78) u103 103),Z1866,Z1866⟩,⟨(R Z2652 u20 20),Z5808,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3403,(R (R Z7551 u64 64) u128 128),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R (R Z7634 u24 24) u28 28),(R u65 Z25 65)⟩,⟨Z1181,Z4512,Z1181,Z1181⟩,⟨Z1950,Z5425,Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R (R Z5834 u39 39) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R (R Z7775 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1382 u28 28),(R (R Z4644 u39 39) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2183 106),Z5511,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2843,Z6756,Z2843,Z2843⟩⟩,⟨⟨(R Z562 u76 76),(R Z4012 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),(R Z4829 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2316 109),Z5619,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3011,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u84 Z1018 84),Z4346,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1818,(R Z5113 u78 78),Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z5724,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3182 u64 64),Z7311,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7663 u24 24),(R u1 Z44 1)⟩,⟨Z1236,Z4555,Z1236,Z1236⟩,⟨Z1975,Z5442,Z1975,Z1975⟩,⟨Z2754,Z5871,Z2754,Z2754⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3823,(R (R Z7814 u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨Z1409,Z4712,Z1409,Z1409⟩,⟨Z2214,(R (R Z5534 u39 39) u103 103),Z2214,Z2214⟩,⟨Z2882,(R Z6831 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4044 u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1592 93),(R Z4855 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z5646,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,Z7020,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4390 u39 39) u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1834,(R Z5132 u78 78),Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z5760,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3260 u128 128),Z7356,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R (R Z4591 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z5463,Z2067,Z2067⟩,⟨Z2778,(R (R Z6448 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3866,(R (R Z7851 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1469 29),(R (R Z4758 u72 72) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2248,(R (R Z5565 u39 39) u103 103),Z2248,Z2248⟩,⟨(R u113 Z2939 113),Z6857,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z883,(R Z4156 u78 78),Z883,Z883⟩,⟨(R Z1654 u128 128),(R (R (R Z4879 u39 39) u72 72) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2440,(R (R Z5672 u39 39) u103 103),Z2440,Z2440⟩,⟨Z3066,(R (R Z7157 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4438 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R Z5154 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3351,(R (R Z7500 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3690,Z7739,(R u12 Z146 12)⟩,⟨Z1344,Z4619,Z1344,Z1344⟩,⟨(R u109 Z2122 109),(R (R Z5483 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2805,(R (R Z6688 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z471 12),Z3963,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4809 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u106 Z2282 106),Z5593,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2985,(R Z6889 u24 24),Z2985,Z2985⟩⟩,⟨⟨Z936,(R Z4186 u78 78),Z936,Z936⟩,⟨(R u106 Z1753 106),(R (R (R Z5094 u39 39) u78 78) u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2508 113),Z5698,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3102,Z7248,Z3102,Z3102⟩⟩,⟨⟨Z1139,Z4475,Z1139,Z1139⟩,⟨Z1870,(R Z5179 u78 78),Z1870,Z1870⟩,⟨(R u84 Z2663 84),Z5812,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3437,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3527,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1193,Z4520,Z1193,Z1193⟩,⟨Z1956,Z5429,Z1956,Z1956⟩,⟨Z2731,Z5853,Z2731,Z2731⟩⟩,⟨⟨Z255,Z3767,Z7784,Z255⟩,⟨Z1388,Z4682,Z1388,Z1388⟩,⟨(R u106 Z2187 106),Z5516,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2863 u24 24),Z6771,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4018 u39 39) u72 72) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1554 29),(R Z4836 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z5623,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3018,(R (R Z7000 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1022 84),Z4356,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1822,(R Z5117 u78 78),Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R (R Z5729 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3207 u128 128),Z7323,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R Z7667 u24 24),(R u65 Z64 65)⟩,⟨(R u84 Z1245 84),(R (R Z4560 u39 39) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2042,Z5448,Z2042,Z2042⟩,⟨Z2763,(R (R Z6028 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z303,Z3830,Z7823,Z303⟩,⟨Z1440,Z4722,Z1440,Z1440⟩,⟨Z2223,Z5548,Z2223,Z2223⟩,⟨Z2889,Z6840,Z2889,Z2889⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4132 u78 78),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1606,(R Z4864 u72 72),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z5650,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3044,(R (R Z7036 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1038 84),Z4416,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1838,(R Z5137 u78 78),Z1838,Z1838⟩,⟨(R u49 Z2578 49),(R (R Z5765 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3318,Z7370,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7712 u28 28),(R u1 Z104 1)⟩,⟨Z1315,Z4602,Z1315,Z1315⟩,⟨(R (R Z2078 u72 72) u103 103),Z5469,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2782,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,⟨(R u29 Z1477 29),(R (R Z4764 u72 72) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2252 12),Z5576,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2950,Z6863,Z2950,Z2950⟩⟩,⟨⟨(R Z906 u20 20),(R Z4166 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4898 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5677,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7182,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1114,Z4448,Z1114,Z1114⟩,⟨Z1858,(R Z5160 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3378,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3716,Z7743,(R u12 Z159 12)⟩,⟨Z1350,(R (R Z4627 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u106 Z2166 106),(R (R Z5487 u39 39) u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2820,(R Z6719 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z3991 u72 72),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1503 29),(R Z4813 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z5598,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2989 106),(R (R Z6916 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z959 u20 20),Z4319,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,(R Z5099 u78 78),Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z5702,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7259,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1144,(R (R Z4483 u39 39) u103 103),Z1144,Z1144⟩,⟨(R u109 Z1905 109),(R Z5184 u78 78),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2667 84),Z5816,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3455,(R (R Z7596 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R (R Z7611 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1161,Z4498,Z1161,Z1161⟩,⟨Z1937,(R Z5189 u78 78),Z1937,Z1937⟩,⟨(R u84 Z2673 84),(R (R Z5827 u39 39) u103 103),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R (R Z7753 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1356,(R (R Z4635 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u106 Z2175 106),Z5500,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2835,Z6724,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z522 12),(R Z4000 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1508 29),(R Z4822 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2305 45),Z5607,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2999,(R Z6972 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z969 84),Z4332,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1799,(R Z5105 u78 78),Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z5715,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7273,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R (R (R Z7651 u24 24) u64 64) u128 128),Z35⟩,⟨Z1199,Z4538,Z1199,Z1199⟩,⟨Z1965,Z5434,Z1965,Z1965⟩,⟨Z2743,Z5863,Z2743,Z2743⟩⟩,⟨⟨Z267,Z3793,Z7797,Z267⟩,⟨Z1396,Z4690,Z1396,Z1396⟩,⟨Z2199,(R (R Z5524 u39 39) u103 103),Z2199,Z2199⟩,⟨Z2869,(R (R Z6817 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4030 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),(R Z4846 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),(R (R Z5629 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3030,Z7009,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1027 84),Z4366,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1827,(R Z5123 u78 78),Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z5751,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3233 u64 64),(R Z7344 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u29 Z1261 29),Z4579,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2047,Z5453,Z2047,Z2047⟩,⟨Z2771,Z6084,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z343 79),Z3855,(R (R Z7831 u64 64) u128 128),(R u79 Z343 79)⟩,⟨(R u84 Z1448 84),Z4730,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2232,Z5555,Z2232,Z2232⟩,⟨(R u49 Z2902 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4142 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z4871 u72 72),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2409 109),Z5657,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,Z7137,Z3049,Z3049⟩⟩,⟨⟨(R u29 Z1044 29),Z4431,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R Z5145 u78 78),Z1846,Z1846⟩,⟨(R u49 Z2589 49),Z5778,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3328,Z7383,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R (R (R Z7726 u28 28) u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1330 u28 28),Z4610,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2095 45),Z5475,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2787,Z6612,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),(R Z4800 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2270 106),Z5582,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z2971 u42 42),(R (R Z6873 u64 64) u128 128),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4176 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,(R Z4903 u72 72),Z1712,Z1712⟩,⟨(R u80 Z2474 80),(R (R Z5683 u39 39) u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3088,Z7221,Z3088,Z3088⟩⟩,⟨⟨(R Z1121 u24 24),Z4460,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,(R (R (R Z5166 u39 39) u78 78) u103 103),Z1863,Z1863⟩,⟨Z2645,Z5805,Z2645,Z2645⟩,⟨Z3397,(R (R Z7545 u64 64) u128 128),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R (R Z7617 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1177,Z4507,Z1177,Z1177⟩,⟨Z1946,Z5419,Z1946,Z1946⟩,⟨Z2705,(R (R Z5831 u39 39) u103 103),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z227 65),Z3759,Z7769,(R u65 Z227 65)⟩,⟨Z1360,(R (R Z4640 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u106 Z2179 106),Z5506,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2839 u103 103),(R Z6753 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4008 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1528 93),(R Z4826 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2313 109),Z5615,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3006,(R Z6980 u24 24),Z3006,Z3006⟩⟩,⟨⟨Z980,(R (R Z4338 u39 39) u103 103),Z980,Z980⟩,⟨(R Z1814 u103 103),(R Z5110 u78 78),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z5721,Z2522,Z2522⟩,⟨(R Z3179 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1231,Z4546,Z1231,Z1231⟩,⟨Z1972,Z5439,Z1972,Z1972⟩,⟨Z2749,Z5868,Z2749,Z2749⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3801,Z7803,(R (R Z294 u72 72) u78 78)⟩,⟨Z1406,Z4696,Z1406,Z1406⟩,⟨Z2211,Z5530,Z2211,Z2211⟩,⟨Z2876,(R Z6821 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R Z694 u16 16),(R Z4039 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),(R Z4850 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2338 45),Z5640,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3034,Z7016,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1031 84),Z4374,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1831,(R Z5127 u78 78),Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z5756,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3255,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z4587,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2051 u39 39),Z5460,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2775,(R (R Z6232 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z360,Z3860,(R (R Z7842 u64 64) u128 128),Z360⟩,⟨(R u84 Z1457 84),(R (R Z4755 u72 72) u78 78),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2238,(R (R Z5562 u39 39) u103 103),Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6854,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4152 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1644 80),(R Z4875 u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5666,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3054,(R (R Z7151 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u93 Z1076 93),Z4435,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R (R (R Z5149 u39 39) u78 78) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z5785,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3337,(R (R Z7396 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z7733,(R u65 Z129 65)⟩,⟨Z1337,Z4616,Z1337,Z1337⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5479,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2794,(R (R Z6652 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u12 Z462 12),Z3884,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1493 93),(R Z4804 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2276,Z5589,Z2276,Z2276⟩,⟨Z2979,(R (R Z6880 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z927,(R Z4182 u78 78),Z927,Z927⟩,⟨(R u106 Z1749 106),(R Z5091 u78 78),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2505 49),Z5694,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3099 u128 128),(R Z7241 u28 28),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1131,Z4466,Z1131,Z1131⟩,⟨Z1867,(R (R (R Z5170 u39 39) u78 78) u103 103),Z1867,Z1867⟩,⟨Z2659,Z5809,Z2659,Z2659⟩,⟨Z3432,(R (R Z7567 u24 24) u28 28),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R (R Z7635 u24 24) u28 28),(R u65 Z26 65)⟩,⟨Z1184,Z4515,Z1184,Z1184⟩,⟨Z1951,Z5426,Z1951,Z1951⟩,⟨(R u113 Z2719 113),(R (R Z5835 u39 39) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3763,Z7776,(R Z244 u77 77)⟩,⟨(R Z1383 u28 28),(R (R Z4647 u39 39) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2184 106),Z5512,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2846,Z6759,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z567 12),(R Z4015 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),Z5620,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3012,Z6992,Z3012,Z3012⟩⟩,⟨⟨(R u84 Z1019 84),Z4350,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1819,(R Z5114 u78 78),Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3183,(R (R Z7319 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7664 u24 24),(R u1 Z45 1)⟩,⟨(R u84 Z1238 84),Z4556,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,Z5443,Z1976,Z1976⟩,⟨Z2755,Z5872,Z2755,Z2755⟩⟩,⟨⟨(R Z298 u78 78),Z3826,(R (R Z7817 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1410,Z4716,Z1410,Z1410⟩,⟨Z2218,(R (R Z5543 u39 39) u103 103),Z2218,Z2218⟩,⟨Z2885,(R Z6832 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4046 u72 72),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z4858 u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2358 109),Z5647,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,(R (R Z7021 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4392 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1835,(R Z5133 u78 78),Z1835,Z1835⟩,⟨Z2574,(R (R Z5762 u39 39) u103 103),Z2574,Z2574⟩,⟨(R Z3261 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R Z7705 u28 28),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),(R (R Z4592 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,Z5464,Z2068,Z2068⟩,⟨Z2779,(R Z6468 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3868,(R (R Z7852 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R (R Z4759 u72 72) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),Z5572,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,Z6858,Z2942,Z2942⟩⟩,⟨⟨Z900,(R (R (R Z4158 u39 39) u78 78) u103 103),Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2456 u64 64),Z5674,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7169 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1091,(R (R Z4439 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1854,(R Z5155 u78 78),Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3352,(R (R Z7501 u24 24) u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3691,(R (R Z7740 u64 64) u128 128),(R u12 Z150 12)⟩,⟨Z1345,Z4620,Z1345,Z1345⟩,⟨(R u109 Z2128 109),(R (R Z5484 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,(R (R Z6700 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z476,(R (R Z3978 u72 72) u78 78),Z476,Z476⟩,⟨Z1500,(R Z4810 u72 72),Z1500,Z1500⟩,⟨Z2285,Z5595,Z2285,Z2285⟩,⟨(R u106 Z2986 106),(R Z6890 u28 28),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z954,(R Z4187 u78 78),Z954,Z954⟩,⟨(R u106 Z1755 106),(R Z5096 u78 78),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2509 113),Z5699,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3103 u128 128),Z7249,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1140,Z4476,Z1140,Z1140⟩,⟨(R u45 Z1879 45),(R Z5180 u78 78),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2664 84),Z5813,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3451,Z7588,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3528,(R Z7643 u24 24),(R u65 Z30 65)⟩,⟨Z1195,(R (R Z4522 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1957,Z5430,Z1957,Z1957⟩,⟨Z2734,Z5857,Z2734,Z2734⟩⟩,⟨⟨Z258,Z3769,(R (R Z7786 u64 64) u128 128),Z258⟩,⟨Z1390,Z4684,Z1390,Z1390⟩,⟨(R u106 Z2188 106),Z5518,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6774,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),(R Z4837 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2323 109),Z5624,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3023,Z7001,Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1023 84),Z4358,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1823,(R Z5118 u78 78),Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3208 u128 128),Z7326,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R Z7668 u24 24),(R u65 Z65 65)⟩,⟨(R Z1251 u72 72),Z4567,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2043,Z5449,Z2043,Z2043⟩,⟨Z2764,(R Z6053 u24 24),Z2764,Z2764⟩⟩,⟨⟨Z306,Z3835,Z7824,Z306⟩,⟨(R u84 Z1441 84),Z4724,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2224,Z5549,Z2224,Z2224⟩,⟨(R Z2890 u128 128),Z6841,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4134 u78 78),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z4865 u72 72),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2382,Z5651,Z2382,Z2382⟩,⟨Z3045,(R (R Z7067 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1039 84),Z4422,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1840,(R Z5138 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3319,(R (R Z7376 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7713 u28 28),(R u65 Z115 65)⟩,⟨Z1316,Z4604,Z1316,Z1316⟩,⟨(R (R Z2079 u72 72) u103 103),Z5470,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2783,Z6552,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),(R (R Z4765 u72 72) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),Z5577,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2957,Z6864,Z2957,Z2957⟩⟩,⟨⟨(R Z907 u20 20),(R Z4167 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4899 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5678,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3080,(R (R Z7187 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z1116 u24 24),Z4452,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1859,(R Z5161 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3384,Z7522,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3718,(R (R Z7747 u64 64) u128 128),(R Z164 u20 20)⟩,⟨Z1352,(R (R Z4628 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u106 Z2170 106),Z5495,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2822,(R Z6720 u28 28),Z2822,Z2822⟩⟩,⟨⟨Z512,(R Z3992 u72 72),Z512,Z512⟩,⟨(R u29 Z1504 29),(R Z4814 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),Z5599,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R (R Z6931 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z960 u20 20),Z4320,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1786 u39 39),(R Z5100 u78 78),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2513 113),Z5703,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7263,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1145,(R (R Z4484 u39 39) u103 103),Z1145,Z1145⟩,⟨(R u109 Z1906 109),(R Z5185 u78 78),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2669 84),(R (R Z5823 u39 39) u103 103),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3456,Z7597,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7612,(R u65 Z19 65)⟩,⟨Z1167,Z4502,Z1167,Z1167⟩,⟨Z1940,(R Z5190 u78 78),Z1940,Z1940⟩,⟨(R u84 Z2674 84),(R (R Z5828 u39 39) u103 103),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3741,Z7754,(R u1 Z200 1)⟩,⟨Z1357,(R (R Z4636 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u106 Z2176 106),Z5503,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2836 u103 103),Z6729,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4002 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1509 29),(R Z4823 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2306 45),Z5608,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3002,(R Z6973 u24 24),Z3002,Z3002⟩⟩,⟨⟨(R u84 Z970 84),Z4333,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1800,(R Z5106 u78 78),Z1800,Z1800⟩,⟨(R u113 Z2518 113),Z5716,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7276,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R Z7652 u24 24),(R u1 Z36 1)⟩,⟨Z1200,Z4542,Z1200,Z1200⟩,⟨Z1967,(R (R Z5435 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2745,Z5864,Z2745,Z2745⟩⟩,⟨⟨Z270,Z3794,Z7798,Z270⟩,⟨Z1401,Z4691,Z1401,Z1401⟩,⟨Z2208,Z5526,Z2208,Z2208⟩,⟨Z2870,(R (R Z6818 u24 24) u28 28),Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4032 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1580 93),(R Z4847 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2332 45),(R (R Z5630 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3031,Z7010,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1028 84),Z4368,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1828,(R Z5124 u78 78),Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z5752,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),(R Z7345 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u29 Z1267 29),Z4580,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2048,Z5454,Z2048,Z2048⟩,⟨Z2772,(R (R Z6100 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3857,(R (R Z7832 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1450 84),Z4732,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,Z5557,Z2235,Z2235⟩,⟨(R u49 Z2908 49),Z6848,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4144 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z4872 u72 72),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2411 109),Z5660,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,(R (R Z7144 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u29 Z1057 29),Z4432,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,(R Z5146 u78 78),Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z5782,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3331,(R (R Z7387 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R (R (R Z7729 u28 28) u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1333 u28 28),Z4611,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2096 45),Z5476,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2789,(R (R Z6628 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z455 u77 77),Z3881,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1489 93),(R Z4801 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2271 106),Z5583,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 Z2975 106),Z6874,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4178 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1735,(R Z5088 u78 78),Z1735,Z1735⟩,⟨(R u80 Z2476 80),(R (R Z5684 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3092,(R (R Z7227 u24 24) u28 28),Z3092,Z3092⟩⟩,⟨⟨Z1125,Z4462,Z1125,Z1125⟩,⟨Z1864,(R (R (R Z5167 u39 39) u78 78) u103 103),Z1864,Z1864⟩,⟨(R Z2650 u20 20),Z5806,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3399,Z7546,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7618,(R u65 Z23 65)⟩,⟨Z1178,Z4508,Z1178,Z1178⟩,⟨Z1947,Z5421,Z1947,Z1947⟩,⟨(R u113 Z2708 113),(R (R Z5832 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7770,(R u65 Z232 65)⟩,⟨Z1375,(R (R Z4642 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u106 Z2180 106),Z5507,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2840,Z6754,Z2840,Z2840⟩⟩,⟨⟨(R u79 Z556 79),(R Z4009 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1530 93),(R Z4827 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2314 109),Z5616,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3007,(R (R (R Z6981 u24 24) u64 64) u128 128),Z3007,Z3007⟩⟩,⟨⟨Z988,(R (R Z4339 u39 39) u103 103),Z988,Z988⟩,⟨Z1815,(R Z5111 u78 78),Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z5722,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3180 u64 64),Z7307,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z7660 u24 24),(R u1 Z41 1)⟩,⟨(R u84 Z1232 84),Z4550,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1973,Z5440,Z1973,Z1973⟩,⟨Z2750,Z5869,Z2750,Z2750⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3810,(R (R Z7807 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1407,Z4700,Z1407,Z1407⟩,⟨Z2212,Z5532,Z2212,Z2212⟩,⟨Z2878,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z695 u16 16),(R Z4042 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z4851 u39 39) u72 72) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2339 45),Z5642,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3035,Z7017,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1032 84),Z4378,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1832,(R Z5129 u78 78),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z5758,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3258 u128 128),Z7353,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7698 u28 28),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),Z4588,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2052 u39 39),Z5461,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2776,(R (R Z6292 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z366,Z3861,(R (R Z7845 u64 64) u128 128),Z366⟩,⟨(R Z1462 u76 76),(R (R Z4756 u72 72) u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2241,(R (R Z5563 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u113 Z2933 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4154 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1646 80),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5670,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3055,Z7153,Z3055,Z3055⟩⟩,⟨⟨(R u93 Z1077 93),Z4436,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z5151 u78 78),Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z5787,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3339,(R (R Z7397 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,Z7734,(R u65 Z130 65)⟩,⟨Z1341,Z4617,Z1341,Z1341⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5480,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2796,Z6656,Z2796,Z2796⟩⟩,⟨⟨Z465,Z3885,Z465,Z465⟩,⟨(R u93 Z1495 93),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2279 106),(R (R Z5590 u39 39) u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2983,(R (R Z6882 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z928,(R Z4184 u78 78),Z928,Z928⟩,⟨Z1750,(R Z5092 u78 78),Z1750,Z1750⟩,⟨(R u113 Z2506 113),Z5695,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3100 u128 128),(R Z7242 u28 28),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1137,Z4468,Z1137,Z1137⟩,⟨Z1868,(R (R (R Z5171 u39 39) u78 78) u103 103),Z1868,Z1868⟩,⟨Z2660,Z5810,Z2660,Z2660⟩,⟨Z3433,(R Z7570 u24 24),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R (R Z7636 u24 24) u28 28),(R u65 Z27 65)⟩,⟨Z1186,Z4517,Z1186,Z1186⟩,⟨Z1953,Z5427,Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R (R Z5836 u39 39) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z3764,Z7780,Z247⟩,⟨(R Z1384 u28 28),(R (R Z4648 u39 39) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2185 106),(R (R Z5513 u39 39) u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2852,(R (R Z6763 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z569 12),(R Z4016 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1552 u78 78),(R Z4834 u72 72),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2319 109),Z5621,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3016,Z6994,Z3016,Z3016⟩⟩,⟨⟨(R u84 Z1020 84),Z4352,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1820,(R Z5115 u78 78),Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3205 u128 128),(R Z7321 u28 28),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7665 u24 24),(R u65 Z62 65)⟩,⟨(R u84 Z1240 84),(R (R Z4558 u39 39) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2030,Z5445,Z2030,Z2030⟩,⟨Z2757,(R Z5984 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3827,Z7818,(R (R Z299 u72 72) u78 78)⟩,⟨Z1411,Z4718,Z1411,Z1411⟩,⟨Z2219,Z5545,Z2219,Z2219⟩,⟨(R Z2887 u128 128),(R (R (R Z6838 u28 28) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4047 u72 72),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1594 93),(R Z4859 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5648,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3042,(R (R Z7030 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1036 84),Z4412,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1836,(R Z5135 u78 78),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3263,Z7362,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R Z7707 u28 28),(R u1 Z102 1)⟩,⟨Z1304,Z4597,Z1304,Z1304⟩,⟨Z2070,(R (R Z5465 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2780,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3873,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),(R (R (R (R Z4760 u39 39) u72 72) u78 78) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2250,Z5573,Z2250,Z2250⟩,⟨Z2946,Z6861,Z2946,Z2946⟩⟩,⟨⟨Z901,(R (R (R Z4159 u39 39) u78 78) u103 103),Z901,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2457 u16 16),Z5675,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7177 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1095,(R (R Z4440 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1856,(R (R (R Z5157 u39 39) u78 78) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3357,(R Z7505 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3697,Z7741,(R u12 Z152 12)⟩,⟨Z1346,(R (R Z4625 u39 39) u103 103),Z1346,Z1346⟩,⟨(R u106 Z2164 106),(R (R Z5485 u39 39) u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2817,(R (R Z6708 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z3980 u72 72) u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1501 29),(R Z4811 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2293 u76 76),Z5596,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2987,Z6894,Z2987,Z2987⟩⟩,⟨⟨(R Z957 u20 20),(R Z4188 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u106 Z1756 106),(R Z5097 u78 78),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2510 113),Z5700,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3104 u128 128),(R (R Z7256 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1142,Z4478,Z1142,Z1142⟩,⟨(R u45 Z1880 45),(R Z5182 u78 78),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2665,Z5814,Z2665,Z2665⟩,⟨Z3452,Z7589,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7644 u24 24),(R u65 Z31 65)⟩,⟨Z1196,(R (R Z4523 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1961,Z5431,Z1961,Z1961⟩,⟨Z2736,Z5859,Z2736,Z2736⟩⟩,⟨⟨Z261,Z3771,(R (R Z7790 u64 64) u128 128),Z261⟩,⟨Z1393,Z4686,Z1393,Z1393⟩,⟨Z2189,Z5519,Z2189,Z2189⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6778 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),(R Z4840 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2325 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3026,Z7002,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1024 84),Z4360,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1824,(R (R (R Z5119 u39 39) u78 78) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3209,(R (R Z7331 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7671 u24 24),(R u65 Z66 65)⟩,⟨Z1254,Z4568,Z1254,Z1254⟩,⟨Z2044,Z5450,Z2044,Z2044⟩,⟨Z2768,(R Z6055 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R Z321 u15 15),Z3842,(R (R Z7826 u64 64) u128 128),(R Z321 u15 15)⟩,⟨Z1443,Z4726,Z1443,Z1443⟩,⟨Z2225,Z5550,Z2225,Z2225⟩,⟨(R Z2891 u128 128),Z6842,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4136 u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z4866 u72 72),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2383 45),Z5652,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3046,(R Z7110 u24 24),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1040 84),Z4426,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1843,(R Z5139 u78 78),Z1843,Z1843⟩,⟨(R u49 Z2586 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3320,Z7378,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7716 u28 28),(R u65 Z116 65)⟩,⟨Z1327,Z4606,Z1327,Z1327⟩,⟨(R (R Z2080 u72 72) u103 103),Z5471,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2784,(R (R Z6567 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z440 65),Z3877,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R (R Z4766 u72 72) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2261 12),Z5578,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2959,Z6867,Z2959,Z2959⟩⟩,⟨⟨Z908,(R Z4168 u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4900 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5679,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3082,(R Z7203 u24 24),Z3082,Z3082⟩⟩,⟨⟨(R Z1117 u24 24),Z4455,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,(R Z5162 u78 78),Z1860,Z1860⟩,⟨Z2628,Z5802,Z2628,Z2628⟩,⟨Z3385,Z7525,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3722,Z7748,(R u84 Z177 84)⟩,⟨Z1353,(R (R Z4630 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u106 Z2171 106),Z5496,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2828,Z6721,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z515 12),(R Z3994 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1505 29),(R Z4816 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2300 45),(R (R Z5600 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2991 106),(R Z6960 u28 28),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z962,Z4322,Z962,Z962⟩,⟨(R Z1788 u39 39),(R Z5101 u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2514 113),Z5705,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7264 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1146,Z4490,Z1146,Z1146⟩,⟨(R Z1920 u103 103),(R Z5186 u78 78),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2670 84),(R (R Z5824 u39 39) u103 103),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3458,Z7598,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7613,(R u65 Z20 65)⟩,⟨(R Z1170 u24 24),Z4504,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1943,(R Z5191 u78 78),Z1943,Z1943⟩,⟨Z2675,(R (R Z5829 u39 39) u103 103),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R (R Z7758 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1358,(R (R Z4637 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u106 Z2177 106),Z5504,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2837 u103 103),(R Z6736 u24 24),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4006 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1510 29),(R Z4824 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2307 45),(R (R Z5609 u39 39) u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3003,(R Z6974 u24 24),Z3003,Z3003⟩⟩,⟨⟨(R u84 Z971 84),Z4334,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1812 u103 103),(R (R (R Z5107 u39 39) u78 78) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3158,(R (R Z7277 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R Z7653 u24 24),(R u1 Z38 1)⟩,⟨(R u84 Z1228 84),Z4543,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1968,Z5437,Z1968,Z1968⟩,⟨Z2746,Z5865,Z2746,Z2746⟩⟩,⟨⟨Z283,Z3799,Z7801,Z283⟩,⟨Z1402,Z4692,Z1402,Z1402⟩,⟨Z2209,Z5527,Z2209,Z2209⟩,⟨Z2872,(R Z6819 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R Z692 u16 16),(R Z4035 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),(R Z4848 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2333 45),(R (R Z5631 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3032,Z7011,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1029 84),Z4370,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1829,(R Z5125 u78 78),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R Z7346 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1278,Z4583,Z1278,Z1278⟩,⟨Z2049,Z5455,Z2049,Z2049⟩,⟨Z2773,(R (R Z6168 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z354,Z3858,Z7834,Z354⟩,⟨Z1452,(R (R Z4753 u72 72) u78 78),Z1452,Z1452⟩,⟨Z2236,(R (R Z5560 u39 39) u103 103),Z2236,Z2236⟩,⟨Z2916,Z6849,Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4146 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),(R Z4873 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5662,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3051,Z7145,Z3051,Z3051⟩⟩,⟨⟨Z1065,Z4433,Z1065,Z1065⟩,⟨Z1848,(R Z5147 u78 78),Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z5783,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3333,(R (R Z7391 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1335,Z4612,Z1335,Z1335⟩,⟨(R Z2107 u42 42),Z5477,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2791,Z6636,Z2791,Z2791⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨(R u93 Z1490 93),(R Z4802 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2273,Z5584,Z2273,Z2273⟩,⟨Z2976,Z6875,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z924 84),(R Z4179 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1736 u42 42),(R Z5089 u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u80 Z2479 80),(R (R Z5685 u39 39) u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3093,(R Z7235 u24 24),Z3093,Z3093⟩⟩,⟨⟨Z1127,Z4463,Z1127,Z1127⟩,⟨Z1865,(R (R (R Z5168 u39 39) u78 78) u103 103),Z1865,Z1865⟩,⟨(R Z2651 u20 20),Z5807,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3401,Z7549,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R (R Z7633 u24 24) u28 28),(R u65 Z24 65)⟩,⟨Z1180,Z4510,Z1180,Z1180⟩,⟨Z1948,(R (R Z5423 u39 39) u103 103),Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R (R Z5833 u39 39) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z7771,(R u65 Z233 65)⟩,⟨Z1380,(R (R Z4643 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u106 Z2182 106),Z5508,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2841,Z6755,Z2841,Z2841⟩⟩,⟨⟨(R u79 Z557 79),(R Z4011 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1531 93),(R Z4828 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3009,(R Z6985 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4340 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1817 u103 103),(R Z5112 u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),Z5723,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3181 u64 64),(R Z7309 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7662 u24 24),(R u1 Z43 1)⟩,⟨(R u84 Z1234 84),Z4552,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1974,Z5441,Z1974,Z1974⟩,⟨Z2752,Z5870,Z2752,Z2752⟩⟩,⟨⟨(R Z296 u72 72),Z3813,(R (R Z7811 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1408,Z4710,Z1408,Z1408⟩,⟨Z2213,Z5533,Z2213,Z2213⟩,⟨Z2879,(R Z6830 u28 28),Z2879,Z2879⟩⟩,⟨⟨Z696,(R Z4043 u72 72),Z696,Z696⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z4854 u72 72),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5643,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3037,Z7018,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1033 84),Z4386,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1833,(R (R (R Z5130 u39 39) u78 78) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z5759,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3259 u128 128),Z7354,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z7703 u28 28),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),(R (R Z4589 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2055 u39 39),Z5462,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2777,(R (R Z6400 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R Z375 u16 16),Z3864,(R (R Z7848 u64 64) u128 128),(R Z375 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z4757 u72 72) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,(R (R Z5564 u39 39) u103 103),Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z6856,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4155 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1649 80),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2435,Z5671,Z2435,Z2435⟩,⟨Z3060,Z7156,Z3060,Z3060⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4437 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R Z5153 u78 78),Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z5788,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3341,Z7492,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7735,Z141⟩,⟨Z1343,Z4618,Z1343,Z1343⟩,⟨(R u109 Z2121 109),(R (R Z5482 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2802,(R (R Z6672 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z470 12),Z3886,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1497 93),(R Z4808 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u106 Z2280 106),Z5592,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z2984 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z934,(R Z4185 u78 78),Z934,Z934⟩,⟨(R u106 Z1752 106),(R Z5093 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2507 113),Z5697,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3101 u128 128),(R (R (R Z7247 u28 28) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1138,Z4470,Z1138,Z1138⟩,⟨Z1869,(R Z5178 u78 78),Z1869,Z1869⟩,⟨(R u84 Z2661 84),Z5811,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3434,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R (R Z7638 u24 24) u28 28),(R u65 Z28 65)⟩,⟨Z1190,Z4519,Z1190,Z1190⟩,⟨Z1954,Z5428,Z1954,Z1954⟩,⟨(R u113 Z2726 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z249,Z3765,(R (R Z7781 u64 64) u128 128),Z249⟩,⟨(R Z1385 u28 28),Z4679,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2186 106),Z5515,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2861 u64 64),(R Z6768 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z4017 u39 39) u72 72) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1553,(R Z4835 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z5622,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3017,Z6995,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z1021 84),Z4353,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1821,(R Z5116 u78 78),Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R (R Z5728 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3206 u128 128),Z7322,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R (R (R Z7666 u24 24) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1242,(R (R Z4559 u39 39) u103 103),Z1242,Z1242⟩,⟨Z2041,(R (R Z5446 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2762,Z6012,Z2762,Z2762⟩⟩,⟨⟨Z300,Z3829,(R (R Z7822 u64 64) u128 128),Z300⟩,⟨Z1412,Z4720,Z1412,Z1412⟩,⟨Z2222,Z5547,Z2222,Z2222⟩,⟨(R Z2888 u128 128),Z6839,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4130 u78 78),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5649,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3043,(R (R Z7033 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1037 84),Z4414,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1837,(R Z5136 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2577 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3317,(R (R Z7369 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R (R (R Z7711 u28 28) u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1307,Z4599,Z1307,Z1307⟩,⟨Z2073,Z5467,Z2073,Z2073⟩,⟨Z2781,(R Z6516 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1474 29),(R (R Z4763 u72 72) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2251 12),Z5574,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2947,(R (R Z6862 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4160 u39 39) u78 78) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5676,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7180,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1101,Z4446,Z1101,Z1101⟩,⟨Z1857,(R Z5159 u78 78),Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R (R Z5793 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3359,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3703,Z7742,(R u12 Z156 12)⟩,⟨Z1349,(R (R Z4626 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u106 Z2165 106),(R (R Z5486 u39 39) u103 103),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2818,(R (R Z6712 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u106 Z505 106),(R Z3990 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1502 29),(R Z4812 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z5597,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2988 106),(R Z6905 u24 24),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R Z958 u20 20),Z4318,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,(R Z5098 u78 78),Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z5701,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7257,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1143,Z4479,Z1143,Z1143⟩,⟨(R Z1894 u39 39),(R Z5183 u78 78),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2666,Z5815,Z2666,Z2666⟩,⟨Z3454,Z7591,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3533,(R Z7645 u24 24),(R u65 Z32 65)⟩,⟨Z1197,(R (R Z4524 u39 39) u103 103),Z1197,Z1197⟩,⟨Z1962,Z5432,Z1962,Z1962⟩,⟨Z2737,Z5860,Z2737,Z2737⟩⟩,⟨⟨Z262,Z3773,(R (R Z7795 u64 64) u128 128),Z262⟩,⟨Z1394,Z4687,Z1394,Z1394⟩,⟨Z2197,Z5522,Z2197,Z2197⟩,⟨(R (R Z2866 u24 24) u64 64),Z6801,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4026 u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5627 u39 39) u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3028,Z7003,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1025 84),Z4362,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1825,(R Z5121 u78 78),Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z5740,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,(R Z7335 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),Z4575,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z5451,Z2045,Z2045⟩,⟨Z2769,Z6064,Z2769,Z2769⟩⟩,⟨⟨(R Z323 u39 39),Z3847,Z7828,(R Z323 u39 39)⟩,⟨(R u84 Z1444 84),Z4727,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2229,Z5553,Z2229,Z2229⟩,⟨(R Z2892 u128 128),Z6843,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z830,(R Z4138 u78 78),Z830,Z830⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z4867 u72 72),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2385 45),Z5654,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1041 84),Z4427,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1844,(R (R (R Z5140 u39 39) u78 78) u103 103),Z1844,Z1844⟩,⟨(R u49 Z2587 49),Z5775,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3325,Z7381,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R (R (R Z7717 u28 28) u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R Z1328 u28 28),Z4607,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5472,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2785,(R (R Z6568 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R (R Z4767 u72 72) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2262 12),Z5579,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2961,(R (R Z6868 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R u84 Z920 84),(R Z4174 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4901 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2468 80),(R (R Z5681 u39 39) u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3086,Z7208,Z3086,Z3086⟩⟩,⟨⟨(R Z1118 u24 24),Z4456,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1861,(R Z5163 u78 78),Z1861,Z1861⟩,⟨Z2633,Z5803,Z2633,Z2633⟩,⟨Z3393,(R (R Z7530 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3733,Z7749,(R u84 Z183 84)⟩,⟨Z1354,(R (R Z4631 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u106 Z2172 106),Z5498,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2831,Z6722,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z516 12),(R Z3998 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1506 29),(R Z4817 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2302 45),Z5605,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u106 Z2992 106),Z6966,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u84 Z967 84),Z4323,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,(R Z5102 u78 78),Z1789,Z1789⟩,⟨(R u113 Z2515 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7265,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1147,Z4492,Z1147,Z1147⟩,⟨Z1924,(R Z5187 u78 78),Z1924,Z1924⟩,⟨Z2671,(R (R Z5825 u39 39) u103 103),Z2671,Z2671⟩,⟨Z3488,(R (R Z7604 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33542 ok33542)
