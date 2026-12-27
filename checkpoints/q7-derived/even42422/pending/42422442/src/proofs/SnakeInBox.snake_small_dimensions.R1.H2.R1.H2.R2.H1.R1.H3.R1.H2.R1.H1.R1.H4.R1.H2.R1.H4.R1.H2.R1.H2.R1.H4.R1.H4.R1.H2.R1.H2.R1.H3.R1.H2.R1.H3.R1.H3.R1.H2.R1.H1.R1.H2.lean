import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s32830 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 100066027552796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 882795697320525860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 17181802604) (lf 7047274535) (lf 7047274535))) (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 138550679928886) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531337228) (lf 2097275) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7449944145)) (node (node (lf 12013707411) (lf 1335374) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 7895981169550786134046) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531287650685304852) (lf 90169885884436) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 16712130775)) (node (node (lf 1269787) (lf 819750794189783086) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 90170356359204) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 7674737348549831868472) (lf 6375989279) (lf 6375989279)) (lf 17249050873))) (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 112160789856286) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1098969578946330662) (lf 1646665) (lf 1646665)) (lf 1908841)) (node (node (lf 1006739467) (lf 3162487) (lf 1006739467) (lf 1006739467)) (node (lf 532527) (lf 117661435084876) (lf 532527) (lf 532527)) (node (lf 8707800064226900869260) (lf 90169080578056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007157)) (node (node (lf 10537312403) (lf 16644595832) (lf 10537312403) (lf 10537312403)) (node (lf 1405158271937331252) (lf 7527055302971760164908) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12617996332616565440534) (lf 127553416003606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 66528306077753)) (node (node (lf 8117414155484147122316) (lf 918841538447507508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 698140415009931276) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 8560226106682844512324) (lf 17248821457) (lf 17248821457)) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 1062957274601717828) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787)) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 136354475212896) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 129751499767816) (lf 53331750412365) (lf 53331750412365)) (lf 136905641320661)) (node (node (lf 30238650327059) (lf 1135014318951071772) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515701) (lf 7896071249239915102252) (lf 1515701) (lf 1515701)) (node (lf 778315) (lf 8707755005684329529380) (lf 778315) (lf 778315)) (lf 1121531563521933496)) (node (node (lf 1843357) (lf 918844288233209928) (lf 1843357) (lf 1843357)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8781587036667273412678) (lf 1990887) (lf 1990887)) (lf 3178765))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181295691) (lf 13959913552) (lf 7181295691) (lf 7181295691)) (lf 139104127590573)) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 7084333436405832597532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 114358605185036) (lf 1728595) (lf 1728595)) (lf 9298276040563618513076)) (node (node (lf 14429905047) (lf 810742501865848876) (lf 14429905047) (lf 14429905047)) (node (lf 1548467) (lf 9298023799943902789678) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 7674737338654227218470) (lf 15101305045) (lf 15101305045)) (lf 1153060609204256956)) (node (node (lf 10773348923200854310916) (lf 123158389325902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 936833944576983060) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 134154378182736) (lf 7852564549) (lf 7852564549)) (lf 3440925)))) (node (node (node (node (lf 548871) (lf 3260715) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 10469621788) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1062939682415673380) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 17181868148) (lf 7986798631) (lf 7986798631))) (node (node (lf 1188989884648439812) (lf 3309923) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971407) (lf 116561118134336) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 1108013062084804712) (lf 112713566560397) (lf 112713566560397)) (lf 893009)) (node (node (lf 14161436819) (lf 14227767363) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 7527055295275178770462) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1153055654958497812) (lf 121510330671253) (lf 121510330671253)) (lf 136905775308983)) (node (node (lf 1286299) (lf 900827139535339566) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 698136016694919176) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 9002947957855609290808) (lf 14967038111) (lf 14967038111)) (lf 17249018049))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 101166211170440) (lf 123155906297886) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874311) (lf 891813891691561016) (lf 57729796874311) (lf 57729796874311)) (lf 16712016103)) (node (node (lf 11476770955) (lf 3342711) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 14227767374) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 101164197019656) (lf 61028331806791) (lf 61028331806791)) (lf 64329148440629)) (node (node (lf 10537312389) (lf 16913031292) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 810742496161595436) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 17181098006) (lf 118211661586583) (lf 118211661586583)) (lf 1693419988130267192)) (node (node (lf 10551960982613777399830) (lf 900827140072210486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 882790748511567884) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 127556503011396) (lf 827427) (lf 827427)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 140750642249755) (lf 114912455598217) (lf 114912455598217)) (lf 8389501035)) (node (node (lf 112710479093899) (lf 10940039198) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 6420178592157042720796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223439) (lf 1153049057083326472) (lf 6510223439) (lf 6510223439)) (lf 134706483601589)) (node (node (lf 47832447049751) (lf 819741998096760862) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711688377) (lf 7822338316140471222316) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844098957338) (lf 114360215797796) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 1007731)) (node (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 17248559293) (lf 891797947900542990) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 127556637229126) (lf 1925315) (lf 1925315)) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3424599) (lf 2617434119) (lf 2617434119)) (node (lf 846771849111306380) (lf 117659824472116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 1107999867945271376) (lf 15772246155) (lf 15772246155)) (lf 1135037413930598572)) (node (node (lf 43432789794823) (lf 12885426211) (lf 43432789794823) (lf 43432789794823)) (node (lf 1499191) (lf 864776895597117468) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 1153051256375050252) (lf 16309199059) (lf 16309199059)) (lf 9298276040562678857908)) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 9150485879449511854132) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 8560226090190170095654) (lf 16980353237) (lf 16980353237)) (lf 17249001711)) (node (node (lf 15369347237) (lf 138551552344142) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 1071941933398343700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 8781695128555888640080) (lf 16443580645) (lf 16443580645)) (lf 3359007)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 136349911810076) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 828753601303609382) (lf 127008023060679) (lf 127008023060679)) (lf 15638257863)) (node (node (lf 145140366778372) (lf 3359083) (lf 145140366778372) (lf 145140366778372)) (node (lf 855780147877691534) (lf 138551351017536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 1099009161364930670) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395719213236274)) (node (node (lf 46731190509587) (lf 14362001475) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 7896071241543333707806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 7305649325995941199894) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577781975)) (node (node (lf 1286173) (lf 95662746656814) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 936833943771676680) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818512) (lf 134152767569976) (lf 193520556818512) (lf 193520556818512)) (lf 141304224555201))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 127555698213000) (lf 98967589650476) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535120437257) (lf 1071957876786708536) (lf 44535120437257) (lf 44535120437257)) (lf 16712016073)) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 12148170899) (lf 16912449614) (lf 12148170899) (lf 12148170899)) (node (lf 43435743043599) (lf 7674737322161552801800) (lf 43435743043599) (lf 43435743043599)) (lf 66528305913909)) (node (node (lf 14295408773) (lf 783715955829489692) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 819749695416352812) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 7305739405685070168100) (lf 135804116066455) (lf 135804116066455)) (lf 141303956300009)) (node (node (lf 12819095695) (lf 918839882200670272) (lf 12819095695) (lf 12819095695)) (node (lf 12953575599) (lf 1044920335097200652) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 135253084520516) (lf 942147) (lf 942147)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 11677581358) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 13288824902) (lf 936859236700815496) (lf 936859236700815496)) (lf 8389501005)) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025331) (lf 6715389547731715719196) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223433) (lf 7305649320498383061004) (lf 6510223433) (lf 6510223433)) (lf 136905641205973)) (node (node (lf 10671546515) (lf 107212987547678) (lf 10671546515) (lf 10671546515)) (node (lf 499739) (lf 9298276000423524368428) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 134151425392676) (lf 1810587) (lf 1810587)) (lf 14020088513050675347516)) (node (node (lf 1368227) (lf 963882476215304259) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1062934733740933134) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 135253218738246) (lf 1597603) (lf 1597603)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3473755) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 15838961772) (lf 59928551710733) (lf 59928551710733)) (lf 1957999)) (node (node (lf 96217938911371) (lf 13422362659) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 918820091125661724) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 8781388847497343172622) (lf 16309182611) (lf 16309182611)) (lf 66528440148023)) (node (node (lf 7896026205551422750854) (lf 1008900885470511148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 9298023804341949300790) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 130853024677926) (lf 16980353181) (lf 16980353181)) (lf 17248936127)) (node (node (lf 125906229502117) (lf 1008923970718318659) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 891797948437413910) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1153051260938453072) (lf 15906676933) (lf 15906676933)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 98966650126366) (lf 11208532105) (lf 11208532105)) (node (lf 963880284776317062) (lf 11141341222) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040911015)) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664227982) (lf 123158724870216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121509793800333) (lf 140753864188020) (lf 121509793800333) (lf 121509793800333)) (lf 16577880275)) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 6641611587432091074604) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 7674674279463350894614) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 1279055281468424204) (lf 819754092724666420) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12684992669) (lf 1071941932593037320) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 7674737355146901635140) (lf 15101321425) (lf 15101321425)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 3020251147) (lf 112161729380396) (lf 3020251147) (lf 3020251147)) (node (lf 12101532530700077023240) (lf 936856485035114564) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16040960235)) (node (node (lf 42333143932939) (lf 3441021) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308920467) (lf 138552693194836) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465358) (lf 8707800026287440527368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 112434676557187077582258228)) (node (node (lf 117110136348821) (lf 85767142006812) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 7379562415175108132908) (lf 16711622839) (lf 16711622839)) (node (lf 1108003719927611542) (lf 107763145932836) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905641238713)) (node (node (lf 12953313437) (lf 963875879145463872) (lf 12953313437) (lf 12953313437)) (node (lf 1564855) (lf 1107970729880502284) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1153055658179723332) (lf 1990885) (lf 1990885)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 136351119769646) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249731208) (lf 1071965573368102982) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104127639757)) (node (node (lf 918828891447050372) (lf 11677491246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 7822194192156302082076) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027423944) (lf 1153012773467504652) (lf 14027423944) (lf 14027423944)) (lf 139104664461493)) (node (node (lf 12282224791) (lf 1134993975838007326) (lf 12282224791) (lf 12282224791)) (node (lf 1007679) (lf 7527091332868290822190) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 1153055656032239652) (lf 1728715) (lf 1728715)) (lf 141304224719069)) (node (node (lf 29140078338053) (lf 116553870327875) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 698140415546802196) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1153055658313941062) (lf 7047258181) (lf 7047258181)) (lf 3293463))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 3154468879) (lf 116560447045686) (lf 3154468879) (lf 3154468879)) (node (lf 59928551661581) (lf 16375570548) (lf 59928551661581) (lf 59928551661581)) (lf 16040911023)) (node (node (lf 95668115988618) (lf 13690830883) (lf 95668115988618) (lf 95668115988618)) (node (lf 93696104730989123407855654) (lf 7379472335485979164702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 114358739402766) (lf 64327135158293) (lf 64327135158293)) (lf 16712130803)) (node (node (lf 1220745) (lf 1135001672419213347) (lf 1220745) (lf 1220745)) (node (lf 4362575917) (lf 900825483825446976) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 1153051258119880742) (lf 6510338127) (lf 6510338127)) (lf 140753999085758)) (node (node (lf 30239724199943) (lf 86871887822876) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747289221) (lf 1071941933532561430) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 135255500439656) (lf 15369543845) (lf 15369543845)) (lf 3227941))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 105563585773596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 891802896575283236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 135255903092846) (lf 7449927751) (lf 7449927751))) (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 109964048269376) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 1062977065811017832) (lf 114912724082885) (lf 114912724082885)) (lf 909417)) (node (node (lf 14161191059) (lf 639043) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9150359766565317345310) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 114359142055956) (lf 134704470319301) (lf 134704470319301)) (lf 16712130743)) (node (node (lf 237595) (lf 900815587817930787) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 129752774959212) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 108863999754296) (lf 15101321431) (lf 15101321431)) (lf 17249050849))) (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 15637880997) (lf 10603839518) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 1107976778201088038) (lf 44535120453701) (lf 44535120453701)) (lf 8121032777)) (node (node (lf 5033287691) (lf 3252619) (lf 5033287691) (lf 5033287691)) (node (lf 532525) (lf 123158993305676) (lf 532525) (lf 532525)) (node (lf 8707854109071898132620) (lf 7674593206973476683784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528306159701)) (node (node (lf 12147925139) (lf 16912449571) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058262908980) (lf 783720898397323308) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12618104422856248672278) (lf 129752439291926) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1693419988264583272)) (node (node (lf 1302559) (lf 98961281540148) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 738675560435449868) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 8707800059272789360708) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 136350985551916) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 1071964473856475204) (lf 128107132035271) (lf 128107132035271)) (lf 15772246187)) (node (node (lf 9887797121271134789642) (lf 10940022812) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 64325255864357) (lf 138553498501216) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 130851011411976) (lf 5436465229) (lf 5436465229)) (lf 136905641320629)) (node (node (lf 47830836371475) (lf 774708756708950046) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622837) (lf 9150449846254446313516) (lf 16711622837) (lf 16711622837)) (node (lf 1007711) (lf 8781541981979301953572) (lf 1007711) (lf 1007711)) (lf 1153058410315186360)) (node (node (lf 1843393) (lf 109964249645128) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 747682759824424974) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 9002947965552190685254) (lf 1892547) (lf 1892547)) (lf 3195149))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214667) (lf 13959651408) (lf 5302214667) (lf 5302214667)) (lf 130307497500845)) (node (node (lf 25840603750411) (lf 12214255651) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 7822203199355556839452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 8707800028486463782924) (lf 5839167571) (lf 5839167571)) (lf 9298276040563618382004)) (node (node (lf 100615985488019) (lf 864785690750451747) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 7379517383576880857140) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 108862791794726) (lf 15101305037) (lf 15101305037)) (lf 1153060609204125884)) (node (node (lf 10773348927598900822020) (lf 136347495546947) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 10403086356) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 135253889826896) (lf 7852564517) (lf 7852564517)) (lf 3473693)))) (node (node (node (node (lf 155659) (lf 3211569) (lf 155659) (lf 155659)) (node (lf 12282290311) (lf 116558702215196) (lf 12282290311) (lf 12282290311)) (node (lf 47834058006599) (lf 1071946881670430756) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 17181884534) (lf 6912794663) (lf 6912794663))) (node (node (lf 1188989884648439812) (lf 3342691) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015105872015) (lf 117660629778496) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 1071986464089030764) (lf 130305886871693) (lf 130305886871693)) (lf 860241)) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 7895990176750040891422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 6125057705276382412822) (lf 134704470204565) (lf 134704470204565)) (lf 16577880279)) (node (node (lf 1302683) (lf 918829992434565166) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 738675560167014408) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 127555697705016) (lf 1826975) (lf 1826975)) (lf 17248821441))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 127555698213028) (lf 136350046027806) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120453641) (lf 936849887965347896) (lf 44535120453641) (lf 44535120453641)) (lf 15638257865)) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 7717969971) (lf 14362001486) (lf 7717969971) (lf 7717969971)) (node (lf 44535523106831) (lf 7674728314962298044424) (lf 44535523106831) (lf 44535523106831)) (lf 68727597867093)) (node (node (lf 12147990677) (lf 878288799225069596) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 9150395803058917769260) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 7305658340891777351716) (lf 135804116164759) (lf 135804116164759)) (lf 141303956300021)) (node (node (lf 10551960982613777399822) (lf 918834384642531382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 891797947766325260) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 129755526299716) (lf 942183) (lf 942183)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 140750642962500) (lf 128106595131529) (lf 128106595131529)) (lf 7315742797)) (node (node (lf 112711552835723) (lf 10603749406) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 7822131141761518780444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 1153051256106614792) (lf 53331750395977) (lf 53331750395977)) (lf 139104933028069)) (node (node (lf 10256632915856606773254) (lf 864777994370547742) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 9150503889449974857772) (lf 16711688377) (lf 16711688377)) (node (lf 1827037) (lf 127554355527716) (lf 1827037) (lf 1827037)) (lf 1007723)) (node (node (lf 352291) (lf 112163272900684) (lf 352291) (lf 352291)) (node (lf 17248559289) (lf 936833944174329870) (lf 17248559289) (lf 17248559289)) (node (lf 1925283) (lf 129755660517446) (lf 1925283) (lf 1925283)) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3539287) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674276) (lf 123157382692916) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 140751448268880) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1067481769849749676)) (node (node (lf 43433863667727) (lf 12886237248) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796967) (lf 7822284264148849655836) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 1153055654421626892) (lf 14295916691) (lf 14295916691)) (lf 2023543)) (node (node (lf 118208171532423) (lf 94568939372588) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 1116991671688085556) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 8707800042780114944038) (lf 14832803997) (lf 14832803997)) (lf 17249001695)) (node (node (lf 12148056197) (lf 963886874261880899) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943859833552900) (lf 1098963531162615828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1153049061915164752) (lf 15638241477) (lf 15638241477)) (lf 3408159)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 138548935098396) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 882796796832153638) (lf 118210990497927) (lf 118210990497927)) (lf 15638257831)) (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 1071961176664260774) (lf 112163608428616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960662733) (lf 1108016360619688046) (lf 130306960662733) (lf 130306960662733)) (lf 16577896691)) (node (node (lf 46732801122323) (lf 15033172003) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 9150449838557864919070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 90170020102166) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577781943)) (node (node (lf 10478020865789331144716) (lf 107214061289518) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058221) (lf 10402988040) (lf 12685058221) (lf 12685058221)) (node (lf 23623114846) (lf 135252279214136) (lf 23623114846) (lf 23623114846)) (lf 141303956119745))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 127555698196616) (lf 100067101294636) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729259970569) (lf 1107986673805738040) (lf 57729259970569) (lf 57729259970569)) (lf 1117020816129425608)) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 117661971955796) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 108860778528776) (lf 61028197523471) (lf 61028197523471)) (lf 68727329300533)) (node (node (lf 14295670933) (lf 878297595318222876) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 7822239236948668891180) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 101166076067876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775456441)) (node (node (lf 122606218043535) (lf 105558351282211) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581247) (lf 1062934733606715404) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 17181474884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3539277) (lf 13221666949) (lf 13221666949)) (node (lf 3020251173) (lf 116559910174766) (lf 3020251173) (lf 3020251173)) (node (lf 8560226109437932765320) (lf 13288562758) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389500973)) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 7084324429206577840156) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 7674584201973245181964) (lf 123709085556937) (lf 123709085556937)) (lf 136905641205941)) (node (node (lf 12282159251) (lf 954849988058832926) (lf 12282159251) (lf 12282159251)) (node (lf 1007677) (lf 7084360467899201519662) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 135250937036836) (lf 1827027) (lf 1827027)) (lf 1711436586065756220)) (node (node (lf 1400995) (lf 1008918477656555596) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1071941932995690510) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 17181491270) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162391))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 109963377180726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 15973179502) (lf 59928820162629) (lf 59928820162629)) (lf 7449960495)) (node (node (lf 96217938911367) (lf 13423108168) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 6641602572536254922782) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 101164599672846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13798705064518622167094)) (node (node (lf 1237141) (lf 1008913530458210348) (lf 1237141) (lf 1237141)) (node (lf 855787295240175770) (lf 9150485880549023481910) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9298167940976408625308) (lf 134151559610406) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16577847519)) (node (node (lf 125906229436549) (lf 1117010363385823299) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 936833944711200790) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 1153052360450097232) (lf 15906676901) (lf 15906676901)) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 1597573) (lf 1597573)) (node (lf 15637733541) (lf 100066161770526) (lf 15637733541) (lf 15637733541)) (node (lf 1035937878814244998) (lf 1044926383417786406) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577781959)) (node (node (lf 13490004101) (lf 3506547) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 138551887888456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 140753998405750) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243)) (node (node (lf 46732801122309) (lf 16643981347) (lf 46732801122309) (lf 46732801122309)) (node (lf 66524279136309) (lf 6715398563727063498796) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 107762206408726) (lf 47834326425623) (lf 47834326425623)) (lf 66528440393833)) (node (node (lf 10537312397) (lf 864790088998453300) (lf 10537312397) (lf 10537312397)) (node (lf 16980091053) (lf 140747891343368) (lf 16980091053) (lf 16980091053)) (node (lf 17248821471) (lf 108864805060676) (lf 17248821471) (lf 17248821471)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 7181017131) (lf 11543363628) (lf 7181017131) (lf 7181017131)) (node (lf 12101532530700077006856) (lf 13154607172) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 15906726091)) (node (node (lf 24740957888517) (lf 3473789) (lf 24740957888517) (lf 24740957888517)) (node (lf 8929043885775664726162) (lf 123159664394326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 8781587002582412951560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 112434528969722038816768052)) (node (node (lf 117110136283269) (lf 107212853329948) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 7527136367765052981292) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553853078) (lf 1153029267752779812) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303956185273)) (node (node (lf 1581215) (lf 1008911876090257472) (lf 1581215) (lf 1581215)) (node (lf 12819226783) (lf 140747891376140) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 114362497499206) (lf 1876163) (lf 1876163)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3539279) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 138550143057966) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 1098987171132375110) (lf 1663051) (lf 1663051)) (lf 139104127639725)) (node (node (lf 918828892453707914) (lf 13087653934) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915996881045) (lf 7895981168451274506268) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034097868) (lf 101164465455116) (lf 15034097868) (lf 15034097868)) (lf 139104664330421)) (node (node (lf 14429708439) (lf 1135014319085289502) (lf 14429708439) (lf 14429708439)) (node (lf 417835) (lf 7379562416274619760686) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 101166210285606) (lf 1728667) (lf 1728667)) (lf 141304224653533)) (node (node (lf 55528894341157) (lf 116561319460942) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 738675560972320788) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 127557308317776) (lf 7047258149) (lf 7047258149)) (lf 3326231))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 117659958689846) (lf 3154436111) (lf 3154436111)) (node (lf 12249124497688531386436) (lf 16510050422) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 131407344877742)) (node (node (lf 95668115988614) (lf 13690830915) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407855638) (lf 7527046288075924013086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 8707800029585975410702) (lf 64327135043605) (lf 64327135043605)) (lf 136905775538391)) (node (node (lf 1515669) (lf 1135001675037114412) (lf 1515669) (lf 1515669)) (node (lf 4362575901) (lf 8265042170506912530496) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 1153055656166457382) (lf 6510338079) (lf 6510338079)) (lf 140753998954686)) (node (node (lf 56628540203047) (lf 94568469331996) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311429) (lf 140747891458070) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 17181769832) (lf 1892455) (lf 1892455)) (lf 3260709))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 548869) (lf 548869)) (node (lf 12282355879) (lf 109961632350236) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 11007123492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 17181818990) (lf 7449927719) (lf 7449927719))) (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 112163071557696) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 1071984265065775208) (lf 114912724082829) (lf 114912724082829)) (lf 909393)) (node (node (lf 12013723795) (lf 1597518) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 9297933719155262193694) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 129752305074196) (lf 117112149942421) (lf 117112149942421)) (lf 136905775440087)) (node (node (lf 253979) (lf 900815593925050414) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 130852286586990) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 114361557975096) (lf 1843423) (lf 1843423)) (lf 17249050817))) (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 15637717129) (lf 116558836432926) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 140748629696550) (lf 57729259987013) (lf 57729259987013)) (lf 13282196222757368004680)) (node (node (lf 80396297311661228071944203) (lf 3277175) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 167130062766124) (lf 136353133035596) (lf 167130062766124) (lf 167130062766124)) (node (lf 8707854107422429315212) (lf 91268592222216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66528306159669)) (node (node (lf 14295408787) (lf 16912769148) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732695606) (lf 7822203208151649861676) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 103367511432038389123694614) (lf 134150485868566) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1693419988264583224)) (node (node (lf 10551816850382935736334) (lf 963869282075697204) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 747682759690207244) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 9002947964452679057476) (lf 843877) (lf 843877)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 1098986071620747332) (lf 128106595147913) (lf 128106595147913)) (lf 1071986469458493610)) (node (node (lf 9887797121271134789636) (lf 10469531676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64325255864341) (lf 138555109113976) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412361) (lf 134149546344456) (lf 53331750412361) (lf 53331750412361)) (lf 139104664576213)) (node (node (lf 30238650327047) (lf 878296495940796446) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622837) (lf 9298023798844391161900) (lf 16711622837) (lf 16711622837)) (node (lf 778267) (lf 9002902910864219226148) (lf 778267) (lf 778267)) (lf 1153058410180968632)) (node (node (lf 123158188507292) (lf 954873085252239432) (lf 123158188507292) (lf 123158188507292)) (node (lf 17248559295) (lf 828747553117241358) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 9076734941847163109446) (lf 1892515) (lf 1892515)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 12080234548) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1044949473161969744) (lf 15772262603) (lf 15772262603)) (lf 139104127393965)) (node (node (lf 43432789794827) (lf 12215148598) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857884217955877012) (lf 9297978754052024352796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718215763) (lf 129751768203276) (lf 7718215763) (lf 7718215763)) (lf 9150688575524852891828)) (node (node (lf 118208171532435) (lf 900827139401121836) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 7379562419573154644020) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 1153030367398641702) (lf 16980386013) (lf 16980386013)) (lf 1153060608667254972)) (node (node (lf 12148121765) (lf 136352529055822) (lf 12148121765) (lf 12148121765)) (node (lf 97926090784102505085681668) (lf 9933119508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 17181573200) (lf 6778560549) (lf 6778560549)) (lf 3490077)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 117658213859356) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 1098968479434702884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 8781713156148537688168) (lf 16040927463) (lf 16040927463))) (node (node (lf 1188989884648439812) (lf 3178857) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131404458746023) (lf 123158187999296) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 1108015261108060268) (lf 121510062301381) (lf 121510062301381)) (lf 1657385143260479568)) (node (node (lf 1220629) (lf 14362001443) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 864777995108745246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 6789140491931134230550) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577880247)) (node (node (lf 1269907) (lf 918841538044854318) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 882790748243132424) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 129754720993336) (lf 1843297) (lf 1843297)) (lf 141304224751841))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554490237064) (lf 138549069316126) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259986953) (lf 12349300792) (lf 57729259986953) (lf 57729259986953)) (lf 16712016101)) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 15033172046) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806735) (lf 107761266884616) (lf 61028331806735) (lf 61028331806735)) (lf 68727597867061)) (node (node (lf 14295474325) (lf 774708756574732316) (lf 14295474325) (lf 14295474325)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 91270471270436) (lf 135804653068487) (lf 135804653068487)) (lf 136905775554793)) (node (node (lf 86441664369572064459407374) (lf 963870381587324982) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 936833944040112140) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 130855037943876) (lf 843843) (lf 843843)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 109962840309806) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035209) (lf 140750642700356) (lf 128107132035209) (lf 128107132035209)) (lf 7315742765)) (node (node (lf 95118293049477) (lf 13087522846) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025196665124454420) (lf 9150296715071022415900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 1153052355618258952) (lf 5436448841) (lf 5436448841)) (lf 139104933028053)) (node (node (lf 10256777031044682629126) (lf 900827138461597726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2039993) (lf 9298077842039919706156) (lf 2039993) (lf 2039993)) (node (lf 1810643) (lf 129753378816036) (lf 1810643) (lf 1810643)) (lf 2072701)) (node (node (lf 417827) (lf 954875276826345539) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 10403037198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 130855172161606) (lf 1990851) (lf 1990851)) (lf 3195157))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 136351522422836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 15570526312) (lf 1679437) (lf 1679437)) (lf 1135037413930401964)) (node (node (lf 9961448981879698046982) (lf 12885450816) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 34638441930791) (lf 9298023790048298139676) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309215443) (lf 6125057700878335901710) (lf 16309215443) (lf 16309215443)) (lf 66528440377399)) (node (node (lf 118209782210711) (lf 107213927071788) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 7379562420672666271798) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1153035864956862502) (lf 16980353229) (lf 16980353229)) (lf 17249001663)) (node (node (lf 15369412773) (lf 1008922877850550356) (lf 15369412773) (lf 15369412773)) (node (lf 117111747322053) (lf 747682760361295894) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 8781713142954398154832) (lf 15638241445) (lf 15638241445)) (lf 3440927)))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 94568603549726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 891803996086911014) (lf 127008023044231) (lf 127008023044231)) (lf 16577847527)) (node (node (lf 13490004103) (lf 3285391) (lf 13490004103) (lf 13490004103)) (node (lf 1071952929991475342) (lf 13422411848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323533) (lf 140753461534830) (lf 130306155323533) (lf 130306155323533)) (lf 16443662547)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 9298023791147809767454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 8560027923010472411158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577650871)) (node (node (lf 1279038238836817932) (lf 963865983540813870) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 1044920334828765192) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 17181376568) (lf 193520556818512) (lf 193520556818512)) (lf 1157563659344150720))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 140749837656120) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939)) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 123159530176596) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 114358336749576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727329169461)) (node (node (lf 99516339626117) (lf 864776894858919964) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515703) (lf 9150404810258172526636) (lf 1515703) (lf 1515703)) (node (lf 999917328870719638) (lf 9076626836764408348708) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303956283625)) (node (node (lf 8191210140077751713934) (lf 105558351306816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1071941932861472780) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1153049061109858372) (lf 1892581) (lf 1892581)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 3020251149) (lf 117659421818926) (lf 3020251149) (lf 3020251149)) (node (lf 1044945627757707400) (lf 1044943975603830854) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315497005)) (node (node (lf 774704907278172292) (lf 13087637548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573477) (lf 7527046286976412385308) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 90169349013516) (lf 123159329734856) (lf 123159329734856)) (lf 136905641074869)) (node (node (lf 14429642899) (lf 963857187447791646) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 7084369475098456277038) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 17181212708) (lf 1827019) (lf 1827019)) (lf 1711436586065690684)) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1098963530759962638) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1153051260267364422) (lf 1876069) (lf 1876069)) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3539291) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 15972917358) (lf 44535388872717) (lf 44535388872717)) (lf 7449731119)) (node (node (lf 86871016292486) (lf 13422362691) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633159703) (lf 6715389548831227346974) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 107761669537806) (lf 1744981) (lf 1744981)) (lf 113038991888536552793096246)) (node (node (lf 1237129) (lf 1116987276527599660) (lf 1237129) (lf 1237129)) (node (lf 1548349) (lf 9298113876334496874550) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 135251071254566) (lf 1826911) (lf 1826911)) (lf 16577716415)) (node (node (lf 8412526040113556504708) (lf 1135024762163740739) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 10403102742) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 130857453863016) (lf 16443547845) (lf 16443547845)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 1138823) (lf 1138823)) (node (lf 15637880999) (lf 105563719991326) (lf 15637880999) (lf 15637880999)) (node (lf 8486466154191170060422) (lf 1062940781927301158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781927)) (node (node (lf 1646729) (lf 3195253) (lf 1646729) (lf 1646729)) (node (lf 4362461229) (lf 13690847308) (lf 4362461229) (lf 4362461229)) (node (lf 8707854109071898132676) (lf 1152998479547695112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16309182643)) (node (node (lf 10182836931262867980292) (lf 16644333688) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 7084333445201925619756) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426780905495) (lf 1153030366324899862) (lf 65426780905495) (lf 65426780905495)) (lf 66528440393785)) (node (node (lf 14832345229) (lf 900827139937992756) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 698136016963354636) (lf 16980091037) (lf 16980091037)) (node (lf 15101305041) (lf 1153030369411907652) (lf 15101305041) (lf 15101305041)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 3154468875) (lf 116559775957036) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614661) (lf 13154345028) (lf 114912455614661) (lf 114912455614661)) (lf 15906726059)) (node (node (lf 42333143932933) (lf 3506557) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1153035862943596552) (lf 1712209) (lf 1712209)) (lf 112434676557187076642734132)) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 864785691690139692) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 108862657576996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315284712)) (node (node (lf 1843359) (lf 1116998268757762112) (lf 1843359) (lf 1843359)) (node (lf 1564847) (lf 698139315632504846) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 8560226107782356140102) (lf 1876131) (lf 1876131)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 100067638165556) (lf 7315234829) (lf 7315234829)) (node (lf 5302231115) (lf 1107994370387132486) (lf 5302231115) (lf 5302231115)) (lf 130307900154029)) (node (node (lf 7527046286980775231620) (lf 12080930868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 9150359765465805717532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034097864) (lf 107761535320076) (lf 15034097864) (lf 15034097864)) (lf 134705544077493)) (node (node (lf 12282159239) (lf 783720904101576748) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558540946620442) (lf 7527136368864564609070) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 107763280150566) (lf 1663131) (lf 1663131)) (lf 139104664527037)) (node (node (lf 10773132750418740527108) (lf 117653516173379) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 882790749048438804) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 129756331606096) (lf 7315693637) (lf 7315693637)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 12248998395249496195084) (lf 16509788278) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7449976937)) (node (node (lf 783713206178758790) (lf 13691805772) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730988573316399126) (lf 774706002561171486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1531287650685304900) (lf 17181032462) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 136905775538359)) (node (node (lf 1515657) (lf 1135014320024813612) (lf 1515657) (lf 1515657)) (node (lf 8389140541) (lf 9150485886046581620800) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 7674728341350577111096) (lf 6376054863) (lf 6376054863)) (lf 140753462083774)) (node (node (lf 10846928735012479320070) (lf 95667980976156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 747687708499165220) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986815079) (lf 134156257230956) (lf 7986815079) (lf 7986815079)) (lf 3309861))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 90119) (lf 90119)) (node (lf 11745419399) (lf 112160655638556) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172895966150788) (lf 1044925283906158628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 135256305746036) (lf 7986798663) (lf 7986798663))) (node (node (lf 145136138895364) (lf 3162467) (lf 145136138895364) (lf 145136138895364)) (node (lf 131403384971431) (lf 12885540928) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 1099005862830047336) (lf 130305886871749) (lf 130305886871749)) (lf 893033)) (node (node (lf 14161207443) (lf 14228414548) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 7084333437505344225310) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 17181081620) (lf 134705007206597) (lf 134705007206597)) (lf 136905775440055)) (node (node (lf 221195) (lf 900815587818102830) (lf 221195) (lf 221195)) (node (lf 8389107757) (lf 698134917183275016) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 8707800052675719594040) (lf 1827031) (lf 1827031)) (lf 17249018081))) (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 15637880969) (lf 117658348077086) (lf 15637880969) (lf 15637880969)) (node (lf 40136939708425) (lf 882806692436803640) (lf 40136939708425) (lf 40136939708425)) (lf 136904835915977)) (node (node (lf 9597722763) (lf 3309943) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1153012773199069192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329415221)) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405189058732695604) (lf 7527082324569524437036) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 135804116164807) (lf 135249997512726) (lf 135804116164807) (lf 135804116164807)) (lf 1693419988264484920)) (node (node (lf 10551960965571011592206) (lf 1135014320561684532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 828747552983023628) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 1153035866970128452) (lf 942181) (lf 942181)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 3375433) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1107993270875504708) (lf 128107132035269) (lf 128107132035269)) (lf 1941613)) (node (node (lf 95118293049483) (lf 13087506460) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 6346391615862070296604) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 17180983304) (lf 5436465225) (lf 5436465225)) (lf 139104664576181)) (node (node (lf 47830836371463) (lf 810734798842003486) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581241) (lf 7527172396562072010796) (lf 1581241) (lf 1581241)) (node (lf 680011) (lf 9076689887159191650340) (lf 680011) (lf 680011)) (lf 1024123)) (node (node (lf 303139) (lf 963880282359513160) (lf 303139) (lf 303139)) (node (lf 12953559225) (lf 882790748645785614) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 1153035867104346182) (lf 1990891) (lf 1990891)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1071971070926241872) (lf 13758980235) (lf 13758980235)) (lf 1135037413930598604)) (node (node (lf 25840603750407) (lf 12214362166) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 7379562406379015110684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 17181016076) (lf 14430150867) (lf 14430150867)) (lf 9298262528114529304756)) (node (node (lf 118209782145171) (lf 918828892922937388) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 7527172400960118521908) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 114360350015526) (lf 14832804045) (lf 14832804045)) (lf 1139544861982818492)) (node (node (lf 11611185285) (lf 138546787237955) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 1044920335634071572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 8707908152260916215888) (lf 15906709733) (lf 15906709733)) (lf 3522845)))) (node (node (node (node (lf 548883) (lf 3162419) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 123155772080156) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 140748495478820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1153052362329145452) (lf 16577798375) (lf 16577798375))) (node (node (lf 145140366778374) (lf 3309929) (lf 145140366778374) (lf 145140366778374)) (node (lf 131403384938639) (lf 136352327729216) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 140753327317100) (lf 130306155323589) (lf 130306155323589)) (lf 7986913395)) (node (node (lf 29139004465171) (lf 14362632278) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 7822284265248361283614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 7231862349700968775702) (lf 990909030104334484) (lf 990909030104334484)) (lf 135805995245751)) (node (node (lf 1269899) (lf 95668451000366) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 891797947497889800) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 130854232637496) (lf 193520556818512) (lf 193520556818512)) (lf 141304224751809))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 1044936279761125512) (lf 95669054717996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874309) (lf 1062950677531951160) (lf 57729796874309) (lf 57729796874309)) (lf 15638241481)) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 16643981390) (lf 12282405043) (lf 12282405043)) (node (lf 61028197556295) (lf 1153029265873731592) (lf 61028197556295) (lf 61028197556295)) (lf 66528306044981)) (node (node (lf 12147925125) (lf 878296495806578716) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297269) (lf 7084369473998944649260) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976533143) (lf 1153012775078117412) (lf 122609976533143) (lf 122609976533143)) (lf 136905775554745)) (node (node (lf 10671546511) (lf 900825483422752832) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 10403020812) (lf 12953575607) (lf 12953575607)) (node (lf 876611) (lf 134153572876356) (lf 876611) (lf 876611)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 112161863598126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 936857584546742342) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315693613)) (node (node (lf 112710479093893) (lf 11543085091) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740197) (lf 9297870667660967264284) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 1153003977374351372) (lf 6510223437) (lf 6510223437)) (lf 139104933028021)) (node (node (lf 10256777044238822162438) (lf 86866653634590) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 9150548925446248644652) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 130852890460196) (lf 1810635) (lf 1810635)) (lf 1711436586065756268)) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 1044920335231418382) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 134153707094086) (lf 1990819) (lf 1990819)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 138550545711156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 42336231399437) (lf 15570264168) (lf 42336231399437) (lf 42336231399437)) (lf 1135037413527748780)) (node (node (lf 9961593105863866925062) (lf 13087801408) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31339772698647) (lf 7527172387765978988572) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 90169483231246) (lf 14430134419) (lf 14430134419)) (lf 66528440279095)) (node (node (lf 118209782145159) (lf 963864884029186092) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 864791189248278582) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 129753513033766) (lf 14832738461) (lf 14832738461)) (lf 17248936159)) (node (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 882790749182656534) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 9003074071839315427408) (lf 16443613413) (lf 16443613413)) (lf 3473695)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 95668115193886) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575462789314) (lf 936839992360697894) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040911047)) (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (node (lf 1071961176664260750) (lf 116561655005256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629957) (lf 1108019659154571380) (lf 130306960629957) (lf 130306960629957)) (lf 16443662515)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 9298275992726942973982) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 9076536757075279380502) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9150697582724241866934)) (node (node (lf 1279055281468424212) (lf 1116988373153112110) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 16980091061) (lf 1062934733338279944) (lf 16980091061) (lf 16980091061)) (node (lf 23623114832) (lf 1153055657374416952) (lf 23623114832) (lf 23623114832)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 109962706092076) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077023300) (lf 891820488761327684) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 109412288176133265261412394)) (node (node (lf 24740957888523) (lf 3416479) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308953267) (lf 136353669906516) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 8560226073697495678984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 112434676557187077582389300)) (node (node (lf 117108525670533) (lf 900827138327379996) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 9297978762848117375020) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 1153022670682914852) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303956283577)) (node (node (lf 1302685) (lf 954868679756505152) (lf 1302685) (lf 1302685)) (node (lf 12819292319) (lf 1098963530625744908) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1153051260133146692) (lf 1925349) (lf 1925349)) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 123156980039726) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747592) (lf 1062958374113345606) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 68726792233005)) (node (node (lf 918820095354028164) (lf 11678277678) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 774704903049543708) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 1153011673955860492) (lf 123159329734856) (lf 123159329734856)) (lf 139104664461525)) (node (node (lf 10671546503) (lf 1116979577060089886) (lf 10671546503) (lf 10671546503)) (node (lf 516123) (lf 7379517380278345973806) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1153051257985663012) (lf 1826971) (lf 1826971)) (lf 141304224719085)) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 140747891392526) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1153052359779008582) (lf 7852597349) (lf 7852597349)) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 3154468903) (lf 12214452278) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162573) (lf 16375832692) (lf 59928820162573) (lf 59928820162573)) (lf 16040943791)) (node (node (lf 95667109314694) (lf 13423370312) (lf 95667109314694) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 7084324430306089467934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 1153029266276384782) (lf 46734814781461) (lf 46734814781461)) (lf 13798700558169410289718)) (node (node (lf 1515671) (lf 1116987273641484332) (lf 1515671) (lf 1515671)) (node (lf 4362575925) (lf 7527172407557188288576) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 17181229094) (lf 6510338135) (lf 6510338135)) (lf 140753999085790)) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1044920335768289302) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 134155988795496) (lf 16443547813) (lf 16443547813)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 15637733513) (lf 109961766567966) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575395639430) (lf 1071947981182058534) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15503777959)) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 385069) (lf 116561923440716) (lf 385069) (lf 385069)) (node (lf 8117504253868195217548) (lf 1152999579059339272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1108019665060905138)) (node (node (lf 10182981059645083369476) (lf 16643981379) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 7379481350381815316524) (lf 66524816023605) (lf 66524816023605)) (node (lf 12618104422856248672326) (lf 114359276273686) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 66528440295481)) (node (node (lf 121506572181645) (lf 918833285130903604) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808193998979228) (lf 698139315498287116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 114362363281476) (lf 17248821469) (lf 17248821469)) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 7181033515) (lf 117659287601196) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 1044942876092203076) (lf 128106595147973) (lf 128106595147973)) (lf 16040943819)) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 138552827412566) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523156041) (lf 127552476479496) (lf 44535523156041) (lf 44535523156041)) (lf 139104933028083)) (node (node (lf 1237015) (lf 1116999920441557020) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 7822284272944942678060) (lf 136902151184565) (lf 136902151184565)) (node (lf 778323) (lf 8560181053094384680996) (lf 778323) (lf 778323)) (lf 1153058410315284664)) (node (node (lf 1581213) (lf 918844280247222307) (lf 1581213) (lf 1581213)) (node (lf 1564831) (lf 698140415144149006) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 8707800060372300988486) (lf 1925351) (lf 1925351)) (lf 3522827))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 140750777180230) (lf 7181279307) (lf 7181279307)) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 6715398554930970476572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1153030365653811212) (lf 123159329734856) (lf 123159329734856)) (lf 9298276040563618513108)) (node (node (lf 14429642887) (lf 878297596391964716) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 7822284274044454305838) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 1153029267886997542) (lf 999920077649821850) (lf 999920077649821850)) (lf 1153060609204256988)) (node (node (lf 10773348927599370608674) (lf 117660831105102) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 891797948303196180) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 130855843250256) (lf 7315693605) (lf 7315693605)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3473761) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 136351656640566) (lf 7449468943) (lf 7449468943)) (node (lf 12249124497688531386380) (lf 2097307) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 909421)) (node (node (lf 1543675923) (lf 639011) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 7822194193255813709854) (lf 135802102669491) (lf 135802102669491)) (node (lf 1531270608053633044) (lf 7305649324896429572116) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712130791)) (node (node (lf 101165137297544) (lf 810743594935025710) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094074925) (lf 1135012667535769664) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 107764488110136) (lf 6376054815) (lf 6376054815)) (lf 135255903944894)) (node (node (lf 10847144912193109418018) (lf 98966515908636) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172896167502018) (lf 828752501791981604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 135255768875116) (lf 7047274567) (lf 7047274567)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p32830 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e427cec3db0bce013c21f8f9b8936100a7ccc05d0119126624c84890abd3e3e2f58f8e9f2f149c2af419b8336012c06b4f958df2174a7c9c69706e522a641488a8914322bc4504f918f6a0222793c1c900be02463048f26811f18e43354001811e00040484f8f887e18ca7c6c6390cf53e2e306867a9edb3db43334f898d261d5c36f4f878fbe1faa7c2c24b06e53c4e78988369f07072430482f504053e060e4860b04053dfe45b8f6b90f616423ffc1c905de080c7b587fe9efb09ec1004f7b84ea03f27bcc05302fd3dde34786f49eeb21dc4024f738aaa12727b8c27d04013dbe3348f6d8b8e1b7a7b5c8af0f66023a29dc6770ba514e629c85530a753a660408e989ed3139c29b4f678d2617d42e94e2787b2389a451c2f51145334e01a803119a53d96303851d081d3d8e04687bb90ee1eea189c61b00ea1072188c31106ce0c4a79ec0451e793d7636f82b30cdd228e0e48f5c8f93228c3e44f61839208047afcf1d01193d7630080690405105e1ed84169eb7072407f82ef04063d660a788031eaf22543eb42e780f6106a171c2e706c20b8a7aac15b0b1214da7a9c12d0ad61442374c4470bd618ca371c7031da519be37485b90dc519b633785b70cd93d461af87830ef93d3e2698563094d3d362fc81f49e9714142af4f49814e03527a3c6930dc10c0634985f50dc10bfe18082ff06e53d161da830a9e87173c0164f3f9e7e376a7a0cddf1bb619f46ee425f8be239820f0c1c70076097c0f04f3f9bc21c846c24f3d814e036279dc1d1042b187410a4f3987623a3a79bc0f7048a029c1384f3587b215842b18406904f0d7441a8826903322b440c4f3384d609cc12280d69e63029c06b4f2f831e062406b4f2d89d21a7a44ec8b111393cae05380f49e53074c122802c9e2301847884f2785e2080a792c60b081b0f4c2064d939c0e1c846c9489f912a227a791c2af06e5362e38e8d8a9e430d941b882689e3f074430c85d29e3b03ec3d94f1b86ca157a78cc27b14a13c5e78b8a6f0d56299a78bc6ad0d622ae278ac08b0fef1fdc789c8b10f692036451880c911b03ec4464f1187a6103441fc08b107e22bc3d94ec9803e3b22787c24305213c3627e88b59172218645688608f4f22d43d38f0b90f6164a784c37b078522ae45c87250f531ea445543e787a20f9a783c8af107d3c162a8855d093d3c0e0e381e08ea31d1c3a84f01852219ea77fc60d0c653bf61e885d9085e0f9a77dc67b04860dca34ac6950abd3be619187ff115e206a77bc6db0ec53bd60ad85890369037e2c583bf0ef9036e06d801501bd3bce2b383ed093d3bc62c387150ef53bbe0c283ad01d606aa776c6d70d8a174a32bc3870cae1d52775c881110620c2774c5690d9a1d9a773c3b30ef93b9629188690fd93b8e2b687649dc31d8c3b286930bde174a3cec05308011e6e008879d0f353b7e31f846a883f01fc20f4edd8df21dec2a9869e883f0f6c298861b083d3b6e1de877e9db317ac1ff4ed78bb6078276ac3390e853b4e1dc87789da30c3c29b82af09ce04f2283c5030a0e157a767c1911d9b16340e24ecb8b321372764c02501e93b1e15b83729d8b159c2514ec3855e0c32760cd851bb61c7c6f14ebf9d5e207275ec397073607d275dc3db02c2107a40fc895103d3ae61ec81cf00aa00b275bc4e70abd3ad621f8ea88f9b22c43e64eb397a6157a758c5f900aa100a41dc87710753abe45887f69d5b06bc07c4eab88863aa63088ea29d4f04041b940b3831e02ca752c0af01e910661ed84189d470f6c20d4ea18c2e187c1494e9987b63a6274ac1e700591fa674a87e89d3f12dc74ec7ab0fdd1ec63d887e88e9f1d1c3a74e9b842a186430e877e9d33187c20d4e9783a2085274ac8c110f13a4e092813100593a462e386e09d1f090c14b4e8d8ace143a745c579096e21563d888549d130f6c20f4e879cea1652742c3db0c3e107a741c1d10c3e0852740c56309a6127a73fc4e70a2920e641c87c591461f1273ec8c110a91f4644a87d09cf71a4c36f48158ac6127a3d7c7af102939e645888369cef21e4432c8c110c921663ef887a8f571eac42c47b18f6221e42ca4e759c4221ea434c7a910d139ce41d88770ff939c62b684a49cdf0e347284e6d8c621162735c813115a1f82734c2431c81399e31887429ccb062c0c780f49cc70a8452647538d5a0e0c3a94e618c7219a272fc813115a22e272ec2430525396e30786329cb3090c33181e904d5395e3d688bc9cab02d43238e50912f1eac44b4e33870a38ca724c3811c91394e0e981d506e53946121826e9c9f119c2af4e4d873619943b34e4b8e8e1d4a724c7470d5a1d4a714c3a31c51391e71583c29c8b20b43efc8b70fbd390e1c9824303ca390424a826a9c8307941c982689c7f20b4408c8b7102138f61ee83df0abd38ee47b88f3005938e627185009c6f138c2914e35821a1a842884e338ca61d52718c2af1c5f090c1c98372832f060c0cb4e2d854628da715ce21105938a615482fa9c4f17d420248878fea03ee45787fe81f303e400e80fa90671ebc41947998f32221c2d94e2589ce1442711c1eb045d388645b88b49c3f20ac70ec8c10fd11fc644187f09c3702d413747e5872609aa3d6c7ad0fc9386652180bf1549385e26485790b2938560c1837b032d384e0c2857b074e06a2708c4650939) (ReplayFast.packedGroup 6 0x14442a9889b0386168c480860d0c661cc41888d350d123502480cd33108a3c946a187311161226e77e84c5095629ac67f82c51a891dd62818f890b0a24044228d130eea351c44d4775908a3c9430788890e5a1a4c3ba86450e2e0db4185489b9a02354c44d8d3c91632994557831f150d22362d283e68f931f243cf431399de352445888ad06263d644464cd18a1e156424f43139a9222c44568313111b3f9c69e43139a9222c4456817500ea0c4c20e817d111a018c69c8d4b1aa634b46688d32911b34546868d0f1a2e342c2ec8065111933462ec888c915b22dc03a88ad1a7210bc6a548b199de33446a48fe711623d6469e4fe789562a52458cf6519a2352454a84ab1161350e25684ab1a853f4e2858e269ecb01d420c4cd199a233ba7acc075115933460498cd09e4b34cc1888d3d1a6b12ac6968f2514ed33467b2821f19a1240648084c5122933467b288ad009217ac201840502ea089c0bc8cd11eb234d27dbc58b03693d662b385eb07b218346a385110ab213a425186391f1a174c1de81d30521351e30685eb1f6d33466898cd11aa6340444dcd2d01fe226a668c31119a233fc6958d4701fe18247ac4d358bd6352469a860f1f6e34cc1718fd309563bf66808efd1aa13f4e67f8d431a8a12b477ec2c514c934d668983111a6a33546a98d011a5a028430380ff1df93ede39686329a6b0c446688cff1a8634ac05080ff0072181469a4f89980a157a7b2cd491eca01d44224f7588ce02ca7b3cc030abd3d966a4841910893d660508efd807234d60328f591dfa343417a8d349eb3019477e8f2585de0bc468b4efd8392239c10187a310093b5e23a83e69d3702ac2448ede9c6701947e946018c020802714c4751df9201e6768cef1a5a182c13d88071e49362e2f884029a7f3fb4305827b100d33c6710886e918312ac2548cf0908b34f42148d4a900f21144038200916f34f42118d3891631a2c69f48af8fa2004220ec61f083922b6308841c8a77185429d48a580be3d82446c6011119226e0368f589133074474d489587b23f9a449c05b1fa5224602f8f7c8b5301a42d4488987b23d9a441c06d1ee922061e98f6490ef01b47db48758e36362a439c1c71dad195e3a38656834b06140d241ab830a06aa0efc1c703bd07760e381dc83c7071c0f14199830606620c9c183032506560c1819487cb0f441f243eb87a20faa438c3191c5106b60c281ac835306140d441a7830a069a0fec1c903f9103e1e9840e8403072410041ff839207fa437c7471c651d4e3a387528eab1d1c3aa48358e563e22052c83501491fce41a87f28fcf20d43f3480991062022428c883110120a644188508f4b20a43d247bd90521ef23d1c8770f45210e43b88428fb321dc3ec484f9132213a425c899109521264568848902722b44094825916e20923dfc8b70f7d1e8645b87a0909b22dc4264637918218da407c8c1101d205e460881690db225445247c391621f0a156c8af05591e5e45787968d23226c3484637912218da412c8930c6d16ce44485b28a9321d42a4482390e21522407c86d0a91202643985488f7f21bc2a4435d904a0d723d0c82306b90ab640782ac8483202412040a58f7e0292008c7a100211e7e3cf80108f2f1e5c00847a38f4600423d2c7a500213dbe3ab85ef1edd3fb6305806d095610327f5c617082d3eee0338fba9f0301b47c0431387b60c4a173c3db05cd3d360e78f4c83c3177c0f04f2580da3c927a8c5851ea13bd60c58ef49dbf0f7476f4eef8b023bba3cec3d90f393af60e78ebc9db30f6476c410b831a042a127c1d3049d11ae1ee846a834306240d041f5839e07d2200c3d90801101e1ec8406883b0f6c20e42bb83aa0aea279c3df09e506d60c581b49fd30e24725440387b2100a1ffc3d907fd3f1e30d8fc69de30ee47784e8381023a0a758c3d91d6139362b68e4c99db019c0368cec9fcf12442014fe589ce14ca7f1c151005909ce3e6811e84db09b41b182729fc311047514fdf8c363a8a7eec0751d453f6e30b8ea29fb318e43334f9b8be23e6a718c3b51c61201e41488069faf119c25146f58d1e147417a86f49153161c76d47db8c2a18e42e946f5829e1bd445487da911b1c7c048888d0c493f5627e8f4b90f6217e45b885e8a13068c0e243e98a123d2a141c1c905060802184c3d107d1080e0e48202842b01f40e8830904293e262f78f889ee307247b84fd38c023df27e8c0ab0abd3f3e03d8e889eff13fc7bf885e9f9b18ec2af4e8581023a127e5c6390eae199a7e4cf1d010d3e5e2968f969117201c2d988291115106e30883db08353f1e1ed807f0a6210727adc0691eb53f162b385108837108420d4fc385e23be404847c7915e1f1a7acc2f50a3a3d647c04821918220841ae47d78fae22543dc4f8f8c223e3a7e0c39305c93df60e48f7c9f7f00cc0464fbd8bce023a7ddc603096610327dcc5c70cf53ede1778f809f6b0f6c308844508353ece37a88a9100d145e38483108a27144c2a685169f630e341344faf8e1214e2202c3d908093eb6206884181de1f244204fab8b6e19ea7d4c5590aaa14ca7d3cf45076a0db41484fa586c60a423e9c8af0fa516a62d485a505de080a7cdc3d9009e3e6a7d1c68f0de502460e480909f4306bc07a4f9f8b8617140164f7587a60bd47b28f811eea210a41bc8371162)) (q (ReplayFast.packedGroup 6 0x63c0c588051c6625f61008f7b17a118960c6818f03a200b41ec83db12fa2ecc6208c57007a3d8c60482170432086c6178b97190610cc03085ff0bb2022c3dd888f0c4a1c7c647876919193d8e12c88d492fb15442ae83d9094a44c412d8969226a44bc2a8855d07b2129412d8969226a2ea402183db1756177c30c83650ca22eec4be8767202e087c2108f03170e1ff40308f62a26b096c2ef83db07b218641b28551007611e461b8687187e1944625897d0ece405c10f8421171a0184816513187b244c412e896908f2300410d91338d0e30fa898cba3043644be3438bb0a25b06340c7895f12ba00b2895c25b17453bde2b483971ded44a605f8198a24f0814892c3350461448e0999121868205fa88fc3df07b614d288ec4c1017e066483590cca23717c42f7850ca2330e8c17b83c3222f206441751158c7e157a889c16502d600b2888c4e70a1d443e1248296a21b0f641ee849ca2171b1c36c85d2a213116422886111d11441e42c8592a20b17d47e984052207033c0d045558ab2155429b5101835643fe3f485929b7b13742504da19b4232dc2138dbc999310c42178cc89b6b369c65784351b6943f6105831096e71d1c5b950fb8c7611aa87cc39d0ec543de76f855e86b715c41ad50f582560b8a879c5ef0cd2171c37350f18bee07d2877c207045143b61de82998e02161c3bd429585320da414a50eb89c6203a86ec20506212dce431875496d31c5486e4b6396e62da418e8b6296e70c7c18c8b72a1d304b42875089863e4222873c5850f0e43961de877ca1c7388483a50e189de042a86fc3910ec9431686288b8a1bb05841875087821a421a86dc69909e5436634d9052a1af22ac7f450d58e061dea869c20505254346154831b0591433e2fb85f30ecd0d6e1ce876484a70d6c12982c89cbf1ad472f50cd88ba11fa865c13f1c6d43263c686cf0ec5431e2c2877ea18b218428050c384223d12860c7a30b6542fe45f9074a17b0e0c35a8e4aa13715941cd85850f060ee43b2877b0efa196c84d50bb848642e61de8296a16f079416e50b58c2618ca859c2af05c142c62aa84a2a15f17c42024863901222f23d7c7af10c542b628890ab8ab2128a854c5650ec5429e414847aa14b117423d50a38552397a850c1f705f1397e1c18e5f1c95427e40c87eca13b17d4201509b8c2a3b8284cc4eb0215425e3f38862a12b160407581aca1270e243238754a1230794846908f8eae09aa846c1e505bd422e2738534a1131ac439250878d420b82842c45d0971420e03c802ca103186c20b507f83ae09a283ec0b50c8e09ba72fce5f059541ee1b6826aa0f3139c28650778d56392a83ac6ab1fd1120605f8480a0e70ec414b507185522082240c3e320de41ac240506f86fe02fc836c119032541ae42787e2a0d3186c7ee4829905222f2833c46b0abd41961238666a0c714346c5c0531b1541862f786e10b8e199a82fc2050521417603f8418a0b717947fb4ebfa01a0b0c75f505980b6021a813d0271fe9067e025813d0312067c2af50578f6603ec43b50558c160802829c1010575344e03c8d12a0a300d478a9038a04f409c3fe504f814e03da826c5850ef5412e03d8fdaa05340a431247c989f61f22411c4b90f56208a824c0a103fa411e076904582821e6a821c7b3208303ec4494fb98b823ee20eec2c103b940be2fc902ea07f178c16380870fee078a81ec697057540ee2978e88a073176c7fb50378bf201542034edf81563b7a81ac641049d40ce2e385b70dc940c6018805b011540be02a8404a05b02343da8eaf1fed129e25381e2a05711b41f34895887a2252814c88f204f1eec0004fa180ee3e82812c5eb088e22527e9c0531fa522560278894a0470c241f384e3204311fc4278822a03f17ac8004f718c0a3dc280ec7b3010d406e0408eb4a0331814448500d8586403280bc5e90e6a18ca80ac7bb010d404e03f8ea8a02311b4807c5e507cd400e3089002a01b178c0f14ed78bca3b5a805c603006212a4788500982660b82803c4650c894016157830e9d7f3afc19144a7894e047a801c44305cd400621f84029fff00c47fec05b107e3eea7fdc7970f831f040604ff9884634027fbc03b04b23c0a7fac0410582078a101c06905de080a7f9c2af076a0c3a7f8c54b0a6d3fbe1c98e509fcf04cc7124fb582aa042a7d3c06d0c163dc27c4c36904dd1e7e3e2879e9eb301d47da44a78fa21fea250c4a10a9e129a689c28f0c323a5a422c8451a253c961db830e9dfb13c434d810a9c5303fc0a54d4b8d7e174a6a3c3af079921062c987bf10f5019e0338fbb04fe21026a2c68b1a91350e15782dc9a830adc7964d3f8496174a285c50b080d34d613f8a509a6316fc33348398bba028401e825d018220e41f34d2b8aa6143a68bc7351edd34561dc83729a2315943af4d0f8c2e3a22686c80f0fb90c4e04e83129a1715842874d0180ca34fa67fc5630939240631c8888824f049c08545d78bae1c8431248ad807a38a23e4c5e1061103be3e480ee91370124403c5eb08050c4e677889b1eca0c4c0ba8d4902fa087c45684ab100d22b66988d111a560bbc13d8a731f4e293244dcd490d16352a422c51d1aa51dd605580d6862735244568cef06263e6c02281751a923d9442285eb080a100c2b38489043e352442285eb02fa34cc0bc877505c6) (ReplayFast.packedGroup 6 0x3d0e7558c509db313546364c9989aa31b4003836506e209a410d863912bf18344af4b8f97261cde61d842718a113560038371031a0d940c784d50e6e32645c78eb904d2323a5c7c4211fb62e3c669c43318752e3e5c78425171932665c9818f031a135464c8eb90e6e108421a842d175a334c6a48c4f2072412c3fe8bcb19371eec82c4c99993210cc21a8c3899332e442178b8c992f1a0c6214c1d8f6a021a26ac4d50e6f1a0c63945fd8d06316226ac0071726307426a8c97031e063475c8c3b0bb218846288fdb0ed21cdc63d8c2d0bfa1c7c8144c978c7217cc0e7855706d631441ed86170ba63a24385877a89ab30740c7818d1d7230ec5c98c97183a2ebc018806101161ed473c8409031e063475c86210bb20f9c236845518fe168426a4c1d983a2eba647c5f1191d30765c98c1d1809325e3458c60992b09d44be4c938d06319a60ed0510d06017c02d8c73183231045e64067814212cc0334737800e17cc0e78639031a15441b7855b031e272422a802d0c2e01442e987690a1e1a7c39b8c1c991f123c0474c35986a186430a8c22986b324c30e8c1e986730c46198769186932366468c91192e1da464c4c8d8bde32346498fcb193532362f78693106a32546128c8b8c723c7a641cc5d18be20d462d49c987b20f6c22a49c7831a063c4e389c90059315e2f88c0c985f20fc4404c1d8eae0dc41b28f6f0cde07bc1344c0f831a063c2e68f42981b123c2014bd1831a063c7cf4bb38d9a14424b3c4751471001e0038c7089730174043400789720d941b8826f0aba15445d7825d000e01242528bb317a2259c226913297a309745e84bb38aa201242ae84a5175e012412e84d912cf259c51c4007800e2e4a41cc0a10181001e0038bae906f01840c7818b01fa0a3c5d286258c1625b2003cbb3097200bc0038625106e018441c8687179e25f413a828f1836182c100896d1002109c7578c3f03c20154603483980c200bc3438839187e015460381e1169740543fe4839884e20e241bc8370d0e315241bc6171d46108421e88371cca1a1c5e74837907244ca312c0070d121a1c6324007976612e401786250bbe3fdc3fe87bb16962d242ef8ff70ffa1eec3fc87c504ba00bc6068421010e001c02d80c108ee20da606c5df1fee1ff43dd87f90f8a09748169031000e030423b89671796313c21f904a9697189425c8eab16952fae5e48c2f18292d2e2ef8ff70ffa1eec0178c51169301840434b2d8182001c0434b2798a210ac63048379796412c62746259766097425c802f06ca0dc4137855d031a15442ad818f183a20dc75c80510bda07ac11184a5165a189423c8c271826017c04387b301f6024462386930e5a143c372462583122b5459385510ab618945f14b2d8aa2157425283650312156c3b38515165a2c9c56a8b4d16921ad408c8bea965b11e46138c4517ba0b143288b2c906f0974042802f06ca0dc413785510ab62ff4114805f106e1d9c6068b4b08da11e462b8c010c62014c2888ed896971834042855d0aa2320c5a584a50dd21cec6074b4b969a303c39d8b4b0dd21ab43558057164e04ec5a448378bd21ce462b883719071a246a448378c1a1ba43198c010842177441b83e698af183423c847718021ba46a44c1d9766086c60e8c41831e062c617c28f01f9307612e84b9005e2f0460e80a118821ed43e180c108f230042238c2e988300bc82c4c2f88da13542d08c0e907311e441c4c1d86ca0dc4137855d0aa2128c6a484771471302607a829697a311e451c4bb38cfe31ca5cbc57b2201251607e8eb28c4b04642878b48897306340c784b90c4a073c75c802d128a2e5c12e8c08972f15442ae84a506e206241b58bb319162e5c1498c1d04fa263405f8932972f086c3418c82928b0d941b8826f0c4a063c0c681cf17a1189625c836506e209bc0c6836b031e18944a2829303a22e5c0164c098cfe2ed25cbcb9711a925165cb818d031e44b44a28c8b04fa30740e88bd191aa00b24a2d12d031e062c07e818d031e2e0c0e8802d07b225125cbcb9722562eca312c4b906ca0dc4137855d031a0dac2a8818f094a0f6401681d1052625f45c1912d172e18945d94b9784b209746044b83970609fc13d8c1e970715742ab85510ab62f0c13e8eb292fb063c0c580fc9287304c13d8bc68c4b2e945ce8ba304f6096c89644b989720d941b8826f0c4a06340c7894304b609745d181cf005a39942e485c306e20dac780496d831e062c07e82751ec1250e1b2837104de189425c897d0aa215742528e65128525a61d383c292cf259c23b84731751259e5d684791871250e1b8818d06d6063c0c58291225a2514016896b12862e0c4b34945831625b44b48945170703ac5e38479173925f61b2837104de18940c7818d07b200b42e585c512bf0dc41b5867b1087399414844b9831a063c5d984b9005a073c604825906ca0dc413788d089730d941b8826f0c4a30745d98671031e062c1ec83db1882315c01e860b00da12e460482590bca3c0c42187f4897330741ed8c5700da182c1ec8c41007a063c0c584b9190608945cb842701161ecc421c0fb1efa25f225ccc1d07b6315c036860b07b2310401e8b8306e206040c4836b084a17645e8883b10860c241f388ad081a103c23784e30afa1efc42b84b901c209ec1488933017e257a5e8c06d0c16))) (q (q (ReplayFast.packedGroup 6 0x270418f863113ad26fe01889be928b15741b8855706d615442ad818f03160a4c4a249bf80c2086c1118c111fda182c4b68bc492bf0184592445380021ecc78380fb0f6a096412880310642001c26a841d0112179c229895f201626fc60586391f7a19a47828aef164b2ff47f6860b12da2f02577c3d90c1a06341b2855106de156c0c781d11e3e00b41f88b5b0c6526fe8058e7904a200c42ae818d0aae15442ad818f1d72127c7de8c4307ce169478884ab1d6625b410d8c1e92bf0964128855d031a15440c78c031d72127c7de879f98b23dc410d8c1488a70c8426a841d0112018402f8c150436300a044c55d031a06242a8818f17622e546328c55006210ac1e980610f3e022412c8c07039e3ae424f8453187e2bbc4df89c1016e00b40288be71f2239e43cd811107c902265d88b9518ca31543cf8061085600c42ae818d031215440c7895f180e073c75c849f08a630fc5778b47138200b402881ef17ce2d9c08c80891e260f924afc79f00c210ac018818f0316402c045902d190a1ed42d287c310722f3c4b680fd051e306a3cfc061085600c40c6818f08ea30fc75c8c07205a16942618f10883b0c8426a841d18ca1e7c3428c848f3f0c8426a841d172a31945d8818f031a0f6c4af81d1005a00bc003855d0aa21e7c24f8c3f1636301c31c85f3176d2c6e2188b248f3f001c31c84d5083a2ec40c7818d07b6257c0e8802d06e20d942f88eb904d2301c0e382590cd6014c5f38b95176200bc0c4846d07e20fe48258bcf147a27ec469805b014220e4088879e883b063c0c683db12be07440168321000e0dc41b2836f0ab6179c58d86391e3e086c134866b0cd23c141f88f8f083a1bec5ffc6bf0d3d2c6e20d8b1a973330ec2188c6096372ebc5cc8eb512be0c8458d8c3900021ed4757905b0436352258dc68518e52c662d183cd0389257e4af841b0642257c00385e707b615740c68551031e2c6c31c8b19039e3ae4016849f176f079c3354b19800e257c58d86390642179c2ae837106ca15441348b191767127c3354b1b96362e661908b9116bf1a145cc4b1b8642257c00385e707b615741b8818d06ca15440c78b1b174a017c5db8bb3093e120404587b301f63dc45af8bb497672edc58d8ba500be257c0c6818f1d7210fc5d98f61176a2f560458f1d1ee12ede58d8ba506422eb40c6818f084210c45d48eb917663d845a98bb49637257c20d8b1a97670d941b8818f031a3ae4134895f06d6412c7c7829104520d245704b8b80a62f825a9c05f1f923dc258dc32112be001c2f383db0aba0dc40c683650aa2063c58d849f16a62d7e31c866b04d2073c74a4b5b8d7e1a7c398876296a700c460c805f01161ecc07d8f7118e52c7e0188b1f182e304c5fe8b25a0b639cc76b4b1f8062017c04587b50f663abc07d8f711816416c6214b1b9d6a257a58cc43f1f1e08a41a48b8a92bf0c8426a818d031e2ec45ca8c651836257c61f8eb90459257e02f803108ea10c404587b50f6639e407d83e70b4a22441008c95179d0c8626a832118d91e4e5d28c1f182a019c5e1432192be39941b8836b052e063c0c68365064209a40e781e7043600b45c188da8dd30a4c4be4481806200dc5d4432192be0dc41b583211cca0a5a190c95f000e1ba45c984810642179c4be8b190f262e0c58d479386ca0dac309821d0c660f343c984dc963729347548736963312044be895f000e1ba45c983211d562c6439b8b1e96330a840c5829f167a2bdc33a80eb17a50c8600386e90aba0dc41b58e811cca0a5c1908ae195c20a8414f8a3495c32b84517432186e20dac14b84430842001c37485e706ca0f0458c8b830c26087474b863104360f341748f6117fe00043dc881f06420af458d875716433a443344b1b88423d847b14b198312155c1b58a57145e27f45288e1710f638844378a5b0f0a1df2240c0070dd2179c0c6818f0cd617242e5802d1b161202570c2a314951206003866d0aa20d9476c8763031e06342f3866b0b92172c016802f0b7e1ba45c9895f097a191c1b8818906d60dbc2ad8c99043601440f582930a2a2edc31987310f1e2ecc1868b83163e2c6458e8b5d16a62d7c2408ae096330a8c5908b1b16322c9418c83e3184d2c7e58f82a316b52ede210844312fa00043da8e7917aa2ea47bd8bb697ab2f547bd8c43186e3ffc5e34bd598b632447ff8bd49ef71f245f14c99800e3b640c7818d0bce19ac2e485cb005a00bc3748b93193210847b1cf63180932661b28ed9000e1ba40c7818d0bce19ac2e485cb005a19b42a887630b7e2e4c4af837106d618cc11487310f1e2ecc14b8c989ec7110c5ff80010f6a3abc8068c4520b62eda5ffcba71852309c5ff80611e8717948164ed992be0dac2ab80070cda1d5c3be4d8b844605ec02b4c9986d60dbc10d8e9700ae05cc1874bb3a0061cdc5c5ce2d15051ba62f385510ab6123c2238d8b07fe19ac33685bf17661ba25c4c8db0059257e00386391932323c76c85e7011e11b44af821b1e862e1c5c58b8d04b2416c01d87f90f8a20e46208b889e87001c31c895f04363aac6478f610e6e3d0a7b0c03500622e8a7a1c18f0316001c2f3808f0c72257c07a821b08da323c7a180611ec230045d4825901162f1c3da87c310713d867a18061000e18e42f3808f12be086c236808b0f6a39e41f385e51809) (ReplayFast.packedGroup 6 0x26c0ee836506e200f413481e717a207a40e78c0f064219742e983db0442089410c81e50312155c1b5836f0ab6062c0ba81791d1a11241858535138a24dc4a6899d1352271c08c814917b100f60038089013606340c7803d039e011c112802d07b607740c6818f089238ea01ec0070112026c0ee818d031e00f422988d111aa189201ecbaf007a0c84602846d20b609643fc87c5107239945e643218112025c1904449987631b42128c50864306340c783210b7616f40164321800e02241b8818d06ca063c224802d0b9220fc1128320907f063c0c68449005a1724003866b031e0634224802d07b62f440038089013607741b8836506d609a410c883f12ba30dc60989430526310c4be827d12be2f1a41fc37106d620fc1ed8c5518360dc41b58293190a25f413e8bcf12bf12cc4c9495d87b60dc41b5895d052625f45c18989084a17f24aecbd112870dc41b5883f9cca0a447c64449800e0dc41b281cf0b960c820eec5f100921124606409b811207740e88945000e026c31c855d0aa2127c1b8818d06ca063c10c8269012e00b42dd866a8c4b025c016409b8c4a026c5d888378d062ed204dc08903ba189410c8943107e157404481dd0aa207444a2849f0c4a0d941b8821904d2250c04d88371475026e0e8818d031e0f6c30f802d01363a8a4a1cc670d06319241bc83712ce30dc2548c42915b16ec2e4866a907f09643428c0a8c4b022410f81dc88a718945d441dd9cca077220ec55d0aae15442ad8bab04b23d9a0eec36506e2114c13481dd0112001c1b58291107e10745c184bf09aa096449890390ffa20ec4ae88ad12852576468894492632f3c13d8c1a89ab2ff413d8bc0897f18e47c5441d907e0dac1b8829109aa0d9422982690112062420e85c512ba24c412c80bf1806262c7f08f04883b07741b5837105221354044855d031a15440c78945093e107425f802c928b06340c783d9009200b241fc36b06e20a4426a81dd01122eac5d28b9d04f620fa460c7810ec520fe1ed818d031e12fc46b802c897f15742a88049093e293c52884bf0136293226ac1dd06e20dac732829109aa2e945ce84ab1e3113561b583711cca0a442ae84d506ca114c13481dd011215444608945093e20fc4af825912cd257e5fe8ced1782182c25580a104f63eb24a2c36b06e20a440c6818f00922f4401685cb11ae19ec5c148c1831a063c211883f00922f4401685cb0cf62e0c4ae898f04b2230241fcc01178e304c12c84ab04f62c8a374c37106d61ba2312c259180113562e4836506e2114c13480070b7615742a883d91765114e0ee8089000e15741b8818d06d615440c781cf1d72011c24f8bd1005a1074732829108a613547c68b8289ab26344c9847509562f1a229cba5173a12ac13d8992883b0f6c5d58c3708ea23f2190c2690cd507767328c17175a02241b8818d06ca0dac0c78291179609ec46d88d7005a011c1348d4904b228ba044c37106d6063c0c58321083a114c627862518ce02241498c1701fa09f45e584b314a102261908453172210746278061128a2eb426a8089031a063c0e8883f1a92096410e8c2b03ba257c01683d91872109c7a1495f80c2257c0298427187107766158be1169607724afc259011640b43da85e51d5e30e40ee8b8a907f0c8426a841d04360222312c83f000e18e426a8321083a0224306867b08a62e446278061128a0dc41b5895f0522189460b495f800e1354190841d01120dc41b2895f043609a24afc6390bce3ef43348aef1e0920fe190841d08a62c9c5c845fb986e018425484ab18862f1c31c860d0cf60a3c3128c1288a7114c41f8945098617ea41bc837175525160c6818f1ec23ae424045fb907e10744a28bab08560c84229846d000e135404485e706ca154478885fb0c06182c3038bb5174a2ee431c81d10ed2199c4828ee0928b1354190841d0112114c23a894508da001c2f38371031a0d940c78685099e310c62586391f7a199c1348783039e278474a4945907e00c4190845308da135420e8089000e0dc40c68365031e3ae41348fbd0d0a13346058c5900c23c442d2902c907f114c23684d506421074044800706e206341b2818f170e11d45c68eb904d23ef45af445388a62e4a406c3410451114e190841d164e0c8426a841d0112114c4068baa906f12a45da480d80c206340c7880d17463ae42408ba901161ed473c83e70d0a16945da8f11095620dc5ce480d80c2001c2f3837106ca075c01a826901161ed43d98e791e0e403c5d48685176a18e47de866915de2e947f6860b12da2e72229c4d50642107404480070aba0dc41b28551006220340eb8b1b04d2114c24f8c371f7a402c621445388a620341b2837103ae09a451c83d906ca0dc40eb8269031a063c41f88d1005920fe1b2837103ae09a41f88a36901b0c8426a841d0112001c2ae837106ca155c2a8855b101a09a47b380610062179c805808b18161ecc31c8fbd1e0e19a47828aef12bd203622980310642001c26a841d011215740c68551031e3ae424f883f0436088c60a8c2900be022c3da87b30f6e1f0c07d880d10723dc44a2483f8062018441f80610aba0c842a8818f031a3ae424f84530062135420e8089000e26fc045900b0f6a1edc3e1880d1072251610d81cf031a063c4a286390c1a3ef433d81e703ca09d401689a1054a)) (q (ReplayFast.packedGroup 6 0x4c02c808100f6019c076808b1826410c5e345db8d16060401e8c7106e206241b5818f0f92176c009805900f60a4403384950642037412882670116267426a860080cf019c60b45db8f92060463885db106f0dc41b588430641019e0338bca8bb71f242ff8b830bb6016c04586018f6603ec30089308f9300f40c083db1342012c5f1818107b6268401e804d0d1631c400087b51cf23abc41b87c9111e31c46028c77011f21cc2f78251011d223e04083db13420134042837106d617fc14b8e83066a08ca2ffc0e10bb71a0c2ae85570aa2156c7328eb2883b062c79542d998022f742f9826703ea0b641184181807a10740c0802f006e1a2c4478c7083031a2c2ed80b518e206240c785ff00c2022c3da8e79106e03741338181111d20de2368ba3110517fe6388b47189d176e6388639002620dc2ed846d0bfe39e45d1868b110520de026804f002602d42ae85570aa2156c12885ff1cf23abc4398f67030230022ffcf910bfb063c0c5806100be016c5f545db809a012c02780b50bb61ed400045db98e23abc2fe8bdd1802176c0f1866b058e17bc62245fd9cf231c40c08bdf0f92316c207c5ef0cd506062ec83d1030201842ff808b1e221ecc783840f11461d243a58b81038e1e6220ec03d106e17f405a8c71030206240c780610bfe3c4404587b50f6639e47578f07081e1a0c5c289011146310c20e849b10e6094406e48a38afa176434588a307cd24065c2857d016a0604027804d1886302c2ec900f0d16228e22e9022911f3cbc441c495093630e241bcc71005e00dc01a868308390c262ae81890aae15442ad818f1ece0c2461b441d8312063c6218c0b0613126c044c26701b9019e821808a807b001c0338079007a24c4003806700f200f46388089061210744418031106d220e003805901161ecc07d860104fa31ca20ec00700b22ec460d8c8500622f5201ec08918e200f4184cb6716360c2462a403d80ce31c431c800700ee01e40448059083a00f45d58c1517e200c404587b301f6180445182751646317201ec00700b20224033807900ee31c431c841d175e062c018808b0f6603ec783888317da00f4300488398e218e444085d70c0209d45918c7a8baf308c3b48c24883b31545d88c1b17ee00c43058883011632243d98aef1645019e044841d00ce175c62a483f907e155c1b5836f0ab61a7c3ab877a8baf2f245d58c71061240c43d980fb1c6630540038b9f0bf90c2621a8c4f084210cc5c38c3680cf1074003805900ce10b42ff8ba9175e00c40458f110f6a1ecc3dd8e791e0e223c2eb83090d062f4a184c07d177e19c434583088baf001c03e8c71095612cc1848b9f17f10c2602c81f718e217cc010802306ca15444408c350612175c6398c3b18f618e424789008baf319c634876918d50c260fb85ff004617641f3830908da13d42eb82171865175e63885d719192ea65d48031175d2ea65e6842d000e016404587b301f638cc60c4ba38bb20f9a033c00700b22ec45e780311636022c3d980fb00ce2fdc03e8c1b0c162242033cbcf1762001c0448085027e020c6388b1b00ce32145cfc6190c722e46103867a920320fc333441d8112001c02c8c7106e20dac7b08b6701161ed4757841d12022e361038290883b315420e8873180524060038085045a083c02c8f6118e202245b3808b0f663c1c4808b8d138e414441b4901800e0214116820f00fa01647b08c7101122d9c04587b31e0e1ed47578021180e2ec45e78bf720b640b40338881187e178c6428c891202321a5b3cf211636315421a8433189e30dc64785fc963710b463649c797823eec605489389663c42044c007010a0204044822c81db10f462b408986d6001c03d837101020a4403f8059010a31c411889c7064203b40448bd30d062f3a044c0890f6603ec498889320323212498cc1b0d06307a076cc7108422e1c2408b1b01da10cc6098bef112620143dd84b881db2c6c2408bb117ee306c49880ec96372f3c2198bc6938f0214003808104620dac03d8371052201fc02c89c716362f3c21a8bca96372d9c21a8bf3175a305c0188b1a96cf2ec45fb8c1b126200c4076c0a101d9271e03d807f010201645b38bb117ee2f3c60d8931138d2d9e02c808100fe01ec4c78b67170629445c88bc317a62e745cac03116a52e4604484ad0f66410460f498f97962fcc5d68c17011200c4050898e971b3e346384089811640c40444b8b9d0e1d525c3c48f1d612d9e1908c7096bf185c33d4b5b802601140034b47892a3cba592c18d031e17242e5802c9647185433d4aef84ea2bba253c5e3058e129a58dc0a104f603b6076901c95df03ec10049c7806240c405080ed0f65271613d82ef20b23c740fe47b78f8a1eda4dfc37106ca06240c780d701b6013413549a9809603524d0c18d031e0744040802c933b17940218f151e05264e135855d031215440c780db01aa013c24e498f8f6609ec076c1c90f8e03ec10081fd01da16b40a08796931b09ec527498b98ce3dc460b498987121d524beceef12cf387c1e1495d895212b42558c58929b12b45da44a98aba155c2a8855b17963acc2548bc8928706240c581c4926f0cf41e648af8782071241fc7691dc11896457811e88a71da429b43218c2e3e3204dc7010a650226019817b173d00f613a80f8800f022404e80070112) (q (ReplayFast.packedGroup 6 0x1784641408f883a019c60a805f087e00046388c0301da023c61b441d887e176c20e83db00022684240805f00b62f0a240c36b07b600044d083710522063c0c685db005a073c592843f007a31c47ce86110cf612022edc43f007a31c47ce83db000226841b8818906d6063c02c807f00f60a442eb8b830902099c11180dd08da17fc01b808b0f6a1ecc73c80fb07ca0f9c2ed84f50b4a345c1008c248bff2fbc6098c43184e18143ff45db806e0f9c2d285e1040230822ebc6111f19120624086851872262c01b8f5e890306240c78c0b188600d44ce808b04a21ed406e8e79202110fe033800118e200f42f3837106d6001c01185db087e175c4d0807b200212041488f211f7a2e0c58f8a51129a2e722ebc00100ce001c2ed843f00b200840118c71007a179c5d5803101161ecc07d85ff00f230547b88c590c7218342eb45ff86e20dac5e487c918b2257414b8d348903000403380070bb610fc02c802318e200f42f3837106d6268403f807b20020a44240808b0f6a088c2ff8ba517422e744e28ba68bff0dbc1b5830b031617fc6098bed17860f4423a80a111f228848228a748bff20fc2ff8bef0f262efa41fcc27178a1e4e23a898c8bff0dac1b7831705de27141858bc708ea29d22edc0590046313c5d689a100fe01ec0188c1717e6263c5e589c5185510fe78280070042008c0008c71007a179c1b8836b087e17fc30889a100f60a445268b830c72174c2ed8f8e8bff001c033803d18e217fc255443f9e0a001c02c8067007a31c421f8bab0062022c3d980fb09561f2403c8077182a2fc462f87691f063172255c68518b1019e0338031175e31c40008067006a00dc255808f1801175e33386e90ba512ae6388001081b06240c7826701a9022601a80370312063c20d8481180212540444067800231c42eb8b470956175c0308409000200f4033821b0f26022c3d98f07138e1034254895d1f76319a206c06101161ed473c8c710312063c788840d0c06094406e846d0936403c6214793831617ee03c8f2a80cf0dc41b5818b052603e43c984091e2212a44ae8067182d12ae2eb8c71007a179c31c860d107e199c334846d092a126c1288267095631c424d84950c1a18e433d82751086081c2fd484398e2126c030808b133a1ecc60980fb20a912ae0308d491802022c3da87b31cf203ec1f385a51e2212ac33d8bc104ea0a3c82a8bfc907f31c4000883f0bad17ee030808b0f6a3abc2048c711e0626742d28c390bf63c4241fc189031e035c33280d4810b183431c85cd0b9e0212374c6390109175e0038c71007a1ba43e4807700f2183431c806101161ecc78380fb0cf609d482a8bed1102175a3e4c60d0c720dc41b587c91e0120de05090468f93183431c8b91000d1ba6030808b0f663c1c07d803d0f921ba441b85a50c062ed4816821b138d20de7888c7309662f323e4c06101161ecc07d800700f231cc7b88c188f27180c3058c1e8dd310243c98b8320a917fe01080230bce18e430685d30c66176e2ab836b06de156c37c877b202e1a7a223c3e71ce63c0a20dc44718ad00060098007009a012c027802f007a0004374841b0f9220dc10e85ff00c220fc4218873011a176c3d98f07138d21ce6218ffd178d210e0098007009600bc5f48ffd177920fe6188ffd1789176e78a85da8bff30dc5ef8c030bfe30a2206c7b50f663abc783840d0b4a180c7818c0a906f004c73247c98026001c0278736883700f437486130026001c00d8c710bce18e420d8f1e8dd320dc0008013000e006400d8c71007a179c3e48013000e013c6098c15084e00bc60f86e90c06224c5e148378002004c003804f007a31c40fb805f0e6e20dc3748b83107e1ecc07d8f710402182c62c483f805e023241bc013000e006400d85e70f9318e430685d30837180431c8019003602161b28551107d019e02f81f701161ecc07d8f071ee2262c7f68c588003004c003803d010a31c400081f70836017c308804d0096013c01780190026006c63885e71732019c3e48bdb011626743da87b304a239e407d900f1ee211b47de8be88f93013c5cc805f009a00bc6388fbf0f6a1ecc73c80fb1ee21f241f38c0518e611b44ce82511f791f260268c710bca302c00c801b0bce0d942a886390ba620fc300c66701a219a2033cb9900be31c45ee8c011f7e2d4c81f87b31886311407d86390ba61a4c6238609112225b45e34001807a004c755803d0026001c02680671832013c000821d1876301461685ff8bca409a2edc5e51fe900060338013000e01340258bdb009e2f742f28be1005e00f463880010f6a39e4757900f1e0611b41288fbd0026001c025868517d1106e3088013000e01342f384430c660d3411440678026106c01ecc71007a019c2108f9b19a631b216cc46d111906060e7804d0059019e0338c6c81db179401b8189031e022c4ce87b504a239e481580dc811f126c7974067807a02146388189031e06041ed868b00ce00bc01b80350066268444182d901ba18041338d4880cf1a2c0c0803d18e2176c03380ed106e019c638888307b62684620804f009601345e38bdd1802016c04587b5207e3abc0478c4481db00f40c085db07b603b44d0804f192d03b601e81810d16176c0338c7101da180464940ed982617fc02f80ed011518062f8889481db2e0c300406798e2) (ReplayFast.packedGroup 6 0x22043aa836d20f92fce0958ba897e3091c1b94bef82ae3f8a5d4c0d317512fb60f88beb8da60b8a5f4c15121312f9e09f8f6897c7139c7a94be1816a3b125efc18d056238ba5ecc38917b2065a5dac0f317692f760f7812f05c52f6e09a910297b3395c7f44bd580ea05fa5e9c1ef1e612f460f88270979f067406990f6979b1b7c1704bcb86da0a4a5e4c6a10e492d6e2b38b5a978f387c0d54bc58c7209aa5e1c39306da0b4c1344bc1842a226403c82d8977f16d47d54bbd9a26226403e81b497730db41b18371173d2ede1b6836305bd2ed6078802c97670acc34f497392e225cc2e94bb185661b0c76e48a98e0222a25d7c2b100592eb61c98e2f1ca60acc2e94bab8ace0fb44c2850c975315bc0d04ba78d420b9258fc713163d2e96124829a97470ef4389870d173d2e860278458973f394c69f8372973b08d41384b9985660dca5c8c5b90b6a1c5a5c4c94d05c92e1e1b98e53048e174a167c393059d2e1603e88989707013c2034b818d32174a5b4c06f05b12d9e22c844f00ea3a225adc3ed09392d5e2548b2301bd0b3e13582cf06e52d1e2c583bf0efd04e609c81a0964f19e42e94b1f8e1a174a58dc205013a08c258cc247200d2bbe1d18e46938f20cc1e149c59fd20434350851293430e9c0d5499d8732034c137498f8cee401a4c6c39901a639424c5c149130f15fc0d449858ab212724c1c6510ea925b6099851292bb0fb428946fd8ba61bf4109830c929b0db4138470785a609c237ec6fd0e0e174a498c2af1e4924060f2823291f3090c13548a3807e40fa44dc05f138922561c2911c84a70dfc12945d98bea1762449c5771c6d22461dc8b68911f139c874488d8982433225cc03309711d2e1c9908c8e9301947be46378e9618da156c1cd05591a463a48690904b1d2c41240a5830e0292120c1cb0481220e1c29128888b0e5c222488187120662439c043201d210e0369054907f185c81d42d79b261c6c38f8d9082030b5c08040ed8bea03b241bc3db13411ffe2b890f88fb7112c44d47c980aa3d323e3c3b31dce1f6c3bd479f877a19e41048e5c8f27133c2ca47379d623e6c1344137826e0682312c3890fbe38840cb90871fd117fe1cb81330db60b822fec2051e89176e2c283b90ef517661ff856f2209175e2bb85928a173b940d444d586d20d7c13544ad814200e431244ab876a417a254c58b077e1dea240c45d0a91111e0ac83b7061511163678760887f0db41b081e504d510761498297014e420a206c39320f642321f2c37d20ed0c86380873e8627199477143098dfe3e5216cc3bf1f6d06c624384970abd06060d883bd01f10406080903c81db014c285408f831a063c0c0408b8bde3db2044c0131d45019e3668762800300040338b92810b314461d842318c1019e5ad8c71031a063c0768007168e3cbc24d806703a200b41ed821f0115019e076800703163cac076800716b631c4206818f06e206341b5829100ce135446b8b8880cf019c2108c7116b603b40038b471e5e11b424d818f03120354128808f010a11140448c3e81db0254033c0670126001a033cb5b18e2155c2ad8b47081a3e6c0768bd100ea01cc03780710a6a0c4c04784490c1a019a047c18f031203541288f2f08da021404740ed98e22d6c7cd840d168e03b404583db134205f4115408b9e5e31c40c7818901aa0944236840d0892022c6038c3f010b179404240ed98e22d6c5a38f2f031e062406a86630c66089c0768789031603b40c48787038903b61b281890aae0dac2a8818b163103760ba8536811f30dc61c8c131a022f1a045c189031e035c23680d504a202242ec80851a8902263458c38810b010c223406780ce15742ab85510ab6307c6218c6718b23fe4759406797060dc41b58293011100f602185e51e050006638800100ce021401e873708362c9a044c18b01f229444ae84a90966313a042c001007a31c41b8836b07b62684042800700fe01ec14885d717060224528808b18e60dac1b88291000e01641b78f71100a1eec047830b149203742568bf305de30aa06ecbbf05de2f12047c00700b2088c7b080868117305c5e184ad183d02261ed80011342306401e806707b600044d08085000e01fc03d8c7106d60dc414885d70112179c30884210c66022c02c85570ab6023c3998537082d023e5fa89c51859022e5e18b5317a50216033842118e23e6c5cc8c7100022d1a033c00118e200f42f38371031a0dac0c780850112019c1ed86111342110c80182910c660c845c18985005a016403f8b4706d60dc41488b831306261c1b7808b0f6a1ecc07d87c7011e3dc45d28bc317da309441b873b06162d5a047c55d0aae15442ad8bb5183e3acc8248bf880cf31c401e8001010a022420d80670bce30dc04780070046008402c808b0f6a1ecc73c80fb01ba01e460a8f7118b218e430685d30cf61ba413a866705b2080206ec55700ce15442ae855b18e200f40008085083630dc0478bab0112001c02c808b0f6a3abc82d8f670f6603ec3e4879e811f2d1c638408580ce107462784ab083a019c638803d087e023c10d8c030c26074400085e70c72037461b83d90936174c042866681bb03b402c85fc811f019c20e843f000231c401e8189031e305402f808f03ae099c184822301ba00dc614846d01161ed43d98e7901f60f941f3809109ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c64c8bcca26721442cb513186f20df4522512f874629e2896c5770a3d44ae2e685c30e2d3ade00f801302791b063608eb697b70efc5ed4f638ad23d8a680c18b1a0206d203ec07d0a6944a62b48eed0ec541061c487df1c4222043aa80b5208141ee358907a842305741088310a24f04b40d0511d8bce3982447c56b111d446631487429a0304141b94c238686308a182c3bf03120e747298d00820b0c140824f61802a3d8288bc015002603d25c0ce3d1702157a882c2bb06e51d8633086cb0ec1440e22a84dca1f32ed45915019845640641144bdb8316394c5ed50f78b0e4392082c10521e31a6c15d4ed787563b5a836c38120d943a62b4850ca1ab0b046a44f2582a63c925d4c399175104de2b58399019a04da4cec6471339430e154907aa1630e4403342cb86ee0b2a438c13f10e1222e15a90b083ff072444581fea1830df43aa50bf87061d4260dc5b50be6306a858c3370bf90c4e1cd83129f77408c0ac83351f7542b615483a31e0e445c17c50a183ce40c284fc39b0d7e1d8a848c39b06e542361028335088d421e7e285592089420e0579044861b0cdc18642c7858e065a822c567094a4114251507d84d218e42f98666a0f70e0483d4b9d83ae2e7283dce6b1e2541c672686650ed21c4458c8eeca0bf02bc2354c1f877e062c7298c1f0ec94156012801f01ed41463808f68a0931c0c3bf504790da1bca822c3ed09b93e461c68f90983f196c60f504386021442244c5670abe122428a50418c8e09b281fc3a920e140e634b86e0a06b1c547b4503181a209a2816c3b30f123df2815c69d09de0aea814c2b70619409e15482c8a04708141da8e5ca03b13c434f50158552405280cc09d0c65405618c9118a0230ae41b9500f804a005c06b500b88b6157a7a9c1971fd204347a950019e26395c85e4fff83ce025c11949c79db2271a7fec1cf03a208aa033c56900cd39ae08c8e6a9ff3079c068826c9feb011406b4fed856a0c3a7f1c31f07853f2e37888709f7f16247b44fbb8ed243727dbc09d02fd3eb67bd83089f3f108426e4f7b8ada3dea023c22b008e08c27cec15905b13e561d88f91868e0f327c5c3b11efb0d241e64f7b8cbe1b2c3af4c31877230c26a5c56d1dc61d8c32c865f1a953db61d7833107993d9e08c86b105953d8e366875e98831e046204f61802603da648c3b7192134fe10284ab052a0db469f4f5f8c6208c27a9c6a11c493d360d3813f21ba17f43b48bca981b30342fe4f438c12080276cc3891db13c9615a85fc815b0a240564047808e43c2790c6eb21412c862f78b209e3f08441484f1d8bda09b2368c6d10d822c9a78cc5e90dcd34de0cb8d37058f0b1c7f44f158da21d12789c3810232065a72fc1191cbd3c464168f0787460f0a72ac3890fbe388472a498b8756262a780c5b50dc139564408e550ea93b963ef81969db31f7c7108197058a3fa276bc1490afe0bec84f81a89d8b0ec41e64e6b9cd60b2a75bc6d10ba531761c48c5d11013ad6013801901ad1af61ef83d90a191ae6026804b05b9169e35e85a70d712c9e33b8b2698270d046094eb3803a004c06c4e918052006c06a4e8187f204ec7464e798ace12942ac8514974b170c30a8ba5005939ce20884569c8b09240648f749c7717b42f482e29c6f171c2df87169c67139c70fc3ed1d19364e2f786689b2307cc1714d3f8ed234fa6c5c1d303a20a4a6a2c5870efd17ee14b85fb052534fe143830c9a6b139c2b383ed0a1905a62df866882c705a40b1802c98270abc60948c1872e1b3c4604d178ace3ada056c0ad206934062b8818906b6307c31c80de99db1b3c3c087fe97b715b47718659183d27562b7839517b507ae277855e826b0e5409a81ea93a7274c4ea802c99a70ee486a4c9985ba17dc17047f18ca21d421aec7f106b9306e115823300e63a5a0fdc12f183507e60fd81f92181325e2c481b4992b1c0c1874c939c563fa2648c58902da06d2291c6f109c605242914c8d855e224262ec7e718b932260f290f4990f162c71e4c5b8c1a316a642ce450785320e37884e30a1715fc2854c7b86f6066263bc15d2185307e25480df0b16185460f4c73880e40dc027826898770e4c0f78c3a98e31e141e64c6b87261b64330876098d30e240cb4c6789da1bec3618bb297e70e4c5f94c65884a32c262fc2af06152da60388b68974f0e245d34c45816a31125fcc38917f1317645f87508ed71c5c3b5908a98b7183c3bf4c59837603e262bc389032e1f9c85f4c5589e6157a627c2d306e5311e086817e988b1eb4440422f8c6208ba5fac38917e9310e0f8840c85fb427c17e4bad877a2eb2620c703095130fe1dd8e2e9877033413441398ad604e261bc4770ea92e9e0cb8fe9021a2e9a0b5c16b0a7130d62b390ac977b162c1df8bbc98670df47254c318e2a1dfa616c6d5185704cc171494d8726253416e4c2983ca09b2613c6791db52eb633c86771759308e36981ed05c530861cb9090983f38f477041eb83d60b7260dc1eb05c530661de8679052618745a34bc1877a162c71e85d3176a19e414d4bbd97822ef45a34c178db6257260ac36904e1304e1028446982308141864c0d82ea449a605c15f082614e2603c54d0ab21292601c13305622fa2600c17505b207125fec1d5175d2fe63aa8e5711012fde2a590b097eb38843ef83930c4a) (ReplayFast.packedGroup 6 0x34a2044c1df1fee096c6738f9b1c0100be3988c7f0e621cb4704802f08423f1c69491dd0c5a183c38c8d55039e40bc75884f5030e0b14683841707b21bec29680890ba5061e17783231036061c07d85a8805f477439884211f8e34a4177862d0e320b0c2f1802f080a13d41918187903a206c44e80fb0405022623283e8805f00bc75f400b830e002c80184211f8e40948ee873101122fec5eb901b184a027c5cd8075000d027e018889a81131084005809f001610843078088830f002c8128731030e406c66c4187a04a1cc48ee842100163f1c6678bbb0e5a33ac38c82ef013e00bc02a8ebf19ad027e01d862d0e5a183c2028403091a120c1f491de807714b4840400ba04a4774316872d0e621c64174809f044a07740058ceb19be335c6748cd90586178c12d81df0fea03ec43b8175199d002e3168421013e0124202902503ba089413687190e621cb48ee82e9001635ec69782c304b230b4518400b813e0894398800b00763552005c62d0842027c02484050fb611b438c87310e5a477417481871c1213d438c82c3201a1fec40f889f0fa21fe43e287f501f6002c0ba8d1c801701b40054187844a1cc46aa409f8e321cc4396862d23ba0ba48128b2d1aee017c67380311f922cb4398902519ce1c64396862d23ba0ba404f80311aee017c7048421205e355407ecb4b2019027e5968731204a339c01887190e5a18b48ee82e91aee3274247848308da017c70484f507f2061c04387b50f721f0c3e68eaf113a207c8068d5500160af40fa8251235220e4060809f04ee210c43b8d2919fa09d41f48077036603f213bcb530ee60fa2005c00b040216942d586ba80170c8c17682eb04ee002a0c3c4f50e621cb470491dd1a0e017c0188e01010e0b1445187b48017169c193874706fa0a7406080c5030e002c410811f0fba065a64ece090842100c758802f1aaa40343fe87bb005e017c0434b2d8e62331a451c03904ba1f0c3e6811f0016030220dcef91f010ba68128421043e086c6aa8e091146014c201841b08da0ba401a900d0ff21ff43e287bb169200d466f825916590ba664e8ccb03c2096401d87f91d7e1f141748839193e344c33f8ccc9147331c6e98d0700c2228a5a9cd6516a6375a8f1ccc71ba610ac6f24dd9a3c6374a684c2c10586342268ecdd91aca453c68e51e9806e35dc44d8d28a3cf331c6d984311bc9479666384271b65478e6d984231bc9478623284a2a3bf389420b51dd8e621ccc6ca51db8586096c0ef42038d7616ac10151d99a9a36346fe80432019475e12d803ca3ab0b0c6d751d3858636928e8c4fb1a0d473e2b0850ca39b13746f251cb8ab2153c28651c98ac214348e3c5530b4547162b3850c9eef134454948459aa621147bb47918f221d8a8e1c5611c4947061c981e5171146fe2c78e751fd13f3688d8fcd0ccd3e1e6348f87035146f6619871d07854026157832d201122ae4558c32a3771b3c8c74fad8f023d8c25486591f5946e614f89fca36f44cc41850b18f1e42c28dac3bd0ef146ce15189faa363184420b50078cb2401a8d7c65f0dae1d9a8d6c3771fc5431685e86b5218946ae1c081968a4715fc2914c178266305a5a2c37b16891d861cd87609e4b0cd479241fb868207ea5f4c12517d1263e125898ea03b0ae480e483f80fe20fa8d4c3710002191c1b2826e9b1700d46a4441d9b1610725b9c37d16e51bd603686f48dd3170437451a787ea049c0164c8586f63212808c18d2021310e2f48c42a34b32b42178cbea3470e1c72551a1870a06627d7c1611f5d467e1af830e968b0e145a2515783de455a616c3451859321664281988faf048c3eb51818bd646028cece570cad466e312888106da386a784c3a71e11466632b8a34a32f007400980d48fd31fa42ca51958a22143c36e804f08052e0e24d8b82a2fb09343225149a29210028bdd17b195a45f465f51938ab2153c2885191870a065a8c7c3970ecd4636012801701b1462e1598f2ca2ff073c8bf4bd3872609ac5e9826ea31315c43b34b4587122d1209cc3950271461e0f78056824f13ac09351678566459a8c2c4331b3d460e13390f4a303013c202517ba2f636a42138dc8a2ff074c135517d884a32ca8bdc42d0866366a7dac64700011f5e2778fb4829b1f5c0a65179872e06242b8837305a21d9a8bbc25b04b2338a8bac5eb0809349e3788d26a29301548a45173872e442c3b351718ada12728b7c2b1056631528b6d16d142945860e79160a2db27e44418a20834f15ec3d881a686170abc1dc830a824f0ac40934fb585623ed28b5c57b21fe069a8b4c6dd05bd459e3648f2c970f0e4c5c3516590be13f28b1c4ed0e1614da8b0c1d10451457e3ef8882a2bb36ec6ed842d1969456e2f883fe970717c45c1515987721c348145157825e015a8aac14922a11fa63f481a8a2a73a0c11651518af643fc0d4514f85de3afa5e3c3a7178d453658f877e9a2b0abc68a514b835e05fa8a4c393009e014c5c45147a27228728a2c39303e217a4135840d06da05ec172410b8562048c085514382b614d28a0c07700f2317a6b8c98b14e12ebe7298baf06e509fe13f827b1ae144fe2e085b50dbd44f603b806f02fd20360f2880ca2770f941be8e46a273285414e8a16a26f15ec1d391358b2a1fa40d54d8f9ab609f46c751018af60e9c8804bcd85c2)) (q (ReplayFast.packedGroup 6 0xf646cd8043202e1cc46e78dd105e23afa4f2c42113c92db61dc8d3e93cb0f6c4f24b538842106c1ed83d91b3608946e489ed885e36ec4f2cc5113c315d426e48b787b60f6445b8d4893b7276c4efcd9f084a376a4edc429084636a24e9c6851e81271689988bc89f3411c401441b8842106c27c48878b0e157a3f4c3d907be43a220dc41b09b9167e494865311a9106e20d84f90aeb0f741ef857489f30f6c1ec84f9195a32cc2118cb489f30f6c1ec89c507b60f646cf84271b75106e1ed83d9171d026e2bd83ab0fd1021604d841b07b60f642cf84f90109167e1ed83dd07b20f7c2cf8dd90aeb16742cc855e8967221c806441b8136106c48c84c51209106e20d84b30aea24624e7c43318c915d61ec859710f61f7c7108bfb0aea22044c480b5194d106e1ec84b31b3e0f6c1ec8d9b0966026c214842b0842170c2dd83db07b237646568da9044e089410f8d7f116e3574319800b87b21c6439a800b1b5e36c416182f108352716218842b1b3525ce6168c6892430abc1c990b691fb467444146f5871a40b235ece210fb515060e581cd0f4112ce7cf809a895f429c4c4409b813612bc48c44b189661a32257c4af08e212c227cc5a118fd12be257890a896317343a684af0b761b7c5b684b10d562482258ce090b423782257cb7d003600ac0148023013612bc4e98b6d07121d342e485c30b7617341ec847113c2117433389830ca222ec45e884f0f5a11fc6348883016a04344b9851318521b82257c3d907be3a345d084f888e312c447b409b96da12bc2a0847101360f6443d87df1c422fec63488811fd2262408680b50d42191c73c890a8a83026c2a0887b0aeb1f7c710888108f226222a0cb6d095f16542ba857b0aee15e41ed83df187111c65b6859701360f6443d8bfb13c9026e47e8b6d16a60f6423884af138a21ec04d8918895f1af42578b6d16a615044f646bd895e11c447e8b6d16a623dc1ef86bd1fd222f43d6885118d2043470f89ed0137026c2ca46bd895e1a8448584f98ace1af2258c3db07b218c404e8454895f11c447e8b6d16a6060c3a389190136165443c887b0fbe38846348fe909f20444407871907b236cc48283db07b2366c2e485c3005212bc2588dad19ea19ec7d08769051e346c6d88d5d0c0e1bd2238cb6d03061d1c1ee83d90a9615d44ed859510f221ec3ef8e2118d222047f48989016a191c25289cf09f2203c23889cb07b60f646d98d9b095e1dbc6d649cf87ba0f642ba8b6d0a96276c2ca887b1c42262432387df110202d425289c50a8315044e749db96da2d4c48c409b87b60f7c2bb85790136277a47ecb6d16a6246447e888113af1f7c43d859691fb02d447e8b6d16a6246447b874d0b760f742e683d9193a275c66589cb1de61b7c62589da99972db45a9891911fa02d464e89d707b20e242bc859510f638844c49077194f191c25089e5938a273a4ebc3d913ae279425085790c8e327e2ca8e75131132765b68b530a82246247ec8fd16da2d4c48c83db07be22043ef887b0b2a15d42bd85770af230e64a8914313bd23f65b68b531232327405a8921187223f42a0c389064e260c3288541214d30e61ee9045120a30e44854c9d96da1d342e485bb0c8e262433388bd092621442ca85750af615e471e818b12a130e63558579237d2d4e61c85a10b3a2d4a61cc3d91b4e30e42cf4c4b8d5636925b6c8f7097a312c64e8b6d0ac6246264ec8fd098624122cfc59b0b3e38f2625c4bd07b232742c9887b0fbe38846258881131202d432384a111f9327625e83d907b611442ba8c9d0af215dc4ef4c9d82ea447a625c3890fbe388461b8880938b1f7c71089c518d130be2c49142985b395c4c44bfb8fbe388463484fb1fd12df61ec83df0ac22df42878ba18d4204345ec4b7d87b20f7c8e74b6d87ba0f64886849f16cb191c5b1c0b517f12d4e1ec8c4b0b3238f2596c4fb07d5228e0228ba0913b18e431e8296907316d42df866a903b10842f3860f001618ca40dc05d185d1fe65c180ed03411fde36d90088fb70e1c32987548f871cac2f787571e8d1ee60248e268f6b143c84e85108b4f15942d347918c36222235dc87b1c2d18d61c48e47131118665b18b6d16ca0c6c5be45e38c2208c20ffc27d0c6a07fa2d5d02f09a640da2d4c60b0e92221c01e45a787221e422d2c25b1e0514b612d8cd4891b17d48e14327899e19445c543238caa194c55342ed8c1a186411642d385a6414a175c72d1e8d0ba61c38653171509ee2bd913484ef15ec5c54203876a45320fec3970aca43220d9c31d1e0d00be1c98e2f17e219ea005c731005e002c044c21f1aed002e398800b0112061e8f28dd281131cc439691dd0842002c01791e523ce022480181871d32329a0c3c03719fa38246bb905904361ed46aa8eaf201902266dc8d5f195e367410d90031a7633dc01a90590fee4032017c7190e621cb48ee800b005e07dc2108db31c12379404491e5198e374c7e3900323d233f2044c2251aaa010c80687f501f602247e38dd30c16210c3a482751d5a33f2044d14f1a5100be21084bd23ce3764112821f1f8e35dc6d98e091aaa34a402182ef00d240343fa80fb1ee207f4702827b209633f2005c731001600bc6bb821f2036478a017c731001600bc8f18421044a47743968e091ba6355416185e301121fd407d887702ea) (ReplayFast.packedGroup 6 0x224a0dcc5850eed03d61dc877c8017021400580f503720f6207ac58b07b9002e00581c3123202140118029119a30a448280f51e72236c49d83ad04f5093e1d7824e8b3f0ecc632441b876239721eec7851dcd093e194900484670f2c119400b837e0ecc00542019d0e1d4a005c0231d22001c0058347037608041e6839107b1080601485c9049e106c25e81c312320f241b982a70f0a24ac0c2857b040224cc4978941046e0e1c1d687470f423daa1ecc201118d002e1a3841b03860ec40df800b0c06167c0dd84bd1232165c26d887b0fbe008c748808507ba0f640148e7101ea1d5c14a82970fd2086c5db88c711c23c4c485459f883606fc25e85c30cd621ec2cf85ba8cd7070c2ca89188b7738842dd89288c07008c1a383b1010a00a4762836303763022005c00b103623da2f2c3b30ef1170e0e189190376254220dc41b037e312a2ddc75513120e1c49744cb884e371a20dc1c31232106c265866b0836170c2dd85e5069218ca2f2c3d912ca22b46d183db1b7e19ac20d85e5043e32e421388f68bcb259445683d91b46180c6a485e5010a37b41ed8dbf1ad601b4452827d1ee220047578ff719c63cf467d829512bd22961148603810a25944568ded07b636fc30183d91b4619ac10d82251ad632e413e8427006e2292335c5c90b7619ac49f89658836002c4b28655138124fe6f380850d0637b249dc8db01d62332265c93b1396132c4e1493b898213144e0481d87162072305c25b19ad17462bd8590889b33246da4449821a02d40ca4085810a113400d844913ca0712224c449097a006c48c844d0c1602142388795127e23bc49d85790b2a21ec71087df0a9617242e1867b077a1dec1ed83df038a136c6178567225617440ac83e5134e0b64196828f18bd182e042844d0892006c30549c984360a423b9c38504ba0662305c1c509b615b44f24085889a231c0428929003624643058449097a19c41c8856d07661e144f28ee30c8e25442ca887f112e1a3431083cd09ba05f44e4460b8036136c224444d837e006c22684710ede182c3ca444d8036112426e84db13c2162c3b98e0b089a206e04e89c8889b112425e801b1232165c43c8e1d07b6374c1ec8db3089a331c01b801b1232002c46688ef1036384a632c39118e1225632a8894989717242dd83dd07b23a4424f84a10ada19a261cc37d130530b619b90dc867f0e2c19f4c2989922412602c4db1bc9269e4a08f13134d2fee2678f76978310b46554b8f8f020c4a3fdc3390ff52df62c88b53909e21fa4fbceeb078527be8af887a93db0e6c3b249e9898216524f2c18b190d24fe49f808513ed24ee49d808513d1256e1df82989257256c49549518af215ec4a849e1831215bc71e433f867e0f324adc08512b5276e3588e3892db3c4c49ed0970a0122de26190cc913f04b45d4486d9c5625a2422c39d034120761948d468bbf0e2c2ef47fb855e0ee464a479985520c6c3788ed68d6f147469246498ad2143a305c1890ae238f2303c43f0e95177e157832905c117761a181e505c517464f78085127911c600584708b5323344828eef11b516961c5833f0aeb0ecc1e6449390f6388485e41ff8daa25b200dc00b089207fc00d85750893002c47b841b87b60f641e7c09d08a10b0e2b285850f06168a00dc02300363cbc0034201810a24a20ffc4d311ed071e2c1853481130ec4787402b8bbe1692005c5d107b200ac4ed84210b8616ec31983d90836174401589db043e071c6ae82270112089445b800b1b65071e1ec85d10056106c4ed82270112089445b821f0842170c1ed84230086359c03681c71bba376440e90171bc6181c6f041c78ba200ac20d83d913b6087c2118d67044e022411288b723ae1fd407d887702ea347a044cd7f08463612015c1c7083611241128d550ba2022403681c70836112410f849308420f646d98e0118fe475c16187f519fa03ec7b8802b1c0902260e3841b011211220e3c4490b76170c21086330e62405c20d8227043e089424985d107b2071c305806d0c9208044008eaf03fe34e46bf8daf0bbe476a0ffc41b0892087c11385bb0b86108431987310ba2124c1129017038e182c2d4806d0402200475783d90c920f3c2ee91d7180a33bc6998d511aa61a3c178802b03fe353a100c5c90b863dc410082750d6e024433d8d8e8d6f17242e1867b1c0519266d58d4d1bfe36346fe80430c0f12cc04845a98ba2124c20d8449044a087c11385c30842405c2dd86330e62071c30583d90e92200475785a923b236aa2d4c5d10926106c2248225043e089c2e18421202e16ec3198731038e182c3a488011d5e0f642d485df04b6077c16191d51afd16a62e8849308361124112821f044e170c21090170b7618cc39881c70c161d24401886d0e3234cc6a88d5305e205d442242c384b616a20e3c719079e0f646ae8d5b1a5a35bc6b98d75038e179402185a505861a3c30387f50ff61e6444f86490d6d11261ec83db089210844f045cd8e56037a249c3dd0b9a124c1ef86470002157c2108eca8b9b191c00084210b99174621083db083617446b1821f1b920f644f68d9a8ba30f6c20d83d91b3627946dd842f1b92089c6c18b531a7a10845be8dd28b9b15d426f402b8ba217242dd802b0046006c2e6802909ba136407b80f50ac60a245e04b7d8b76170c319871907b6))) (q (q (ReplayFast.packedGroup 6 0x164a0e8c78317dd00663058019071a45fc323800103a607541d983728033006447582a111ad006600c88eb078e182a00cc0190c15073e1de837280330f040e785cb0032230c1bd892503a20c5c696833511c907461e08019124a230c2e285bd03a2073c4ba88dd121e23946419018921f0dec69745cb83a6073c1cc826901a645fc2e585bd0cce0ef466b43c78762337a013c17b0a1d00862c2877c803300640138021078e243c06b402183a6073c0108ce9078d00860e981cf072209a40104c9387260b7228bc3390a2d320e0e881d50e060ee418648458d42211262ec1730a712bbe3c3829892eb0e4c4ba497b89c625b220ec32b083925d60ea81cf12e30b7c5d082dc92d70c644b0c37d15de392a496c82d036521b61be831f10da1d4a48ece750bad24562bd859291e7324c1e148d18292320a464c5830b45211608691c28e5f1e0c3ff460b80420f1a1e4c57110890f1e47582a311a10e3e1c3832684b30e1c32984d1171500861d981d303aa00841c888c8804309640e9802103aa0f1c305425991e609644bd838f125a0e2c4b081cf079224544ba872f12e2347443d8e1712d524564bd838b0b7a173c38c8cd50dc20e2c4b0838f125a073c1e48bd91b2e35640868d0884b30964479460b86e6062448a800684b30f241c78259122a073c12e860a922b006401380d491e7074c0ea88c999c60dca12cc0011ca60e3c1c583750b7a173c1e383c904b2232437042599186232449281cf11a2247462e82591ab123264928ffd0c621cbc0dd891511e62324268827699c700640108027031203540034cdf83a607541c6917f1f6a0dca48ec91d124a1ab446e490f8cca0e6c8bf4907892a09a2397cce319be0c5c46e89251a4a07040e18177067205ec46188eb11ca0aa472f89071a6620ac70e898b121e160c3974d33870625a2397c56109ce3894397853699bf070c671892511d6349446e838303a207540e781c111860a8c15088d111ae41048b0882d02ea25a47a28cde9a5f0c64696d0411e2134960de88c89a3b38843ef83831db234da68dc2a91cbd344e19b8cf58c621d02677c5610b45338e0e08ce299d7134c2d14ce38f1a33bc6758ce299df006401380d506263ad2675c1d3039e0a8c4688ce9873609a2671c1c311d508be04e822e99bf0c64472451782c2145a66ec6cd1c4933662c3905099af06241ce8e5299ab2584356897a999f24a47694ccd8632430a665c4c32109242e04b81e70451180636d8fe68aaf13442648a94883b08147614323864628e43288a44879b0f341c5836f083a42da20dc5570ab614ca1e6c3b11c5e10fc1d8838b079a1074734826705c6090c5cc85ef1216180420d81bb1e551806053826705c617bc3ab82430c72180489e89a692170a5c48582909993130c2574bc38992069a20dcf3900f2106a20ec24307160ec420e8bc323520dca20ec243083a07943f2441d883a179c0bc8900883b0ec432380010486012c5ef89330839329e2e98baf0c1a113a64ec01d0026035a4b3c9670351325609991c299170abc19682e08497092c80341218ae204840d04c878dfe19e48da4c718bd239ea632c8cd0ef5059627781650a6d317e388870b0ba52636332898c8b23138c2c88f4b0a0111ce12182911ca211cc1344c4b8fbe38847a94b538b2a2d4c23d4c298b0e1dda207c57106b61ffc5e5840e98131f7c7108c691c6a392a49ec93d032d2ff63c183970ec52fbe2c285650ef623343be48ab8d5a0c7c455496d823225b2131c26304ca0dca34dc60f0d36174a37ec099012a00b22a8c7630a9615443bd8e5306110cbe2df832f055e17042da86fc97970e6c84f87610eca196c2e948cd8c2a1d9431c88cc97731c0c2ed4bb580f610625d7c6390c2e174a043c05b0062021a5d6c4a10f9235225d1c7031da912b663484ad11012e7e2c18fe4970f1a4c3958716964f345438b404f809e2e0c20385f50ecd2c7e31d80ab08d5002e0058fac8407002c10149e58016469a4f0c00b170d272e00591729387002c5fe49c1801643e24d3c00b175d259600591288d83002c360495f801641c20b1c00b02c525460058bee9283002c6a5493f80162c9a368c00b0da124ee0058bb49267002c5d6492f80162e7a495c00b177124a60058b1e9233002c5d1441d80161072184c00b0611242e0058c8a8dfb002c37e47c780161f1a374c00b0dd12416005911291ef002c74948ef8016442a470c00b213514ee005853a91b7002c79448d580163bb2466c00b1dc1174e00585d2805b002c01648c79d4616fc235481b80ba03fc0a6881a915b161c3808776914b01d47f048938092100240dc0351f311fa6419866b86323c1a301c613045117262f386688b87002c137826b014e3a522d4c00b076a090c1578e3117be063c8d486b9005a450478f44798766351223bc36d06c60b72239c00b0be6322a047c00b011e001a042c00b22b22c9a011c023010a33842398cdc810b11dc23c8d9e8047377467284751b55002e011800b1199006e09590b68017006c48c8023001602141d3857b1852165c43c8e1d035603842e188d5217616a22e1c2a3001511c61d3915087bf043470a43db865a3fca011c3db07be162c8a1802280530dec0d9402388e202145a3912b02b20b641df8023005203dc8468205179516ee19690048017002c47743d98dd6) (ReplayFast.packedGroup 6 0x36c6260890290ab2154626cc4d1b5b06dc4654c4d91a6249c0c28577189934360c28c4d87aa0f5c3a3884090ab06fc42a88d3834a245a42ac8ed10aa227c15188d290ab2154484857707a20f5c2c98cc906a221ec38e916490ab15dc1e883d7123e24243c085930ffe21ec35091648c170f4c1ea885509690d461eb83d50b26182c43c835306a2203a48ec91d0ea531261e883d707aa313462488408c170f5c1ea81d306ae0d6442040ed8ad2182a027c39d0ae2013c1e4805301da101c2f88ce899d701248574b7d816a2df423e4cc987ae0f4c8968e770bad06960e181a511d92656311843691eb3434634451f98b618ca0d2c1a50a3e23d2422ce210fbe31a44228fe88a3f06f4465851f1205211e2c18f688a3f33ac2c083a707a20f4c1ea8623098e147c21b8cc901c2211c73e84b5054619c485d88d2930323dc01683f90a1d25fe4c08995191a25fa6d2c6db1c9921ae2bf886a8f1b1e341894ceb837a247c0d283d307aa232c47a83a71206131c2c08cc90b0a1e1c66983bd21ca239c14c867119d624426cec417083216d400984029b2f100c60f4cc99206332446c4d8f8c360b9a4f9c9a5118227ca675c4b51d3a262a664c0eb0a3d32561b5836503a1311626c82c293370ef40e8496d8ca2332249cc16d0e2a3efa448c6b112d9219e157832d1121216e1f68c450d422eac8e5864716c63bca404c31d227506960d281bd119506960d283d307aa0b0c3c184bd09a623ec481858110b623641de802103a219c41ce839b096a2314469915f10ad16be1ce81d08a3f0f4c1ea85811d3e06aa156c88312dd09561be89688483158c67541f98e2a14e20d2c9271b2e147c0d289030ac21d1c0c283d707aa16042a488090fce22f40fc8910834b06944cd891f120606141eb83d50e8e16042a487e718d204341d387f3035204fc4848f1311be0d147db41a59336219c484851f1b1e16040d281c1127106964cd8867034a1a8435689dd192a268a0d2c3a706fa1d1c0c285b1001e003400480050b5e3fa45ec88f3116622f445f831d063e38743d6811f11021f2c3e887d3055a053c41381a504aa09e41204d8f933636743a3818507a20f5c1ea88091b1e22f41f690c10d12367a6cec18509a6363e1be874707ae0f5440488bd18661d4c350898313a232544cf499b838623b249ac651131112be32884ae90cf0f441eb87bf8d563c341f245bb8b0a1e1c2d1451f8b7615fc0c2851f07ae0f543df8747124d147e2bf83d707a61fac433898b0a3e1bac4738927067206141eb83d50e8e202445e86310e821a847f48c33126916ee2dd891e90d70524290886b0fe6262a2ddc3d70b76142e37883ab0292142a2ddc8e70afe06141eb83d307aa249c3a387bf101220b443388bd0a42147c09f81c30dd61d4c6c7899b077216ea49ac1c1038624d26cbc1c11189363e1be83a72379360e1dc81d090b7160407583d307aa12f425b885b0fe63bba6bfc589211535ee30d88a49aeb24ec0da40d984c203626b9caa709822ac2668c6a10e5131162b38bd91fd2043445e8c4519a1359632c85d29abf18a40f287e511ca103412386c30ba50f761d983910ada0f726aec7870371356e30787310c65222e2f7863b0ba5006600c888a82c700640b143dd80320f72305c0190c15230e00c88c291af006446b48dd80322372667c019199d1bf600c86fc975f00645d74c5f8032317a653c019194d233600c88cc979700645e5440f8032103a0e8c01903a10cbe00c832e8b5300642d445c38032170a042c01901091e4600c87908017006400542038032080a4f2c01913c9272e00c89ca938300644e04b8180322e024b2c01912c91b0600c86c092bf00644af4951803225424a0c01912812e9600c8ba4927f006449f46d180321b4249dc019127524a600c89288613006418447c780321f1a4a2c0191289241600c890491ef006447b48ef803223ba470c01911c114ee00c853a9113006444448d5803223522e9c0190ba500b600c802c80d301a47c14d599f261d8a253c03f094d354e2c18e889aa315e426282009a9f1c045a34d4b8c8e2fe26a3c3970dc911366da844d1bd610cc65e4d3f9d0e42f2010c3bd004134e61dd90909a6f07a447c488b8f1e0e444a043078ada1d9a0b1c0f301e200b40b1888a86070c1c18183729a6703fc031879681df018c05080ee9a5f1d5c0454d2d856a4382253c0ff094d34963168f149a3b06242c384e70932223a674c39d2311338e344875499bf090c2554cdd8b0e1c043c083bd0ef5335e18f81d29907161c6414cd58fd63874710887921821a242ca4c1b86ee306a468c3ab11a130fe08c89da965b062c61f404180822cb24e7c42f139d320e0b0903491931584464469b80be3dc20eac1d50d3531962b48cdc82cb16240b24c43871a3b1260fc56120f11fde1cb87f6977315b48d742eb8bd20baa495c36912552c7e3c38bb88917122c58f4b198cba2c620fcc3891ea507260e481f8974b18745d24bcf83122f3a4afc95f0625306e18c90ac858f0e041634befa2b645224fbc36f22dd25d62f39144924b0ddc80a48eb8bce306a472c5e718851ba61cd8c1e8b9f173c37448dd8b0e3b6c1258c5e91af161c62f877a9187161c305c39107660f722e5c2b70d3d0f763c28c6507b9171609683c88b7b1e0403343c787661e2414c41d393ee)) (q (ReplayFast.packedGroup 6 0xf4c1ea89e30c16132415082a30ce23a2c4cb897701c23a3a002c8d31206001427f88d306a20c7418f82a111ce237c60988d8800b2124469891700ce234c0c183d707aa2104002806711a60f5c1ea8183108232041e98c53109217444d781f307a230f421e8f8f18c631bc340871b18ea1da463e400598f2212447686a100ce234c1eb83d1055a164c43d885f09fa0f540c1884106a61f7c0cb8199110a20cc43e87a9109a21e44328359034a16c40078009000a16b41e980291fc6047c3e587cf0fa622843e2814b0a421bdc39183d1001a00141ea82a30d161a1c23d80c0855b240c46941f389fe234c1ba82ad0e022d1c33881f30c1627620f9c4ff077e0ab477a8701168e3d5427681650de6019c4ad87810faa400433888d30542182c4c889a3127624fc1a2812f03e62faa379c4ff055a1c045a386711092234c30589b4855b212446988a711961bac37982ad199226e2379c8d3199226b2156c06706f60ab4783831911a6232c3758cc90fb21bcc38c88d313ea26943c089f3088a15b432388c513a11bce46986f30ff2019a465c4ff00ce234c0c183d707aa12a45a387810faa1d1c1c487d9101e21e44598ce30b29229e3ec806709fe31043818b470faa1fe63a388d303060f5c1ea88408fb31bcc46947d58ce2234c30589e686eb13fc4db87d50fb2249c15684ff10921e042de8c4100163bdc1ba89ab136219ac4cf47d991a61bcc3ec887b0fbe30b449347d98f26234a3eac06711a6060c1eb83d50e8e0e243ea87d911f624442bb880f0fba21e44598881186e16523ecc8d30de6019c1c4874711a6060c1eb83d5101e23d43ee88791166043444085951fd21d5405a84bd0d42191c61a47d5936e13fa156c83110a220b43ef88d30faa1f643fc85d709fe1e044ad80df077e1c64424806713d626e47898e15134a27cc08683450d9e11141cb856d05c618e42a881f105591fe64698e1713cd1f66415806711a6060c1eb83d50e8e240c40747d5905a1f7c41584ff00ce234c0c183d707aa26dc61689270e8e203c379c5770ff113fe03381a511a6060c1eb83d50de6255427f89590e8e1f5442046f380ce0694424894b06f6234c0c185b100120f5c2d683d307aa15dc2eb884106a221e443d888506b20c5c43287df106614848968e15027e1bac17989491c520ee480287d9128e229c7f186f289ff069446984ff18ba019c0d28849129621ec44287df106638540868c6512ae00a4641894889ff0694424894b00ce234c1e883d712a613fc4a3839711961e044ab894f0b2e21ec44287df10be20cc70a84fd005204343508c8b1291253e0d288d30992253a465c1a512a613fc4a3839711a6232c62ec7d50b25232e0d2884912963bc44a483a309fe251c033837b07a20f5c43d88850fbe217c4198e1509fa0f0c014810d0d420c5c4ab82e106ce0a62424c1a51195174646983d107a6188c2688849086d069646985d10e8e069449348d78b0e235a624c58709ce15a43af87650dae235e1af836511ae44543be41a580ce31240d18191034a1e140e24c4991a632042e843ff8bea0ffa616c6cd0ad2019c3c085bd1ec60d7c1ba8197021a144c28885f10aa61dec3be86390611232e0dd88ca98531a848044be5872225925d9c56911aa1d7a156c067055a27425c4ce89083e218603d82d889ff019c78981190fc2218427f47058e0a1bec2e948f580ce060c1eb83d511e92d7e2b487630ebe0d8432f86591252333c796893e96a70dec0a4857f12cd27c61dc870d0efd27762768bb2939b0aa418d907a93770e6c3888c5f11de19840f88b88936f056c66c49998e0630b2482c5f508a906d62c489050369103e3c088ad06b6185c1ce8781115a250431c840e8f9b317c46b8c29077a2d7a090c39d07920484094802c823b0e743e685d9023a0f224bfc15f019e25be0b983c8819f0324067802c919b1da4466491f8bd2179c67448c587a20f542678b5290ab472c24f47d58af2253a27fc3d107ae13fa3e6c0531fa642bc674411d970633a2033c8d300ce047448f45c59a3a171208ec8c512de249c4db88c50ae2230c47689b712fe266418b831d057a23140db812b023a32344a4411d90aa003c004800507ae0f540c2857b074e4544420814f0faa1f3408e8be492ff26dc42a897f13330d44481c579120525fe18b831d063e266438a816121ba0a844bf49b790aa24424b7c8d31a1a36b248bc579136921763ca84a880cf231442a8067124e069448b8d0d1222232c3808b470ce2240c305c5790992182a3fcc57913b917461eb83d5030a15ec42040678f021fe42e8806713a20c4c151896e80cf1ffc35f835b0bde0e740338db90e0222b45c18baf18ba0f222e8c7f9073a019c4db87ff0d4206941e883d709fa217473e85d1115a0f1c6248671137615e46da45d18ffe1a841eb83d1073a019c4db84fd10be21ec18281a513e2375c2e849b7939a27ac4db858707b9375e264891118930f1c4da45d18ba225523fcc78108da0e742b881a506b61ffc03387f9060a36e44aa89f10af631226dcc6bf0bde0f441e988ad175e366a424c597109221f26dac3d307aa132425a4d0d8af634326d8c37d036531361df8ef496fb15e425b485590aa2312484c34d0e7d21560d2891710aa15dc62683d107aa23ec6d8890916fa0f22484c3d107ae04340968f7f1211) (q (ReplayFast.packedGroup 6 0x15c44cc815f003a1f5c095858707321c2c38888cd11da272c1ad82470eda19148bc855902fe14d437e90689557196c8198ce8954318fc82f47078e161c4447689cb0e0e2fc2545cb230ef92416644801b013a3d742f4890494f705bc0b3802c94d33ebc52ace990a2d0f4653a8a7914ba29dc1e890bc92c3289450d8961143128fe3358a80944f1bf40bf4a0d95122a4485e8a5e93cf279c4474999873204ac3eb899893eb15347f849f394da42f455b49ef958a1ad453649eb8c8a174a4f3d09d17c51c1e1b6870693c705542aa449f89ba127a4ecc6630cba174a4d6c9ad0059274635585008bb30e642ec8bee939f36844e78bc11b3126f646d80b293730eec6ba49b585762fc2382cfbf0e0a3ba24d8d115163126be1fb91c4935b236c7ba47058cc2196c38249ab9d32412c72e49a38b1203c44d1893a8d3f13b434f49a5804a268e277906692ef090c72089a3187625da4d1c34103ca024c877466b86ee19aa4acc15f12b1267e0b989998342076e06381da8dcb19843724997816604824c8c2b5212125de063802c92e3090c134496186321ad44b0495982aa00b24abc4bd17f61bf42098450881f1c04207853892ab09a413685e720c9006e1cc801a92a711dc84782e2929f0794720826d0eae2eda080c5710201252e10283352051252626983ed08a1251e3588728924f0d5483d4917842624ba486c761061116ce18491b483b7033401641d983b2076c2d948398ae204ac36783452376460c1e4410192220ef41ce818919da1e0448687ff06b61afc3658839127e24bc3718101057646341e4490d873a1e043ff8f7b12821afc486430b840a0c2a488c7810ec22f2c84f890d927e1bfc8da49038f022f2a47dc14f1eae004247ac6f9127d23b6330865b0ba5239e33a8cca8fd322141bb87e891bf349418448d986fa3b644b448d387020662465cc9d1e5523163238c06914f0fe428948a391463cc2424c39319151fe60ac89988f4702d4086908685f3072417c45b38f4616ca32bc5951cea195a3ecc7df23351f562698baa8fa70e4c13744ff89fe1012002c0051a6503be00280ee895b001425641c9800a0722008c00500211e9600287a48f2f00143cb45b3800a16ca3d1c0050f451e6e002879a85cb098417247cf8bfa05d411847cb8c461c9a3e2c6b5217d1c6e2b184d30b751bde227861b16cd1bce2d08db28d0302d4822460b97322c9a2e8cbf11a02415415d45b1897a216a2d6c383064d15161028b6d01c23d32060c5810181150e1cd81d0818319d40758eef1d3a332a033c0c1144e06f403345218a8a150c4108b9d059113fe00b84f289570d145f641f387260794157897080cf019c55d85791555019e0f98abb0182019a0f9c0c1144e06dc0f943518486408c255867101c2332a166c7a720ed07ce0608a27141a07cc16687810f0a2af45458aab1c2e2214419802914f60a8c51f82a11f762952166ca0d157e0b3451f8aab09fe385c2648a6910f6327c3ef8e210c8e31a44408fe9021a02d435091c0859b0d4455f41f3941a0304513818b03e60b3455f831315420efc06f86e9095215a4559879310f61f7c7898a6918d624cc30a8f8d164600bc22282af1c6d0b360f98a0d0182289c0c580df059a29541218aab1c2e132443d8c9f0fbe191c44080b509fe29a41c98bd1126513fe5068aab1c2e21ec7108fe90d421f7c44080b518d204342648c9f0c8e0e241938aa10b1a40048438ab2859b0b3429044fd89920ba2166c0c10376289a060c4ff157615ec27f8abb03e6030427e8aab09920b343c28a8b0b5a29544c68aa1226e038422e8793110a20cc43c8243077a1e0455e818521760a443b7820514f606cc1a98377101e29a42708bcf1c8116b606084ff15760b343c2852185422a2a27fc1c109f90b3606081f309fa0d6c32d86610c8e0c4c55087ff0ae206241cd879310f621341668a55077a090c8488d59155624fc4468ccf016a04041e444fd89fa2a2c0f980c1073613fc4cd82a114a913fe28484fd83e603041d983d78f0a3e42166c4fd10f103060608abf059a2aec0e08a0d03862a2c1508a550a421e1c55e8aab074e07cc27f81ab0352018c09f838904a224341eb80e50dd60dd441683c300520c5c86e8a7a8a4307cc50681c315160e9c1508a5509fe0ef482686eb07ad13fe1c487eb1c3a1f7c710882b18d222047f4898907860b1405a86471fde29a21ebc1f304860ef41d381ab01c20a4425581f714f6306c534839303ca39045b288f8859b2afc0f983d714aa0ef412184ff141a06241cc8373054e06fc545837d064e2a840698ba917e604340968a69156642f435a88b9102641fc16644ff83e62afc128890d09fe2a2c1d38cd51c2606ac55580631c2e03941ba887a89ff0f5c52a81f3071a395478544fd9c3a3bbc55543758fbe38841ba43d795560f561d684c907a703ac13d42ad87663e420f9c1f305590f4673a89e886a3194c1c38b8b09922aaa0f9c1bf03e60ab61a88a8a83e70ab451f8785053e07cc52a42ad947e0ab41518a8a855b283451f8abf055a21bc45e88511c2e2aaa1bac005071231a40cc898301fe00e47fd4351854628fa156c1c3157507ce1c88f94834b27bc3c9414b86760f32060c5811555019e0de8a26801f0fe473c400d87e24422004c61b171100160f98849000a26f427f83bf11a6) (ReplayFast.packedGroup 6 0x30ba4efc93f11b905b638a816d1861275e04e914a8a431a8429049b58f2a3bc2382cd35174238ca284c5870f02334a26bc39b02b61c1225dcc4d01c2056c3808b4702db14e43388409097500ce027858d02da2a0c52f8a03150e13142bc859510f6135c01981c489af1f7c7898a89235604347108381186a2a441638e4b18961a842b3851309ae3ac46a4416d8aae013c2c68509009e275c4ef837b14aa05b40ce8a2b0b2a0c7c43d888503a61f7c41983a31e2626d46418a2482db295402789d713be2c9c027859710f622143ef88331e2605b44474b2789ce2fac6264a55809e275c4ef8a6d1432165c4428833005205b452e49df93fe27e45088a0906ee0c7c2bc81d3074628040b6c16d13bd275e0278b27186e30f461a89d70af2165443d88850fbe20cc789866b14aa28924ebc9d7155130f6593858d187615e42ca887b110a20cc0e2866b0fbe3c4c4db8a5594aa29e261dca23156240044db8aa8986f28640ad847c964f27fc4fc8a090af2165444288330cd6280452ac709192229545934c3589ce15a41cd86cd18ca3ba47269062985b14dc299815f1fb52fbe2ac917093bf1c5455e403389ba056c0d1818b0a32379468f8795077e313455e839b17d61c2c38887150a4e1534476902b1b761d9c5f8806b202e22244ef80328dcb0e6c2a684ed0ec61b943b24beb82b616247aa8d8f0a692f5662d8bd18c662e762f6822896cb090c69c495b8f02256a593c1af0a712ace8d6802913fd275e4eb8f12941b2adc7898a10935b3c5c4d649f390f6221441988d893df297c5448a0320022a424f3c3f508a926b64f78ab6934b400456249998b1a2d924cbc9ff0d6228424b0ca8912af299c55b899f144924165018f1314bd223e5448a0b156e00a453c46198b1a013c0e245d986fa0dec50941eb940a2a5c5309001153505360c681ea811b13b44ec40338c3236140bd817d1a0632d407f8033029a023223ec701157907c64fc8a19144a40045164137935a032c016404f83120e642c381b7009e139c2b58137113e223c096855f13ce0f840d0845b016a031c4ac8f690a6a35ec2098e9b02fe26642558f2b062e43841b38e8f03e10bbe1508a4e83e30d6c0ce81f10b2a0bbc43c8e1d02410d6e26484cf15390bbe2ca887b110a2134419847d12d20ddc53141f1943a03361508a16809f013c43383b91de21c542c38c31019a0e640c4858d0f2a2aac0f8867b04863b1c2e988ed1a6d07c60b086170a7106762bd8579144504865258eef150d04766b382ef1b09013e08e8121009e0d6c4b0404f8b1a04745f987d7024215c44cc812b0792031c027895709b6013c4b7835b1b3e27cc5f741218b1a04745f984db019a1e54090819d03e226640098413012a115c22885eb080d07c62ec87110fae06dc2c38399031215342a785350826076c482824321ca24cc0f88271011617c42f390f502fa1162482c1db073203e42fb877d06d202cc61d802c8bef2c8c7c68abe8bb3302c4fa8998833b1f5c09581b70732057c4cc81db0a9e05dc0ba819d0a6224120cec5870ef60da41de85d88243067408ec0cd0b0e163408e812115562584385871118be23b448f8ce9111217dc4cb84db01a609b24cbc5710312283422c89a5012a076c136496192de15c40db85870732302c29b855509da13bc0ed89611566265a090c0cd036e048208ec0cd036e161c1cc81890b1a155c26e81210b2e15c408e8aab10fa1ea450689a5164e1bac385871121e223b40e78ce917d61a8439187250c461862593c0cd036e04842c684dd0aae165c4428833136a25bc4f941cf8486073a506c0d30cca12824f9cd1f0a72378c17a8e991acd26d65388a5d143629fc4cfc3a723590486090857b0b2621ec4428e21106628341d3899f158a46b4537499f93e63c5c61944ab873200b40ed84aa92c30e640ed88db095704a40d0419d97e603345b64121943a258451640cd819a058428b820b164d0336380858d0242033426e84db18162ea40b98b2682431c040db858707320624633812b0fae2fcc255819d02be05d44cc81db0a9a153c29981210822174c12385d912663b6a2ecc0f9133e02cc8c38958824306742ec8120833b0d1409587010a722f5459341218fae057c0ba899903b6455c09040cd8e0203346058b2702aa076c2c38399031205cc0ba8177175206842a685330822067412183bd06e640f467a419d833a1dfc1b48e6d133f40dc134419d936a3e347c440cd87320334090819d02be05544cf419d8aae1c040db85870732062429c8537164e3a6420a84ed09de0aec6f18de51a3e359c5ce82f511522f42090c701036e161c2a6854f033a27d4299815f02aa25647ed88db115203e405940cd8e02161c1cc8015002604a40668121164e06840bb854d0a663a8c75485c10b6a1b9c3a04bef94ea29e41f18a7297a329dc5388a4917a2286a5f5ca8f155e28ac52c8bd181d644025e0cbf118bd2eae2678a84973b1dc45f88efa971316d42dc85b705763bea5b6c58d0f2a2d9626f8bfb1bc92c9e0db87010b0e0e640c489f50a6e15544cc84ed09de076c0d08129005a236c059818101f21dfc1b9828f0a2e414a55ecabd0a7126d67dc89b50cf52afe123826e957b2d1c82582d88cfb32dc65d867d19712aee15c90e09567060407c877f0cf223b4728496f82be05540ed896e86b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ca4c2c161012e2612176c58718621c54176816f176d0bb60f38ff905da3e32187c36d048e0c3c5e8c70f0ba5172e27685ca842b085429a4bb786220c3c15a820b026d254e0f289528eb3161c1e2838d046608c448081e911320594107841b0eb1178e74185e296fb3eac77f4b27837e327459685c1164e183c3068478964f06fc1e2838d1ffe08cc4808f2f01ae09840129104930b024c593440d9ff2032c4ac817f130a3adc0f28901101a10347418c710a712db674c906906212616068813712c208a41308984965b3a5c55e45e38bc62af2593c1791a5a04da2e5c70f0b952bb647586390f0a199a55ecbd10461066e1c681bf02c205fc025819b1e6600940f2813c956713bc46d88a294ab15cc06b8f2f1fa101f62c388991d0601f23acc7590a7927a62ad875893c3404c29949cb83ce08aa4e0c1bb006526ee2da8d30935f156c45149a3879600ca239c24312e211cc7ba81e7202200b244ec3b104860e34737895f113a199a4cbc67f0d0e37a24c2c18d1d4d25d60f28bb71c8125867418f3b0a710d261a4911892bf09bc2f98268929b1a5478c4939a0222762451d02b06e51f4e01681db01651d66276902b17e2174a0b3c16711b60c0a394ca8f140629c45448723939a297a383c38307022bb2265c0c1150d11362268cbd1b4e18cc30884ca8c3316240ad89b88c0303e409b45f78e460bcc39445098ad2180226bc54d130905be0b78167026d0b460998e3283ff0e8c1d28a48809f11a47cb4033809e16340e282d10066090c1c9815b0fae16244dc81ef206207fa23dc09501050b562ab91cc85a31634027803303fe071416883bf189a056c3eb894307260b54385871113b211ec26b8619048e0b3c137826b0196313c51344d78f2a1da458c816c88f71c2c38889d90b1a3134019855709ba2fac6f2854d0f2a1da458c89ca85ab0efc0ad8abd095211ec3ca42d18a1207120ffc58d009e07140ad80330fae162426b84e702663da429a861b03fe0eec4dc8ef5002a004c17386fd13ca05fc28982d1165907fe26b804f0b1a00cc0e28c4d02b616247b484e70a6a186c0ff83930e0e136c7b082d51e6217dc06f470785ce313226bc4d70b1a136c383835b1bca00cc027858d038a056c3eb8589137204bc1dd8ef50726250c1218b990f2a1d6404c91208eb3056c5f58abd0a9a15643b4871111da19144e5470789ae013c2c6803312720b541ad8de485ab07140ad87d70b12250c1c98795077e3134451847b0e161c444768f611e621f4c3ac86d90e0e278416a894c8fa73d848c7854d0a6a104c46d87d288f7056c1c98b4713ea14e460586171f1a00bc23d918e914705ec4af870b0e2223b45e9836d048e27844dd89751145257e0ad87d7168e14e460586171f1a3d8446d8bd29273135c2c6804f038a056c5fd8de516da2af43b4870b0e22377c476867f1bb9249e7ed8c9d04dd135e2c6804f00660d1463381c51286256c3808c4d0ae62d1c26b893f0cee268c0978bec82cb1da40b2488f8dba26ba35dc4e70a6601fc7b44619989a12a406f90551ec227020ffc4e7026607fc1a2815b1eaa35fc6bd817e8a7f14fc2c945218c2214e2284cc4d09af3d8482a8701168e056c23e85391816185c07b88db1f1a029c3e9447b85aa3cda0b6c56d1395059658c8c5e8067013c019816514be280c543838102da2a2470b887910f6387473e87df109a38848d58199021a02d47198a8508ba130426b8a8f1c922a441cd856922220f8423d864714aa2874728812089af2a1c5428a5f021a2a242bc838118ca0c9c548416d9e261f7c35d4165809e16340e285210a12135c0b6816509ce00cc30c8e1710f221ec73e87df1c2a313408680e11c6630bc2048927111e2a9a493c57908ba130425b488f8e0a2a94356896b127229d230cc9b702c9142626b816d02ca013c70b8885106619ac49c8a0089af013c2c681c5009e27fc0b681650066135c536850914de14860b284e7031616242b4855f08b605b462680e1185e3d54204895f06b63a2a284c5790e0a298c4f48885106600a449c8a5c89af013c4ff837b02da15e4019816509ae29bc38284bb864e298a0b6c04f0b1a07140b68aaf009e29940b284e709762ac428484e71eaa24e44af8a77153a0e8c5598eeb0f251426027816509ce00cc5328a0902da2abc45884bb1562062c2c485690abe0e6c1bb8c4d127202bc53b8c2f1eaa0e8c55982a90c36104c3858c85105620b447b88ed016a2044290851089771ab44b58f550e2a29da0b6ca6502ca05b40ce8a23074e0ddc6418cd914ee04fc18c896682db013c5048a6502ca068c26b8c3a82cb00cc02785090af2186425d816502da249c43d88850fbe20cc789896082db013c01985090af2186425d81650b12056c70b887910f6221473e87df10663c4c4478c4d01c205b20b2c3771422282c4cb831f0b26074c43d887d06aa0e9c1d183a510221ea44fc8a0113fa0b24394858b189a30c438a80f1051e075c31081650dfa08b225dc04f0b1a12ec0e24927809e385c28446198c32013c4ff85090af2162425d8a6d02b6164c43c88851cfa20cc0148a5d189a03842bc816d899205b225dc04f0a1215e470b88791cfa132425d450994ca282455490011e262ac43ef882d0cd629dc2848a651e261f7c4168aaf1162249c8d64a5589ce31340708b7d0812) (ReplayFast.packedGroup 6 0x27a618c85908ecf0e6c33085e90ecd272e1cd86611a6d264612183b51321271630b8e990529270622c861108a126fe4c58066895b03fc25649bd8d5a0c7c1d749a383120e640e749978f0e43b24c2c7011ab9255615781e5072625524bfcb3911062b9a36ac6d50e89259e1cd896692c315a4323875712c242924b3c2af17e2252a4b0c3e10a291d861d985451d8913064468a86878b0e4c3c086cf088a1d8432d83c4833b13040ce494b855e0ee4195894a92ab38843ef8ba692971d2c4778713041a3b0a3cbc2490f2d24363508c3291e70db41b182e091d728d44418a0291cb038466f48ad89922bc2453c56922363122451cad700522cc244ec37906ee28c244ccedb1e420a523ecc4ed17fd1f4e19d8ec48f6746645484797876a3c8a3acc8fd14591d4e3cb87b28d0f191c3438cd119d11cde0a6802c8e0f27143ed4387870e0b32372ce7d1c3a061422e84b5081214cc29c84e1027e203c1ac81a88c7318e4235413b8dba04ec6c84215842a14ca321ca09110628ea31cc64306e5180e46d87d28b53139c372459187562d4a2bac3431abd15ce2bb85908aa31a244cb42db85b6313a29ec781121913f61da894a80370d0400d44df8262229a20ec57909f9106e0aa897e881b0ddc38343d38066019a1e8c3b508390cbe1da832e8083178402043c58f0215421d7c37b11e50cc631c8ca6861f0e9c4b342ed872616a2169cbc90ecd09ee0198a38841f1f4400841f18f0222b20d3c5790af62c320cec3ad07a5022663386d30ba501ce234917c809b07d4028804d079100ce019838d00e602247ca419b8b0e30c438a8bcc811300cc039808902c20ccc38a90dc811300cc3c2807303760ec4121819b0112445c0ce818f0ab646a473289590bf601ec29e419d806606ec76480e1037e161c1e3807302960ec4121838d1146073c8788537027e40f40b98fc503e22f0c08e419b806601cc1c6819b0456073a0cdc03300e6052c3c281bf037606741e3835b0b2a21ec710820f0336161c13d80e11d92069c8788be684f700cc039814b0f0a06fc2c683cb037606741e3835b0b2a21ec710820f0336136c2c38f39113a1da48078f69207a04fc301809b1d8229fa0cdc35b006601cc1d88243071a16342b9819b075609ec0708f39113a3b7c13389bf0001099e4518886845700044df91a880fb388403e420f945628643a98a2c8417184429941eb87120b320cdc3d1150105be16b8df682cf29647778aae823b2abc5548a7714122734532407da1261f62039c033071a01cc1a3857480e700cc62c807d00e6261403e8073023a00ca039c073013a01f4039803302ce0f141e58e83071a161c5c288990eb2083c317821b033630ea0b3c07d00e600cc1c683cb078a3d7c114823103d2079431589e9078a0f2c1c685870f0a059423c8abf1f1a23ac596840c80e701f40198073130a047619883af05d901ce08e807300660f144d1811d1d0601f41e385870f0a2ef45c288990eb2083c10d863311ca30dc05a8b2d01a607c40f5857b0b2621ec0b784d102cd05be3ef904111a629ba0b3c9ff142634fc505411d80fa00cc08e8331130a08a411881e903ce356c0b78310823b00cc03e89a3023a0f141c6858702ce16d462d87110456272c23c81e50c2e106c0498ab305a5059e1e3838d02ce08ac31986631ff209ac1b68c4a82cf161c1e2838d03d207940b289e9185a11e208ec033078a268c2c38231078e2f5203ec9c101f2059c019838d00fa047410682190415059e019838d00fa04741068167041730bc0cdcbc50cf5059e105820d071a0cc41d781e903ce023c0b3830f187a0dcc2e982b5005a11a405982671906066a119ca191e2627e208ec03300fa0cc438a8161062101f64e080f900fa0474039c07302ea258208ec07d013a01f44d1858d09be2fec11981750239178e758873704d5047629c876904fe347c08e8a4884672fec2c684df00ea41a47ed81750bc501f6119807d1d06163426d8033071a115c309821b1d2e06fc64e878512a901f611989a3006608c4315822903ca079c0f4838d078a27a403e82d38b0e14cc29a8c5f02be2c9416948eb979e2afa169c105178101f601989a3046616340df82290826023c11883c50c5607a41c685870f0a01f455f8aed08f205fc3858c5f05a62fc203ec22903d208c431581e513d2079c7af807d14a9178e13f8d851bc6347c1798a4884670d6c2c684db1382178c4de8e83134600cc62e823318c623ac0f48b2704d9318e20190b5139d26f65498a4d152a030450f45e3934600cc118822903d2356c0f38c5d0bc62c9c29c815502be25647d489bc98bb0f1c019427f84fe33e2629c56707ee143a625c17502f2024c8708136978b091c5e24c3d875e3b1a61dc16508f102261c683b11e72022412190a104863964103893f202204da29ec5870ed214f23adc75b0cb6419a5e6c28f062126fe32389be83f305840fc424f979a093a324c4e70c9130de2f38f1c8c1f10443078538986b152c7b94abf9f1a2afa617c58718612f4e60391c4976f11dc7204aed871a1044298847915da2afe55f867a80e301c403a908a965b0344065895902fe23dc13084130bc509862c3908a80fb139c2c3807d046208a431781e504c20dcc81c860321163da47c790d90a25180e2738173020a144c7c785328467004c0f38b2d0c06)) (q (ReplayFast.packedGroup 6 0x3a342ab84dd08ca3184283416798121acc0b383d51551059e1c4857b21fe0b340b346b3875a1acc5cb44c58af63bbc26287b0911f139c2c3888f18be2f5423c41eb8f4e0c9c22483c71442161c1ee81bf12fe00cc51685571446165c0f5887b09ce159c71089750d2125fe2c383dd037e00cc1688a2d144607ae2bc829f16062b1c0f58afe92ab155c17442159d06085242cc3890af62e5c8a8859310b212b2376ca35070e2a22359c0eb15611a8e1d6857b172e164c8a880eb10f62ba45bf89b30fbe2d142564691958e1f6c567438f950a0e3c54844e5916622f470e87ad03521acc63442ab8d46139437682ab0d210dd61d6857b22a22e5c2c9806301c621ec710886f06e906561508326817b02f408b819491f725fc5bb483985420a7c57b474f8992288a2d2c37b074e15ec2c9874f2202074c8a8887b01d2039418e87df11f60662193ca4700fb0c9c03e84718f121692193c07d08e21124570832714960f4c1d39151027e05243fd8a4881430eac2bd859322a22e5c43d81450fbe0dd40508880864f2c1c1be834500662c2c2bb85d7064e21ec5848bf517e62b22097c12f02fd1d3e1d3857b10f221ec70e87df1c2606ac70a8c7b022e0444077447188923b34570807d1072296a03ec4710e9e25540df83d30bae21ec19e838b00fa27f24aac47112aa28ba35ec5930d7a21ea3a7c47108921d3a256c063095a065a31bc10d0c6d2b7e05083748e9f16340e2874f142d1e9e1e98ae08e9f15ec2c9887b1c4204ac1ca874d15be0cb485986a118661d3c3d3865117e62d7256fc57b0b2621ec71087db10f238745178bf307a6262c5aa8c3916b111c62388a5b12970cf42cf41cd8072073247dc197007223ea238c4491842285c52d80671496252c52c806708e22b842c78adf055e0cb45298a4f099e2f3a238c0d900ce11c40a48a489297296458e8ae10626369456f832d12952b7e56f8b2714912b7e57188d115bd036619682af072e062409583c91a2a0b7435c80a901b12c765f98ae08f4f2d843d387db1639255620e8a508d3b17047804449889225540dd8a5e85771a7415d45d183162d5c12385d09647107453249538012343c5a34449837630ec4aa84488b1f3bdc09983930682254a224cc3100ce30f438c8577072616340db8b230f2a280c54384c90b1e21ec3ef8448987b2a3c6188067068a06dc1e2857714062a1c54884c90b1e2fd443d4c3b83762b82618c1bb184300cc5704c1d83da45a2462c881131202d44624c09853e27ea591c3bf0316037c2548b230c2a091c3054bff94261f6c4fd4bd58cf6185c29948ad899e22b24b3c4cf236e00a238fce0b1b2a1c7c6fd4245848a3dd24aac2a1148e0a845ff818b14b225541df81b713fa2f541e985d7110a20cc0148967149125561508bff14b2296c604803300ce06dc4fe85d710f622144aa883300522922604c2a117fe296452d837d145e29440db857913fa23f41668a4f14a6307403385d710f61f7c7108c08983b3134273870517d530263b990c097ff2ffc5ea82a1078a291a5ffcbff0542291a5ffc34517aa0f4c1c981b717ce0a844fe807d17f721ec2eb4be78542296a5f0c4c915612f561e08ae0878b0efc1e24bcf83ca0e4c16e874b021a1a842b94bcd821a2ea25e4c3ad21292f1649582929303159c4c04bc382a63fb25e0c64717c12ede072806306e92ece1cf837296bf469465a49df80a6100a373cfb9177e1b9a4eec17b2086009a4e2c6610dae33a24a0c9c51d450ad615a81252131221e2738886927b1da48c5893e92530abc6a182df021a1a8449e42fd82920bf44c547798ef22d7c32c865f0d8a24fc66748dd93822352109c56d065a084c8c78ba707a1084e1cb83bd0db2084a3d7cc3f0f5e2e123bcc98f16be2ecc36b8679199d1b363c08f7b0b7a1b347b1836106be3b7432c83090ba61de4306873c82db05b432c865f13be317c36389dc82db15b48c7898f02da1b6433c88dc91f7044447d42138d8e1afc49f8ec30496084c477476f977215b433b8679119a24fc4b288d509d23cb43b783070a2a0dbc0d846bf8ada233412589288b670ef43c08f7b0b6625041b086bf127e092c2e946bf8f021afc76e45b38b7e19e42d94ba78cb2197c4944ba1877a161c5d0877f0cf219dc0b688ef0cbe27744ef4ba1873a15c43858711119a277c125865f02d901361ce8571219e0132576c45d15d914f63c0853c970b0e047b34b53870241b43588e6a967341b484b8c3e96630c648134b2d87724122488c53913ea2ebc3b248a781d6239a030c43700c21e6c60e4123824604bc01647538dc61c0c19c86d10e7d1b961a68e668d6704fc623453d877a24442a590e50ef619dc29e46a799a61c0c37183390a96240c30687428ce7139c45342f78b0e130c76d86710dc908fe1c486b51e26395c3f841c987121d1c154810f0d4e0b1435987a105ee08fc0e4464b98be277231bc1e506822eda224c341089112e60a287530971117e22f86730c9608fc31b4b27863a16424a5c94b055e091c610420f89c622420e6c20f023d072e0e581cd1041208e2be8822961b30fc84b906e93a3138c4e8486389c6218c83b4af183de00b2576c57d21d52b9e1cb81d0957f158428849758712302223bc1e51c8225d45d084769567195405f888320d622da224c94f0892254a52ac9290efd) (ReplayFast.packedGroup 6 0x24ba064c57b071d02863eb812b072a27542b781a10192033c4ac80a081b30364151816c81b305b41d380ef0af603642c9915110f6388409f8067068205241858b3716660f9459a40d982da03bc03180d904f7019c1d39151029228ca0b6c16d01de018c0df806701b2084e2bd86d281b3084c06c40ef81de0a8c07783c10b0e219c1de857b00c6163413d87950b2643dc3bd887b10fa19dc3758e210f52317c15286a1069f0d040f690f4854b30cc5a88b37063a1c9213dc0ef00c604ac5d08867146615ec2c9887d0f5221ec42683c9016a290c13d831d0d0e22dc51d40ef82da03bc031812b079206fc5d080b50af6164c43d884d150a1954260416d8af6018c0df828881df018c05ec1bf14690286049817e80c7018c09784b1158e2bfc0508445160603bc57b80bd1602175c43c888510ca20cc014874115e902f6097886702da2bd44b38afa80c70284222857b0962018c56c8593110a20cc43c8865102e39f470e80a115ba03bc5698e13027e0d0405e8adb0d320f6456840bda20203841d3857b030a219c2c3816d15a22b540d9831d099e0d4c1a788990ce2228c22e8841096a1384204853480c70284222857b0b262214419887b0fbe02841cb806306f6440470a896901c2043418b80bd055e31dc6458d4319321b1c30540bd910a20cc43c8e1d096202f4519802913162d3a05ec4b104ea0f0428c85a480c715ec2c9887910ca12c405080ef167e2d0c0318b4111a21d045974063814205b42588b3b10ce2cbc1d591510af6164c43c8e1d035621ec3ef8b3f04ea050403180bd12c62cf4072879b10160a92258c2a30962028425cc12f01de2872258c2a3014203bc25c8aeb014211142bd859310f61f7c25844b98546028425c8522888b0ef43c083450d9e23042d984450a961df47de87448a4703bc54444b9814215ec88383bd2322220c08684b10f020d1436788c10b6611145d882e30a962a142f987c6896303bc4758a8f02da084c033843991a229c2077c7850fa5028607780a1083b04bc50a40a181de27ec20e80ef01420e9c1c487470af606142c9910122a221ec03187df0a822b7c0cc40a1883a0e242bd80ef0b2621ec3ef8e21032e392c08686a1119e28d405085df1465107652280ef825e03bc20e80ef025e28b2088c9bf150103be2bd859310f638845ff86bd0af6164c43d87df10f2219470e82752342464444180b5017602dc0868ab912462a9c08882a315220e2c19e8b59158a1d8454083ab0a4645445cb8067027e03bc25c80e10fae13243d88439144e2a6a21cc87b0fbe21fc44b884b0c4610e43b984b08e830cb41ec4089868a319c38088a90cf219dc49f80891c761d0235ec57b0d79107620e8a2292ff107450449179552107455c457995fe2b1c5828b03071215e416643d9855e0f441ec85fc8b4b28d44fd8a3d1486233c2d24835897a0d6c42d85568f2f2c3c57b838716251bb67f491a3158d1b4e2c988791c3a35c234cc3ab22a918660a4830e82470abc63b82d50245182e49f83bd011e245c14a42d5831e1e5a144ca8f0dda2a42097c3bb025e0d140ea828901e203cc09182e311e60b5411287410e8a1da410c829285ab04bc1a28c03051307541a283bb05b205cc17188f318460a5c148867704360c243a041d58d861b4a097c1b7025e2da40be81bb0b1a300407881d502460e5c04e80970aae137430c8bd513860a2458382e1168e20d46ee867f1bbd075609781d5012e18620eac12f16d203c4091858d037621740be8c13012e2e444a8893b17aa3bf473d871711e63062097c1b705aa0d041cb8bf3025e300c16c817303aa2d1c33c867711de2b8c17182b31639075616c8173072e2e4471b81d50c1607ec4bf88ee8c17055c0a883bb031625445d282490c1507561cb858b0776316c0ea8ae285ab0d042c681bb10ba2fcc0978b9118060b640b982d50f2a037c49f86c90d3207ec4798fc52326254406d80b285ab300c16c817302ae163442e8bf3025e2e441dd8e7b03f60b8c47989510f2a037c68789c90b1a0b5422a8457206e12443d84c0381e203cc091914a97e70abc0ac832d18ee0b648a580f102452f1649f8bc4825f056c09786198fae18625eacc0312a200b40499122979f175c2718fd491d723ac5424ac9813a2b221ecc13f07b12dbe20e82a316dd2dde2688a9a8af315e457e44798cf21c4423c4b61893209c25aec651116d1cae772887a8da71b4c39544458f021112395c72b127e037a5acc7890fa52d562158dc8925f1b0c49749b38a9a42aa144c3bb031603c40798289134d1cae36986c30e5626ca58ec1ed127d2c2e68f851d1b7524ae1b68c1d125511ee103847a9613163421084d1239918ae315862f0ba52c1e1dd818b01be12a414486790c1528be71087df145e2ffa574c36d056624fc1494ae38776062c7c288ef05c12b26104862b046128be44091a1148926ce49f8b4692ff082471147d387161f4a447c07f12a51ec61248f748f4f139c74046438292349a1eec7851ded059e033832702ce0f740ce857b0c861e9a359c46d06461f7c7108bff110626245224643837e00cc3c9887b0fbe190a1eec327089200cc14f8a1483d7284c1ee8a0a82cf07ac193816707aa2a720b3c7a703d606fc0b3832687bb27ec1c38a1082cf161c1ee83c7006616340b384e70ace04cc1688511111e))) (q (q (ReplayFast.packedGroup 6 0x9ee5418a610cd629ca104c44d1ab6273a0b3c20915c22d1c16c80e701e603c447b816684132d1c073817302ce2b82100c5670abe119c4c041678cf219dc3b788d506c2144c79683f7127d03de0b381cd09ce16240ad853517d601ec07b8d3508ce029c590904482cf139c2c4815b0a6a0eec77a8beb00f603c40b341cd89ce16240ad85351ed2186c0c58d1708ca235469a91c517d606c464b835f060d065e2bb8aa704022a920b6c57713fe28441008a128133159c00a801302620fe44c0817f0ab2011404c849e82cf23dc70f4143869a1d0a097c25b1b0d039e0db80e7032e05b4073c063025e06ec62680e70286059c0cd81cd04122a3a0e6c1bb189a018c0e68a8e8287039c0978c4d00c6050c22482091e261f7c416819b04f629620cdcf130fbe21ec0cd427b874a0a748d68a428287039c0978c4d00c607340a1419b8a7e22420a1c37b02b6050c78987e10fbe204c416866b03360f0c1aa8b85042629fa0cdc317063e066c53f41cd837633741cf81cc84271c54075420982b606ec1df895b0e02353c23e839f1eaa02b43738d13135d07361df87f911521c0405689af1ea904be03180670bae21ec3ef812f03762412097c0670bae21ec3ef806323663c4c097419783762a220b6c2a31479059e0dd806314bd050e031812f854628c2075c33521b9039e0dd91b31405038e05f82a906362d4a06cc4c914c902f6537886f14610286154831b0f5d01f62648a3a80c70af403180bd0142112441c807c81430af4031812f057a018c03e83ad014203643fd813f22a1036615e806300fa059c05e83ad22a205241508b2e817b11c4050c2bd00c6112405080e3057a018c0b38449017a02842eb887b1c421a4415e8063089202f4050816704120af40318449017a02840b38b05158e175c43d8e210dda1a8405080bd057a018c2248b0502ce2c0c2eb887b1c42262432383890fbe066405a887f10960364099893515f6257473c8af907c21344311843708162bf2071c1bf228d02f615e80a100c6112403e816d1071028610980a1057a018c03e83ad01b2059c2bb859322a221ec0a48e21017a0e54071829d152229c461491a281c728cc51a8a45121a402205ec2bd00c6059c2bb859310f61f7c03e83ad22a2050c43c8b9701ce038c07582130142036427a827b075a0af456b8b45017a065c0cc8979039909ee14e86a284270af403181670aee164c43d8e2100fa0eb45cb80eb071603640df80a109ea084c80486a104f6468c558427b948a27ec467885884270eb48a881491502084c471885882db0f7406cc2bd00c6059c2bb8449054a09ec06c913902d9036615e80630892059c2bb80d9054a09ec0df8acb159a2b1c1c38ace854b252c13d82bd00c611248a3427b857a018c03e827b075a2e5c0758a3b053a2a1a13dc2bd00c601f406c81bf049f0eb45cb80eb1411084e1d69151029228020b6c797162904be14f807c81b3064415e806302ce15dc22480a101b204bc1c28a2b144a0b34516412f857a018c224857881b3028415e806302ce15dc03e83ad01b20abc196812f0bae454443d813f0fbe464414e810d05120e2c127412f8bae21ec51e8a4321c6291206cc3ad0bae454443d81491c422a0453c907514fd028603180a115c20cb42cf40a1857a018c0b3807d01420a7c15e806308922852050c3ad22aa2e5c0758a7680c704bc03180a101b205b2031c063078204bc7674063814204bc031816d943a04e60df89f880c7018c050812f0272019c0b682098bae28b4678887a82db028420e4139814212e2031c0630a12028409782131439032645988bd1c3a1eb40d480bd9c3a1d1c0c281ab039612b2050c16d041204e406482a300c605b41048139019215ec05e88b3054a0d045f180a10d4230cc3c98b4c819306fc51a80c9054904e643c80bd054621e405e8e1d041202240df816d0192019c4c58b6f16e103260df83410142032205ece1d00c6082404480bd1c2604fc13d81390ad60d0409984e7014205fc04e9194817b02f410442a58bae019a104c2091229084e109830b0cd90826097858d115e21e470e83410af604bc2c68209054a0712104c20910f2387443d834102da15ec0318133065e0eac4c581a900ce04fc273858702fe14dc29a809d01261c44751432f9c420cbc4378a80865f1f6c572420990f238741a0857b041228d4152c38b0ec10826152816d00c604bc51a83bd10f6388443c8e1d06820e2c185806713162cdc5688fe90c4a262435082b30c8e30ac4c781ed0ba60824574430b8266139c2c382131d1a0b86323800103610a9643c8e1d068215ec51a838b0ec205b451a866d10f23874031812f042609ee033898b1465084e1a08133071611e4109827b18560b848c981ed056624fc4f5427b877a1b74364893f0ba60a4c8398645040e3a92109c92b0d9223ca0b6c063068217fc36d813311e605b41a7813906ce3bdc097893d0bf505b6031857b025e16340b688af042505b60b685948427018c28480670fee21e470e898b07ba29c20b6c135182e155a09ac35b0b2902261a08395055e3c9416a8c77026a00b2031c063011204bc06cc2a31429018e0448063025e06fc50e408982da0a8c03180d902da03bc13d806301b204ac044416d80c6036409581bf0112019c10980ef877a0d14095839503120abc1978c8b1932) (ReplayFast.packedGroup 6 0x6fc0238063017a02942bd8213042207aa109ca6f070e29b205ec0a5008e0134031825d06fe1e241098a130d6a194c05e425d964629ba052c0630016011c51689f920022862023c04d037e011c052804d072208cc1a387851d8a46e2119cf130fbe21ec48a40a5809a0e443c2829f068e3b141934047808e002c03180a4808f011c02681bf009a018c0058233069609741bf878f0722084c7c591b884bb15ec3c789ff034a298c00c82398c4e1bfc3a1423384661f7c43d8e171445011e02681bf0472011c005806304ba0e14144857b042629b41668a6e8513084450c425d801627e42bd81ea8473026c031800b140a287c53083850427046403e409b81360132052ca191456066c4fc409b8f0a2c22023c04d037e01341e380470136019c15a85d710f61f7c7898a12808f01343c78391133215b43b180190696018c1a486290c3a011a04dc04d01360f1c052414784ba14b2096cdab1a0a13ec6fe40bd9c1243cc70040a580c6019c2eb887b1c4202f44ff409b809a0e443c78f7d07620a7c193407d8af61cac2c9404d814a084c14a804d025a01f40058a1d0af6164c43d8e210f660f2405a857b0b2621ec42686550511013602681470b1a084c1858063052a08e4109807d028e002c5478a1d0af6164c43d884d14be2a2432a809b016a0a2645b8a8681371ac4474857b0b2621ec42f88791c3a161c1e4810d02e61404270853702422a1c38a809b14e108e603e814700160aac144807d1512002c03e814704260a5454782ab0b2621ec426806700c6297c358865504721302185c66d0f2a1954700414780fa28d403e804d0016084c0a38bab034e195a0a3c14700fa2a42155c5770af62c4211dc17b079108e605a83c9151204345e784750ae5084e03e804d150907660318a30828f0a540808ae08237002c50a41138aee335a075c5770f25033e1ce85bc809b0134052c07d14690136005807d009a245450e404d80fa21e470e800b143a21ec71087db15220c2c5478295009a1714544841b00c623a452f8587150e048404d821314e1026e26486b106fe15ec43e87a910f6204443c8e1d10a20eac18d809b055606ac8138725028a050407286eb0dde3b6c0ec8671047619342308824809b019c43d8e2110f2387403e82950016018c50e8a5f0fb6262c5488a71009a0e74052812d1772054c1e480cf15c2057435f80ea814b21e470e887b1c421f6c548830b151e019c42f8a8913b604341e480b510f6217c4ed811302361ac45e788e910fa1ea4442846d0b1a2a1c2648147062a02943d2834f107a12544398d48814b039411c846301490d3e3d2883d07ce21cc3278d4c862b108431184dd21aa251a185c5b3024101f618582a3001628542bd807c86170a8c0058a15074e018c518889d10f2221470e88331c2619ac8d683c3027e28cc52183170e060c441028ae080fb01f42ca42ff89922aba15ac4930bad02b672280ac84f7314c7a38fc4840312f410084c904f50a963ac8a2085372474581415382a60ad214ac00b1d9909ee42d8b7e84972ae44de8ab68423066c4d2420985520d744c5420189a213245bc414781d2051c8b54167867205740bf4135831e0802082c3190c3103de1de8edb05361bac0fb8c1a81cf0ee418a40ad867208441da8bc30059002e0dd8ae1036e002a04cc2950da22d1a005c58d0016026426d835b0cda0c8c6ee40998016036c2c580e70316018c2c6856909b60d6c056809901ee0fd40b3813501e2041449d81af01be2d1c5f482b509d60ae42af851108d61f0c2df876b203e3d0209ac58b02ce0efc6268c0105b2223c4a884570492316c059919308d2235207bc0e701ee04d42738bea826b039c00585690132163426d835b015a03dc0828b4701e603c447b8953026a012449d84031e4a2e4209ac0f72296019c005833506b615dc09a88851066018c13d41058b16062c550855f09d613a449d83fd127d03de005835b00c6313416c806702b2223c2bb8135110a20cc13d40998016163426d80e70ad2026407b80f101e623dc324850f069e442207bcc4d054a0b6204cc0e70016163426d835b013203c407988f70a261b5c362893f168e037c6ad806301ce144c3e18f408133039c005858d09b60d6c0568c4d18020b64033815902e6223c2bb8513026a1b5c362887b127e1f7c04c8b46815b1e046f240999722082471688fa801706ec07381b700c6163400589b701ee3132005cae100c6002c073858d049600241cf83bf0b16062c08282d901e203cc47b830b052a1e541808f471642037c7468b91015a0cbc27582ff01323d2214ac6d10b99092e2b3858b168e217436884df02ce144c28883f709d224fa0b3c12502e626e2005cae102ce00241df858b01ce002c16c80f101e623dc18586d70d8a24fc12588d518b60a541f68e1f08aa0d3e27586fc852b162c073800b05b203cc07888f706161b5c362893f04962354031816701be1f0c2c684dd052a0fe449d8be906da306214acbef1d19002e0b3858b0316039c2b3800b02b22e4471b815702a208042ac8b810c3a13a449f81af05290cbe6038e8c8617159c288851309d60c1e1fc89b8820b159c0c5815702a204141008f8506e6156412488f712a20fe428982eb1b26411424e804522050a960ab8175221109ee152858d09ba36ec205827a854b2a1c532866b14ed)) (q (ReplayFast.packedGroup 6 0x162c2eb887b034a1f7c71083a3235606643aa8e4b05d2043405a86470d4205640a983071cf105b615a891d02d9065e0cb81b70339084e3358a7e833b003c004800b0066019c48e8577142229641d281a50b25065e004800b0066019c15a891d032e2adc44f819c832f003c004800b0066065c033419d923a28ac5528a59033a2aba0cbc2b5123a28ac508816d9236084a007c009026a002c0198067123a2a3a004c00b158a0bb417c81350066163442e80090dd6019c0b6831f06ee175c089887d07461ea484487270c42003c6b9858b1502065c55c8ab102b23e740a9845d137203840788e8b08162a6c37e89e6801f0bb417c824302da0c7c09a803300ce175c60c858d10ba1bac43e87a90e4a1a84844887b0fbe0ddc08983a3036e162c5098a81157246ac0cc815902a61c3408680b51372276400742f98066019c0b683770272296a176cac502da00cc033837702260e9c163416d952204d600581350766052c1eb800b071a40b409a82ed001603640198067071a29bc2cb887b037e39540b642ed837604d417683910f0a3e52176c2f905da002a17ed023040a021217cc2f900160e3409a902d07a615dc2c988791c3a262c174833300310be6005838d205a0f4c163800b026a310c0bb838d1eda40b41e98d2902920ba653f891d15010b361e9800a826b04d43c283b31f22002a127c58b0ba104d60dd813483930ea40e44135837e002c16681350066019c193891d071a40b452c413580160b3409a824f13f104d601980670aee0ba43a7859510f60bb409a8a1885db00cc03386f5058d0ba61ea88ff06e90b3652d8ab107aa28b2163ca2d123a28aa14ac295140d0afe2b59126857719dc36888df0e7d0a9614f8a5a84130614104429b89363dd214cca5914a6083c4fe4295954a083c54f428985520eac17e42798e021d0a0f8c65f0cb2317a03ec29906ce01f41af870103e224444fa86cb0ec5097645987c484b30d848cf4245914e3a745e442398a8e12d2119c58b01be2cb43ca4213874e175c4f9885882cf054c0b38eb883d70d145fa41d990f622140d287df10663c4c3358b74834b0e0443d89c7110904e61d28112826b0cf45fa4123865a0bb208dc747074e15ec0c28377226e165413c887b110a1e84710883318660afc4b440ed826a2602062c32d0245030e1bb8b30817b16e432540a5831a264204dc18b16c901f637d87d880c3042415d404d81960912023c3a905f100661de85448007031400180c28017002c023804d037e076450a857b00321e4c359887a8033011c51c80a50af6026c03e80610032159c0238a45146e216c1f684bd0b2a21ec3ef8e210349029600580471429026e02680190ace026c46180668137013400c807d00c2002c02380630bae21ec3ef809b00fa01840268019008e018c5188a37070202f204dc56715e62be48d580ed07da0434695407d80c200642b3800b008e029403e809b00ce139c08d857b0b2621ec4ba8a448237018c5798b0515fa3544581407d80c20294005804700c6026c08d85d710fe212c43d8e210fbe1084031858d09a21374522838904ee220432380b509422eb41f082c700f9046e579829b1609029602680a5009a0d2c00c80610016011c2eb887b0fbe42c4210856700c6163426884dd1b0a046c522838904ee22044ba8647016a42aa08dcaf31db22c1203ecb291656102c4ca4061808e01340df89fa808f01340df80470af604e4030807d070a0d6c2ca832310f638843598755154d01f6030804d0b1a136c1ad87851bc901860f5806100320fb4023813900fa15ec02681bf00c6046c5f0859510f61f7c5179191016a04341978b2112b907ae0238139070a0064030804d017b03b42a980bd1c3d04e609c804d037e25fa09cc04d037e284c02681bf0f0a04e42c688ad180904e602680190ad21e1486f865917ca013403081bf053e27f41a38ac880fb011c03e801900c215ec08d8138834b23144ba41398032013485883c700ce01843c4804700fa06fc55888951c2e2a9c43c887b07da38743ef8a2f1316464405a8a81021a2e8c371911d065d046e17484bd10b60d6a03ec04d003206fc858897f1425018600c806103d6011c026857b034a2a4c03e8955153501f62b388c30f0a2a5403383d50d3229343bc8a7280c3046c023857b03d60e140268019037e018c2c6813903b2248c5378ac5034a2ddc31183b3154e165403e856710f221ec43f810d022a043c70e8a2f1096225c05a80b7068e01841f08dbd0c8e2c8434685151cfe0a7c33884e10aa6019c52d850b1dce151454041d983b20132030c061087504e609c804c83d701340df8a05023607aa108d1771a9107ae02681bf142607661a3859e82731e24584411b808e15ec12c40bd821a01f2023c0190016011c05e811b027215dc0338a2d0e0a0a9209cca2d054a16c4174411b801604e402640bd808e002c50f800b09a21c1c5164047809a0e443c2800b1f2a0a7c50b4019803228f405e80470032076411989fa808f046c00cc04d037e018c005804d008e00645128a0b0af6069454f8917156e299c1c8856d0f0a230c03387991eda29e200cc04d037e006205ec1bf009900660238917009a011c0058a250032282a052c3c700cd00662bd81a5153e00643c7834b014a08e454b40a58af6069454f85b314a613145544047809a) (q (ReplayFast.packedGroup 6 0x24ec0268950819f033c53683610366423452e411b81320b1a075c0eb07a502660058099000606dc50c4099801e090c1e98099008e000c07580d914de0df44ce827681d7011c2bb8003015a0df425d40ad8132000c53740998016003c0238099015a000c1cd8665019f090c1e989ff0bae21ec3ef8e1b18f502b60078099131a002a04cc047001e002c04c8003001614f40ce80670aee298c53689ff0f262214419802914ba0cd41834099800606dc50c800f033a019c2bb800314c61e4c43c8e1d1cfa067403385770006262c5328a6306a22972023c1350006297a007c00f00060652007c003089204d450e813505d1000e02380ad0006033c3fc800f057a002c087837707a615dc2c680eb056a16b408d8099106a2e2c2ca864710f606943ef83a32356234c3d18a748237175c89781d881d7000c3fc800b07a615dc5f08595110a20cc51f40cf801e0ddc00583d30aee000c2c680eb056a16b4089883517160a842ca8647149e21ec0d280cf0ace1f7c71081ff12ea4104381815906720c4446285050432059a089c2a114a503ae15e80030016043c5f3400f800603ac3fc800f141228043f48e1681d7003c05cc2a113f902b609a800b008e003c00182bd021e044c08d840d0172002c1e985770b1a03ac2b38201171602b42ca40eb80160f4c2bb80ea8173002c05c83d2823704d40078a02822704d415e800300162a44087c3bf0f0231041cd853d09521be412740cf809a029c84140ad90f6191c3ef897511a615643404047858e003e0db800b008e003c019889f00ce15dc06780ad06b6165444288330cd6046c89b80e10b5a29d466f8a4e819f011c01980670aee000c0678120815b16b45104047833a019c023800b056a043c5d48129144a003c15a85770006044c66a870315523bbc4d08a5301c202b2023c00b0006019c08780470aee04860078a2d17c20a840908a5a82270ad42bb8377020a29e2087c00b0aee003c0898139056a043a09cc35b17ce15dc51681218b2a2214419866b226e239454041138aee003c1bb80030f0204041508a17020a1a9c524410f8b5a2a7a007c1b7033a04d4155800f0006033c005889f01d72a442d68a84801f067409a8003001e019c05cca91056a2a22007c00f008f2e3c005400f826a069c0808bab0b2a21e470e800e8013119462f40038016002405c810f01d6162c023866507362ee472686c500062abc1508e1714b222144c7893f1066080c109410f821e002c00183d3141a1f7c5fd410f836e02e608780470172002c004839b1c9a2ee436283d30aee0ddc0018a2b020a29fc1508a59127e408a023c003008d02e6001804700160674033857706ee000c5158aa5020a0a843c98a7f14b221e473e80b8821f04d476680eb0006002416682ff001639345d486a1021a15cc55b40eb833a019c2bb80030bae21e44428e7d1066011c150866b14b2002c53f80b9955e0d445524047826a2a3a001c0eb0242000c00480470172002c72686a107a619941cd831f06ee04e408985d706aa21ec43e87df10221ea416582c90e4a04340eb86eb04da2d1c05a876f18f627f205cc00b001204840ce80670aee011c18f837701d6000c2c685d70272044c43c887b07461f7c426835b021e15a41ad86e90736062c15e81cf0172280453b8a7500c246ac469810d016a258472840b9848630641cd83bf03163e740528ec701e602e2087c4db1cfa0d641ab8a4f03fe294422e8f9d02b20cd440780e11a32146c25b40478242002402380eb026a1634501800b07a619942bb81970bae292c43c887b1cfa1f7c8d588d3021a02d48228a87065e116c264867507da12d42058a82817323b42e14047826a067403380eb0242000c0048a850bae002c43c887b10fa39f43ef884d0f5202e453886f106361c943578046817315dc09a8f9d02da038454388e71495011e09a8a851406234c05c91ab021e04540868e7d0ad21ba41cd84cf033a019c0c582bd008e292c0e78a8702da29c403086f112c20b4a0b6c135150e15dc1a84047902e39f42bb813508be011c5388f9d01c2239c543404785521bc402386a50e49048616685d710f221ec442881110660484075800b235a0e941aa831f06ee00241cd816d0cca393435082c903ae09ac121829882db39f48d683a5053215dc14a866b02da066c554835114f105b650083511411048607582cd026a0af42eb887b0fbe05b2075c1b7000700241638121063e03ac005846d032209444c680d3175208ec0bc80f919b632a467980030f6e021a075c009058e074c0ce806702420c7c1ce82f914420afc07580b510f621f442687a90d0e223451142f9933e20c4428835b0b2d074e005819d00ce048400482c70aee0c7c1bb85d703a621f41d083a707461ea45108a251436133c35890890ae61bac08682f907910bb649f85fa82430bb4090430793960bf217cc3351786076c0ae90fc824304d40ce806705562a142eb88791cfa387409a800b143a1a64538812106a22a1a176c2c7001204d450e800b131a0ba652583d5150d0b1e09a8ecc833b00cc00541978012002c3328e4d131e1e7c46a416d920a2a22007c1211439002600580090066019c48e82b5001e05b444f8ab6801f003c00580090066019c48e816d8aee16b4552400f801e065c004800b0066019c15a891d0706284455b816d058e) (ReplayFast.packedGroup 6 0x91c545904c853b105c84086171ab90a662b28bfc852b400c16c8fc700fe3f6c5a3427786861d0a06fc78701bd093e0de8a14841b05b4437820c848b03146a1420d837e06da0b4c5e90dbd03962da8168800f001c047837106ca00043238992818f05b432881e681130a84090401b834e03ac00d831d0401006e07282af041a006c04480c6841b03ac1578317036e250c0e283b7088e304c1068121053a073c1c981e50e962fc46a186a111de04345ec816c847715447a086850d163832117c581035108b663487e7117e24d210ac44b00921012109c3b9127e434a101c4e70aca160c64a8c490ce6157c31d88d718be25940dc86171fc9000e00189128403000c53e41e780062a8a0edc003156907660018a2883ab000c5bd41d3800629aa0e7c003148106de0018a0e835b000c55641a780062b0209ac0031531029689f901680470cd410281ad2046008c58d8c370109008e0d684d92046073c0b781b7186e100c0d08361040a0ed43068633061a1cc466f872d066e02940b1904b07320e341218e4100ce07148e48023153e069c5318135140d073e0d6902303420d8410283350f9d06de81181ad03ce09b41028fd90bce025c11641ad801e06b41b08cdf211a232a0d6d02319be081412180a7193a403c7988ff50b86079c7ec85e704590686121907d1ca1067629a8fdf0a6d00ce38a80328323160412241898e22309a0b7c5e71fb105763c3815d02cf0ef4826415d91ea439a0acc003151a29f418c8a6a801f003c00d82b112ed053e5db81a8826b1ad44bd412b8de221c2094c3ed16b61d5c286411b8ed201cc62f4101820205ba056c1c101590406350887505ae37e207bcb5f01ee376c2188da881ef10d48c240ad801e000c05640c780062a340638a4081cb000c5358a8d063e2b02063c29d14ad02b60ce80ea801f06fc007403f8b0e114a007c0ef00ce00fc380803f036e02b407b80ef00ce03940638243073203bc0338189077a22a47648f2b1d4a19dc147800f12be145c333856f04cd03de05681b701f103960af807b0a7102b607281c101de019c01f83990b0e1c0407b80ad02e605540ed81a10a9a040461688a88203000c52b82a1151903de0e081b7018e03bc033803f01ee1c042c386bb02be14dc270902b1346000c5358a57151a2b0c5148a7d156a2ab43a3818506320aa435a85811dde1fac3f9881109020b2c5e68aa281ef1c042c381610a2e3ebc04080ac81cb039406380ef00ce00fc1cc8189077a161c38088a9181602b433b816102e605545d48b890cce003a074c00314d604d456140e5818e03bc033803f0732161c3808c0b01ca02b40bb817302aa076c0d0854d0a9e085430181e7045d02b629b855513ea13bc05640e58e0230bc64186e71a25031e0778067007e25bc207403f838200fc0018ac314d62b0435680ef00ce26d453e896b151900fe0758101131a000c5568a6b15820c7c55180ef00ce06242c384db098600fc3ff8ce917c6198432d8ab518be1ac476d8d89127e08ec27680c70eb500fe00181890732073c15381b7145229ac56089130ae2090c07780670d42161c2c083a7063e0ddc4cf830f105620b470e881103560b2c16480e101d2039407f803f00223d5c0a782f7119a03da080c003151a29ac560831f06ee06dc5148a5700060e9409440ef837e000c0e08a8d033a000c08081c1023606dc5148a8d074e05640778a7d029215fc0ae812b17522a8c0c881ad01c20d145f68189077a24cc747415d82ba07040b6415d820233b40acc1b7020207040ac816d023602240b341598202070408d80eb0112000c0e0874d036e0564520837902b9056608081c102360624718813902b1069e54d8ab115722a9c1f1840b1b3504060e08100832f15fc0c281058e8e218a080c00314d606fc0cb80eb0202000c53e8383036e0414514419781d604040cb8003033a000c44f8ba9156a043427190c4832f03ac0808003023606dc5518a29187215fc4598e7d033a000c1a88aac820b15fc08241018006065c56181010235065e0db800315862a340cb81a5800606761518a4083370274884419780062a341bb8a290afe065c0828a7c832f046c1218189073a073c1de82b7032e0afc4e282ec832f06241ce81cf056e2aac3cf89cb0ba5065645a89d08323033c3f5416d80062b0a0b3c0eb00060df40aeca29158229f42bf831d0c3105660018ac30b1e2ad209cc00314522b044688a7c826b42f455a412992fa2ab208dc11b038204860018a5682370a840df800303822a32075c003151902963848c10808f029402340d9882a14e2067ce21187102b625580150c05018e0ae833521f900ce53d8536801f0e640ed8e508007003c0018063077a2f7c02381350066090c1c9858d015a033c0c5858b17320362067c1350006003c03183bd17be16344bb81c4815b003c0018063077a090c1c980cf0006003c031824307260ef40f28e41015a23e42fd85cf1731036606c834503aa2f744dc81730bb903663ca885d01be2e4429d40cf83162e64056c39303ca1e7c47688f881330e4c0f2879f13b223e2023c393065a0b5406282af1a8631dc578400b9ae22872001c00b015a011c0018099001e036408d80eb06fa0f4c2bb8b8b0c8e263c2ca887b1c4230cc350858b110a20cc00189ff019e1e7c7fc904103d20c242e9901d1372))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce271882281e326a424440bb81760752074c1c30021031e2738fcc810b398c04282511c59030e1558f08810b04d40e083bd026a02142a18a36810b281406180c7105a2a6c51b8243010a298472081e5016a352c3f24085826a19ac04240c7940a2a6c0618e211fd21a844c4864711e228dc50f8a95018e3874415825511b20c5c3038a60818f16041d3814f1341031619581f2818706f409a40bb83862a0a05bc54d238d026e544897b14bd01860308bb2810b29cc3a68e63040a408c66f80230cf22c7c19a9159157a02144ec809303d23cac136409988061234200408f87e603a2013ca7115122a445018d1b14bd006e1de90c68033389c2fa88890a0e11942014011837e000e00883b3002200641c58003126d00660db80990006004400c801b055a073c0d3820103a627340ed84e7004e0ecc2c3877b03a6069c0b686ad139a076c18d90a311fa043413d81e6804f15a4461401b8032000c778401980ce000c00d81d9013206dc00c81d3011e080409c898b03b61fac77b87df1c42009c0b6408f8022000c40e401980ce0044001801b03b202640d381b70f32080400c816d1c9222cc70e8333076606b477781211eda0d8c869867905f1006604c81a7003607643cc82010022000c1c88f6c8007000c008c01b0389000e00d81d9013206dc00182010136048404781d300220062047c09b0242000c10082af065231dc1c580c5048a3264047891907a100660d381d90f0a05b472488b30666387400c409b8036076404c81a7036e026c0e9878502da392418588b28137000c10082af06520e2c00d81d9036e1e140b686250fd60b4a001c0030f0a05b2001c1b70132000c0d381830e8e0e2404d81d30d5a392445988b9117a40fc40987ad046a08dc8688881039e075c05a8fb08137006c0ec8003061a06dc0018881016a0cf419d82ec804f31a40868881016a0e244378e4b1312073c35086472381000e0db8099003607643c2816d0242069c1a3800312e62f6432986ad039e0f340e940038f0a05b41c4874702420eac0d38183004e000c0e982a906361ab472488b3117222f441088130f5a0b2444081d7016a095c4b881ce80070d1c0b681210756069c15e814b039e21bc32988b311722fe470e87a9016e02ec00181a9002316040d64003821a000c09f8141028a3edc00881350fa2188c08f86ab0bed009e3a68747034e0e341c581cf03a60834154831b0d5a22e445f88271026094a00dc2b3039e006c013809b1f3a0c1c09d409b824206ec063401b837603ac0d281bb01d602640d38201036e00a441687df004e026c06180f1035a006c8a5809d026a13742638d8481e30f7c07540c3872606ec0758099034e08040db80291056205c1df83a3004e006c0c58c4d05b2019c09f815702e6054437882fb054e0dcc16e81ef11b5026e0dd80eb0132069c10081b7005220ac40b802703a6026c62682d90256019a04dc0eb034e08040e989cd03b600a441787a9105a1f7c2c5801b035e026c3e581351c2a04344eb409b8dd61bc47b48066804f0d042c581bb01d60cd410083a30132006c0d1818b034e06dc0e982a9139a26f40be81db02da15a4014882b105a205c3ef8811013614640ad8c4d09ce3efc0e6870b0e2235fc0d68beb09b605ec2af80270a221bac0f38f8f08422a8444586a105f6385426180c3103619f204dc0eb034a074c10080eb034e0e8c4de80291056205c0338fcb027e0b643788c1b03ee05b44e681db077e026c72e8088813715a437480eb0112162c0c580f101e6026c4e582ff057224fa074c76922ce24fa04cc2890376058c19f8289013206da063c2a101d5026610080eb07460dec087816d01320cdc1d78635078632143508647105a02d43ef8e2118d2043484381eb01d102660b680eb062e05641508477024202d404c80c717f1043e1e2810e82c70d0c0758289067e0ce40448cdf040a242c0b1434383760a2219fc1cf05120ace0dd82a301d50a2614481e703b20acc06081ac85670a240f381d9036e0484159834b0f12310c0d68ab3039d0ace07582b310ae0cfc10081ad054616041a881ce867f03ac159882d0fd60dec1d3898b00ce33740b681ad126a19ac2c082d501910ace3ef8e21110630e40e7853d02d90a2614487890389026604c81e505650a260e283c700ce0ecc1a581d9036e0d0c2d98c4302da073c816833f0ca60d8c0e9834503b61d4c15d82010bca0a4c37581f705110d167898e570f890d0e090829f0dea073a19ec29f039d0cde075874d018e18d2197c07b1a1d0c9e5ae882918710c560eb80c31c7e19aa14bc35f052d0c363ee830b9c3a0b4e77781ac846702c41b94153877a2f1209dc1bb036e05b407587f9003621740d386eb0e1a0b4c0ed8153127622ac0e9832d027624fc11942ff8736090c81e80611c9a1d6c2e142d38d56435a165d15d05960b4c65942f9840a45641b083630bfa084c60681750c5e2af2029c0531b2d0a0e302828280a7307c02991c285ef0794135843f0d72236a176c477129e05b2174c65f1ac90b7e0248f7885af0cac49042d5987222ec42786510986429422e88bd0f5a060c70a84f716e50ace1c982b30d860b7a166c66305990b4e2148cbe859b0fbc7a742cb886a2d52163cc5f21010afe88a87cc856f0ee452a42b586be3052155c8451059091e2c283690486) (ReplayFast.packedGroup 6 0x254a104c0eb0b42331c6e981d71bf5081665e81cf1b8d080e2fe86eb219508061af8fa483fb159c42a40bb81761faa0fbcb0b1bc5072e05581ca83e7138c43541d18492090c06a41678f0e059a0e5c48508d506ae2c18d16832f01a417a8fb2832b004c202405780ae00b208bc1f31b9d028e3c183128067005c01284ef006500162bf83a7030a0df43a390750322065c27188b3117a045c3df8e1d03961eb44c381ab1102028c002846f0f8106460ca9076825317ac77f40e387da04a4076850d08ca025446e40a18b0a000a04dc0030f06028403380e3150a026c5ed8d830872287204dc0a100ce07d427a839d072e026c50140e38142019c071839d072e0e6c5018a5f161a28d2071c0030142019c27181d11b060efc538850b1439028600180a10382280a058c191150d028600187831de229c4050856509ea1c6407181f70d2607c405886d90e4507de001878301c60c4c51a816703ed038e0018783150a038c2548167143a132c52540e380061e0c7788a710142159427a87190d2607f405887650db20e6c52f80e3146907f6349871100061d74476899b146a07de14f8a4a8143000c3c185650b0a1d7c0b8872f0ec6297c501835f07361dec51a80a100ce3bc40f88a7101c62a12050c0030aca1e0c3b1839b146a16141af877b0e5e280c0b88a5f0ebe2ce405080bf14e22e9c54241f58d421ac43558a5f02e22a420f9c6b71c0d0126024809883d7373c6f081bf1b5d07a62b087b48273160c09c908a810b10cc04241e7898e02120edc43101090766217808483af10b404241d5885602120e9c4290109073e2138084839b109404241bf884602120ddc435010906de3118084835f0eac104408f811e372208fcea1023d00ce2c38032814b1cd405241ad874e3e1a0d4c07d1369069e03e829c834b1e0c10140ad878202b20ccc065050506262218294817b171c05e41878bd608520b8c299000505b62c3818882c72b9c001415b8256463a0acc1fd0005053e2398e8e801b004c00641459eca46c407b41398ac2160c42384e72386186c2878ea30026006203ec0030382000c4cb83c700fa2b8409c878d188904e61e38003028a01f4577836906be265c4c287870272161c3808ae1029e178c0ac84d901ed056604285e3030e05bc493414f815e1b9c484414580062bbc1b587870272161c380817d01ba09e4190854d0ab2139c4a6407d8c62000c3c387010e7a1d0c0a28997130a04e4373817700f905160018aef06d6265c4c287870b0e1c042b08b9f09ce2efc15f41398272000a09dcf6909ce278209cc997130a1e1c1e3870104ee12fc2ba8ae081631d946a3875e815f139c35d8f6902aa03b2047cd210a3a37e2046c4d3000501ce31c855e807f187c2fc8055043620dc74c843d015e08ec040808d00063cd409c803f1d0601cc203808f0c76174c744846b0b961c3c05886c90aaa05140fa408f811e157a039cf351d1204ec2e98465029a00b4126829b00e504ee2e5870f0d2a15542338a7a815f00fc30f867b015e000c09c85f900aa3cd441b803f1d06023410b861f0102119488a8e8909de3e5c29481370f920ee480240af800604e42fc80551e6a20dc01f861f0102101c33d9115011f139c744403f811a015441b8e99087a17e401f808f080e02bc5d784e900063cd409c85a30f063f32057c08d015e0ef488740af800604e42fc80551e6a20dc046803f011e101c040802d09d643ec2af408f8c3e020424d8487092e1ec4001814f005900fe2fc805504363a6410b80af087a187c452808102ae023c0018f350272168c09d817f02b204f4081803e82b3187c452817f087a3cd409c85a30102141401fc03f1a1d04ee2fc8055043620dc74c808d040a02bc143808f03ea000c09c8f35087a168c0e181bd02ae02040fb83e1027e343c29489590276157c026826f08b63af43c3815902c624940ad8a1a82c72a145438a9112da280a0adc3a7124a2a0450089bd14fd05665378a6513fe25b4531408f8bf2015441b861f114a085c74c81570436023410280af051a0a1c48082db02fe20fc143843d0102000c79a85a302b2343c4ac8f75011e101a0acc1bd0102035409d80250a5205c20abc1c1000504ee41b8f35027212643ba855e815f10f411d408d9d3210f410d808d051e08ec30f8fcf027640dc24b808d050a0a2c02a8837042e17e430f88a50282055c2a980af02b207d4132893882b30ac416d90e082af125c243855f09da27643e482db02fd053e74481390299023609d9037042e015441b861f0bf23a0c0a7815102ae121c0ac8f9701f21624498855f011a07d20acc61f1f9d055e2fc8e99027640dc0a78151087a187c7e78e830c3e020482789b317ee128c29b846517a105462b18002829f3a0c30f80811d750506294852f036104ee09d85050296015409280af906e020401680af000604e42af413b842e187c452817f00aa20dc30f814b010206bc0a0813a82971584001414584ca0c0a09dc511207604ea0a0c4e71f9d04ee75285068273187c0408d5281ef03dc22c8084826b1334042412b8aca000a090ceb1205e120c68b411f9d0a3f3c148410f88160212075c45705960212044d17b0109003e1f1808480070044075808900060a8c00781ce81df03bc03340bb8ace0e243ef8e2112ea06644c485591781021607480850175)) (q (ReplayFast.packedGroup 6 0x56403e8aa700ce0a8c2bf814914720a842c881ad149e0c5c0868bed02b9056e001815b0382281a0adc199144203a454283a7033e000c4de8aa702b62a7c10789cd00ce09bc53a415b8006067c0cc8a2101d22a141d389bd154e0694033879914ea23840ad419f954a06645108003163e01f40e08a7500ce281c4f481c3150901ce0c4802b077a396c039877681eb000c52180f500ce03a451a819f038227ec12281b3147a1e0c5229077200222fc518883310ce00a451941b3948603d403380e9146a000c0e089fb048a000c0d28c83148a28cc422892c833f000c07a8067038a28f452180e9146a067c5229131038227ec422882d1de206cc51941c5948603a451a819f148a03d40338ef1146606f61d18808833f03a407a80671486055c4fd8197147a000c7788a33139a28c41cb899b15c1065e0d28002831300ac28f40f581ea03a451a40f59486000c1e080f51462065c5229131033228542bf83a7031228cc0e0832d13f600140648a3d1fd204cc3508abf185623cc27481ed04262b820cbc0f51462000c1cb81971b0628ca0ccc1bd0005065e07a8a31031228541df81628313290c0018b27038227ea07aca4300060c7c0e080f514661bc41548ed7049d03d64fd8a43063e0e040c18003037a28542bf83a7137a29142b285850f06176c07a85a30dd619c425e899f061e20ac41788331cfa1ea410b808d147228ec22e84b50a3632042a440c3941201f45578809063a030c554412f848626ac14840fd821e372207dcdb30312331a078c02b1dfd01ce3068b7c80df08cc039406d8b16157a022c21f052500f62b18fd6805703c402285eb0c5e00ac74c821f050900ae03785ed01e201146a4802b0bd6179c2f4862f0b6a00f46c38da31bde35ac021900d0fea03ec0368fdd05ce32e467d8f27025e1da46ff406d805603c402285e7007a361c2f48def0bda35242f58da3008640343fa80fb1ad636fc03688431ee203f20a3c71d038904be0cc8dde807b17542f485e70bd603c401580450bda352412d803d0fea228407d85b50c5e08a47ee806f0cfe377c5df876904ea359c4218dc51b02370c38e82f10c123e8a01ec03d03be474c6be406f8bda03c40228d49005617ac2f385e90c5e16d403782291fba37c46d38d6d1b8e00f43fa867f01f609ec6f940fd84ea2efc6f6406f81e201142f5862f043e3a641028da6807b010c01e812f201a096c6f7404580de094c61b81970cfe38140228bbe80df094c00181c30bce17a4688862f09b2065c31685ed0bd62b840228bd31c12051c5218a450d5628f2022c0fd008a000c10f83bd033e01bc141419f80060a440e081d0832f179c2f48dfd0bce00ac6c6862f0bce03f410f84dd0b42065c6bc827504fa2efc70741978c5e179c2f585ed01fa087c2da8fdd1af236dc6ea8d57033e210a07ec0030c5e03f474c85eb0b42065a07ec02b173900d601a80fc838b024417886090d1e13e20cfc0430965065e66386f30313073c6e9412d9b5e373c0e78cc480bf3cac75284a48057017c2f3802b043a35ba02fc5e90bce00ac6fe81c50baa179c113802b04020a1c660803700be0fac41e87bd20b1017e31785e700be00ac8098d23038a18bc2f485e70bda089c02f802b236209341438cc1006e17ac0c4812d1a99062664d87fc825b13d401b85b51d46007c28c85b70baa416c0f182bd0d521ac402d8dff0076149c0968ce50396067a02dc609032d00ae02f824d0c5a06240158227198d00ae2f68d55050e016c0154287849a017c801862d031233f2015c035169600aa0e2c24d00be17ac2f3862d031236dc31685eb0bda089c126805f0312400c6578d3b006a00ac3fe87bb20b233da0c4c3cb0b421e5448f81890389094e2d0800280bf000c2f5824d0de618bc14381cf043a089c2f685e704a6358c69e91d700be1fd407d869b1b9a374c5df876904ea3d0c6e84287844e32cc10e822705120a1c65242898fea089c2f685e70512475c6604289844e3282143c06d01f6210c7b88275044e2efc661424d8bda03c411385eb049a352410e85e70c5e0a1c65a42018402000a143c2851ace377401587f501f61a6c6ef904b19f21d243048de30ed208d2142cd9f196a073c6dd427b908609d45df42659f2e4202108ca8f05422962100c46d043a089c07885ed0bce18bc26c8d490422094461b803d0fea03ec13d8265177e34dc1cc8201193a0a0e0de8f2a84f716d475181c1193909961328cb119463e9c65d4265839e099434d8d60842317b423684d9001e17ac2f385e90b6a084413c846d0645084613d91b11d46307c7598211147909ee6df81cf1971094e1298cc084f31e0c68840f18c5e079c09a8a9d0c5e03c425e85eb0bce12840f380b500060704504868917f103c631781e70bd203c400185a7156103c6001862f03ce04d425e862d150e03c455385650ece056e1518a3881e317ac2f385e90b6a30d426b8cff094215742338ab1155e39340ad891f232e03c45328ea315521ac40f541718db605c213bc9df07d216d4124c249003a3a8a0ddcc61037631b2137c7831de109960e781db1b81095e2d080f684ab3fac840877e846708cc2af4253839e372a126cd491b16010c65542498b6e0fdc235424586f60de44fd42379bf606ec6f242359b6637940ed8cc6842f06dc3934215978e3c22106c88f10c2) (q (ReplayFast.packedGroup 6 0xb740f78137005a303c0c08232808b09640048151045201f43ab85ef09ce02bc3888f470fae0b443d380ed020201c400c400980fa0964004808b01660a2a004c15902ae03a403e800900ae031c0008a87140603042c08ab3149603d4121827d077a05bc5488045185e24d453883ab09c9031e0748057018601f40008f3f151d030e0ac84c3150d00fe01f823081671d5c336822b0165015e0ac800900fa055c13e866d00ae28445098a0905420c9c4fe886d016a090c72089fe80af01f413e8009074e055c02b8aaf156221b40618a6510ce29da02bc15900120304261858104fa19b403e80010c8e096402b8ac514b60ef411580b301163cfc2f3816f05fa3a3c54080e1063a0852059c259018d015e261845d0b020dec1d3818504b225cc4c48b7305aa12bc08684e509c203241f080dd057a009c38a8056801301f40cc80e90c8e055c12c8009143a27e4511815904fa117426180b3145a12bc4b983e1021a009c512808b016d00260cc80e9143a002403e81990c8e055c51589f904fa28b442d8973144a04640de8a1910ce286a004c259001201f4080817b03e206940d880f683e3096483480dc82f7071c0ba80ea820309640e281ad0415002603e819901d2139c0808009033e09f408eca1d144a28ac51681bd143504060cc84e7144a01f4074864702ae096404580b304fa28744fc80b7945628b44b98345037a043450c8849143502ce13e866c801302dc27684e70ab201f400081990c8e055c0598527082227641748f6f00123d64220810105922b345b18b16801303a405b807d09da0ba427389d91ede149c294855b0a9a00040cc864702ae09640bf810d023a04042f3911d00122b82059c4ef09da066404e845101d6126c1f8817b02be14ac4ac80b302db276409b816d01f102ce2ac827d0b92097c31e8d45030202ca0bdc09d0332139c51284ed00fa0004323815702fe08fc08682e9023a27e462b8a2c823b2b344b98b16811734bc045812b0451015e4d6815b199a0e8c125402789ce0b2a000c17704b204740a882290002009c39d821c804f000408e817d01ee03ac0d28487035642bc0098ea3000205f407b811d034a17c40758259036213b45d7849b0c3e0812000c259023a05440bb817d033208fc00080f701d6121c2f8849b07e2104c0a6802d031e06c47cb84ed0ba62ebc31e80b31db603e2000c17d02ee08fc12c811d02a208a40bd831701d2191c0ab873b0bce088c19a83410002009c0e3853903e21db40b28c5f0c7a0182013c647000238cc7c7841300ae0ba44ec8033004d015e0a8825909da2aec2af84670916015a13fc25922c504761a6811c847f183c739411d84fa047210ec1c5035a148208ec17d04b226ec08e81c5034a03dc8ad80c78296031a08ec17702fa047407b80eb0be2104c333863b043a08fc0a5828d07ea2c947cb423f8cda0e4c2f886670c7a31ca10ec17d023a03dc2f886670c7a3f64336817b0332418413d8407222e087414b8c72843b05f408e80f702f6418413d903701d600448a9411d937605ec0cc81570bce05bc3338335068208742e3906102a609ec0ac80f9023a08fc261827e847f294c4fe8a47047e296a16dc0db01521f9216cc2590a0d0b4e6fa8ddf03a63732025c04b1b3e366c0e98da88097012c6dd81cd1bb5012e0df81d91b91000e0258002837706ec001425784ae000a166c7d50005030e0618002807b00f4001427984f2000a024c0490005071e0e3800283d307a400142cb9a16000a0d5c1ab0005028e051800282cf059c00141398272000a164c81500050b0e55f8002857f42a400142418482000a05bc0b70005026604c800280a7014c00142b999de000a0d3c1a70005037e06f800285670b340014247848e000a158c5af000505760ae8002855b439c00142ab8a86000a154c6f300050a7638d8002853735740014299992a000a0dcc1b900050a564cd8002852316ec001428d908e000a010c02100050a2e464800285132c7c0014287973e000a141cc1f000509f6161800284f7470c00142758b56000a137c8e10005096e7a8800284b3160c001424f8f06000a126c78b000509163c380028453168c001421f8b3a000a10bc59b0005084e2cc80028413000c2d081ba8037006c0014205840a1a143458df4840b33841028d691bd22e5465b42058d06377a100c3bd031107e600185630c1a12fc708867a83db16d420241df80ea343a09ac13502b1022622a808883a30a4c1978290839f082400141cb9292000a0e2c02b0c6506d662f80ae835301340da4163a01611fa028c07b1d49002676d80091f2d012e27781c680670a8c07a4011866a30bc0cf81f9082219ec3208f8d0e2a00441dc80331de21e2c2c1816104b23edc0ab8ed1009601440b14011802206a20e1c0b91405070616f91748377331c37980851bf5067e0cf81f88367079c458419f82c2067c0be8b6c833f058474c819f1d32449453481ad8056396a00cc0f7003206960dd8b92833f0cd4188411382262a220b1c27115c1056e53c8a5d068a2a020acc15901d22a120acc15902b6298c1dc8163154e055c50382a3018a28e20acc157140e056c5318199144229d40ac8aa5063a1644033819f154e058c1de82ee833f055c503837b033228844b4882d074e000c89d8845153d05660ab8a0702b6298c0cc8a210006) (ReplayFast.packedGroup 6 0x4f201bc5190032331c02e8e0900b6382c8ee80371aee086c01a8d54806f331c6d980372006226c67e405b9c12006438c868f1d32016c6bb409f900e45d424190252006406c8d88259027606ac8ee8b9b17ae309404f8bba82a73aa48d88013051645d20a7c0f703be113a0a0c51d1a5104e612c82408263120c097c6950bea157c28384fe825331b462881d717250496025825300390466501811914bd048606980ec82370964209873681db05442e989d923c103960a0905c808b114402240dd82a23a242e9801f08ca3152020c0dd0262096402040e394e2052450e40e18e6206b206ec259004e0fe4020c041015d036612981bb236203ea06ac14b12e903260cc8a1c803b374c00e8db2818f05e416140bf82a2128a059c259033900260748008813b02740a88290815313a434982c2813b224c0a582908133274c169409784a6380200ac5f507fe100c00a80131b3a231c16c403b8076027430d9081012e3a8c0098098813b05442418264812f09dc3ce408b8832105c2da8194810b18342f380431f1901c66f28cc703aa374a037c1ab176901966fd8db303b23792030c5b50c5a071202fce99025d015618481b880a7331c6fd80851b65013e0018f648093054402480a1045101260228003042e01140a8806703320a441268189035a0ee41de817503ee079c1088a230c8629da022c285008a32b40df8cb2808b0a140ea81db1b35010e050815d0401010612c89590a56015a01fc0651f85003e12c854f0aaa1da4114400382ea05e404e800f08da000c0228253007e14e40278049044a1cb48ee8e09055217846aa8d090086078c3fe883b0082341a027c21d00930aa400e8dd2807f024c04b809d0006011401f800f04a605e4013817d033203a47ac90690e860124189871f01a9012675185bf0b6a41a47ac8743227e013c334813701f2390c024404f82a2017c09b894115c1000e04e8093012e05d400190691d460a340f640038126025c04e8003001e09644a2812103ba094c0a8817502fa05e413081871c4e1d7c3a282e3009326b47044003812625140078151013a067c04b817502fa05e40ab80e904b2001c114804904c214e40e38003205e389c4d9802d05c602a4065827d0eda0182024c09d0126251404b817502f23a8c09c81ec808b001c007809d02ea096426b81f10a6900fe0ba84ef03e2000a00ec1cd1bf5003e007809d09b1003e0bc809d012e02640ac813502f2009c6cf8157013a003c505846d003a036c51e80bf19c1007604e819f14f2055c003803f04da00747fa403f844207945338d85063203a4544401d8152055c505800705b609ac533838d07362a244878ab8802305841ed8010803318440e2400989ce052c12c8009003a05e40b981311ed2098430d803f0202069400c8f9701ee0924029403f803a05cc13082591ed204c4099817900120a2c003841311ee00fc07b83f3023500fe0c7861b0296407c14182eb009e235200ec0090516139c003827b059617d400e83f5007e407c14382610236256201fc4e7059600741fa827b029609640bd8441082600fc3c88531164a05fc283846913ca09f44ee403f84f6139c16585f5003a05ec208844107ea00240a58259000e055c146817712b2063c2838469015623542e986c90d2e00fc7dc823a807f09641de806f073e00fc136401d89ce0b2c13d800904b2040402481e902f6069400a8013118e141a004c4e704b20024719827b059604041fc80af02f6186c7ee801880130a2c273814b04b205e40b98133024a3da40048d3507da038c17580f6801309640bc84e70202069407b81ab07ee11940da400784b201f40048045000e139c69a91c504f604040d881790349001e13e8001803a001c00085e70be203dc0bc81750b6a3edc7ee401d800e01142f980010bce17c407b817905c601f422789ad03d5001e004825902a208a403e800702ca00743b8805501a201c47d48539059205d41f8812901d501c60cc911700120344009865d008a185c5d7867b0d3e0d840a74055801209640a8822902ca011402a8baf09da40740384055801209640a8822902ca06647d485330a72053427680b312b10076004825902a208a40038165008a066400d8d4501f20d9c026869f13b201540a6801d026e256406c4055801209642ac84871f52037430880f6803b001c00480d104b2054411481651a8a0da41af82c900aa09a2003c01d001219a473084650c7a022c004825902a208a400980e9185e055c1cf80bd0eda001c13340bd80362b82045c0e904b200240a88465029a30bc31e8157073e022c4d78079877a2b8200ec0e904b2002403e80450002066432381570fae02f40fd808b00f2007405980e51cc2031c06480f91db614ac04e817f021a03d41518a0312e62a4206ac033151d0326334863d1cc203a485c8ae0818f01f40e28ea3215e012a059c01d02d901e6004804503f609640a88229017a1f5c4ac802d00f227640b280d880f30004004804503f61f5c016895901d201f40458559017a0664323815701ca035416490af0dfa104c0bf810d016603e403c8152816711ec07a82a512e6070a045c00904b201c602b807d04b225640168535082607c408090af01ed015e0a8818f1c9d011612c800902a208a403e80010bde1d5c0228f6f0cde3d7436f87d7072613b413f817302be)))) (q (q (ReplayFast.packedGroup 6 0x174c4ec83ef09ad003e04686f7170608ea006c0a10002007c00b818d004a090414e808d014605443b48771001a006c00780671a1e018c0fb803d02060424345804902d2023a024c04907260b944d3403d8142000400f8151011a09043b4801b001e343c051829d0ee200340c6803c80c7028400f8d0f031a02340a88062801f02840a68155001d018e083803da22a1264315804a80370284051829d000209043b48771001a023415986df01da316c30b844f01d6006c4d9853300ce00f44d68175022d00f60ba810a803702840c680a302a2121c0d8814d0206041c0848067022e098c7e089ac801b3ee480e8bdf0cdd000600880a3053a023401e800d0332006c25082b31e0a191c1988fb91266055c00080b700cd006e0508199048200343b88769007a023406880d3019600b437e8c0b008a018c742824303a100360ab8199014201b402b803d011a1bf407b800d005a00ac00d400d811a00340688007094101b6050803d048202342ac84d70592198c06880d3019601440168b47003500f6050824107de0fc40ab8077007a014476d8b470036180201ec0a100ee055c01e848707e20fbc0a8806d00ae006c0164077814200f417080a107de01dc49f824304821dc40ab803d0cba191c1f8801101460a742ad84ed1266019c08f80c9127602da03bc0a104821da401e84870cba054433d8fb90c2e032475680f90a7213cc036405182ca436a01ec3f107de02340288199007a055c00d403d805a04dc053803c803701dc00d806280ef028400883c1053a028c58c82b7023a09043b6816500ce001412182070525001614e80a304a20014008405181420fc41f78241011a05443b480510b8e16fc31f898f01da0484065802d00f6018c036816b09e5018e14e80a304a200441e08c0b00ce018c03b407b8142004405183ef011a048407680cb07e20f0414e825102a2046c03f808100ce083406e836f01ce01de08e800587820a840898be7042200144fe4051814209043b883f1011a01dc30b867b01aa03f4028807b1e5602fa07ec0a100ee0fc412087710c2e19ec12181370826047a06ac20d127606a203bc0c9033201da064c0a104821dc41f8808d009a04dc37e80a101d6316c33d8243171901de04680f9051e01dc7958ea5017d01de05082410ed20a740518095181601dc033880d0cde012205bc0b714262ae4562820f14dd02de4d6866f0bb21d4445f8833017602dc4ab40bb93f228444cf89fe816f094405b8345000a29b202dc01107820a8410880cd0c86292200ec0a104820072020c2a114a10046020805b033e0104074805b1de2093c548871502ae280c054801113dd016e033804101d20a241dc8a8f150e032405d808d04fa2a4402d81571405032605081b70312095407e405b814202a40db818903ce016a05dc067008203a4543857d05122a3c544809b1522055c19a8a0320ea0e24459819110ca043408c82d7055e03d414f8a4b04060f42020c0e9019229c41d580bb011a2a1c06a807d151e055c0db8a0300822a2404d81f515223fa445988b91c3a1ea42fb822e80830234001807d0082098410e825300690356543806701de043c50181f31512035454886cd02e22a3c3cc8a5e81ab0eac0a489870fd60354270886a817729c41d5815104fa0a440ab8a91151e280c08a806711a205244c380bb151104560ab8a0304fa2a440a88291151e29c41d5800300122a243949075150e16041a084e481ff04e400e40ad83ce043c11c852480d3060c03440a9811a216a00ac43d00290036046800c8097113c0254055848a015204fc14b110d01b60c5806c813b04ac5e5409782561ba2048c6d10559021e09589ec80e3093c182406f82961432035c151094901a608a81c880cb0e4c17b405d81521c5a02dcddb04a637ea01fc4d90c6201f402d8295077a321c0ae83630d961d1401f817d023e022202dc0e915c1014e0bc8512809f0d343a24049935a045a01fc2450256240c13c82bf191e096a01dc17d01d500e6129803782ea007201ac25902a208a400e81bb0a52120c63f855e80630eb44be401d806200dc01a804f003900d60188f59006e00e4018800300ce00fc0d6872d1c12089401d8d290552474401a403f9c1605046e9403b82f200c201cc03700ca00c47ac80371bca012409a4037806234a401b809d0006019c7b28de51ba614740e98e0b035a37ea01bc031043e000c109817d02f234a426c848309223d9401b8275043213d463f8dd31a0e36546738d77025e03fc01c88771c1220041628272806f00c400184d91eca120c10f8067042605f40bc8d29006e061c27a8c7f006a04bc704403798fe374c6fd8d551a0e3654097810f058238243a282e30e422daa01acd55094e341a018c03100e208d40a98237198d00c6694803100a631fc6638dfb03ae374c01a8e0b09b2120c24784911d32025c6738d7700d220044028eaf0f7607840438d5519fa01bc13a4035998e075c6e98c7f007500c601b840901f64094694806b198e339c018803f00ce050470581ad0e5a477470480351aaa086c6bb9057169100d601a8cc6807f087429c82610e66070201bc03700263aac6e940379ba646c46948019013e1c648018cfd198e017428c8259006e1ce43968d951c1614dc7b482f309de3a646bb803f0122182415e88031eb6207c6838325015a) (ReplayFast.packedGroup 6 0x291a003c0c51cd22922002ce6901e9000e000815701b602d40ac800f001a001c001837b190a31ec18e87e7117e260c00280110332011c06640118332286a001c15700050036000815701b6003c1c98011001a0abc19686b91e62337c05c400d80220e9c000815701b6003c1c980b502b2280418e800d052a004e4fe80c1141100461d380010782055c06d800f201e327405a815906f6321463d82a1062e0c743f187e7109e22fc4c1801100ca191c45b8a76802300040ab80db062e0e4c15786b901ae02ac008802314b50046050800104560c5c1c9812b0fee011c2af811309c20794494400f8002055c06d80b5001e0e9c0088c8505420c7418f8a5d148e09bc0114011801e0e9c000815701b602d44ff831f001a00441378a008023028438c8157016a003c1d389ff063e003409581a3017620b4426882b1c3a000406d81591316019c127827d0532021c2d484bd0c8e058a007c0b502ae001c0078c850005003e18f8199143100362ec800102b20f0c642882d019e284a003c00101b602d40ac83a1055600143288bf9000500160cc8a2c800706644fc400180220004001829d0065000e00080110782001c00281a700060492002c011078200040078007001a00142738027020205e41044005800a004c0d680f10179001e003800d814205440068228800f094c003400d802200041228032800f003c1fb800700360032003c01100020f0400340138142004c044400f80220004007807d0065003e00080110782003c00281870f7200cc122804e800b02847b280050249003e050800100220f04007801380f20952007c011078200040e780a1000b001457083bd02ce0622003c04315c100160d680038c5a0574570400181420004002800f034e006400d801f000e107c82e85290efe0d7c1b4836b0006095c81780e516c1001e00380130006001c000800f034e007400d4013801e00047b280d90289001e00780050002022c0508005000240bc00f800f0036009400b801301a20fec05980510efe0ad42478006804b0014000801f001e069c00c90af0476000400782530035007e000800f003600143b88fdb0026007c202805f177d007e00780011fb6069c00d8075003b006412b401b803a107c03f8fdb0371003e002800102a2003c148807d048a091c012802b0c5a006c0ae801f0c1a3ee42e9846501f60284817918109fe3c6c138402b81420544092804f025204c2012c00f0002091401b401f9632015200dc62d0cba021402a400f8142001400080a30036003c0398189038a0294015836706be0da42e0874b135a007c0f5812d044a241c26a401f81420dac8179181056a06c4247800709fd003e00081cf014205440008005003e1ee4675902f0036028c00781750452000c0bc806705c626b408b87690131007e000812480370014000801b001a00ec00dc0a1031205f4111835f06d209a426a9181092a0112002c0a10002001400d813b2362007c0c4835f06d20094113822304d2135424a849b008900960ab80a1003e028c00d8001038a00441e0800501e22d1c0c48367004a1a7409d80670f3e03342bf807304a603e402686132362176426f8035058613ac0168059012605fc09f830f116206cc0878dc51ac2051c6e1403582e623dc0bc8082804b07940998c92803f028400d8001000a04ec0a88291048a0d3414d816709521dec39f80850c1a03e41b586c1009a11944d8850700d613ac068802d0126036200dc005003609140a1401b81420004002801b00ce007c0e7905d041a09541dc83bd00b5007e0338f65001a05d40fb808f03ce06dc557401b814202ba002c001000a006c00f802500120034129906900690096051801f0002001400d9081024a0c0428180a100ae073c0ba81270126260200fc001000a006c0a88291034e003200dc72d0359001637580010036001407081ad00c20a2403e830902ba019c58c8671002207fc000801d027e007c0cc80cc803f00442bf89870fde1fb43d58869015a010200dc0012102107c14180ff07ee0592002c005001f0004006c039039d0016050800102a20a4411481ad0eda1da458c800507f20fdc15b8165058e03ac006800f09d606643cf80930c01003e06380ea801b06b4075817900b90016050828304aa012a000c0a1011a0a74120800107da0014006800f0eda1bdc62d8b870e2e13a4037400f80020fb4046800f059a01bc0fe865d0cc613a427580d10196174c01680951381003e050800f1db60004051815700220a845f380a913f9003e050808d00020fb4002802504821dc40a781f9048624fc274811f1c3e05e40e5400d81420fb4120829d011a028c0068769001e006c00f80258b6a17a45b3401f8dc204cc16b401b89fa3ee2007c3ed011a0b346a086630661003605083b907da023458c877f13e20adc38986f713b217a4166400580020a740468008800302841208151000200140a689e302ca0fbc0508005000200340a8814d13c61c2c58c808d000618ac07b4005814200040068b19001e0acc15b8067053a028c00883c10332055c764811d21760012007c0a10002007c0c6808d001e17042788e8909320f3a007c0a10002007c0c6808d001e12640cd400f8142034c033800d16320a7405180110782006c2da82b7001e0ef41df80050239003e050800d0efe316c007401b811a)) (q (ReplayFast.packedGroup 5 0x1450e80e301610016005800301d20a24538800d14960ea45018a91071200040ac86510e8e001403e824501be2ef405084a90c2a19c41df818b00ce000c54484e3149600040ac818301862a1c5ab8f8d005e11742be848101e618fc1538827050227dc10f8d6a801702840748003001a292c5488a03000a01f403382450512000415c800b14be003c0c583bf01be12a430a824709b23e3431882cf0da9003e0748003000205642658a1c8017000c53883a907121d1c000815903322874071800b0afe06bc7c387eb0fda08f4710881900d21fc2006c0a100020564074800315221944501800500fa019c12283bd004205741218a870c5a003405a81a1023e0e4c52f800f15120ae404884d907e6014c044400f8e8e060c576825c801b01f403380e900062a1c2be800102b2117406183890ca21d1c0c188b72042214c27084e30fce2a240c98091021a0b0a002c0e9000628d40028a03000f000c000815915662a1a002c07d01dd000e0028157000606640038aae800b0014004c00104fa1364127803f049e027437f86e4800f0014001800700120e6c14a40098002056451580c114b1001e000815914222acc07a40058332055c000800302b2001450989f9142230e44598e1d051201f44df8a00800b00040ac8007145a30e445f883300060014004866b143100260018007000205645168c39117a1eb43288a2b22da2fe41508a17072602d40d082ac800f00040ac8003000e20ac4168e1d1c4230e4562828900fa0442003c0010546000c7848007158a29145f3802315020c645378e69016a31ec3ee8e1d00fa26fa003cf09062e000400181590ca230e45fc88b3016a387400383191316019c03e8e1908ee29b2003c00102b219445fc80b505423c2418b82a30006001c1448a491466091415684770576056a003c0011c3229fc0118a58800b286c1448a2a80070664001871902ae00040ac800713f2002400982a30009002638c8157000e27e4000815913fe02ec1bb831f105a38844c18a13001227f41de82ab006500260ab80311411001e0018719054603d4003839b04de0aac127829506d20afc3508009054209a45248315148d002638c82a301ea001c155836900063902003c719054603d40018007145a0024006806710ce2a04014882d0fbe18dc70a400d8e320a8c07a8b271502048c5f34009800e2f9c0038a6f145a267c41687df1e262ae470a810d0e320a8c07a8a6f063e1c640008023150208ac2c8806704f6009c04f8009060200547d440078e3200040ac82a301ea000c61c88bf106636c41508007001a003c436802314b9003e0008023143500361508a1710da) (q (ReplayFast.packedGroup 3 0x15f40008159151e001c548874708ba030c0778a0303060e2449a84af020a22cc1f08a89101e138400482ca801700040ac8003151e001c5488747150e11740618157140624d425788b3045a0f840c1800102b21174001810d004e2a2427b880f0332160450e40078006026c5448007032e019a003c00b0006093c5438a03001a025c0038a34801b000c5018a1d0006026c544817114be00040ac8ab30f3228d41378a708017000c04d8a8902e2297c03882b1143a0ee43cc8a7080130434116400580fa002407780e90006280c0008159152219440058a89000a0d1452f400581d2000c0068a4b00fa019c144800102b2) (ReplayFast.packedGroup 0 0xe9000a000c543800b00ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32830 : (runProg 6 (evenMask 217) (s32830,get4 s32830 0) p32830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32830 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R (R Z4756 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1760,Z6362,Z1760,Z1760⟩,⟨(R u49 Z2579 49),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R (R Z4847 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1950 u46 46),(R (R (R Z6651 u44 44) u64 64) u108 108),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7208 u44 44) u108 108),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R u127 Z3031 127)⟩,⟨⟨Z618,Z4375,Z618,Z618⟩,⟨(R u29 Z1506 29),Z5899,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),Z7697,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1029 84),(R (R Z4775 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,Z6438,Z1818,Z1818⟩,Z2628⟩,⟨⟨(R u1 Z195 1),Z3850,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4870 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1973,(R (R Z6799 u44 44) u108 108),Z1973,Z1973⟩,Z2946⟩,⟨⟨(R u76 Z486 76),(R (R Z4040 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5422,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2211 u44 44),(R (R Z7377 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3067⟩,⟨⟨Z722,Z4436,Z722,Z722⟩,⟨Z1553,Z6038,Z1553,Z1553⟩,⟨(R u80 Z2481 80),Z7742,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R (R Z4808 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1848,Z6550,Z1848,Z1848⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z270 u8 8),Z3881,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,(R (R Z4895 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2032,(R (R Z6864 u44 44) u108 108),Z2032,Z2032⟩,Z2975⟩,⟨⟨Z524,Z4184,Z524,Z524⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5458,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2303 45),Z7534,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4556,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z7772,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,(R (R Z4828 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u45 Z1885 45),(R (R Z6602 u44 44) u108 108),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2778⟩,⟨⟨Z300,(R (R Z4000 u8 8) u72 72),Z300,Z300⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨Z2083,(R (R Z7009 u44 44) u108 108),Z2083,Z2083⟩,Z2994⟩,⟨⟨(R u76 Z548 76),Z4318,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1485 93),Z5540,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z7597,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3206 u125 125)⟩,⟨⟨(R Z906 u20 20),(R Z4632 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,Z6202,Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R (R Z7800 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z969 84),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3773,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1190,(R (R Z4852 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1957,Z6666,Z1957,Z1957⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R u65 Z452 65),(R (R Z4023 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,Z5226,Z1406,Z1406⟩,⟨Z2180,(R Z7291 u64 64),Z2180,Z2180⟩,Z3035⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4384,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z5958,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z7709,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4779 u8 8) u72 72),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1824,Z6498,Z1824,Z1824⟩,(R u84 Z2663 84)⟩,⟨⟨(R u65 Z226 65),Z3857,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,(R (R Z6832 u44 44) u108 108),Z1983,Z1983⟩,Z2956⟩,⟨⟨(R u76 Z496 76),(R (R Z4044 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1440,(R Z5435 u103 103),Z1440,Z1440⟩,⟨Z2230,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2230,Z2230⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R Z747 u16 16),Z4476,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),Z6062,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),(R (R Z7748 u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R Z6565 u64 64),Z1857,Z1857⟩,(R u56 Z2736 56)⟩,⟨⟨Z282,(R (R Z3982 u8 8) u72 72),Z282,Z282⟩,⟨Z1329,Z5059,Z1329,Z1329⟩,⟨(R u56 Z2038 56),(R Z6873 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2982⟩,⟨⟨Z531,Z4207,Z531,Z531⟩,⟨(R u84 Z1457 84),Z5474,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7539 u44 44) u108 108),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1648 80),Z6134,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2516 113),(R (R Z7776 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R (R Z4832 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),Z6622,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2782 u120 120)⟩,⟨⟨Z318,(R (R Z4005 u8 8) u72 72),Z318,Z318⟩,⟨Z1360,(R Z5140 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2115 109),(R Z7030 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2998⟩,⟨⟨Z555,Z4336,Z555,Z555⟩,⟨(R u93 Z1490 93),Z5614,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z7606,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u84 Z922 84),(R Z4644 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1736,Z6218,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z7804,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R (R Z4765 u8 8) u72 72),Z979,Z979⟩,⟨Z1799,Z6406,Z1799,Z1799⟩,(R u113 Z2604 113)⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3801,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1195 u88 88),(R (R Z4857 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z6690,Z1963,Z1963⟩,Z2916⟩,⟨⟨Z466,(R (R Z4027 u8 8) u72 72),Z466,Z466⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨(R Z2185 u108 108),Z7311,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3042 127)⟩,⟨⟨Z671,(R Z4391 u103 103),Z671,Z671⟩,⟨(R u93 Z1530 93),Z5998,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z7715 u44 44) u108 108),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4800 u8 8) u72 72),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1831,Z6518,Z1831,Z1831⟩,(R u84 Z2674 84)⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1990,Z6848,Z1990,Z1990⟩,Z2962⟩,⟨⟨(R u76 Z500 76),Z4134,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u84 Z1444 84),(R Z5446 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2235,Z7513,Z2235,Z2235⟩,Z3083⟩,⟨⟨(R u80 Z758 80),Z4519,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1581 93),Z6078,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),(R (R Z7752 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1095,Z1095⟩,⟨(R Z1866 u108 108),(R (R Z6574 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u56 Z2748 56)⟩,⟨⟨Z292,(R (R Z3990 u8 8) u72 72),Z292,Z292⟩,⟨Z1337,Z5090,Z1337,Z1337⟩,⟨(R u56 Z2047 56),Z6950,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2986⟩,⟨⟨(R u76 Z539 76),(R Z4224 u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1471 29),Z5506,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R (R Z7549 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6150,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7780 u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,(R (R Z4838 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1934,(R (R Z6634 u44 44) u108 108),Z1934,Z1934⟩,Z2787⟩,⟨⟨Z340,(R (R Z4009 u8 8) u72 72),Z340,Z340⟩,⟨Z1369,(R Z5157 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z7091,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3009⟩,⟨⟨Z564,Z4350,Z564,Z564⟩,⟨(R u93 Z1496 93),Z5661,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),(R (R Z7614 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u127 Z3246 127)⟩,⟨⟨Z927,Z4675,Z927,Z927⟩,⟨Z1751,Z6258,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z7811 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),(R (R Z4771 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1813 u103 103),(R (R Z6422 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u76 Z182 76),Z3830,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1199 u88 88),(R (R Z4863 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1968,(R Z6706 u64 64),Z1968,Z1968⟩,(R u113 Z2933 113)⟩,⟨⟨Z478,(R (R Z4032 u8 8) u72 72),Z478,Z478⟩,⟨Z1414,Z5418,Z1414,Z1414⟩,⟨Z2189,Z7345,Z2189,Z2189⟩,Z3052⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4423,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z6014,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2470 80),Z7733,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1050 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1843 u44 44),Z6538,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u113 Z2708 113)⟩,⟨⟨Z256,Z3876,Z256,Z256⟩,⟨(R u93 Z1299 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2001,Z6858,Z2001,Z2001⟩,Z2969⟩,⟨⟨Z504,(R Z4159 u103 103),Z504,Z504⟩,⟨(R u76 Z1449 76),Z5454,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2239 u108 108),(R (R Z7524 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3093⟩,⟨⟨(R u80 Z806 80),Z4531,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6094,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2508 113),(R Z7767 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨(R u24 Z1107 24),(R (R Z4823 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1870 u108 108),Z6586,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2768⟩,⟨⟨(R Z296 u72 72),(R (R Z3995 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1347,Z5095,Z1347,Z1347⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6970 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z2990⟩,⟨⟨(R u76 Z544 76),Z4247,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1476 29),Z5523,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z7565 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3196⟩,⟨⟨Z900,(R Z4623 u103 103),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6170,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7795 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1151 24),(R (R Z4842 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1943,(R (R Z6643 u44 44) u108 108),Z1943,Z1943⟩,(R u127 Z2831 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4013 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1382,Z5212,Z1382,Z1382⟩,⟨Z2146,(R (R Z7145 u44 44) u108 108),Z2146,Z2146⟩,(R u127 Z3026 127)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4361,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5709 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),(R Z7626 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z953,(R (R Z4751 u8 8) u72 72),Z953,Z953⟩,⟨Z1756,Z6278,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z960 u20 20),(R (R Z4757 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,Z6366,Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R (R Z7828 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z1167,(R (R Z4849 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1951,Z6654,Z1951,Z1951⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5219,Z1400,Z1400⟩,⟨Z2170,(R (R Z7265 u44 44) u108 108),Z2170,Z2170⟩,(R u127 Z3032 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4381,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z5935,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R (R Z7698 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1819,Z6442,Z1819,Z1819⟩,(R u56 Z2645 56)⟩,⟨⟨(R u1 Z207 1),Z3854,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4871 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1974,Z6810,Z1974,Z1974⟩,Z2949⟩,⟨⟨(R u76 Z488 76),(R (R Z4041 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5423 u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2212 u44 44),(R (R Z7378 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z724,(R Z4439 u103 103),Z724,Z724⟩,⟨(R u29 Z1554 29),Z6046,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u108 108),Z7743,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R (R Z4810 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z6554,Z1850,Z1850⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z271 u8 8),(R (R Z3978 u8 8) u72 72),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1322,(R (R Z4896 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u56 Z2033 56),(R (R Z6865 u44 44) u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z2976⟩,⟨⟨Z525,Z4194,Z525,Z525⟩,⟨(R u84 Z1454 84),Z5461,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2304 45),Z7535,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4560 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6118,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z7773,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,(R (R Z4829 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u45 Z1886 45),(R (R Z6603 u44 44) u108 108),(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2779⟩,⟨⟨Z314,(R (R Z4001 u8 8) u72 72),Z314,Z314⟩,⟨Z1357,Z5108,Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z7011,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2995⟩,⟨⟨Z550,Z4325,Z550,Z550⟩,⟨(R u93 Z1486 93),Z5588,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z907 u20 20),(R Z4639 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,(R (R Z6206 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R (R Z7801 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z970 84),(R (R Z4761 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1770,Z6386,Z1770,Z1770⟩,⟨(R u49 Z2591 49),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3774,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1191,(R (R Z4853 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1960,Z6674,Z1960,Z1960⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨Z455,(R (R Z4024 u8 8) u72 72),Z455,Z455⟩,⟨Z1407,Z5229,Z1407,Z1407⟩,⟨Z2182,Z7307,Z2182,Z2182⟩,(R u127 Z3037 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4386,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5974,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7712 u44 44) u108 108),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4781 u8 8) u72 72),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1825,Z6502,Z1825,Z1825⟩,(R u84 Z2664 84)⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1984,Z6840,Z1984,Z1984⟩,Z2958⟩,⟨⟨(R u76 Z497 76),Z4124,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u84 Z1441 84),Z5440,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2231,Z7492,Z2231,Z2231⟩,Z3079⟩,⟨⟨(R Z748 u16 16),Z4479,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z6066,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R Z6566 u64 64),Z1860,Z1860⟩,(R u56 Z2737 56)⟩,⟨⟨Z283,(R (R Z3983 u8 8) u72 72),Z283,Z283⟩,⟨Z1330,Z5066,Z1330,Z1330⟩,⟨Z2041,(R Z6877 u64 64),Z2041,Z2041⟩,Z2983⟩,⟨⟨(R Z533 u12 12),Z4211,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1458 76),Z5478,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2313 109),(R (R Z7546 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4592 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1651 80),Z6138,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2517 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R (R Z4833 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),(R Z6626 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2783 u120 120)⟩,⟨⟨Z320,(R (R Z4006 u8 8) u72 72),Z320,Z320⟩,⟨Z1362,Z5141,Z1362,Z1362⟩,⟨(R u109 Z2116 109),(R Z7035 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2999⟩,⟨⟨Z556,(R Z4338 u103 103),Z556,Z556⟩,⟨(R u93 Z1491 93),(R Z5629 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z7607,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u84 Z923 84),Z4651,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1737,Z6222,Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R Z7807 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R (R Z4766 u8 8) u72 72),Z980,Z980⟩,⟨Z1800,Z6410,Z1800,Z1800⟩,(R u113 Z2605 113)⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3803,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1196 u88 88),(R (R Z4859 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1964,Z6694,Z1964,Z1964⟩,(R u113 Z2921 113)⟩,⟨⟨Z469,(R (R Z4029 u8 8) u72 72),Z469,Z469⟩,⟨Z1411,Z5265,Z1411,Z1411⟩,⟨(R Z2186 u108 108),(R (R Z7313 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z692 u16 16),(R Z4392 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z6002 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z7716 u44 44) u108 108),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4801 u8 8) u72 72),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1834,Z6526,Z1834,Z1834⟩,(R Z2675 u120 120)⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨(R u93 Z1287 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,(R (R Z6849 u44 44) u108 108),Z1996,Z1996⟩,Z2964⟩,⟨⟨(R u76 Z501 76),Z4136,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1445 76),Z5447,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2236 u108 108),(R (R Z7515 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3087⟩,⟨⟨Z768,(R Z4521 u103 103),Z768,Z768⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6082,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2505 49),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1096 24),(R (R Z4819 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1867,(R (R Z6575 u44 44) u108 108),Z1867,Z1867⟩,(R u56 Z2749 56)⟩,⟨⟨Z293,(R (R Z3991 u8 8) u72 72),Z293,Z293⟩,⟨Z1341,Z5091,Z1341,Z1341⟩,⟨Z2067,Z6951,Z2067,Z2067⟩,Z2987⟩,⟨⟨(R u76 Z541 76),Z4227,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1472 29),Z5510,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R (R Z7550 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4602,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6154,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R (R Z4839 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,(R (R Z6638 u44 44) u108 108),Z1936,Z1936⟩,(R u56 Z2791 56)⟩,⟨⟨Z343,(R (R Z4010 u8 8) u72 72),Z343,Z343⟩,⟨Z1370,Z5209,Z1370,Z1370⟩,⟨Z2133,(R (R Z7121 u44 44) u108 108),Z2133,Z2133⟩,(R Z3021 u63 63)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4352,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5669,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2381,(R (R Z7615 u44 44) u108 108),Z2381,Z2381⟩,(R u127 Z3254 127)⟩,⟨⟨Z929,Z4683,Z929,Z929⟩,⟨Z1752,Z6262,Z1752,Z1752⟩,⟨(R u113 Z2555 113),(R Z7814 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),(R (R Z4772 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1814 u103 103),Z6426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u84 Z183 84),Z3840,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1200,(R (R Z4866 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1969,(R Z6710 u64 64),Z1969,Z1969⟩,(R u113 Z2934 113)⟩,⟨⟨Z479,(R (R Z4037 u8 8) u72 72),Z479,Z479⟩,⟨Z1417,Z5419,Z1417,Z1417⟩,⟨Z2204,(R (R Z7355 u44 44) u108 108),Z2204,Z2204⟩,Z3054⟩,⟨⟨(R u80 Z708 80),Z4427,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1535 93),(R Z6026 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2471 80),(R (R Z7734 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1844 u44 44),(R (R Z6542 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u113 Z2713 113)⟩,⟨⟨Z264,Z3877,Z264,Z264⟩,⟨Z1304,(R (R Z4889 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2002,Z6859,Z2002,Z2002⟩,Z2970⟩,⟨⟨Z505,(R Z4160 u103 103),Z505,Z505⟩,⟨(R u84 Z1450 84),Z5455,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2240 u108 108),(R Z7530 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3096⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4535,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1593 93),(R Z6098 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1108 24),(R (R Z4824 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,Z6590,Z1871,Z1871⟩,Z2769⟩,⟨⟨(R Z297 u72 72),(R (R Z3996 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1350,Z5096,Z1350,Z1350⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6985 u44 44) u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z2991⟩,⟨⟨(R u76 Z545 76),Z4248,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1477 29),Z5532,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3198⟩,⟨⟨Z901,(R Z4624 u103 103),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6178,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7797 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),(R (R Z4843 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1945 u46 46),(R (R Z6646 u44 44) u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4015 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1383,Z5213,Z1383,Z1383⟩,⟨Z2156,Z7147,Z2156,Z2156⟩,Z3028⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4362,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1503 29),Z5712,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R Z7631 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z954,(R (R Z4753 u8 8) u72 72),Z954,Z954⟩,⟨Z1757,(R Z6290 u64 64),Z1757,Z1757⟩,⟨Z2575,(R (R (R Z7822 u44 44) u64 64) u108 108),Z2575,Z2575⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z967 84),(R (R Z4758 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1762,(R (R Z6374 u44 44) u108 108),Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z141,Z3764,Z141,Z141⟩,⟨Z1186,(R (R Z4850 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1954,Z6658,Z1954,Z1954⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5220,Z1402,Z1402⟩,⟨Z2171,(R (R Z7273 u44 44) u108 108),Z2171,Z2171⟩,Z3033⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4382,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5939,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7705 u44 44) u108 108),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1031 84),(R (R Z4777 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1821,(R Z6446 u64 64),Z1821,Z1821⟩,(R Z2652 u20 20)⟩,⟨⟨Z218,Z3855,Z218,Z218⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z4873 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z1975,(R (R Z6811 u44 44) u108 108),Z1975,Z1975⟩,Z2950⟩,⟨⟨(R u76 Z489 76),(R (R Z4042 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5424,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2215,(R (R Z7380 u44 44) u108 108),Z2215,Z2215⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R Z745 u16 16),Z4447,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z6050,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z7745,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6558,Z1854,Z1854⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z273 u8 8),(R (R Z3979 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1323,(R (R Z4901 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2035,(R (R Z6866 u44 44) u108 108),Z2035,Z2035⟩,Z2978⟩,⟨⟨Z529,Z4196,Z529,Z529⟩,⟨(R u76 Z1455 76),Z5462,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2305 45),Z7536,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3104 u108 108)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4564,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1642 80),Z6126,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2514 113),Z7774,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z6606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2780⟩,⟨⟨Z315,(R (R Z4002 u8 8) u72 72),Z315,Z315⟩,⟨Z1358,Z5136,Z1358,Z1358⟩,⟨(R u45 Z2089 45),(R (R Z7017 u44 44) u108 108),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2996⟩,⟨⟨Z551,Z4332,Z551,Z551⟩,⟨(R u93 Z1487 93),Z5598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R Z7604 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u84 Z920 84),(R Z4640 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1734,(R (R Z6207 u44 44) u108 108),Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z971 84),(R (R Z4762 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1788,Z6390,Z1788,Z1788⟩,⟨(R u113 Z2602 113),Z7833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3793,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1192,(R (R Z4854 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1961,Z6682,Z1961,Z1961⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z459,(R (R Z4025 u8 8) u72 72),Z459,Z459⟩,⟨Z1408,(R Z5260 u103 103),Z1408,Z1408⟩,⟨(R Z2183 u108 108),Z7309,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4388,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5990,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R (R Z7713 u44 44) u108 108),Z2435,Z2435⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4782 u8 8) u72 72),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1828,(R (R Z6506 u44 44) u108 108),Z1828,Z1828⟩,(R u84 Z2669 84)⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1278,Z1278⟩,⟨Z1987,(R (R Z6841 u44 44) u108 108),Z1987,Z1987⟩,Z2959⟩,⟨⟨(R u76 Z498 76),Z4130,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1442 76),Z5441,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2232,(R (R Z7494 u44 44) u108 108),Z2232,Z2232⟩,Z3080⟩,⟨⟨Z750,Z4491,Z750,Z750⟩,⟨(R u29 Z1567 29),Z6070,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),(R (R Z7750 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1863,(R Z6567 u64 64),Z1863,Z1863⟩,(R u56 Z2738 56)⟩,⟨⟨Z290,(R (R Z3984 u8 8) u72 72),Z290,Z290⟩,⟨Z1332,Z5070,Z1332,Z1332⟩,⟨(R u56 Z2042 56),(R Z6880 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2984⟩,⟨⟨(R Z534 u12 12),Z4216,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5479,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2314 109),(R (R Z7547 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4595,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z6142 u44 44) u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z7778 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R (R Z4835 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R (R Z6630 u44 44) u108 108),Z1924,Z1924⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z321 u8 8),(R (R Z4007 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1365,Z5146,Z1365,Z1365⟩,⟨(R u109 Z2121 109),Z7082,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3003⟩,⟨⟨Z557,(R Z4340 u103 103),Z557,Z557⟩,⟨(R u93 Z1493 93),Z5653,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z7611 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u84 Z924 84),Z4656,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1749,Z6242,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z7808,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,(R (R Z4769 u8 8) u72 72),Z988,Z988⟩,⟨Z1811,Z6414,Z1811,Z1811⟩,(R u113 Z2612 113)⟩,⟨⟨(R u76 Z176 76),Z3823,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1197 u88 88),(R (R (R Z4860 u8 8) u72 72) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1966,(R Z6698 u64 64),Z1966,Z1966⟩,(R u113 Z2927 113)⟩,⟨⟨Z476,(R (R Z4030 u8 8) u72 72),Z476,Z476⟩,⟨Z1412,Z5266,Z1412,Z1412⟩,⟨Z2187,Z7314,Z2187,Z2187⟩,(R u127 Z3044 127)⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4399,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),Z6006,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z7717 u44 44) u64 64) u108 108),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R (R Z4802 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1837,(R Z6530 u64 64),Z1837,Z1837⟩,(R u49 Z2682 49)⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R u93 Z1292 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1998,(R (R Z6856 u44 44) u108 108),Z1998,Z1998⟩,Z2965⟩,⟨⟨Z502,Z4147,Z502,Z502⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5451,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R Z2237 u108 108),Z7520,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3089⟩,⟨⟨Z776,(R Z4523 u103 103),Z776,Z776⟩,⟨(R u93 Z1590 93),Z6086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z7758 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1098 24),(R (R Z4820 u8 8) u72 72),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1868 u108 108),Z6578,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z294 u72 72),(R (R Z3992 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1342,Z5093,Z1342,Z1342⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6952 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2988⟩,⟨⟨(R u76 Z542 76),Z4231,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1473 29),Z5521,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6158,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z7790 u64 64),Z2522,Z2522⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z4840 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1937,(R (R Z6639 u44 44) u108 108),Z1937,Z1937⟩,(R u56 Z2797 56)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4011 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1380,Z5210,Z1380,Z1380⟩,⟨Z2136,(R (R Z7130 u44 44) u108 108),Z2136,Z2136⟩,Z3023⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4358,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1500,Z5691,Z1500,Z1500⟩,⟨Z2382,(R (R Z7616 u44 44) u108 108),Z2382,Z2382⟩,(R u127 Z3256 127)⟩,⟨⟨Z934,Z4687,Z934,Z934⟩,⟨Z1753,(R (R Z6266 u44 44) u108 108),Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1024 84),(R (R Z4773 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1815,Z6430,Z1815,Z1815⟩,(R u113 Z2616 113)⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3843,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u24 Z1203 24),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1971,(R Z6730 u64 64),Z1971,Z1971⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z480 u12 12),(R (R Z4038 u8 8) u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1420,Z5420,Z1420,Z1420⟩,⟨Z2209,(R Z7369 u64 64),Z2209,Z2209⟩,Z3056⟩,⟨⟨(R u80 Z712 80),Z4432,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),Z6030,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2476 80),(R Z7740 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),(R (R Z4806 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1845,(R (R Z6543 u44 44) u108 108),Z1845,Z1845⟩,(R u113 Z2714 113)⟩,⟨⟨Z265,Z3878,Z265,Z265⟩,⟨Z1307,(R (R Z4891 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2030,(R Z6862 u64 64),Z2030,Z2030⟩,Z2972⟩,⟨⟨Z510,Z4164,Z510,Z510⟩,⟨(R u76 Z1451 76),(R Z5456 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2241,(R (R Z7532 u44 44) u108 108),Z2241,Z2241⟩,(R Z3099 u108 108)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4543,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6102,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2510 113),Z7770,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1111 24),(R (R Z4826 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1873 45),Z6594,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2770⟩,⟨⟨Z298,(R (R Z3998 u8 8) u72 72),Z298,Z298⟩,⟨Z1354,Z5099,Z1354,Z1354⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6994 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2992⟩,⟨⟨(R u76 Z546 76),Z4314,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1483 29),Z5533,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3202⟩,⟨⟨(R Z904 u20 20),(R Z4627 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6194,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7798 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),(R (R Z4844 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1946 u46 46),(R (R Z6647 u44 44) u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z352 u103 103),(R (R Z4016 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1386,(R Z5214 u103 103),Z1386,Z1386⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R (R Z7157 u44 44) u64 64) u108 108),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3029⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4364,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1504 29),Z5714,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),Z7689,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z957 u20 20),(R (R Z4754 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1758,Z6350,Z1758,Z1758⟩,⟨(R u49 Z2577 49),(R (R Z7824 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z968 84),(R (R Z4759 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1763,Z6378,Z1763,Z1763⟩,⟨(R u49 Z2589 49),(R (R Z7830 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3765,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1187,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1956,Z6662,Z1956,Z1956⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R u65 Z447 65),(R (R Z4022 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5224,Z1403,Z1403⟩,⟨Z2179,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2179,Z2179⟩,Z3034⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4383,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1509 29),Z5954,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7707,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1035 84),(R (R Z4778 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1822,Z6494,Z1822,Z1822⟩,Z2662⟩,⟨⟨(R u65 Z221 65),Z3856,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z4874 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1976,(R Z6817 u64 64),Z1976,Z1976⟩,Z2953⟩,⟨⟨Z495,(R (R Z4043 u8 8) u72 72),Z495,Z495⟩,⟨(R (R Z1439 u12 12) u20 20),Z5434,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2229,(R (R Z7381 u44 44) u108 108),Z2229,Z2229⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4464,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z6058,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),(R Z7747 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,Z6562,Z1856,Z1856⟩,Z2734⟩,⟨⟨Z281,(R (R Z3980 u8 8) u72 72),Z281,Z281⟩,⟨Z1327,Z5058,Z1327,Z1327⟩,⟨(R u56 Z2036 56),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z2979⟩,⟨⟨Z530,Z4203,Z530,Z530⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5464,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2306 45),Z7537,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4566,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1644 80),Z6130,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2515 113),(R Z7775 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R (R Z4831 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z6614,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2781 u120 120)⟩,⟨⟨Z317,(R (R Z4003 u8 8) u72 72),Z317,Z317⟩,⟨Z1359,Z5138,Z1359,Z1359⟩,⟨(R u109 Z2110 109),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2997⟩,⟨⟨Z554,Z4334,Z554,Z554⟩,⟨(R u93 Z1489 93),Z5608,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R (R Z7605 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u84 Z921 84),(R Z4643 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z7803,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3553,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z972 84),(R (R Z4763 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1789,(R Z6398 u64 64),Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z7845 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3799,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1193,(R (R Z4856 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1962,(R Z6686 u64 64),Z1962,Z1962⟩,(R u49 Z2895 49)⟩,⟨⟨Z465,(R (R Z4026 u8 8) u72 72),Z465,Z465⟩,⟨Z1409,Z5261,Z1409,Z1409⟩,⟨(R Z2184 u108 108),Z7310,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3041⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4390 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5994,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z7714 u44 44) u108 108),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3303⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u84 Z1039 84),(R (R Z4799 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1830,Z6514,Z1830,Z1830⟩,(R u84 Z2670 84)⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1989,(R Z6847 u64 64),Z1989,Z1989⟩,Z2961⟩,⟨⟨(R u76 Z499 76),Z4132,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1443,Z5443,Z1443,Z1443⟩,⟨Z2233,(R Z7500 u64 64),Z2233,Z2233⟩,Z3082⟩,⟨⟨(R u80 Z755 80),Z4515,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2500 49),(R (R Z7751 u44 44) u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1091,(R (R Z4817 u8 8) u72 72),Z1091,Z1091⟩,⟨(R Z1865 u108 108),Z6570,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2747 56)⟩,⟨⟨Z291,(R (R Z3989 u8 8) u72 72),Z291,Z291⟩,⟨Z1335,Z5071,Z1335,Z1335⟩,⟨(R u56 Z2044 56),(R Z6931 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2985⟩,⟨⟨(R Z536 u12 12),(R Z4223 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),Z5496,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R (R Z7548 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z6146,Z1659,Z1659⟩,⟨(R u113 Z2519 113),(R (R Z7779 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),(R (R Z4836 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1931,(R (R Z6631 u44 44) u108 108),Z1931,Z1931⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z323 u8 8),(R (R Z4008 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1368,Z5148,Z1368,Z1368⟩,⟨(R u109 Z2122 109),(R (R Z7088 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3008⟩,⟨⟨Z558,Z4347,Z558,Z558⟩,⟨(R u93 Z1494 93),(R Z5655 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R (R Z7613 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u127 Z3245 127)⟩,⟨⟨Z926,Z4668,Z926,Z926⟩,⟨Z1750,Z6254,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z7809,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R (R Z4770 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1812 u103 103),Z6418,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3829,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1198 u88 88),(R (R Z4861 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1967,Z6702,Z1967,Z1967⟩,(R u113 Z2928 113)⟩,⟨⟨Z477,(R (R Z4031 u8 8) u72 72),Z477,Z477⟩,⟨Z1413,Z5310,Z1413,Z1413⟩,⟨(R Z2188 u108 108),Z7318,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3049⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4411,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1533 93),Z6010,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z7731 u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1839 u44 44),Z6534,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2705⟩,⟨⟨Z255,Z3875,Z255,Z255⟩,⟨(R u93 Z1293 93),(R (R Z4886 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1999,Z6857,Z1999,Z1999⟩,Z2968⟩,⟨⟨Z503,Z4152,Z503,Z503⟩,⟨(R u84 Z1448 84),Z5452,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2238 u108 108),(R Z7521 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3091⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4527,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1591 93),Z6090,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R Z7762 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3353⟩⟩,⟨⟨⟨Z87,Z3682,Z87,Z87⟩,⟨Z1101,(R (R Z4821 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z1869 u108 108),Z6582,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2754⟩,⟨⟨(R Z295 u72 72),(R (R Z3994 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1343,(R Z5094 u103 103),Z1343,Z1343⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6958 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2989⟩,⟨⟨(R u76 Z543 76),Z4243,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1475 29),Z5522,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R Z7560 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3195⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6166 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7793 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1940,(R (R Z6642 u44 44) u108 108),Z1940,Z1940⟩,(R u127 Z2828 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4012 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1381,Z5211,Z1381,Z1381⟩,⟨Z2145,(R Z7136 u64 64),Z2145,Z2145⟩,(R Z3025 u63 63)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4359,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1501 29),Z5708,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z936,Z4724,Z936,Z936⟩,⟨Z1755,Z6270,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z7820 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1025 84),(R (R Z4774 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1817 u103 103),Z6434,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2617 113)⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4869 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1972,(R Z6747 u64 64),Z1972,Z1972⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z483 u12 12),(R (R Z4039 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1426,Z5421,Z1426,Z1426⟩,⟨(R Z2210 u44 44),(R (R Z7370 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3061⟩,⟨⟨Z715,Z4435,Z715,Z715⟩,⟨Z1552,Z6034,Z1552,Z1552⟩,⟨(R u80 Z2477 80),(R (R Z7741 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),(R (R Z4807 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,Z6546,Z1847,Z1847⟩,(R u113 Z2719 113)⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z1311,(R (R Z4892 u8 8) u72 72),Z1311,Z1311⟩,⟨Z2031,(R (R Z6863 u44 44) u108 108),Z2031,Z2031⟩,Z2973⟩,⟨⟨Z512,Z4180,Z512,Z512⟩,⟨Z1452,Z5457,Z1452,Z1452⟩,⟨(R u45 Z2302 45),Z7533,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4553,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6106,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2511 113),Z7771,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3370⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z4827 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R Z6598 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2777⟩,⟨⟨(R Z299 u72 72),(R (R Z3999 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7008 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z2993⟩,⟨⟨(R u76 Z547 76),Z4316,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1484 93),Z5535,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7596 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z905 u20 20),(R Z4628 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6198,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7799 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),(R (R Z4846 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1948 u46 46),(R (R (R Z6650 u44 44) u64 64) u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨(R (R Z2158 u44 44) u46 46),Z7206,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,(R u127 Z3030 127)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4371,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5730 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R Z7690 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z958 u20 20),(R (R Z4755 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1759,Z6358,Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R (R Z7825 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32830 ok32830)
