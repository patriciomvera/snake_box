import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s21814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900818886352863248) (lf 57349) (lf 57349)) (node (lf 16308936883) (lf 123159664394326) (lf 16308936883) (lf 16308936883)) (lf 1826911) (lf 3391773)) (node (node (lf 81000834017446539126980612) (lf 95668115193886) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16980091061) (lf 792711607997562894) (lf 16980091061) (lf 16980091061)) (lf 7986815079) (lf 3211601)) (node (node (lf 10478020865789331144716) (lf 105564659515436) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5436416069) (lf 1044942876092203076) (lf 5436416069) (lf 5436416069)) (lf 131407344877742) (lf 918841536836894748)) (node (node (lf 15637749925) (lf 138550545711156) (lf 15637749925) (lf 15637749925)) (node (lf 7852433429) (lf 7674638245168773726220) (lf 7852433429) (lf 7852433429)) (lf 8121131113) (lf 12215148598))) (node (node (node (lf 1335435) (lf 14227767312) (lf 1335435) (lf 1335435)) (node (lf 12819292327) (lf 85221546491912) (lf 12819292327) (lf 12819292327)) (lf 1843297) (lf 3326245)) (node (node (lf 43433863667727) (lf 123155906297886) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953575599) (lf 129752774836244) (lf 12953575599) (lf 12953575599)) (lf 1621361843598311524) (lf 3342697)) (node (node (lf 1843359) (lf 139649520484396) (lf 1843359) (lf 1843359)) (node (lf 5302231115) (lf 1062977065811017832) (lf 5302231115) (lf 5302231115)) (lf 136905641320629) (lf 95668787241006)) (node (node (lf 90671650296583557193433100) (lf 7822338327135587500096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14899929298) (lf 792723697592205334) (lf 14899929298) (lf 14899929298)) (lf 1139548161054703836) (lf 13691543628))) (node (node (node (lf 13221798021) (lf 7895981168451274506268) (lf 13221798021) (lf 13221798021)) (node (lf 2040001) (lf 127553751547912) (lf 2040001) (lf 2040001)) (lf 1990887) (lf 3359031)) (node (node (lf 44531361898505) (lf 1116991674909655092) (lf 44531361898505) (lf 44531361898505)) (node (lf 1728707) (lf 882795697320525860) (lf 1728707) (lf 1728707)) (lf 1925227) (lf 3359103)) (node (node (lf 10773348923200854310916) (lf 109962840309806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8117504253868195217548) (lf 1130538762373087342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69827109511223) (lf 900814494413422636)) (node (node (lf 61026184060967) (lf 138551351017536) (lf 61026184060967) (lf 61026184060967)) (node (lf 104576584825608356753915930) (lf 9002947946860493013028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523849793) (lf 16644595832))) (node (node (node (lf 9740205138888510980100) (lf 109961632350236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466523) (lf 792718755963994124) (lf 1466523) (lf 1466523)) (lf 7852564549) (lf 3293509)) (node (node (lf 10182981059645083369476) (lf 14362673238) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412670172895966150788) (lf 1130534359494672422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307497500845) (lf 123156241842192)) (node (node (lf 127005338443943) (lf 138550143057966) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750395921) (lf 1044942872669356040) (lf 53331750395921) (lf 53331750395921)) (lf 140204310323383) (lf 107214061289518)) (node (node (lf 35737416622125) (lf 117661435084876) (lf 35737416622125) (lf 35737416622125)) (lf 6510321741) (lf 3211529) (lf 94569274638352)))) (node (node (node (node (lf 286739) (lf 12214255632) (lf 286739) (lf 286739)) (node (lf 29140480991253) (lf 139652339056726) (lf 29140480991253) (lf 29140480991253)) (lf 6376054863) (lf 3522845)) (node (node (lf 918820095354028164) (lf 8264961087021922041886) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564735) (lf 1062934733740933134) (lf 1564735) (lf 1564735)) (lf 909415) (lf 3277145)) (node (node (lf 12684861581) (lf 918828887218683948) (lf 12684861581) (lf 12684861581)) (node (lf 4899512329) (lf 1071964473856475204) (lf 4899512329) (lf 4899512329)) (lf 7986913395) (lf 774708756708950046)) (node (node (lf 3154485291) (lf 105565330604086) (lf 3154485291) (lf 3154485291)) (node (lf 1098999269653364932) (lf 792711602964168718) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712130793) (lf 963875884313002048))) (node (node (node (lf 1089541) (lf 15033171984) (lf 1089541) (lf 1089541)) (node (lf 16711606453) (lf 10402037768) (lf 16711606453) (lf 16711606453)) (lf 123709958095056) (lf 3309863)) (node (node (lf 96217938911371) (lf 139648580960286) (lf 96217938911371) (lf 96217938911371)) (node (lf 17114325175) (lf 91269867290646) (lf 17114325175) (lf 17114325175)) (lf 1621361843598295112) (lf 3244399)) (node (node (lf 1843393) (lf 819750794927980590) (lf 1843393) (lf 1843393)) (node (lf 44535388872717) (lf 1130537662458789992) (lf 44535388872717) (lf 44535388872717)) (lf 139104933028053) (lf 109964250382408)) (node (node (lf 130304007577765) (lf 954868679756595264) (lf 130304007577765) (lf 130304007577765)) (node (lf 135254830145746) (lf 1108015258624950294) (lf 135254830145746) (lf 135254830145746)) (lf 9335178535360133824700) (lf 963886881576763476))) (node (node (node (lf 1543577607) (lf 95667980976156) (lf 1543577607) (lf 1543577607)) (node (lf 499763) (lf 130852286480392) (lf 499763) (lf 499763)) (lf 1925315) (lf 3391803)) (node (node (lf 44533509398541) (lf 12886278208) (lf 44533509398541) (lf 44533509398541)) (node (lf 11953940565910847266820) (lf 1098968479434702884) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040943819) (lf 89620801110032)) (node (node (lf 125905692598437) (lf 963865983540903982) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449747535) (lf 936825693675814920) (lf 7449747535) (lf 7449747535)) (lf 113038991888536552793096246) (lf 107213927071788)) (node (node (lf 61026049777679) (lf 1135017065582280776) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810587) (lf 9076897053841562697766) (lf 1810587) (lf 1810587)) (lf 8389599329) (lf 17047249022))) (node (node (node (lf 1138699) (lf 8265096193911231774748) (lf 1138699) (lf 1138699)) (node (lf 1548349) (lf 1062934733606715404) (lf 1548349) (lf 1548349)) (lf 16443580645) (lf 3227975)) (node (node (lf 47832447049751) (lf 16644374648) (lf 47832447049751) (lf 47832447049751)) (node (lf 1468229559387750406) (lf 1130538757541249062) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 1067481769849749676) (lf 136350381572112)) (node (node (lf 8486322024707362447522) (lf 105565196386356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15034097868) (lf 1107993268392067080) (lf 15034097868) (lf 15034097868)) (lf 9372063017957968363702) (lf 13087653934)) (node (node (lf 1369121227842879504) (lf 139651667968076) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6241755165) (lf 3326217) (lf 116559507521552)))) (node (node (node (node (lf 1204357) (lf 954873077803057168) (lf 1204357) (lf 1204357)) (node (lf 134702322573477) (lf 139653010145376) (lf 134702322573477) (lf 134702322573477)) (lf 6375989279) (lf 3473695)) (node (node (lf 918828892453707908) (lf 7822320294045380313118) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8523358271) (lf 91269867290644) (lf 8523358271) (lf 8523358271)) (lf 16040927463) (lf 3539291)) (node (node (lf 10551816850382935736334) (lf 9298077842039919706156) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7047028745) (lf 1044949473161969744) (lf 7047028745) (lf 7047028745)) (lf 16577880243) (lf 819744752982736926)) (node (node (lf 15772016811) (lf 12214452278) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653364932) (lf 7674638246268285353998) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1007731) (lf 1116998271643877440))) (node (node (node (lf 4630585349) (lf 17046683664) (lf 4630585349) (lf 4630585349)) (node (lf 2039991) (lf 91269867290632) (lf 2039991) (lf 2039991)) (lf 843811) (lf 3457325)) (node (node (lf 95667109314694) (lf 963864889532268588) (lf 95667109314694) (lf 95667109314694)) (node (lf 1581121) (lf 114359611818006) (lf 1581121) (lf 1581121)) (lf 128108474212521) (lf 3277173)) (node (node (lf 319523) (lf 7822284274044454305838) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947084) (lf 1130534364192292972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664461493) (lf 123156577935456)) (node (node (lf 8707709976289488486564) (lf 7896161332227578953792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8120967255) (lf 7674638258362913259556) (lf 8120967255) (lf 8120967255)) (lf 140204310388959) (lf 14362894422))) (node (node (node (lf 122887) (lf 100066027552796) (lf 122887) (lf 122887)) (node (lf 1548467) (lf 135250333057032) (lf 1548467) (lf 1548467)) (lf 8929278100447367282850) (lf 3408193)) (node (node (lf 10035389090457605750792) (lf 954873083440300104) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 112713432342661) (lf 1130511269750145062) (lf 112713432342661) (lf 112713432342661)) (lf 68726792233005) (lf 107214061027344)) (node (node (lf 8412526040113757855906) (lf 8265096203806836424750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731087) (lf 127550328307720) (lf 7449731087) (lf 7449731087)) (lf 140204444672215) (lf 11544059948)) (node (node (lf 131403519221903) (lf 123158724870216) (lf 131403519221903) (lf 131403519221903)) (node (lf 1826971) (lf 9076861041537218084932) (lf 1826971) (lf 1826971)) (lf 3162371) (lf 92369445945360))) (node (node (node (lf 1155085) (lf 138548935098396) (lf 1155085) (lf 1155085)) (node (lf 8389140541) (lf 1107970729880502284) (lf 8389140541) (lf 8389140541)) (lf 15906676933) (lf 3375437)) (node (node (lf 1269787) (lf 7527055302971760164908) (lf 1269787) (lf 1269787)) (node (lf 7047028805) (lf 1044931880975925296) (lf 7047028805) (lf 7047028805)) (lf 1957999) (lf 774708756574732316)) (node (node (lf 97318121824421) (lf 9150503893848021368884) (lf 97318121824421) (lf 97318121824421)) (node (lf 16309199059) (lf 7674485122781442850828) (lf 16309199059) (lf 16309199059)) (lf 2039929) (lf 864790095440904244)) (node (node (lf 106114751766697) (lf 16643981390) (lf 106114751766697) (lf 106114751766697)) (lf 16980386013) (lf 3244303) (lf 94563234840592)))) (node (node (node (node (lf 1204359) (lf 13690830864) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 85221681618958) (lf 65424633159703) (lf 65424633159703)) (lf 15101321375) (lf 3195173)) (node (node (lf 43433863553039) (lf 10603839518) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228243487) (lf 138001863180308) (lf 4228243487) (lf 4228243487)) (lf 16040911015) (lf 3195235)) (node (node (lf 999903581552459918) (lf 117659287601196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15570903236) (lf 1130534362313244752) (lf 15570903236) (lf 15570903236)) (lf 66528305913909) (lf 13087522846)) (node (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 712727) (lf 9076861011850404134926) (lf 712727) (lf 712727)) (lf 2056435) (lf 109962102161480))) (node (node (node (lf 4630683653) (lf 918826693429919772) (lf 4630683653) (lf 4630683653)) (node (lf 16711590057) (lf 107762541953032) (lf 16711590057) (lf 16711590057)) (lf 1990885) (lf 3178801)) (node (node (lf 9346855575561) (lf 954858789789138990) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581245) (lf 130852286480406) (lf 1581245) (lf 1581245)) (lf 1049465172316979368) (lf 3449251)) (node (node (lf 1400995) (lf 9150449847353957941294) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 1108015261108060268) (lf 114912724033677) (lf 114912724033677)) (lf 9150688575524852891828) (lf 783720904101576748)) (node (node (lf 8707709976289488437388) (lf 117660629778496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549304248285167688) (lf 9076590807967389319204) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 1148555359906676926) (lf 1117015863829921888))) (node (node (node (lf 11208351879) (lf 9150449837458353291292) (lf 11208351879) (lf 11208351879)) (node (lf 1564843) (lf 85221546573836) (lf 1564843) (lf 1564843)) (lf 7047258181) (lf 3178821)) (node (node (lf 29139004465171) (lf 117659019165774) (lf 29139004465171) (lf 29139004465171)) (node (lf 117111747289221) (lf 1130531060959739942) (lf 117111747289221) (lf 117111747289221)) (lf 139104127639725) (lf 109962102112272)) (node (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 882802288551657480) (lf 53331750412365) (lf 53331750412365)) (lf 140204310421719) (lf 1144008874291871788)) (node (node (lf 8781505959783715651750) (lf 13690847308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663131) (lf 9076897092324469669996) (lf 1663131) (lf 1663131)) (lf 3285391) (lf 1116978477548142608))) (node (node (node (lf 24740957921293) (lf 11275583518) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107741) (lf 738675560569667598) (lf 8389107741) (lf 8389107741)) (lf 15369543845) (lf 3359055)) (node (node (lf 1302683) (lf 9150395803058917769260) (lf 1302683) (lf 1302683)) (node (lf 5436416009) (lf 1098975076504469552) (lf 5436416009) (lf 5436416009)) (lf 140203773485231) (lf 810737553593761820)) (node (node (lf 128104984289447) (lf 116560312827956) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 6493992581253686394892) (lf 1744981) (lf 1744981)) (lf 991351) (lf 1135006073083625524)) (node (node (lf 105564995961000) (lf 123159530176596) (lf 105564995961000) (lf 105564995961000)) (lf 14832803997) (lf 3277077) (lf 95662746484752))))) (node (node (node (node (node (lf 90117) (lf 12080021520) (lf 90117) (lf 90117)) (node (lf 16308953267) (lf 9150593984532266614870) (lf 16308953267) (lf 16308953267)) (lf 6510338135) (lf 3440925)) (node (node (lf 112711552835717) (lf 9371729702649489375262) (lf 112711552835717) (lf 112711552835717)) (node (lf 12684992669) (lf 882790748645785614) (lf 12684992669) (lf 12684992669)) (lf 860263) (lf 3244369)) (node (node (lf 10478164998020038606868) (lf 7527172396562072010796) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729796874309) (lf 1130531062973005892) (lf 57729796874309) (lf 57729796874309)) (lf 139654017663150) (lf 10940022812)) (node (node (lf 15637815465) (lf 139650057355316) (lf 15637815465) (lf 15637815465)) (node (lf 64327135043605) (lf 8560172032700990390284) (lf 64327135043605) (lf 64327135043605)) (lf 991337) (lf 1116992774085738550))) (node (node (node (lf 1597579) (lf 1117009263874179088) (lf 1597579) (lf 1597579)) (node (lf 16577388711) (lf 137998104625160) (lf 16577388711) (lf 16577388711)) (lf 794705) (lf 3162407)) (node (node (lf 81604190059559036492267526) (lf 9371954882630858309662) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953575583) (lf 130852286480404) (lf 12953575583) (lf 12953575583)) (lf 1621353597059760200) (lf 3244397)) (node (node (lf 15101075615) (lf 7379508373079091216430) (lf 15101075615) (lf 15101075615)) (node (lf 15772262603) (lf 1071984265065775208) (lf 15772262603) (lf 15772262603)) (lf 139104664576213) (lf 107214062026798)) (node (node (lf 90673421238059478307651596) (lf 7896125303430559924288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135254830145746) (lf 936838887815544854) (lf 135254830145746) (lf 135254830145746)) (lf 1139548161054703804) (lf 13691805772))) (node (node (node (lf 107763146522757) (lf 94568469331996) (lf 107763146522757) (lf 107763146522757)) (node (lf 2039977) (lf 138004279394312) (lf 2039977) (lf 2039977)) (lf 1892547) (lf 3408183)) (node (node (lf 44533509398543) (lf 954863187835650102) (lf 44533509398543) (lf 44533509398543)) (node (lf 1613893) (lf 1044925283906158628) (lf 1613893) (lf 1613893)) (lf 7449976939) (lf 3383707)) (node (node (lf 10773348927598900822020) (lf 9298059828740921819182) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8707854109071898132620) (lf 1130538762775740532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528440148023) (lf 918828892922937388)) (node (node (lf 61026184060943) (lf 139650862661696) (lf 61026184060943) (lf 61026184060943)) (node (lf 1827037) (lf 9076734923155465437220) (lf 1827037) (lf 1827037)) (lf 8523817057) (lf 16912769148))) (node (node (node (lf 1188989884648439812) (lf 112160655638556) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400987) (lf 882790748511567884) (lf 1400987) (lf 1400987)) (lf 7852564517) (lf 3342661)) (node (node (lf 30238650327059) (lf 15033761888) (lf 30238650327059) (lf 30238650327059)) (node (lf 5839118409) (lf 1098969578946330662) (lf 5839118409) (lf 5839118409)) (lf 139104127393965) (lf 123158389325840)) (node (node (lf 100616656707719) (lf 139649654702126) (lf 100616656707719) (lf 100616656707719)) (node (lf 12396576851988690042896) (lf 1062957271447273480) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140204310192311) (lf 954858789453594670)) (node (node (lf 26941189365777) (lf 123158993305676) (lf 26941189365777) (lf 26941189365777)) (lf 6510321693) (lf 3227913) (lf 109962437656592)))) (node (node (node (node (lf 9518673074317735018500) (lf 12885426192) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 64324987297813) (lf 9372062999808240975958) (lf 64324987297813) (lf 64324987297813)) (lf 8523604055) (lf 3359007)) (node (node (lf 918828891447050372) (lf 100066161770526) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362592311) (lf 1071941932995690510) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 3293529)) (node (node (lf 14832345229) (lf 8265060173910305767468) (lf 14832345229) (lf 14832345229)) (node (lf 57729259970569) (lf 1130534361507938372) (lf 57729259970569) (lf 57729259970569)) (lf 16577896691) (lf 878296495940796446)) (node (node (lf 3020251147) (lf 9150449851752004452406) (lf 3020251147) (lf 3020251147)) (node (lf 120960574963908) (lf 6493992582353198022670) (lf 120960574963908) (lf 120960574963908)) (lf 16712114409) (lf 1008911880586788928))) (node (node (node (lf 872488965) (lf 1117015860944044048) (lf 872488965) (lf 872488965)) (node (lf 1581239) (lf 16844488712) (lf 1581239) (lf 1581239)) (lf 843877) (lf 3326247)) (node (node (lf 96217938911367) (lf 783720904437121068) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819226783) (lf 96767425511446) (lf 12819226783) (lf 12819226783)) (lf 136904835915977) (lf 3285391)) (node (node (lf 123158188507292) (lf 8264961095818015064110) (lf 123158188507292) (lf 123158188507292)) (node (lf 59928820162573) (lf 1108013062084804712) (lf 59928820162573) (lf 59928820162573)) (lf 139104933028021) (lf 112161461657676)) (node (node (lf 103915460010125) (lf 963875879145553984) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510272597) (lf 6494001601647080685604) (lf 6510272597) (lf 6510272597)) (lf 2089087) (lf 1008922875703066708))) (node (node (node (lf 2617319431) (lf 8264952078723155656732) (lf 2617319431) (lf 2617319431)) (node (lf 516147) (lf 138004682096648) (lf 516147) (lf 516147)) (lf 1925283) (lf 3506491)) (node (node (lf 44533509398537) (lf 1135012670488936512) (lf 44533509398537) (lf 44533509398537)) (node (lf 11953940565911115702276) (lf 792724804284579878) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040943787) (lf 94568939094032)) (node (node (lf 99517145063557) (lf 11677581358) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436465167) (lf 792711602964119560) (lf 5436465167) (lf 5436465167)) (lf 140204444672243) (lf 954857689941966892)) (node (node (lf 91277957943850287122169870) (lf 116561655005256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1827027) (lf 9076861030542101807152) (lf 1827027) (lf 1827027)) (lf 8389599297) (lf 1135043456478969976))) (node (node (node (lf 1006739467) (lf 117658213859356) (lf 1006739467) (lf 1006739467)) (node (lf 4362575925) (lf 1071941932861472780) (lf 4362575925) (lf 4362575925)) (lf 15638241477) (lf 3260743)) (node (node (lf 10256632915856606773254) (lf 16912810108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1646665) (lf 882802294390292528) (lf 1646665) (lf 1646665)) (lf 1135037413930401964) (lf 138549404860432)) (node (node (lf 8486285992611741450374) (lf 109963242962996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15034097864) (lf 1044949469739221000) (lf 15034097864) (lf 15034097864)) (lf 9372063017957968232630) (lf 1116988376039227438)) (node (node (lf 1369129474381414416) (lf 14227767374) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 8389369885) (lf 3195149) (lf 1376272)))) (node (node (node (node (lf 1335429) (lf 1008916274136809488) (lf 1335429) (lf 1335429)) (node (lf 16443154597) (lf 138555109113976) (lf 16443154597) (lf 16443154597)) (lf 8523603999) (lf 3490079)) (node (node (lf 1171471) (lf 109961766567966) (lf 1171471) (lf 1171471)) (node (lf 4228309039) (lf 137999849668628) (lf 4228309039) (lf 4228309039)) (lf 16577798375) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 9371864818334892130348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035269) (lf 1130531063778312272) (lf 128107132035269) (lf 128107132035269)) (lf 9224480056519836713138) (lf 864780749256523806)) (node (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 134155184283844) (lf 8781442890692871716878) (lf 134155184283844) (lf 134155184283844)) (lf 1007723) (lf 1135012670153392192))) (node (node (node (lf 1409392645) (lf 86871887822876) (lf 1409392645) (lf 1409392645)) (node (lf 1581237) (lf 137999849668616) (lf 1581237) (lf 1581237)) (lf 13060808272824844976162) (lf 3359023)) (node (node (lf 95668115988618) (lf 11544100908) (lf 95668115988618) (lf 95668115988618)) (node (lf 1441187619047702576) (lf 127553751547926) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 136904835670185) (lf 3211639)) (node (node (lf 352291) (lf 7896071250339426730030) (lf 352291) (lf 352291)) (node (lf 114912724082885) (lf 1099008061853302892) (lf 114912724082885) (lf 114912724082885)) (lf 139104664330421) (lf 1376419)) (node (node (lf 8707655931444491223180) (lf 116561118134336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120885321) (lf 8560081973902582349860) (lf 8120885321) (lf 8120885321)) (lf 1148555360443678942) (lf 1144031966183538774))) (node (node (node (lf 2617434119) (lf 7822284264148849655836) (lf 2617434119) (lf 2617434119)) (node (lf 1548459) (lf 138005219033096) (lf 1548459) (lf 1548459)) (lf 1876069) (lf 3440961)) (node (node (lf 1204243) (lf 963880282695057480) (lf 1204243) (lf 1204243)) (node (lf 117111478853765) (lf 936839992360697894) (lf 117111478853765) (lf 117111478853765)) (lf 13429788191944845590572) (lf 98966985670672)) (node (node (lf 8412490009117514285188) (lf 116559910174766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644900102929465358) (lf 96760244649992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140204444672183) (lf 13087637548)) (node (node (lf 131403384938639) (lf 136352864600136) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728715) (lf 9076861048134287851600) (lf 1728715) (lf 1728715)) (lf 3187075) (lf 900805692213133328))) (node (node (node (lf 15944059559947) (lf 139648446742556) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094074925) (lf 1130538755796418572) (lf 4094074925) (lf 4094074925)) (lf 15906676901) (lf 3391821)) (node (node (lf 237595) (lf 95669054717996) (lf 237595) (lf 237595)) (node (lf 4899512329) (lf 1130531061630828592) (lf 4899512329) (lf 4899512329)) (lf 69826438094895) (lf 878296495806578716)) (node (node (lf 11342766245) (lf 1008905279020580916) (lf 11342766245) (lf 11342766245)) (node (lf 14295916691) (lf 738667307118788620) (lf 14295916691) (lf 14295916691)) (lf 8121147509) (lf 1008905283517022260)) (node (node (lf 864788446912544936) (lf 16912449614) (lf 864788446912544936) (lf 864788446912544936)) (lf 15101304989) (lf 3408145) (lf 11543085072)))) (node (node (node (node (lf 1335431) (lf 1117004865827602448) (lf 1335431) (lf 1335431)) (node (lf 11437260579116744491030) (lf 90170356359204) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 17114587351) (lf 3227941)) (node (node (lf 25840603750411) (lf 1144001175227056158) (lf 25840603750411) (lf 25840603750411)) (node (lf 8523341871) (lf 138002668584980) (lf 8523341871) (lf 8523341871)) (lf 16577781927) (lf 3178857)) (node (node (lf 1302685) (lf 123156845821996) (lf 1302685) (lf 1302685)) (node (lf 15570960585) (lf 1130537660848177232) (lf 15570960585) (lf 15570960585)) (lf 68727329169461) (lf 1116982328389730334)) (node (node (lf 59926672416805) (lf 138550679928886) (lf 59926672416805) (lf 59926672416805)) (node (lf 7986667543) (lf 792723697592205332) (lf 7986667543) (lf 7986667543)) (lf 2056427) (lf 109964249645128))) (node (node (node (lf 4630814725) (lf 954855490448949276) (lf 4630814725) (lf 4630814725)) (node (lf 2039989) (lf 138001863180296) (lf 2039989) (lf 2039989)) (lf 1876163) (lf 3244337)) (node (node (lf 26939175854093) (lf 11678318638) (lf 26939175854093) (lf 26939175854093)) (node (lf 1581233) (lf 138004682096662) (lf 1581233) (lf 1581233)) (lf 9150634525732254580904) (lf 3187075)) (node (node (lf 1466531) (lf 9371810776238875213870) (lf 1466531) (lf 1466531)) (node (lf 130306155323533) (lf 1108015258960576620) (lf 130306155323533) (lf 130306155323533)) (lf 9298262528114529304756) (lf 878297596391964716)) (node (node (lf 1433647) (lf 9150548936441364922432) (lf 1433647) (lf 1433647)) (node (lf 1549304248956272712) (lf 8560226089090658467876) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 9408965512754617893054) (lf 1135030262339436640))) (node (node (node (lf 11141234823) (lf 9371810766343270563868) (lf 11141234823) (lf 11141234823)) (node (lf 1564827) (lf 738675560435449868) (lf 1564827) (lf 1564827)) (lf 7047258149) (lf 3195205)) (node (node (lf 46731190509587) (lf 1376334) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412670172896167502018) (lf 1062940781927301158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 130307900154029) (lf 109964249595920)) (node (node (lf 10847144907794593103878) (lf 9150593962542034059310) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535523155985) (lf 936845484885409800) (lf 44535523155985) (lf 44535523155985)) (lf 140204310421687) (lf 810743601377476654)) (node (node (lf 8781505959783715651726) (lf 1117004865827618892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9224371956932425629850) (lf 9076897093423981297774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935) (lf 900806791724777488))) (node (node (node (lf 42333143965709) (lf 7379472335485979164702) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953559213) (lf 747682759824424974) (lf 12953559213) (lf 12953559213)) (lf 9003074085041038983332) (lf 3457359)) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 860233) (lf 1130537658700693552) (lf 860233) (lf 860233)) (lf 140203773452463) (lf 819744752848519196)) (node (node (lf 15637749927) (lf 117659824472116) (lf 15637749927) (lf 15637749927)) (node (lf 5704933445) (lf 7674584201973245181964) (lf 5704933445) (lf 5704933445)) (lf 8121147497) (lf 1144013272338382900)) (node (node (lf 105564995944616) (lf 136353669906516) (lf 105564995944616) (lf 105564995944616)) (lf 16980353229) (lf 3162391) (lf 11677319184))))) (node (node (node (node (node (lf 155653) (lf 1116991671687872528) (lf 155653) (lf 155653)) (node (lf 8929043885775664726162) (lf 136353804124246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510338127) (lf 3473693)) (node (node (lf 112711552966797) (lf 98966650126366) (lf 112711552966797) (lf 112711552966797)) (node (lf 16980091053) (lf 936833944174329870) (lf 16980091053) (lf 16980091053)) (lf 7047274535) (lf 3178841)) (node (node (lf 10478164998020038606860) (lf 900814488709169196) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120437257) (lf 1062957274601717828) (lf 44535120437257) (lf 44535120437257)) (lf 139654017630382) (lf 13087506460)) (node (node (lf 1044931881915957412) (lf 9298276004821570879540) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 134704470319301) (lf 8560226075896518934540) (lf 134704470319301) (lf 134704470319301)) (lf 136905775554793) (lf 1135007172595253302))) (node (node (node (lf 1597587) (lf 14362001424) (lf 1597587) (lf 1597587)) (node (lf 12282405033) (lf 85221680726024) (lf 12282405033) (lf 12282405033)) (lf 15101321425) (lf 3211559)) (node (node (lf 81605370651179753903570950) (lf 136350046027806) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 17114341567) (lf 138005084798996) (lf 17114341567) (lf 17114341567)) (lf 13282196222757368004680) (lf 3309933)) (node (node (lf 1581213) (lf 8264952088618760306734) (lf 1581213) (lf 1581213)) (node (lf 1053954476615417994) (lf 1130534363923857512) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104664576181) (lf 100066832859171)) (node (node (lf 103915728511141) (lf 112163071557696) (lf 103915728511141) (lf 103915728511141)) (node (lf 16510542034) (lf 1044931877552914454) (lf 16510542034) (lf 16510542034)) (lf 1139548161054572732) (lf 1335374))) (node (node (node (lf 1105927) (lf 9150359765465805717532) (lf 1105927) (lf 1105927)) (node (lf 1116998272919437480) (lf 129752774836232) (lf 1116998272919437480) (lf 1116998272919437480)) (lf 1892515) (lf 3424567)) (node (node (lf 26939175837705) (lf 12215189558) (lf 26939175837705) (lf 26939175837705)) (node (lf 11953868503918762827780) (lf 1062939682415673380) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16040960235) (lf 3506559)) (node (node (lf 99517413531813) (lf 8265060175009817395246) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854107422429315212) (lf 639588113840177160) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826975031351) (lf 918841537910636588)) (node (node (lf 25841409253391) (lf 9298276011418640646208) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810643) (lf 9076861023945032040484) (lf 1810643) (lf 1810643)) (lf 8523817025) (lf 16913031292))) (node (node (node (lf 1188989885118226438) (lf 9150503880653881835548) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 2056363) (lf 936833944040112140) (lf 2056363) (lf 2056363)) (lf 6778560549) (lf 3162439)) (node (node (lf 47830836371475) (lf 1135030262674980960) (lf 47830836371475) (lf 47830836371475)) (node (lf 1468220762757857286) (lf 1130537658029604902) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 1135037413930598604) (lf 1335312)) (node (node (lf 127004935774343) (lf 100067638165556) (lf 127004935774343) (lf 127004935774343)) (node (lf 123709085556937) (lf 1071964470836232200) (lf 123709085556937) (lf 123709085556937)) (lf 135805189939383) (lf 1008901984982138926)) (node (node (lf 35737416622097) (lf 136353133035596) (lf 35737416622097) (lf 35737416622097)) (lf 6241820749) (lf 3260681) (lf 112161460944912)))) (node (node (node (node (lf 1106053) (lf 918844280247222288) (lf 1106053) (lf 1106053)) (node (lf 11363464594523139899412) (lf 136354475212896) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376054815) (lf 3408159)) (node (node (lf 918828892453707914) (lf 7896071241543333707806) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362592303) (lf 1130534357884059662) (lf 4362592303) (lf 4362592303)) (lf 974951) (lf 3359067)) (node (node (lf 990895282651873420) (lf 112161729380396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047094345) (lf 1130537660042870852) (lf 7047094345) (lf 7047094345)) (lf 16443662515) (lf 783715955963707422)) (node (node (lf 11745468587) (lf 109963377180726) (lf 11745468587) (lf 11745468587)) (node (lf 134155184283858) (lf 7674584203072756809742) (lf 134155184283858) (lf 134155184283858)) (lf 1024123) (lf 12886237248))) (node (node (node (lf 1409359877) (lf 16643981328) (lf 1409359877) (lf 1409359877)) (node (lf 1499305) (lf 10402054152) (lf 1499305) (lf 1499305)) (lf 876645) (lf 3375405)) (node (node (lf 783713206178758790) (lf 900814494748966956) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 17114325167) (lf 138000520839190) (lf 17114325167) (lf 17114325167)) (lf 136904835899593) (lf 3342703)) (node (node (lf 1335331) (lf 100067235512366) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 1130538761970434152) (lf 59928551661581) (lf 59928551661581)) (lf 136905641074869) (lf 11275624526)) (node (node (lf 130303739076749) (lf 12885540928) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167561) (lf 7674593222366639472676) (lf 5839167561) (lf 5839167561)) (lf 8523800687) (lf 1135023667417153620))) (node (node (node (lf 73735) (lf 98966515908636) (lf 73735) (lf 73735)) (node (lf 94905178124558540946620442) (lf 134150821412872) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990851) (lf 3350935)) (node (node (lf 10035244958226898321416) (lf 1144019869743693888) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 117111747322053) (lf 1130500274633703462) (lf 117111747322053) (lf 117111747322053)) (lf 9224444023324234301610) (lf 107213926793232)) (node (node (lf 99517413499013) (lf 1144009971320078382) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731147) (lf 882783596853706760) (lf 7449731147) (lf 7449731147)) (lf 136905775538359) (lf 963864889196724268)) (node (node (lf 97318524477583) (lf 8265105225299742343240) (lf 97318524477583) (lf 97318524477583)) (node (lf 1827019) (lf 9076897059339120836656) (lf 1827019) (lf 1827019)) (lf 8389402689) (lf 1144050655733727352))) (node (node (node (lf 9597722763) (lf 123155772080156) (lf 9597722763) (lf 9597722763)) (node (lf 4362575917) (lf 1130534357749841932) (lf 4362575917) (lf 4362575917)) (lf 15638241445) (lf 3293511)) (node (node (lf 10256777031044682629126) (lf 17047027838) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5436416069) (lf 1130511270421233712) (lf 5436416069) (lf 5436416069)) (lf 9298226494919463764140) (lf 734173611149213724)) (node (node (lf 8486322021408760414342) (lf 8265060178308352278580) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839167571) (lf 1108015258624950280) (lf 5839167571) (lf 5839167571)) (lf 9150697582724241866934) (lf 1135002774548742190)) (node (node (lf 97318524526761) (lf 14362001486) (lf 97318524526761) (lf 97318524526761)) (lf 15101305045) (lf 3244301) (lf 900814488306286608)))) (node (node (node (node (lf 1597573) (lf 13422362640) (lf 1597573) (lf 1597573)) (node (lf 1098981675319574692) (lf 139654620758136) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15101321431) (lf 3522847)) (node (node (lf 25840603766799) (lf 112160789856286) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228309023) (lf 96767425511444) (lf 4228309023) (lf 4228309023)) (lf 15638257831) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 11543363628) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13960290500) (lf 1062963871671484496) (lf 13960290500) (lf 13960290500)) (lf 2007157) (lf 1008895937332641822)) (node (node (lf 26941055131685) (lf 117659958689846) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 9002803819577788989454) (lf 1761367) (lf 1761367)) (lf 2072827) (lf 1144019869408149568))) (node (node (node (lf 2483134469) (lf 774711505353801756) (lf 2483134469) (lf 2483134469)) (node (lf 16711688373) (lf 96767425511432) (lf 16711688373) (lf 16711688373)) (lf 1892581) (lf 3457327)) (node (node (lf 95668115988614) (lf 810743601713020974) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953575601) (lf 138004279394326) (lf 12953575601) (lf 12953575601)) (lf 1117020816129425608) (lf 3252619)) (node (node (lf 1351843) (lf 8265006131814288850990) (lf 1351843) (lf 1351843)) (node (lf 114912724082829) (lf 1130537662727225452) (lf 114912724082829) (lf 114912724082829)) (lf 9298276040563618513108) (lf 1597608)) (node (node (lf 8707709976289488486540) (lf 9150539929242110165056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120967253) (lf 8781442902787499622436) (lf 8120967253) (lf 8120967253)) (lf 1148555360443678910) (lf 15033720928))) (node (node (node (lf 188423) (lf 7896071240443822080028) (lf 188423) (lf 188423)) (node (lf 1548443) (lf 698136016963354636) (lf 1548443) (lf 1548443)) (lf 7315726437) (lf 3473729)) (node (node (lf 1543675923) (lf 13423149128) (lf 1543675923) (lf 1543675923)) (node (lf 125907571875973) (lf 1130517866820010022) (lf 125907571875973) (lf 125907571875973)) (lf 13429720636300764741676) (lf 100066497314832)) (node (node (lf 8412526037914533249156) (lf 8265105211006091182126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712209) (lf 792723697592205320) (lf 1712209) (lf 1712209)) (lf 136905775440087) (lf 1116987276527599660)) (node (node (lf 131404458745999) (lf 138551887888456) (lf 131404458745999) (lf 131404458745999)) (node (lf 2056403) (lf 9076861061328427384936) (lf 2056403) (lf 2056403)) (lf 3195139) (lf 85767141687312))) (node (node (node (lf 24740152582155) (lf 774711505488019486) (lf 24740152582155) (lf 24740152582155)) (node (lf 4094074909) (lf 85221680775182) (lf 4094074909) (lf 4094074909)) (lf 16443547845) (lf 3457357)) (node (node (lf 253979) (lf 7527082324569524437036) (lf 253979) (lf 253979)) (node (lf 663625) (lf 1062946279485440048) (lf 663625) (lf 663625)) (lf 13503584176538450182190) (lf 783715955829489692)) (node (node (lf 128104447402149) (lf 12080234548) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309215443) (lf 792710503452540940) (lf 16309215443) (lf 16309215443)) (lf 66528440393833) (lf 12080930868)) (node (node (lf 97318457409704) (lf 17046683726) (lf 97318457409704) (lf 97318457409704)) (lf 14832804045) (lf 3457297) (lf 1116987273641295888)))) (node (node (node (node (lf 1597575) (lf 638992) (lf 1597575) (lf 1597575)) (node (lf 11437512784544503578646) (lf 96767426125872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14967038111) (lf 3260709)) (node (node (lf 43432789794827) (lf 116558836432926) (lf 43432789794827) (lf 43432789794827)) (node (lf 8523341855) (lf 127553751547924) (lf 8523341855) (lf 8523341855)) (lf 1108016365787996326) (lf 3211625)) (node (node (lf 15100797085) (lf 136350985551916) (lf 15100797085) (lf 15100797085)) (node (lf 127557309112516) (lf 1107999867945271376) (lf 127557309112516) (lf 127557309112516)) (lf 112434676557187077582389332) (lf 1144003926154002462)) (node (node (lf 59926672416781) (lf 139650191573046) (lf 59926672416781) (lf 59926672416781)) (node (lf 7986667543) (lf 936838887815544852) (lf 7986667543) (lf 7986667543)) (lf 2072701) (lf 963880284506996808))) (node (node (node (lf 11074117765) (lf 11275567132) (lf 11074117765) (lf 11074117765)) (node (lf 1581225) (lf 114359611817992) (lf 1581225) (lf 1581225)) (lf 1876131) (lf 3309873)) (node (node (lf 44531361898509) (lf 954862088324022324) (lf 44531361898509) (lf 44531361898509)) (node (lf 1614019) (lf 747687708499165220) (lf 1614019) (lf 1614019)) (lf 1117020816129196200) (lf 3219847)) (node (node (lf 1351717) (lf 900815588220796974) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 1130538762238869612) (lf 130305886822541) (lf 130305886822541)) (lf 2023543) (lf 810742501865848876)) (node (node (lf 26941189349415) (lf 123158187999296) (lf 26941189349415) (lf 26941189349415)) (node (lf 1549304248956256328) (lf 8707800041680603316260) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 8523849849) (lf 1144037461594194016))) (node (node (node (lf 1188959098322862084) (lf 7527172387765978988572) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2056383) (lf 747682759690207244) (lf 2056383) (lf 2056383)) (lf 7315693637) (lf 3227973)) (node (node (lf 46732801187861) (lf 14228455508) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412634141899923931268) (lf 1130533259983028262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104127590605) (lf 112163272884240)) (node (node (lf 10847144912192639614982) (lf 9298167915131978907694) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523123217) (lf 1044931877552914440) (lf 44535523123217) (lf 44535523123217)) (lf 135805995245751) (lf 819750800632234030)) (node (node (lf 8781505959233624260750) (lf 8265096220299510841420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810525) (lf 3482023) (lf 10603446288))) (node (node (node (lf 42334217707533) (lf 94568603549726) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980123837) (lf 1130494775464869902) (lf 16980123837) (lf 16980123837)) (lf 1892455) (lf 3539279)) (node (node (lf 1269899) (lf 7822284272944942678060) (lf 1269899) (lf 1269899)) (node (lf 598025) (lf 1107982275759226928) (lf 598025) (lf 598025)) (lf 139654017663206) (lf 864780749122306076)) (node (node (lf 11879653541) (lf 123157382692916) (lf 11879653541) (lf 11879653541)) (node (lf 7852433477) (lf 6494001588452941152268) (lf 7852433477) (lf 7852433477)) (lf 8121131113) (lf 864791194952532022)) (node (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 14832738461) (lf 3277079) (lf 1135002771930857488))))) (node (node (node (node (node (lf 155655) (lf 900819985864507408) (lf 155655) (lf 155655)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 6510338079) (lf 3490077)) (node (node (lf 774704907278172292) (lf 7896026205547059920926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16980091037) (lf 1044920335231418382) (lf 16980091037) (lf 16980091037)) (lf 7986864231) (lf 3211609)) (node (node (lf 85837127663780156267462668) (lf 109962706092076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047028805) (lf 1130533261996294212) (lf 7047028805) (lf 7047028805)) (lf 1990771) (lf 92369916772382)) (node (node (lf 1400875) (lf 9372062981116543303732) (lf 1400875) (lf 1400875)) (node (lf 134705007206597) (lf 9076861010750892507148) (lf 134705007206597) (lf 134705007206597)) (lf 16712130805) (lf 954868685058244672))) (node (node (node (lf 7158066364012550996100) (lf 1117010363385823248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499317) (lf 137998238859272) (lf 1499317) (lf 1499317)) (lf 15101305041) (lf 3227943)) (node (node (lf 81605370723237347941498886) (lf 138549069316126) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819292335) (lf 90170355646486) (lf 12819292335) (lf 12819292335)) (lf 1621361843598311496) (lf 3162479)) (node (node (lf 1843357) (lf 98967723868206) (lf 1843357) (lf 1843357)) (node (lf 1679437) (lf 1099005862830047336) (lf 1679437) (lf 1679437)) (lf 139104933028069) (lf 105564391891008)) (node (node (lf 97318390243469) (lf 9371864829330008408128) (lf 97318390243469) (lf 97318390243469)) (node (lf 16510599383) (lf 1107982273275625494) (lf 16510599383) (lf 16510599383)) (lf 1139548160517701820) (lf 1597518))) (node (node (node (lf 1006706695) (lf 8264925057125391384604) (lf 1006706695) (lf 1006706695)) (node (lf 516157) (lf 138004547862536) (lf 516157) (lf 516157)) (lf 1990891) (lf 3359035)) (node (node (lf 44531361882121) (lf 1008911880922333248) (lf 44531361882121) (lf 44531361882121)) (node (lf 11953940561512800755716) (lf 1071946881670430756) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906726091) (lf 89620666875920)) (node (node (lf 95119098552453) (lf 112161863598126) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854109071898083468) (lf 792710503452475400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 113039213253971786519593046) (lf 94568939372588)) (node (node (lf 34637770711055) (lf 13422411848) (lf 34637770711055) (lf 34637770711055)) (node (lf 2056413) (lf 9076861025044543668262) (lf 2056413) (lf 2056413)) (lf 8523620417) (lf 17046986878))) (node (node (node (lf 1188989885118226436) (lf 10469621788) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 9224227824150015983770) (lf 1044920335097200652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906709733) (lf 3211591)) (node (node (lf 47832446984211) (lf 1144037461929738336) (lf 47832446984211) (lf 47832446984211)) (node (lf 1468229558850879494) (lf 1107976778201088038) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 1135037413930598572) (lf 1597456)) (node (node (lf 100617059360903) (lf 7896071253637961613364) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027423944) (lf 1098986069003108360) (lf 14027423944) (lf 14027423944)) (lf 9372063017957968363734) (lf 11678277678)) (node (node (lf 35737416605713) (lf 138552156323916) (lf 35737416605713) (lf 35737416605713)) (lf 6241820701) (lf 3293449) (lf 11274928144)))) (node (node (node (node (lf 1138821) (lf 109956397858832) (lf 1138821) (lf 1138821)) (node (lf 11363716799950764785684) (lf 138553498501216) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 8523604047) (lf 3440927)) (node (node (lf 7527046286980775231620) (lf 105563719991326) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362592287) (lf 1107970730014720014) (lf 4362592287) (lf 4362592287)) (lf 843815) (lf 3473755)) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 5436416009) (lf 1130538759554515012) (lf 5436416009) (lf 5436416009)) (lf 16577880275) (lf 810737553727979550)) (node (node (lf 15772000427) (lf 112162400469046) (lf 15772000427) (lf 15772000427)) (node (lf 134154714497220) (lf 7231916388498450808846) (lf 134154714497220) (lf 134154714497220)) (lf 1040507) (lf 13087801408))) (node (node (node (lf 2483101701) (lf 16912449552) (lf 2483101701) (lf 2483101701)) (node (lf 16711606441) (lf 90170355646472) (lf 16711606441) (lf 16711606441)) (lf 827427) (lf 3391789)) (node (node (lf 86871016292486) (lf 918828893258481708) (lf 86871016292486) (lf 86871016292486)) (node (lf 17114325151) (lf 138001863180310) (lf 17114325151) (lf 17114325151)) (lf 136904835899561) (lf 3482023)) (node (node (lf 303139) (lf 7379562416274619760686) (lf 303139) (lf 303139)) (node (lf 100344237589254090412032012) (lf 1071986464089030764) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664461525) (lf 116561320149076)) (node (node (lf 6936768500368374268044) (lf 1144019866924728384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8120885333) (lf 7231916400593078714404) (lf 8120885333) (lf 8120885333)) (lf 115457101795695841518534718) (lf 1144030864524427348))) (node (node (node (lf 2617368583) (lf 9150395794262824747036) (lf 2617368583) (lf 2617368583)) (node (lf 1564861) (lf 138005084798984) (lf 1564861) (lf 1564861)) (lf 1990819) (lf 3375425)) (node (node (lf 10035389090457605750796) (lf 109962437705800) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 125907840344261) (lf 882796796832153638) (lf 125907840344261) (lf 125907840344261)) (lf 1941613) (lf 95668450738192)) (node (node (lf 125906229502117) (lf 7896161322331974303790) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 936826793187459080) (lf 7449862223) (lf 7449862223)) (lf 140204444672231) (lf 1008900885470511148)) (node (node (lf 131403519221927) (lf 117661166649416) (lf 131403519221927) (lf 131403519221927)) (node (lf 2056415) (lf 8560226106682844512324) (lf 2056415) (lf 2056415)) (lf 8120967233) (lf 1144052854756982908))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (node (lf 4362575901) (lf 1130537656284774412) (lf 4362575901) (lf 4362575901)) (lf 16443613413) (lf 3342663)) (node (node (lf 10256777044238822162438) (lf 1144052855092527228) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 598085) (lf 936845489918836784) (lf 598085) (lf 598085)) (lf 1135037413527748780) (lf 92369916755996)) (node (node (lf 8486322024707295297670) (lf 112162266251316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150867) (lf 6493893502061884063756) (lf 14430150867) (lf 14430150867)) (lf 9372063017957162926262) (lf 1135014320159031342)) (node (node (lf 106114751783085) (lf 15033172046) (lf 106114751783085) (lf 106114751783085)) (lf 15101305037) (lf 3162383) (lf 918828887084204048)))) (node (node (node (node (lf 1138823) (lf 112155421147152) (lf 1138823) (lf 1138823)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (lf 17114603743) (lf 3178789)) (node (node (lf 43432789811215) (lf 963857187447881758) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341879) (lf 107762541953044) (lf 8523341879) (lf 8523341879)) (lf 16577847527) (lf 3162467)) (node (node (lf 86441664369572064459407374) (lf 116559775957036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127557309112516) (lf 1071971070926241872) (lf 127557309112516) (lf 127557309112516)) (lf 68727597867061) (lf 10940039198)) (node (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 974935) (lf 8560226076996030562318) (lf 974935) (lf 974935)) (lf 2089211) (lf 918844280247222307))) (node (node (node (lf 4630618117) (lf 783718704608559132) (lf 4630618117) (lf 4630618117)) (node (lf 1482921) (lf 138000520839176) (lf 1482921) (lf 1482921)) (lf 1925349) (lf 3506479)) (node (node (lf 783713206178758790) (lf 95668786544686) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953559217) (lf 129752774836246) (lf 12953559217) (lf 12953559217)) (lf 1117020816129425576) (lf 3277175)) (node (node (lf 1368227) (lf 105564793733166) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 1108015258624950299) (lf 130306155323589) (lf 130306155323589)) (lf 9298276040563618513076) (lf 139649252352126)) (node (node (lf 8707709974640019669132) (lf 8265105220901695832128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549291054145634376) (lf 9002803831672416895012) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 1148555360443547838) (lf 15033983072))) (node (node (node (lf 319495) (lf 105563585773596) (lf 319495) (lf 319495)) (node (lf 2056381) (lf 85221546557452) (lf 2056381) (lf 2056381)) (lf 7852597349) (lf 3547567)) (node (node (lf 14161436819) (lf 13691584588) (lf 14161436819) (lf 14161436819)) (node (lf 125908377247941) (lf 1044926383417786406) (lf 125908377247941) (lf 125908377247941)) (lf 139104127639757) (lf 109955994902544)) (node (node (lf 8412526040113556504708) (lf 117659421818926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535523156041) (lf 936838887815544840) (lf 44535523156041) (lf 44535523156041)) (lf 136905775308983) (lf 1135001675037114412)) (node (node (lf 7010555477762724118670) (lf 139651399532616) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728667) (lf 9076870070726705397868) (lf 1728667) (lf 1728667)) (lf 3219847) (lf 10469212176))) (node (node (node (lf 24740957888523) (lf 92369580572702) (lf 24740957888523) (lf 24740957888523)) (node (lf 4094009373) (lf 85221680791566) (lf 4094009373) (lf 4094009373)) (lf 16443547813) (lf 3539277)) (node (node (lf 1286299) (lf 98967589650476) (lf 1286299) (lf 1286299)) (node (lf 7047094345) (lf 1071953478740197424) (lf 7047094345) (lf 7047094345)) (lf 13503516619794991923246) (lf 878297595318222876)) (node (node (lf 11879653543) (lf 1116991671688085556) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 792710503452557324) (lf 14430134419) (lf 14430134419)) (lf 8121147509) (lf 1116991674574110772)) (node (node (lf 105564995961004) (lf 9150548947436481200212) (lf 105564995961004) (lf 105564995961004)) (lf 16980353237) (lf 3195157) (lf 1144008871808172048)))) (node (node (node (node (lf 1204363) (lf 139646433083408) (lf 1204363) (lf 1204363)) (node (lf 12282388647) (lf 130852286586990) (lf 12282388647) (lf 12282388647)) (lf 17114587295) (lf 3309861)) (node (node (lf 43433863536651) (lf 117658348077086) (lf 43433863536651) (lf 43433863536651)) (node (lf 12953575607) (lf 138004279394324) (lf 12953575607) (lf 12953575607)) (lf 1908841) (lf 3309929)) (node (node (lf 1581215) (lf 138550008840236) (lf 1581215) (lf 1581215)) (node (lf 1663051) (lf 1130538760359821392) (lf 1663051) (lf 1663051)) (lf 139104933028083) (lf 94569275613228)) (node (node (lf 59926403915789) (lf 109964048269376) (lf 59926403915789) (lf 59926403915789)) (node (lf 135254830145746) (lf 1108015258624950292) (lf 135254830145746) (lf 135254830145746)) (lf 8389566573) (lf 13423370312))) (node (node (node (lf 13221601413) (lf 7527046286976412385308) (lf 13221601413) (lf 13221601413)) (node (lf 16711688361) (lf 138002668584968) (lf 16711688361) (lf 16711688361)) (lf 1925351) (lf 3424565)) (node (node (lf 26939175854089) (lf 12080971828) (lf 26939175854089) (lf 26939175854089)) (node (lf 1663171) (lf 792723704772952100) (lf 1663171) (lf 1663171)) (lf 1117020815994978472) (lf 3416479)) (node (node (lf 10773132750418740527108) (lf 7822320302841473335342) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8707854109071898132676) (lf 1130537662861443182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69827109511255) (lf 819749701120606252)) (node (node (lf 26941189316623) (lf 136352327729216) (lf 26941189316623) (lf 26941189316623)) (node (lf 1007709) (lf 8781587017975575740452) (lf 1007709) (lf 1007709)) (lf 8523849825) (lf 16644333688))) (node (node (node (lf 9740205138888510980100) (lf 900805692616146972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466539) (lf 1130494775330652172) (lf 1466539) (lf 1466539)) (lf 7315693605) (lf 3260741)) (node (node (lf 10182981046450943836164) (lf 1008923975550238806) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8412670170696942895236) (lf 1071947981182058534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127590573) (lf 116559171977232)) (node (node (lf 96218610196615) (lf 136351119769646) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 936856480001851400) (lf 53331750412305) (lf 53331750412305)) (lf 140204310323415) (lf 918841538044854318)) (node (node (lf 1450033) (lf 9371900864724097204300) (lf 1450033) (lf 1450033)) (lf 6510321749) (lf 3178761) (lf 1144001175226662928))) (node (node (node (lf 42334217805837) (lf 7379481342685233922078) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058221) (lf 792718756098211854) (lf 12685058221) (lf 12685058221)) (lf 7449944167) (lf 3178833)) (node (node (lf 1286173) (lf 7896071249239915102252) (lf 1286173) (lf 1286173)) (node (lf 7047028745) (lf 936856485035114564) (lf 7047028745) (lf 7047028745)) (lf 1144045712696983726) (lf 900809546141335580)) (node (node (lf 128104984289445) (lf 136351522422836) (lf 128104984289445) (lf 128104984289445)) (node (lf 5704818709) (lf 7674593209172499939340) (lf 5704818709) (lf 5704818709)) (lf 991349) (lf 1008906383028650038)) (node (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (lf 16980353181) (lf 3375389) (lf 1144009971319816208))))))
set_option maxRecDepth 524288 in
private def p21814 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a0b6c1310bce1a4c314816c8433086464f8cc30d3332b433640098012019e5e1804d00ce199435d85df19aa196e026806280cf327c5d1400980ce124c0048467030612da033c067176117f632d86bd0a0f17840314433867a0b72033c43300ce2eb2219c49319b900260048bad00962ef4219804b09eb33540314067817e03145c6806716f510ce2f38cbf0d26085c66b406799aa123c025813100ce06ec64a416d82b603be0dd80b0801304dc5de8493009a05ec0b5816d042e2e8c0048063000a0e6407785fd0d5619ac65e82e91762122405f8bbf03a62e32004c1bb009a124c2f085e90bbe1af432686bb0d3219bc35685fb197a2ec405f80c5171a2dec0e98bbf0986122427a82e90b560e546408567021e141c0758009086532f665e8cc5177e12241734cef898a13f4676c54b08a133ae026848c99d314341334cdd826e3372673c3991745339624984b699c704dc0b64ce18bc2017a66fcc6700bd019e03680b080cb1314274400180ca00040334cdd82f6336e111816c99b313142804cd78c52330a66ac02d1739334e248850099a305ec25b4ccf8c021832633cc670cb533360188ca498fb31f45dd4cc5997a07345df83511719330e098848f02b931f60268cc3198a2eb409b849502f605b41118c7c998b33346624cbf892632fa666c4930ae2013403285e90bce1934349866f0c523324285857f1781332e0df815a999304c4247815d05d2085c1ca856c9987330c6624cc7837602da65fc48f026217842f485e70d7a193434986990cde18a4174815b072a06ec65f856c998b013463ecbc318fa1232661c589105933063368cad02b532fe22385070a0210cc2618bbe891b12341cb82e8997b073c6114cbb89661faa647c131191d32e633686930d3e32de2c184a4996b018c2418cb09967177c0314cb18bd2193435084a2995f19ec3334cad8d2618a2655c33d011532a662a869a994f07040ad4ca588c20df416443a7976202fc6408b8c874b0e941e583a699470dbc1d14ca18a1611d42284c9386fe0b22359c219192503b617480ed0d6619aa64fc48d073a0ba264ecc911937013434f806319331a4c2f34c9788d2162c25d4c938262324a2f8c6b50be132560ad8c6d00c5324e242805302b923be28585870ad91ace35585fc8a8f10cc2a386990d7a1aca473c31308d612d2472c8e50b9a171c47748e591ca170447344ef8aa60e1a275c4ef086e13aa2dcc257049e16e21a3c36507de0d1a318c6af0c61324624184a4991f188c332815b013231da646c1890395322e0368086828304bc01a819f02813226036808a8adf142c29c456b8ad611042b74c3d854230f2322c6b90c89321e1d08566990b01b40444c8381fa03dc0444c8180da02ba63fc2e718fb31740324c7b809a318263cc01b08a131de24782e698eb015c17446b18d561ac2639c1ff04cd31c612a8263035d31be09b849908a131b628185de98d706fc3fc4c6980c2186630c8c678d7a178231dc6b50c753196251815b18c7140c34d46398d7618e2630c2e718bf018462ec6650d76177a344c0190d11316e0c681d698b3124425b4c57904a0d7c4f64c558d761992629c3c907b20d02628c12f0281313e0eb85008607116418182c6989b14040c682669897116418384a4989314cc2d24c4786420f841974c45883a0462048c41f055e16e2046c08d001e0242621c361019d158e2cb841b0ac616da620c0f50532028408a45238a5e148c22845a78b2e0a9420b85b7092e09f41f885a7098a30ca61fc417187530f60c681ef03b530ee2cb82a50b7130e650685bd142130de4de8a110b82283a61ac3fb0b4d30ce2ca85a50b4e142c2378450986317842ebc00b0bae1752192c4c9064930be2cb854b0b6e0f2c2894c2d855a16ea615c46b05b530a623681750971309e22d8140870f0aa42da4385870a0e1c1ed4c25884204aa611c137092a05e40b54c2188fe129a344c01f015d17662ec8689077121963fa886500fa21122ddc5970b75307e15e81350082009a546c36f07b517de35e85f68d4f1aec3534a8b951a2a2c1ed4c1d88f2010416e46618d261982310c6bd0c31176e2ed8620983701ec03e884298331aac3444c178bba184260ac5970b7105be09b816e982706340ed4c1187ea0e2a607c125106530361f783650681197632e85ed8d6a17b233cc6c30cf117e635585f88d471ad43514c0b8a1614d2604c3ef0681301e1f88281180b16542d3467b8d7a196a2eec5dd0cf518be35f862e98071984349861e980309ec5f84bff87721a1e32d86bd0d0d2ff631f86b90c0516d62cb85b497f7196c35e869c97f303e407e80ae97ef06340ec44bf892612d225ec4bd086a12fa5fac435086e13f25f9c1390276099a5f8c18d03692fbe31186bb0cb12fb640a81e7120d2fae2ca828509c616a2282c28b0a092fa62ee85f5019d2f9e32886018d7e18025f2c27f031a07b40a28be3067606c25f1c14504fe06ba36dc2bf05820f6a36cc6db0db2009a5f0c1ff17bf063413f826697bb03cc1f581028d2f203c05087da8a0b07f410e45038d76188a05ac503087e1412059c0b3002e02d22e9c5d30d2e10ca31ac6af0c6918ce3618632921f193c305c6c30c15184e34a86128d831b0c360481b81e601e408285f3819e180435f85f28feb206c487807b0fe9206e03c807f1035) (ReplayFast.packedGroup 6 0xe8a688c27f17e1343e5e98bd108d61ad2686c39905ea0ba2685c46518a2300c164464b892a11b4671816b02aa192c0a94d0988f2055212cc2590369341e23c81528bb317643354d058c421a7465b461d864e0d9a2fcc5f90c3933f607786589993314416381931991190e2f085df0c42140c0a18c5102b60574139820903120a4c1268643043932a60258b9c9057123c02b81c106922f0a413c03919f903be24780570a0603bc0ad4823904e20ac1d588228cd3120c17b82e70cd23154341869b195105be0e9849902dd2ec60e98bb0992b120c34e869b0cf63154181835b05cd015602a8c948d1b147c22845498a1232942a4868d0cbd05b60288433038605b2681c19108a1337662a8cdc9a0310fc272465d88ba01ac01b819d010219741634cff8922119c25b4cfd86fe0b1267dc4690926161425b4cf987de10a267bc2a904cd33d660c866a99d712341cb8cea99e70fc42d04cf198aa318a675c66b18320eea673c3ed0715309e0278c2699bb1a6c6234cdb81ca175a664c32701153316262869088c311841644ca986c6128c1938ca8998700e46524ca988a60b724a4cca9094d24a64a480e9125133061e58428895310ac16344a7895210ac2534cad883e0462650c4170851327619482c6990f119c25c4c7780161962632c04f19893126242815a988f116425146998d3231125e1cbc31869309e631848f037e2f0e337862b02b52ec624c816a9037015c66446c38936321a076c05501d91afe17f8c9c8d7b09dc40d46bb890a2ec235cc485094d1ade2448cc08d6b0af45e146af85f631f2355c04719891a4e02585fa8d230af4650421980ae0862347c12f184d195e2ca8c488b4f169c61f464d86b2311a081c0f30205044607a8110822b03d408a413f825e04fa0a1c12f028504160798104820f03cc083410181e6040208bc0f5022d044e07a811282b704c40ad45af8b1e16ba30ac6570c29182632b86088bd319342f4468b8d261a2a336c6930cd919d635786748beb1abc2fa463f8d7218fa126c6bf049919ce35f86728ba31b0c2e846418d861902346c6ab0d6d1a0e35a86828bd71af42f5400b8d76002a1e0c6910781192634783c08ba31a341e0424d8c920932005c5d10015318e247805706960b9a219c0510865311602b8cc298830bf4675414188be050261ac05718ed16e620b85b8985703e46224325857e0c92614c5951869308e2088c40983b0af46154beb892a30a2289c5990a2516ce2cb85b28b6f165c2db416b826e05aa0b4c13702d1043607b810c82af04d40ab4155826a05520a8c13502a1054e09a815285c30af417044cd8b3613322d2c5950b49168e2ca85a28b4316542d042058276081208cc0f9023116a62ca85a885bb0af416e42db857a0b6a356c0590d59158e15485628123165c0484be7857a30725f0c3fb17d52f0e19c82dc975b0c1c5d641b9885a13da0d9c1b304a606e25e0cca50d0e0ef234ac10f015d17c618385f080d311c4034464b854e2f82303c607049a1a54325462b8c9a18aa5dfc00f01612ec609881c118c92eb601c8c4b17f617c25d1cc6309492d5e09b8223093605a2469c137184500265ab8009062213d22f8c459192513d627a839516ae17c400445e78062018a2eac10f025513d65d185d5175a2efc5ab80490bce13d2350cbe70565179e00484850bd2179c32686930d4218a425286b308ae2f0c6568bc08bab17545d88009093e05dc18d839911a532b60048cdb175a121465685e899b7126c11188ee997b120c65e4cd787060b220aec13102b9330609884330392330266ac49719b1332e05c8060977f160c00445d596ae17541ca8009062217c6241804d0be12e7601680628bab00245ab831103be127c18d85d5030a339c46945d5809a00242418311173a00b403185d50bd212343268bc30d422efa653c131194d331624285fa997f116423f84a2997b17a432686a1094d323e062806098fb115c2be8c909847126c66d4bbf8936088c47784a308ae2f022eac00905fe17525ddc45509452e36636805c8c7b179c0f486930c792dee05f805c9223124425c400996ae0bf400445ef8d7617ba354c6b50d5113560ce845d065a1352342c0d303d1199605b81bb03d1191e3618647049918e615d81fa8c470dfc01c80e08727167c488400997760e4c00443b987020ee22fdc13119950e4e1c98bad008a2e8c5ab848f073217c617485d58cca1aec2ef84f487272e8c5ab83930ae216242c58bc317820e643428cea872705ec1c944bb88ce0192219c48906a20b9a1c9c495177d00260048b56871f0e3c1e28392885f155c1d243a7892623ba16fc2bd05bd05b605385f10cd1039e21b850081a718e431140678d7617ea004cbbb18fa019c0044069857a00fc219400981a633540268009085e10ac03185e10bd2179c2ef86bd0c9a1a4c35d85d50cde18a417483a7175a323c0ae8b8d02da01a400580e717450e9e65e8c2281a70134004845308562ec405f80c5171a2dec03683a7175a04dc24a817b01a612ea1d3c0c516f602fc5c6806d009a10ac0b684f481a70c545d182bd007e0e641d38027021e034c07646858cca1aec34283b907022e72004c00900cf162403344d589861352505c579141532b6326866f192b0e641744bbf896e12f42358314977b0e542b546ad839a308a221c443088a)) (q (ReplayFast.packedGroup 6 0x34345d4409f9732027c03381bb03a6190c5e340ef81c200140778183179503be5b68bd100620bac04f80ef00b22f1c5d4848f1a422e32077cbd116da00c41758b99013e2e7c5e2846517622e1c0368b8d0bbe027c0778066971b0bac5cc8b8c9763345c0628c6881df03bc05881d3178d2e7e070818100092e660268b6c81c32db40268b6d1a5a2db45ea82ff090603845c6416f80b205ba5c6c06316d918b630f8c990cb50696157841f0b6d0016033809f034a2db40028bc5005e071c5e3804b1966019c04f81c7178e123c0d28d248bfb105c2db41a596da0bfc5ea806709220692002c06716da001417582ff17aa124423684b88be317f465240ed805a2e7463385f0800b019c0768bd508da18b45b68b9f005a03b45ea846d000a019c04f81c7178e0554007804117a22e345ec8cfd08c12e36687806688c30e0c23040ed973e019c04f81c7178e123c5b6804b005a018c2f085df0a06056c0dd80ed04262f6422b857d0d7d03b65b6802d0cf6332c002809f177e0552002c067013e071c5e3848f16da012c5d48b8d17aa0bfc5cc862902b606ec059810f176200141cc80ec97632db417f848f0096348a5ccc66d00a92e36006846d02aa019c316c23b18b1071e02c8bb0838b116c0178485008e17842ef86210a061a3c0a186ab189205740fe8273038a071c323862d03452cee016830919252cde17f84a28c87123c0ad41f399e2177a04fcb6d173e00b404f8bd503e62f2c0b48bc7062232a42f086211732011c2ef8503189206ec15d81f903ee05f40c9868f178918e66578c34864b11e465c41f382d22f1c5b6802d1732011c05f8b8d18c9027e5b6802d1732011c04f8d1b00c5027e0b48bc716da2e6402385df0a06027c0c181f31795027e68d80670bbe315428185e102d22f1c5b68325178a124401681311732011c59b8b3b091e318c61a815b17a606ec04f85010bae10dc06a86ad0c8611945e8432580ce12445b6802d1732011c2368181064a2f2c68d8c590ae2162c5ec83810c72017c2f085e50cf6306465283bd17a2108c3568bd28c7306045b680b9170e069c31c4325973205a45e38b6d017e00b4023805d0bbe140c0f9c48f0bf505a61928bd5173205a45e58ba91a3e2f442358b6d017e019c24c804702f612e41898bd3069607ca68fcb6d173205a45e580bf008e00c468f8bd900ba178433d83091949347e1928bd500ce11a40bd8d0f8b16316266dc17502a9335e28682049997114c23c847719ae2f42639c583094d2cf60308c990d3e311a192cb6d05fe120c5cc8169179602fc070800116d90b8622d8d16856f11e402082e080df01bc19241f396da0be469780610bbe31541cc82e482e3120c17f802f08b6192a052c2e705ca02942188cda82d3019c0e7849902e22f540bc816903e608c462c41f381ce019a0d2cb6d05d60bcc68f84b882e32e645b681a505fe2db40238cc9170e05c45e2802f00c505c65b68171034e00f40a984790bce2f420d2c067039e126459e8b3903e62f140b8816b02d2003405a8501055210dc265815302aa06946394221888e10dc29c41f38bc218845b6802f0d1e064c03381cf09322cf459c817702d2088410f850103e6132c15b8266999300ac0238cca9973010416f464b99620182033c06717aa2db4188864a97af0c9c16346b588b21922325cb6d009a2f5c0338bd508fe2e7c5ce80e19a4a177a053c47f069232e2033cb6d01c22f2c03380cb17a603145c380eb17a200c468780a7007a2f145cf846519262db40188d0f099b01342fe40a796da03845e5806701962f4c0628b8701d62f440188d0f009a018c5b680e11796019c0658bd3018a2e1c0758bd10062029c687804d00da2f5c59e8b390bc2177c33d86210a06329c5e380590c962f142328cc881d711ac18980ea80cf2db417e8bd709122db402680e11796019c5e8846b099a2f1c0e0882b02b62f4c3148313193203ac030802b170d13360338bd117ae12245b680a701c22cf459c80591a562f1435a802f099a2f4a695c0410c951ad6235831301d62e1c5e58bc5036606640bd88ac81d700fc35a406797ae12245b6804d014e03845e58b37167600c463d8061069a0d3c1a485e10bbe19ec310850318aa019c65382e9178e03ac5e284651a2e192616482c707ca0db419886750c9103ae02c849516da013459e8b390c9605d40078ce3173e085c5d480d501d5192e0ba864a994f122c65340a781c22f2c5eb8b6d1732011c0e180bf1a6231542f78351014e01ac6958b869a6334bc5b680e1179602fc02385df00b934be5b68d2d805a2e7a695cd0f086534a624586929a4f326402e4d1d88ca0b1a64ec48b005602e468e45f988ca3272070cd1b16da03845c3802b0bf22f5c2448cb31a4b315402a8ba88d5b0c4c25c44cd869231ea191c323099917e65b6804b008e2f1c3568b9881c32e7c0c182bb03f62ea40d38bc503262db40168d2501aa162c5ec84630702082c62885f901c134965b6804903062f5c25e82eb0912348e0318d2198ba0152687cb6d1a1e0bcc01f8bd0978706ec5e14d1f88d62f4268ec1c900c21a56636815a81d71a540754cd799ae2f6268dc2fd16d93186244804d00560d240638c609a1f2db417582f905e6343a68cc04718be10ca17bc2f7094532e665c82e69a2f00d40cc8c509a2b11dc0aa4d138786) (q (ReplayFast.packedGroup 6 0xf441e483d701fa03e4033814b816e2a2a069c25504c606d41ec80fb079203f460f834501a62c245358a49065a067406287ee81a70f241ec80fd01f6307c1a2819b0052095413181b501a6052c5318a2108ba067c52e816b08fa125469e8a66829703f407c819d02960cb447882cb016e1b72165c8f107a2096c0b5849b0b76244c27989088297067451c80c50fc1034e07e80fb183e00a40a584d1033a0b2c51c80c509aa2b3c0e0848b009607a4069815a89ab03f407d8c1f02ea2c0423f831119362eea165c19d01ee0cb422e84d511e220fc47a86a50382198416382cb01ba2a44514817506162a72268c0fd01f6307c0148a63144211740cf8a5d02ea299c23f8d3c833f03f407c81c10916012c0ad8629193202dc0338a548337095413181b507b203ec12d83c901fa13440cd8135027a307c21d85fb004e0d140cf86cd033a32d45358a5d03b207043b446cd87920f641a2826301ee096c5348b2f160a1b340ec8adb03821d7c03f86f68d9b122401b8175148a2c8406282f3009a2cf20cfc25504c606d40cd80fd01f604d401383c907b2307c1a280f70e861bcc366825504c606d41e483d901fa03ec0cd8c1f068a04d401385fb027a134412d8cb503b21c2a0cdc4d104aa098c0da80fb04b603f40cf819b0e8a1cec0ec81370ea6009a366c6cd14d11cee3a280fd01f21cec3858b2f038602b4544470b8e7603f407c80b701f603f436e8137004e0af43854747838602dc52a47458e8a34fc534419b833e134412a8263036a0f6407d825b079203f41a282bd004e04dc0ec81c90dba1cec3a2819b14d11d160cc819d15891b7636e81c3037e2b7a36ec3d907a20f241eb8a7b03822a2a0e4c0fd01f202da0cfc4d104aa098c0da83d901f6096c1e480fd01f22bd45308af7157e1b740cf8345057a009c09b81d915961cec0e48701816e29fa268c25504c606d41ec80fb079203f407c84d115ea29842fd8abf033e1b741a282bd004e04dc3848acb0282185c24780570a06056c0dd80b70e8e028453f46dd957e067c07d80fd0e860cac1968aef15d60af40138137087a0b7418981850e3d17ee5308af504aa098c0da83d901f603dc1e480fd026a307c013834515d60cb43a2870100f21b720cdca5d14aa296c0df819b0e7510ee07d80fd087513462fd825504c606d46a080fb01fa1d240cd819d14b604d426880268edf0d2c69c44d1833a03f407d819b14b6307c1e483d9068a2974131825b17f2075c52a876f037e13443af476f94ba098c12a825b0792075c52a81bf180a1dba21dc153026a10ec013474984aa098c0da8d410bf6351c1e483d9068a2fe43a4474381f603f43a18745004d1d2613180fb04b603f407c81d70e761c2c01387470e1235243a1470b81f21d243a2870b1a930284541832d14a9351e07e80fb057a009c225844504b62fe469685009a87098c12d85010e9b2fe40eb45fb84aa098c0da8d4101f60f4412d80fd14d22b6c6a18027026a10f4222844b158a066438f8d49160a1d1c6a3874105c617ec3a686250c420b8459084b509fa15442db4d47826a29a412a8263036a0f641e48d470e860d0c18981849a8f03dc6a386f09a93095413181b5026a2b14534819901ee1bc41ec83c905860d143a18d4780f61b2a2fdc0fd01f2123c02b85fa9a87095413181b51a8229a456d8057091e0af4582803701fa03e452280c505e601842ef85030bf717ec663c15b198e2a226a0c3d901f60f2407e8137004e0af421d83451a8629a458280371a822b140a98175148a2c84062830b009a120c59e4d4181ee06646a04d4387920f6415e83451a8632d26a2cd050d1d350e0cd8752996b10ec15e80f7196a06746a0c7450de61b3603d86cc996b298c52d845d02a605d45108a6700620c2c0268cb48e7703ec07e873b0e72009a69fc19b14b534f607e80fb183e298c0148a210616128c69dc69f193203f407c8067015e295269ccbf914a9195e1fb82810cad17661cb85d9091934de10981509a6b01fc0824d3385820e82695c35907c201fc0828b871a5534c6238846f0711194e32286529a5f166c264c4c907b534b609c813703ad34ae1f083309a4b149429884508883110421a85389a470f8c68fc27700f204125e7cbcf05e62daa68dc3f90a52343e14385a480df01bc1ed4c1787fe305a665c26d03c2332a67ec2ad19e3154420d85b6999706240d14cb9882e32ce1568c148a37146c1074caf883630ea633c1950419317605081168c6f18dc0e54c438aa616da31bc6130c6d305e1438c0486630c841984bff8a5616925fac46f00c92f461f88285082e0aa460285b7182a13645e84bd98a522f5216fc47105bd2f5614283f10b49045e14a840d01d2150c08b821d17a719143074bd1892e30ca5e5c1af08e605525e3c36f07412f161908352977f01640134ba9982e0d4a5cfc07103652e6613983e500fe041e06e8106971b2fd44884b878cea18125bdc46d02a12db603e809503c6045462180ef8bea1842070c04b05fa123c0318c5d05d1027e2328d1680730dfc01c8bff0591019e0238b7a800b019c077800501c2346c6978b9909222db403185df0a06027c2808437048612d2077c2eb17322db45c3806301c203bc1898bd305d600145b6802f178a05fc5e580cb00012e1e07080ef0bbe31541898bd3173200140bd8bc7091e) (ReplayFast.packedGroup 6 0x4b20a1c04d05d104b622c8483094a2eb434f8c991452014e018865a8087014c0218af1000e050c1d38aab01f603f451a8a95009203540968027057a0c641cc879c825b298451a802b04c6095407b8135025a04dc0d78acb030a32a4377820b0e3d014e530804315e2001c0a183a71556098c07d825501ee0f4407e8d33004e04d40968137035e2afc565803500a628d40c28a950cb61bbc38f80d50417178403b85d68287010c5788007065a2b2c0a18afd05f6067c111832a8287067c014849b146a0c440a18aeb04162aaa1d3c2eb060e0c341c9caeb15de0676238819c865b0cb41888a34865b12140cf8cb7044700a434f8c990659050e46981730cb62afc2f0867b0c423294164814315f20de4103846f0b0e15ba105c0490622067c014801307a2096c0208abf152a2e742f08c990c421a7c0a1820b15f20cac57e85870a16088c3488569098a3052195c4810af6129216ecc5f193d067e22c845b15d6010455f419d866e0b72021ca6101fa03ec021819f004e0af4575803708920674003846704c60954177832b035e2afc2748465064e0b1c33185e9065b196c51a432b8656060425b432b946a013415e8aeb05de00dc07e80f90336017c05c80af14fd0b5615e8aeb07a20f241eb858b0b122be41c48afd073e0df41cb87a8833f298409a8abf006a095413181af0896010c0ce800708ce0b5417584e9064e0cac5778a35009a067c06385df00c10cae1758135157e0c4c5758465033e196416342d5826a095413181af0896119c1e484e705a712d42c585a483d714a42d2419f826e2b2c2478c5500aa2aaa0cec0fb01fa110a0cdc3090bc2177c33d8c55199a310457c858515f9017621f84ec808728d40218491000e119c0098015098a114402e8aeb00520c2432d8141809a0c242f085df0cf63154666848d15f2142c57e404380ba2bac51a830915ee00a4530826304b60f241eb8a9500860e2c1bf865b0bc219ec413819b02ea2b2c0ec8140833703dc41d807b0fd1050602b80fd01f20bcc64e870080bb001c530826304aa01040d78a350052050402e849509262b2c57e839701c1050651a846705d60b441898aef18c2019457b405d946a0f241eb805d066e239c60e84eb027f14a41c6405d95de031c1878aef07a20f2421184291025001e0cd800715ea298402e8aeb146a0bf451a8041157e00a4316814080bb001c57a819b0052117451a8a950612133459d400780ba001c522406797f22a22003cbf900ba095413181b50336019c582802914d2001c590830b15422a2402380ec800f2c141798b05027e2b142368aa1072617842ef867b0bee140c2308b33000e067456d81751a6d067607e80f9091e1a4c663400788da001c0258adb02ea05441038622827f031404f861f19320134179806080cf29a401480410e8a2b145228067072629a42f085df0c42315462882e10856118c5908b33009a0bf462088ad05d22ce41168395074d019e52280c500822b1401482d505a6019c2f085df0c423154628813f05c2118c1038b211666162c62085390a162ce2033c2eb000101760cd805d00ce288419584d5033a0cb40cf8a3908be0504310869d03d6290424182fb094507ae19383c907ae30740f5838c833b019c0cd825504c606d451084d5033a00a42fd819f0282186c2f6861d17f2289230ec06b017602022fdc3d907920b0c1778345120513560cd806714420cac1ec83c90bf60b0c196834509a917ee175819f1472117c1898a41090634140a044d580ce095413181b5144206745fc8a2501761fba195c19d04aa098c0da83d907a20f241a18a3d065610a4211890a85970dfc4e5406780ce066c5fc8a5505fa00a405f804d00c2178433d862109aa296c22f82ca89ab03ec07e8c1f14c6295c22e8b3a85971d146288a5a80cf066c01480c500ce0b2c26884d397f22a1a268c04d08aa0bfc241864a85970134062802909a20b2c580804115860504693861e8597031417982ca89a3115417f848319623322033c067033600a422f8d170c3e32641c9c2fd0cb507ae248858b11cd019e02e819b00ce13440c0819d0052095413181b507920f5c55e804b03d616a45648393064e0cb42698ac109660e3460e439389220f641e484d507260d1412188e689ab0f641e48343072507ae062819d08d2162c26981eb0922239c25a8ac105d6117466f82c689a71244196832b1582239c00444d1833a095413181b51165019e062819d04aa098c0da87e100ba05d403384c381fa03e40e980b680cf03140ce819b005229e40f5806b00ce17842f58081065a2b04189861c80cf00a403342cb865a19720f5c25504c606d41ec83c90686002419587ee833f28e40208a2e80bb098c12d805d01a72fe40ed405d81a607ac26a8a2f0336067c3a280fd01f201742f1863b09a20b2a02ec0c50052013402e41eb89aa066c069819f0e8a03f407c81410c3618ec26881eb015a28920f5c4d50336034c0cf84c30e8a117c0a0861b0d4618ec26980c503d603143a2825504c606d41e8825b182a17043fb44d58336034c0cf87450052296c510845f18a2185c28184d50bf629740258ca68bf7296c22f802918a2188434e85fb02f6299a2fdc47f166d135612a8263036a03f407c8747115513460e180bb03d10b2e0568a78833f2b1c53580290282187c64c8a4907b2)))) (q (q (ReplayFast.packedGroup 6 0x82c1688548841709541e482d281a70bf40218065065a04b403b80d304150cae1a48a6a8417013407d80fd0416296c60f822314c601842f0867b058e10ac3b78c7a84170134003846704c6095409e802f035e01842f085df0bc619ec62a86831a3a298c2668a6b098a12ec27384d514ba318c69c40d3808604b40328077000e0f641318255079200ac105813d01a606bc195834109763184584432b80ca0cac021820b04aa098c09e81af065a1fbc15e825504c604f40d780fb01fa12a42a4c751004d12a612a8263027a06bc0218065065a0b443f6420b808601940968077000e098c12a820b035e0134015832d08ce31840308ac70bbe131425d8c550a91082e032802b00860cb40268c5f00ca010c196812d00ee001c02680fd01f6307c01581810c3617e41058c3505ce12a4567420b87a2096c1a4834b029613142488cff0b12082a0a5c3d904c60f4412d83c907ae03f407c81d9029517e607e80fb183e17e230dc04d19bd17e618a8bea899b0d241b1432b8656177c62a85e1008606640c98065065a001c096807708ce31842668ac7098a12ec2a4c4e718a6135455e8c630891135615e849101f609541e480fd026e31bc01382d102a212d2266cc610cf6064c01583d901f60f441e483d701fa307c1a084bb16120b1c2158c7b06962fe4545432b80860194196800080ef0f6407d80f7079203f45338a41162200ac19682f9009a0cac26681991586307c1a08317160221743cb8077153a3384269c67b0bae036c16244cd94ce2904588832d0656013417c802b00c217842f5861d09a50cae02682f9005603ec07e80f906522c0460f8ac3033201845d885e3085618ec63d834b0cca2a1a069c30501a50726233826107ae131467f84510b161624289416b80c231b465341518a3e1692069c09f180617e2032c06504c6096c069812d02a229040328b230086299c07e80f905fa0b8405b8a8682a30194021800704c609542338151035e05ac510832b0302292424480fd01f6307c51c803704c6096c25c84b705d60b8451281c903b2338c10b84cd0b122942266c4b70ae212e417583970a920e44526432b949203f407d8c1f04c6096c24a8493146207640e08a2914a228e41e883c907ae0e7c1c5837f072e253a0b5c04317f2098c032825b03b605ac24a86dd099a22ea0b5c2fd00862fe4195826300ca096c0ed80fd01f609540a881af183e088c09a80f707920f5c266816b0dba1354013814d071617b40258837116a018445c85df01ba140c5518d2914e917b652e8adf05c229ea26ac6dd0e4513360328bf900860cac131825b03b603f407d825502a206bc09a814702ea009c36e86d0887707640e44223805600c4531415180ca001c111815117f210ea261c7fb1016117e0f087f28877010c195826304b6076c3fd86dd074712541cdc17b02d50e462c58cd08447119c1e483d7066e0c4c16d84e909d610fc09f88e682a3010c0328007144228e4524846704c6096c1e483d702a2088c51881d90382060469b8a4d14520e441c18952844712540ba84b716f608a4671415182a228bc0cc83d107ae05ec4698a51145a0e8c0e3c39b1161054651781991492098c12d8a3103b2070447940658086001c26281c7044610ec233806509ce0c9c266815108be28845178a390332027c01a861b0bda18742618a2488bf001c262846709ce13340a8847d05fa117a23ec02f0056296a22fc0fd01f2001c2338065098a139c266847d015e054419382230086013422f8ac114c603140cc8061150617842f5861c88fb12441e8825b096e338c62184fc88bf0134003846700ca0c9c111804307b203f407c845f181a12cc057832b00c217842ef867b18aa0b1c162842b06f2050c1ca83af1045117e00384c508ce139c2668137092209541e484b50b4a139c28f879f08a10546248817502a110ee00381c7044604b40218a6714822c0401580c508762b0c04f84650c3e32641798bb11992012c54384c315ad10ee520845f09aa11f424c804d15ae01842ef8bf9087513562628d4309aa011c2618a8689ab11cc032832704462c0403085e10cf6209c54e443b8a061a4c5434151826a09541e4843b02a2005469285a4838f001c096804304c609540d781c709aa299c262847308be03f407d8c1f16020314015813504c6096c31184970632013466c80610bc22fe433d81d7194a2c9c285845102e61ca2311cb2b0a9b013462f8c4089ab13542a680068bf7124427e454d87a21244262825b04151356248800704aa098c0d784730b1212dc0ba84c5099b12446a141c7825a001c262825504c606bc239845f01fa03ec60f81351472290424884cd004e11440a38a29096e0dfc2b881c71462015c2c485d914a1071e2b88ce3038e15345128a5100a21762266c0fd01f6307c248847307a20f5c0c084b7099a29441cf83970f61133651c83c907ae16141c48a4d06fa1cba22fc0fd01f6307c17e82ef147104b617d812c844711c4111444997f229e2221c17115810e9e1a58bf915050cb606580c514c905c60268170865702fc0628a5485c301ac05d816d86a205b2105c5b709f904b602180fb01fa04b41058a211472307c51782e10c421a74639420b8b060cac1058a628657010c07d80fd183e082c52d802f1a76129a105ccbd0415088e19b8064841700ac32d412d8b06) (ReplayFast.packedGroup 6 0x1ac22c803707920f641a2826304aa03dc52280b9016e1f4c36b81b7029a2a8440080dd01b20b240238c7681b72fe401a8b05013a2c8454482f101da29a407d80fd0db202e4522403581da29a404e8b2104c603ec12a80f701fa0af460f81b7006a009c17d86d90dfe01e43a0403581da29a407e80fb183e2b1404e8b2101ee2914550818305b22fe45448311008e02e40358035025e33243e988110bc2036c2eb4183948a098c076825501fa03ec60f81b714d2027459080f717f22a2405c8311016d03b604e80ed164105e668e86630bb63142076c17901362c540b48b05148a2a8402680ec82d300fc0b4417985fe29120b4c33919050296131825501ee03f4044808d007a06c204ec09b162a03dc07c8169148a0134052817901d62c14179803117f22a241b3832703062bd405f86d700c21f4c3ed85e1013a134c5504179814a291402680f914d2001c0bc8adb091e2fe4544817701721a5c2fb40a581362c540b480fd01f2069c0528b0508d61ab42488b2f06a202bc54440a581362c541ec83c9058602920d3c09b162a05a452283c907ae03ac58282f317f22a241a88b2f092212e42348b3307120df4468417785fa29120b4c26304aa03dc522816902ee05e40bf8adb158a123c01781a714d206dc17e885f18f601e448241a7805e026c58a80eb06ce2c1419382f30c7234720bbc09b162a29140218af501d62c141798bf9101e02fc544416981362c545228169008603ac58282f3119d05a604d8b15148a03ec07e8bf906ce0dac0b480eb160a0bcc3cc879b004e020c09481fa82d30f6413180fb04aa096c1e480fd068a307c23586ad036e124424a81dd03e902961a283668137291417c81cd15120d2c0b480c102ee2b1401780f918f6120c244848f16422cbc56d8179039e21dc45b809b014905a6522830f02ee2b1401781cd1512030402380610bc61a0c07e816914d2069c01f80f704c609540d8808f064e0d2c1b141a786aa2c140e68a8902ee2b140b48a69034e064c52280c1060a011c0f9c465007631a462841cd97f2016456d81cd15ea03e40f981d1016507ce2478057148a0be407c8b2f06922f0c05941cd82ee05a4534835504c609540ef81b1034f0f6407b83c901fa0234043803f067d05de0b48a6906aa0f6407d83c901fa00f40bb81cd15b605a4534826304b607cc544834b034e2bd40eb80c318d5069e01e80f701fa069a0f9c16914d200f407b80fd03e62bd40d3c1a7010d07ce52281cd15b6123c02282f501f2032c00085df0a06088a0e6ca4505f207340228059151229141a580c10fce05d4590848318fd07360b48a6901fa00f41aa83c907b203ec0bbcc1f067e320a0b4c07102d22a240f9817715b603f407c8059000e073405641f3861e29120bbca45009600ac06380610bbe31542478d0d156d05a652280bd06aa0f641e480710686098c12a80f702d206d419540a5808e2adc1a5805f0bc2177c62a85ef014905a605e81f3005605a459782f91a3105a60bb804701260c3c0e78b57156e0b740b441f395b60c3c0f98cc88bef1a54664432b86960caa2a4c413022913565778b17194e2b4a266cab901c22b7a254c3d104b6305221dc34915dd0d5e17f8af086830d2c176432d8ca20aca195c7d50fe201fc40b43298fea1f62176c3d907a20f241eb8a8506922a2a16fc0f701f204aa169ca2d00660f441eb83a107322092168c1c10d0a329a0e3c0f9016504c624c8cd881bf15441cf4033838e00cc05d80bf144100ce02180331442295402c807594ba29640708073805a295a019c1c7018a28940e380c500860164518848f026228b4022800d04c6095407b83d107ae0e641d08a2901aa00cc16886250c5217dc2eb866d00e601d417480df10820bac1778379036a0b7c51c42d181f2088e0ad820b837602ca0e3c04314c2071c53f80b91469071e02c8a3515962aac0dcc02b01c30e64070413d812e2952096c3491611034e2628cd2816f20343e9807f0fd901de3e887e500fe1f82032c26304b610ea021c04304c6096c07e80f900ca034c51e832d027a2c5c03b81d915a602dc0e08a8506a21fe203bc06501a6010c532812d00ee098c12a81b9035e05ec004819907a20f5c46983a91562071c58e41b9808601940698a3d065a082c09e8b170912013407d80fd183e2bfc17980610bbe315402a8ab0827b001c2628043025a019403b84910a02098c12d874d000e010c096806500ee098c12a813d0bf206ba09ec4c508ce12ec27384d518a5034e06981b9027a0e9c194876e827b034c09e820b03720d5c0218065065a0c9c0968077000e098c07d825501fa307c0d784bb06560f641e883c907ae03f407c804d06920d2c5638a8b033202dc03081bb0c79082e07d80fd08fa307c11141b98086019409e832d103904f60698327008604b40328077000e098c07d825501fa288406483291472307c0d78a2f0976066416840d3800e010c096806500ee0f6407d83c901fa034c510813d145e307c1a08a39037212ec09a80fb01fa1e8c013814711ad06e61768037019203f407c8a490692122417084cd144a1a0433f80b70cf61a9c0dd81b9058d04f6069825504c604f40d78a2100860664064820b05a329241a487f084170954131813d035e28840218199000e04b4032807708ce03ec07e84c5092212ec2738c53057a)) (q (ReplayFast.packedGroup 6 0x1ce2ed868e80b7120c50e807101e203dc01f803d033e2bac55f805b011a064c34786170c3e315433082e705d20b1c190840906b61ad202dc03f15d6120c003833b15de325462340038016001c001805b15ee013403a802900e501d657b80f701fa0224029833d08760c5c4e3407389062874038800701e203dc01f803d033e2bac55f80a715de0cec04681930d1e185c30f8c550cc20b9c174834f069a1ad202dc00707b20f441e483d7017e032c02d8a8b162e01d4029405b8906001c07b805b025a320c0468029007e00f40c98ac108b6351202dc483009a01c407880f9006232fc22c869d0d3619ec62a82c705ce0ba4193834f069a320c35a800d19022862001c00b00b601cc0018071000e03c407b80fd009a120c63d80610bc2177c64c867b0c42315434f82e9029a287c0b281531612038c19e868f0326023a0a9c4090906116417b8153058d059650f8409090601c4078803f007a2c2456384591a3a0bdc0a9c3210c9105360038349197e052c01f803d0885052e641812d86760cf457f4003826e001c07d80fd0052000c018802f005a038c0b6812d00b2009c15e8a9681c703dc07e8b0901c62b1a096c0f701fa2a0c0718a7880e7016c005800701ee03f4039814d01cb00a4072407380b22fe202dc26304b6076402d804b00e62bdc35b81c714fd0396018802f15d62afc071c33d035a023a03ac00d17f101ce02d804b04c6096c0ec800b00e203c40398a1f00ea0034014803d00c22b1c0e2814a80eb001c029807307b20f441e483d701f22c5c61380b3151501ce242804b000e03dc07e81c1194e1aec16886270c5210b422c81930d52326427b80610052023c19d833d025a2bfa02dc00b000e03dc07e8adf009a05c455e8473035a00f40ab808f04260cec5718ad308ae029a005c04300660114005805900b60bf403a807314ba2aa401584831a420182039c0430016016402d82fd00ea038c015807281c7010c022803300c2177c2818c49013607040708aaa8137010c02c84cc80eb010c022803315e2299c56b8b23005605aa02dc2fd0066010c022800b00b2001c262805b00ea03e401580610bbe140c62a80e51552082c624405b94ce2b5c559802b091e08640308b2b0bbe026c01a403798660f4412d85b68017002c02180450066016c17f8483006e038c015806118f6177c2f18c550c76054c02a8a7682a7010c0038473001a00cc1a880e515562ae426284990a0206ec0af8153032607a2072c48300a9038e24182ff14b23484000403789060bfc0218045000e098c12d81d7006e00ac5308a5514ba1aac35b862914d619b426282e9006a0e5c538403784b6098c0eb804305fe0114019800707b20f441e483d700c2177c281803714fe29ec6538a8b098a153401a8a8e806f0bfc0218045006601842ef8c550a06096c13181d7000e10cc01b8af7098a00d4051c54d15f900de17f800707a2096c63285ed098a00da040c459058d016e5598af1150e299c02180330016016c003800d05fa0b845918499098a0114239801b003a02040c98153013f057c2804081800e1314035802b04aa0f2403085e10bbe17ac62a8081193e0c9c5958c3309c9002e02180450066098c12d80f918e211f417e80610bc2177c62a809f0376075c0b3815f00162bc45618a67150e2acc0978bb1033201ac2eb842b10ea0394174400b8066010c022847d00c2177c2f78c5509060ba40718a7914b62a9c03580a301ca03a4392800a81c700cc0b8409f8086038c0c281650066011423e82fd00c2177c62a809f02ee05c40b4417799b2001a04fc043030a0594019804508fa001c17e80610bbe31542f0862100362bc45618a67150e2acc04f8bb105c2327c580846316462cac6628b2682d329e42198ac6829b0d5c53f8af115ee11fc076c35118f5038e01987ea81b70cdc5f3405f807a017a05bc25b07a2038c60a8af7155604bc24a813708ce09841eb8afd016e121c2d683a915f2144c1ce850908c615cc06d40e3892a04dc67f82d50391036e2a387b30982114205bc49508ce0e4204ec3970b5a282a033c9ad13ea17144f8405f88e606b40a940538676320a023c255079213ac274846f0b4900de05a85b7006b125c2804007948a013401b8b05000e2b1401d803505d6018c01a803706322c140038ac508ca00ec1758255079217842ef867b18aa33341648c4116660de459c84690a16161406d4007808e2914026800d007a29a4014803505d6001c02f80b900cd001e023800d007a001c01a8037063205fc2368b0515420dfc522804d00520bac2f085df0cf631542308c4116662ce405b8ce4808f02745908a45006e2c14018805302ea011c56d4053813a2c84029846d0426055206dcc050a6902de2b885850bb20012029c035148a0bac01b8b051666333433185e900a5027601b849f063200d204dc1bb016d00de04d8b15006e026c58a8035148a00ac02683131642120c175809d00c500de0b48a68806b05dc01a80db156e01645448a45006e2c14022809b162a03e40b48a69005602e4664806b0fb61b5c3f185e102c6175c071880681b7291401b8b0501362c5456d8169156e06e453440b78a06056a04ec5df18aa015455b404781c22ada01bc2ef05860f241eb8aa107160b2a01ac09d164200d4582830701da29a404e8b21006a2c1406d8bf91512) (q (ReplayFast.packedGroup 6 0x144241806905ce337451c4029800600ec520800705a60bec2418053007e00a201dc007006e098c12d804f03b6075c00182d30676020c07584bb145e28e40c9803b05de342c1bf8a28809f016c02783a3009e04dc02d8003006e289451a82d31482019452481c301f603f417d83510ec224f4013803f063101960278131000d013e0018037144a28d40038a31037e013c32186290cda019452082fb0d6e12345248cd514a101960018007006e2894518804f05a603ac51c82ef0d6e034c524405b80060b4c003800d00a501160dd81c3037e29240988a30806f000c1698007006e00340298003006e28b41cc80591462123c1e883d70742011451a83c9147a0bd44158d0d04322924337866d14a218ac34f8497188a085c4778429149a108c357857f11be273452084b3140500de001805b05a500a651c8459000e0cec07b8053011a00f40c98a2f1a0a00ec2328c50801703ec07e87210e46009a001c2fd000600ac0168a57000e002c001802f006200a40408ac08053001c00580f701fa038a001c00b000e00dc0298075006e0134014800b0006001c0328083013e01cc03085df18aa05a404782ed068210cc58b408f809a01842f0867b000e03dc07e8c7b01da12240c9808f064e0cf468e8b08813f03e404dc0591901020e0ba805e80cb098c12d80f903b202cc032807318f60bb41a0808315a501d601b8029000e000c23384c5092201d427284e7064e0cec19e8193035a027c003833d06761244262804d0a0206ec05181d300e6026c0f9815f15fe2a0c1a587e680e7032c03940a3800e0cf419d8327009a028c0658ad3025a190c5f78d1c8147013403081f30bbe04bc567409f809a13d456080cb00c217842ef867b0a060b1c2158c7b0696140453c81bb03a6190c55e4075800e00dc00580748137013403085e10c4231440f9842b15fe0e9c63d407581ee03f404484e3010d01ae00e8c78806f001c0018043003a006c03584c5092200dc02180070006002c035807500b2006c2338491003a1314228804d006601842ef8c550a06098c12a84e7035e140427e81bb0c862aa464f8ae70a96060467f407589221314131825b189e010c00d846709220074262845104c20f5c03a8cff0136144c290851f19b631c4273409b8036119c248801d19dd01d624884c5013e010a035c04d006601842f0802907b20f441e483d700ea026c218848914d62a2c55c806b0bae0354551409b809a01842ef8c5518f60ba404d83991571026e1a8839914ed01d6026803300c2177c62a85030086016403282e90136329c1cc8aa880cb12242478ade8053002c00180070052019457780a700ea039402180b70145039600380a700ea002c014806915d6001c07b80fd0112021c1938193035a2afc2328178816f124c2338589096901d6015807514c1028e57e80a3018229fc02c8acb04322aaa053c06515de001c00580290006119c12a83d107920c5415e80a7008600cc530801b005631842a68af715fa131424884510d222be461984290afe139416684fd0ab2152c41140a7800e002c0404065800e002c014800308ce01945758053006201341e883d7008600cc030854d0bbe066c0a08afd0a063154249881b096e2b2c0b183a10ad90196189819c80530bac17982f90725002e0068043007e002c5758309001a010c005803d157e001c0018467009a00a40538acb15ee019435b8a7e805305ec46980b680170034001826304b600a424a800b01ca076c1cd40ed8bc2177c3108c5505ce10ac2448c51158d0396006805b0085002e0018029092a0034021800708ce1314005402981ca003402180070006119c053800d008600fc56782f300522b7c032848914f602fc07640e5801a000c003815900960bf407280650dba03c42ef812f8a06190a078c02900c50396006804308ce029e26284910017002c2628013002a00de12a83c9006e13f2041c04b02b202fc03085df0a06315463184d48017139404184e68007000c18880030016001c175806906122c02001c00300162bc400380f701fa029c56181ad007a021a053c04d014e2c0407c80e5001a2a7407880bf19022a1a078c465009a00c403085e10cf6324a072c0a716021194018800701ee03f4072806103e617840c9867b17ae023a072c0cb00a62c42053c007007e020619e8c8280e702fc542405b81f23202023c4850945000e005800701ee03f400184c5008e016c0148031005e01cc1aa80cb01020cf4072408181ee03f404781ad025e2b02039c14b000d016e00380f701fa029c02d808900a6021c0408193035a198c03984f481030c9c040812c80b7029c065805b0bc20134030405b819601c400380f701fa19ec0a680f106060c9c04781ad00b505361aa8007025f0c6c03440f1800e03dc07e80e58886038e0d68086814f001c01f803d01ca029c19380e30cf602040968ac1019605c2072c03d007e0034038819301c619ec310868f1582016c05f844881c7013428340a781ee023202dc45901e20134241806118f6177c64c8c550d3e0ba40a985910b26286c09785d2808f001c026805b00ea01842f0867b0c42029c023832706760cf4577830315d5029e0038193035a1a3c55f407581ee03f4072405b809a001c07b80fd01ca001c07b80fd00b602240298087064e0cf45778193035a2bac1818abf0cc6) (ReplayFast.packedGroup 6 0xf45f04147847a051c095418b909601ec4b641478092051c142823d186d051e0a3823d06a1051e0c5823d009221b411781ed031a098c61b8133011e051c5f881af12fa265c0bc85ff0d820a5a0a3cc37011e04cc117826312fa05e43028675028d0096226802504090a5e26c8297055607b40b98bf709e213f41a78497074a28020a3c0f9055606342ca8267011e01c40a384cf069a08141d1c01f002202221a6c51f0b4a0f744f7816113c5051e04783310b46051c66b801f0111082619885a3180a052428684468317238c508886d12b208240c5804907460d340bf860d0c02098c10789e3010609d44be43a3831622820bcc275085605e21a7c40b074508261eb818b047e04aa0c5c11f06a225641a782090092062c142808f04470794111434f823e26f2104c2091421083e142808e841301240c582850266023c08f89bd085e098c4be826b10da278c4fc8a0101e6020c304858f08160db406a89ee83d7039c4de418b823e30da099c3f703d50366190835b06a5033606e820e8093246c471886d08fe04ac116807908fe098c0b582430902069429e89bd132e0a2c02d80e5012619542fa80cf019a0f04175897d00f209dc14580e50ca21804080802d0c9e1904104850501b204cc0c58049069d120623f835088c30084009808684a70fec230409b84a6026a23fc23d11c511f61f4816088cb0fdc2d2446384fa1692230c4dd0a4e168222fc3fb1852169426b84dd0d19116e29485a0841301e43008209077e347a224c00d0161111e1fb8538841309dc07986010c5e093408081a1841206820e8c1d103ed0dce1b983710409110e2ff86030c8e18fc6334195832a191a21dc46d02a910ce23681b2885b10b4282443181ba146a0cec495033910b632982b2885709d41f380dd02050e761ce88a082b30a540ac421d80823422106c6030c7e0832089c0e9081a08745e98112841f2ff410743fd84c625f201ec1b5036200f468a43eb8042004c044416589f205921f2c29d0a910f061e089ee87b3293c2cf8a4687af30e4507416b82d626f21e9c447087e15b2166c2cd18210f061ae89d083b704e409b81d88137076c04d81d8875302bc69643a788e6139a1d1c5450b5d0e764f7839b852a05b20c1c59903050e4e0ed81d70932338a1c8c28117fd07860b389bc818f0fd454640c192ba078449a40bd97e60e2a05cc0bd018e02e40608b8087170ffc07b8c17062e1314048436387f630a426b831686af158c49541d38d8a16ba0d1c1d303450d461a089bc869f30c4031434d85320a6c451434587aa0f1c1c5434380f22dba1a0c2d514210bb624882ec867f0d6c04c80ce866306340f681b0865702d424e43178b2a0694048841f092e0982183c27f0a62137c2d1430584f2020a181c27917b90be620d8cb285ef0f5c1e883a0818f2d2c5b780c7172102f65a58b47017a2d6a176c4930b750b9e25b8c59092616d20e2c2ad03890b760b382d98aa606920b3c167141d088e111886c85ab171450641c789be071a169c1ed17c5071627d84f903890b4629580fa8597025c0f442c7999e020a131c23711c5098636d8c3284bf126c0ec422384de265c4f1821585161a84041420b80f617ca100c26f010507d6147816c83e70f141e98344837f166c0c7826682ff104c0bf4085810a06fa0f4cbe90c2107862e5895a81570a6408a40278156009a0eecccb03a718c430241cf8126016a085c84701062512037c10b010a01ba0e6c60500f619d40b040e783ca2562054c43501cd009e05480268393080428941c78f6e1ed422841c584fe2f7c5f9820108a1070e61182990c6d06fe1fe810c82c715840b141b983b206740ed41a797e6340c133419f851e0a2c444419b851a066a02cc05911a5067602c8ce2830b05140c2419b851624aa035c06b08a2008c0584199855a304a0c1c20104cd05fe04a8114822303a4088417990d2020c4ee415382a608520bbc90f056505d6287845082e30cec1b4416d812e104408a416b83ce246a0b4c1a5006a02420b3c5cb1419059627d845082c7156c228416186b60cc20afc40d0229056e27c832282b303a4206811282af0fac68f415384be06da0a6c29916d901161788044829712145dd414384ee34aa0a0c2fd0a9900de22b80368263079422f412f86de0e2a078c1ed01e103be13b80ee816f0a0405b40a384f2028a096c3091999013e239804e81fb010468340fb87fe343a078c2ad09f605845fb40ef87d234d2076c3e90d4234d2034cbe700d206ba075c417055216da072c26d03ce0aca071c3e71a3d020e1f4808281a3045407780d081ab0c841f283c081a714b41c640b78a56168a053c1d903b601b45df40a387d6041204fc31f0101023e2718c28810701ec0824081882216dc2d9828909e22ea408a40758a9e33b2039c941133e01960f2881480b70abc656405385160aca028c1e10565013e01e81ad02ad011601884590906018c35f85e10bbe19ec62a82c9075e050a01fc02f08b61afa01dc04b189100de2408575094900a62c18ba302b5001e2c084a4800700ec0018029147a00dc5128a3505a6001c07d83d107ae03f407c834b05ea309c5188137009e28e415e803f004e28b41d08399112e23640b1815f008a24a2027ca3d05ea0b0c18a817b119d00ee0018029147a00dc51282d3000e2904186831b0696))))) (q (q (q (ReplayFast.packedGroup 6 0x86424284590056293c2be84a08057086424285990b2a084c24a812e8003086400085030d36011c10c80010a061a6c17f817d053600ec0a586291932012c015859b0b2a1134027803714de0c2c59a404f84320004281869b05fe32442b8804b02fa0a6c01d86bb029618a464c802b0cda102c1ca859705920c442b58497044a11fc0278a6c8623166c2ca800514e60c2e0d683a68593166c2cb84fd09762d0201dc2ff15da00ec185429b84320bfc00085030d3605f414d82c9061731f457d42c9843200043148c990a061a6c17f829b009600ac0a586af14de0cf40278b34853716642ca8213025e15c435c415d8b022c32023c5990b2a084c097857106221ae2003c5c5126d000610c831104320004003803b80620572000c04b04320004023869f19320c2c003c04b02fa08640008007194e00ec0dd829b0d662aba14dcb0b0b36165c22d8b0e808f11340234007890a012c576803108b2057457d849b000d057622c85990b2a084c23b853b025e0de42b882c917f60a6a000c219030205f4000815d090200ec0dd85990b2a31f457d8213025e161c195415d8d36121462a80551559000602582190302329c24584571632032c0258ca7090a057410b8597093a2d0400085df1932315434f840b094e0e542b8856a893b120429e849c88f315c4097433d88f2166c2ca8213028a2cd4537833d09d9115e22b8218899b084c097448b843212140258ca709161a6c2668457807606ec22b44cd98aa015455d448b8096329c2408479043206040be859b0b3216540a5848b092e2cc419b84ed0d5e061459f8587025d122e240803b03760cae2cb832a8433060456c84cd0916134c2408497165a086455a44d383022c0c2668243148608dc0188ad9009616642ca812f0be22ca2245c4cd0302290c0be8ad900962bcc5928ca70c5219b42458055156913360c084c185fa290a25dc5990b2e159c2b48395042e1a6420544a38382250224dc69f19320c2a0d4c59b0b2a06a41d344958ae2312a185c30b0bcd123e2b886be890f0bbc17e8a3a8903166c2cc8135057a11e4228447f966232fc583445b892e13fa22bc5970169113622c8457161911261928365056d00a602b8028853712142524029890a00a20e9c4130536308c279861303a507162cb81c4888f162425e444385020fc45ff4431854a16da216c03108ba0b22207c27f17be06fc280402b8056323a205c48f18e90ff62e089d687f3171c4c143f585de2d621eec415178d0f5e1be8bc082a709fc0a2815287830ab42da432389ae0c8a1c5c0a117510d3621085d4820709d408142d5850e0e2a0edc5c705a90116026804482b70a141a64111852a0442082c19102b5029e0ed80a681db09dc07640c984ee0412055c095015502ee05c80bf0176030c5a4408b819603245a2401f850216a2008c01f0022022a1cec13507390ea61f186bc873b04e40d8437787c20f7c4d04373899e000a1a0c71f03ce1c9a16dc2811a4a16a202ec43500b90b1e23882da843f165c0ff8cf6841b08344dd83b5136108361d883ab136907ae2158ccf02b105e6157834082d70fdc22d416781e60374221842a81cf03ec5fa8c1681af0374106842a819b1464066406f83fa062a012c02511c50126133821f03ad0096131817902ce08f40f582ad009205ac1b988a1045a00942db85b5080213c416389ef0c22025c2ee808501b2278a012c59703d60ab407b816b05060634133802503be039c288822301ae1a240cc85b100dd067e1bb822282cf098c0b38373045a26f40cf897d04d60acc48782c6825f11dc29b408f87f204ba037c16500de023a05ec2af01ee165c14380bc86e7046c02443638162088a1abc28b0859003e007844882ab05541a7c00f001a02ba0bac6db02ea0f6a1a6c4df0a4e168a013c02700690d0607c859717e60d8a173c58317650b76152827d05ce11a423385a2858f0e744cb42238a22081210dc1fd02270a540894187881e02640c3410784ea0f9c083417f853605fa0bcc17911c508260fe80cc838f09f4099417984860d040bc4085850602120dec1bd0435066e306818b831209cc126418789e603620bcc9bd02cf0494024c8e308fe01240954151858e05b20a3c28502a1042e0bb816c81cf008400d83a8811f05240d7404984c601240a3847f011e090c04884f9034a03e407882ad031a165c0f0828504ce14440e3820881830a14133408f88fe04ac1fe8049028e11fc04789bd050a039c16e819b02ce093c20f85b70a7a33c41348997085a0e64500408f90da11fc095834f04de11fc0a3804904c6023c0608925031625b40f2834c818309bc060817902161804328826f062e088c1fb895b12a2146406683af03fa0d5c4aa417983ca0a34060826f062e0fdc3508178818309bc0c3810b0c021944060822385b2066c07382b2830f0b74111408f87fa25640a3834f011e098c0f2819b04de265c159864f0ca218cc300842b030e27e2047c34f028e012416c808f02cd0d3e23f89bc819b09d4066842a869b0d340414317855e165c07c8bf3062e3012058c01f003202c20e5c5511945061e1fa8293083e0abc07c859701220694278805b0126072c0c3826706e634bc01a431789b20c5a1a6c6050bea0cfc4b94297829213840d94147828e28420f6c27508562ff42184147828e238a01ec28509c6) (ReplayFast.packedGroup 6 0xa1c5f940b981721e4c2e48790817317342e787ca8117058c1c340898abe087a00bc0b90176022c5a780c516e1003600b800d011108d64c485cd0b96265c11a89988047008c0414235842e21444c482bd132a105c445828f101208d430682c10c02264c10083ed131e10a41b2899105c62632160c2bd132a202410b8851082e18343008201131e0fbc2148365075a263215ec4170aa210c40d28cf1055a24b44458809012a26240f2821710a208ec121896503f2328c059899301ba2e22114c1910645085e10b8127132e04941148988842f049c4cb8125131201c415e888b051e085c4048991057f05b41af82ca842f049c4cb81251312171c2e6899d133620240f281e7125a23ec1568216857b049c4cb812513121e042e385cd133a0b544cd42b786420d6c33a832f05860c6214dc4691815099609e85b684bb157c2ac812e8157101c05541a380f2068c691423582da2642114c5cd1336089614383ff0219087e20d85b284330a042d24217850a1e0410989970b9e26640998cf113260eac4ca4213882e0fc42db813d1829075e1c58c22838b232447685c111d5070e01286e0838316941e183c90b6e2fcc03a41b991c623242e688ea835b0a140a3815b180a1364097413d892e3014262813c8353154c07541a78ada087c2b34015802a0b6a013c015004d061600a845e82cb00540b24181802a07120bec015034d058e00a8162814f00540534075802a01d20b9c0151a49057600a8bd0829700542914141802a169a09ec015186504be00a8450808b0f3c2cb83d50089044e02682fd19d5010602080fd1a223422035c4170b65011e1548c1480772f6c5e481c11799000613280010361005600a803b008e01ac11e873481ab07a408a405f83de017a035c78f0b9e1f02023c06b008e1cd2069c2ff16bd032e1428c04815f0abc678409d8142070a02ec2a519e101562b685b6809f07f42a1811280770094371402381b219e42ff401d8c12035200ac6e7007600541f88595057e0b0402e4015819601ac1b287a30f4e00ec2ca801d002a008c0578719012e015407b8c8314aa01ec382403b813a00ec2cb804f003a0054011879f0f4e1c1437380cb06ca01543d1808901f22fe403d813d0e31032e027879f057a0c5201dc0f707e600ea05fc1ef180102763e287c90b8204a43c7406b809e1e7a030c3f11941017607c805c80bf0a8462d405d88320f6a02bc2ef05f62d82027c2eb009e0dac15e8487009e0bbc17e8a3900ab0afc1608427084a0f6a027c2fd057a0bbc17a8b5e8097025c1f24047857a12cc18c403b8b2e105c36d4037886a10fc274400587e2118a000c047007600dc0008005043a0f1c1ea821316360e3454d83810b2a165c4fd823513fe27f42e089b2808f00ec01b80050902000410e8213163616042bb8b1f09262c4a01bc001000a08741098001000a03f41e383d5071a112415b8339066e099412b81b5057616542cb8036808b0e842b5403b86aa0f3c1e384290002238c46d835f0fd500e62cd826504ba165c27e80b50932075a002c5990b2a001423b8345042614ea015c4f311d9001601d848300561134002815d094a1a6c62a8055155d00161ea83c7071200ec002802b0002011401c837d149d00ee0028b03005600041a28a9f06fe00e618c88d0806f239446688c70b7e232a002c047007200ac1cb8c410cce19ac33d8c19000a15dc09683b91531001601c8047007614f4027846d00963104333867b00562c34002837f15490016018842d058a00141938036809f11b4000859b0b3204d40274047807611b4000859b0b3204d4023804f89561cd422840478056011c2cc83cf0b2e0f5458784930d8612ec568404788da000467283d5078e11b4025838900022d0c1be88dc800b0f541e38389079e0e7c59a8b07008e0012025c5990b2a0d1429a403b8056000446a4039807206a4000805f0b36165c511803b0bf628dc236802b0002166c132859904ba04d452582e1144e012c22884b700d600540dc82290875012e1e7859707aa12ac2498a53073e027201dca3708da00ac000826504ba24445f58a4b146607642514039948e11b400083cf078e0f5451d845d0072293c01d84b709260e241cf8a53008f0df42bb839713ed00ee5278a3b08da166c2cc83c70b2a0f5409a803b14a6124c228838907b20df43d6403b949e28ec0158509145615c45278cc30706197c35883d90a3900e651d846d005616642ca8a2b068a14d42b8858514a60e5c01c40378b361654272402b85d600ac1928486805700ac1758001097a000401b821d090d00de1e383d501a500ae17d84c0800305cc10c8001146600ac0228ad0805712040208001146605f456682190302013417f802b06362b54065866906922b8424b8ae90af62524620402b800228cc015802d152500ae000821902fa2b345198041030216641e3859507aa00ac06280bf14be29f419c8c89056e06140d6838d15ba04bc22a848e8057000410c817d14660bfc0268481030216642ca814100c213445748c9915ba125c34f833715c21abc02e8c2115ca061423c400184860864000802b0d36140c622821718aa165c02b82fb091a102c5de8a528057000410c802b0ae200dc2be8a4e806f16642ca84cc805708642538001005628ec10c848505d6128422a8a4701b60c3451f402b8002)) (q (ReplayFast.packedGroup 6 0xc5e4f6816d113d054e13f815303f206d2188c5c114110c2e2e58a048613133c0b042ff8822025c01142ed87de0d9465041e983d20f92170c5cd1371060e0c181a685bf0a2c443424d8b92281203fc4cf00fd06f6306860f049a19140de4213850a084a0ffc4970b2a336401a840f016e07fc1e942db827a0e7a16ac41b06de0fdc2ca85a1180a14bc12782550182132460a42cd87ee052c2d041c986ea0722165c4c718090b260fe80cc858f137c2d442c5855e30aa160c2ed09690af612d825504250ae61568212856b0fc421442a9882616ba153c3ef05810a8e147829f84de054213ec2a9042509961328099012a2262132c94b012e2202130c4d7025d097645289f1012e20b212bc3f104ae30142d0824f050211d42b785fc84af0cdc163408f973e028a005c2a504fa0fec005808e8173002c05c40c180160302084c00b0211022e005808a8493002c12e413d801604f20d6c00b0359084e0058212802b002c00a40278016009a0bac00b02e90616005818482cb002c0b241638016058a0cbc00b032d01d6005807482e7002c0b9415d801605720eec00b0d21052e005814a8283002c0a0412f801604ba00dcce90b49002e005801b047a1cca077c2810a71004e135801280ff01fc0ee80ee8017002c372421f87960b3210bc3f708d2119c2d0420380620c242f841f186be0b1202bc2fd00ad070e10b88508003095c000416784ee059a0cbc59504c101261538048832b0924029413984d60d5a085c285062d042620d8c2d04520972060c41b04ba16da05dc5c311d902e620d827d054a023a056c2030a25023e1328c3a8077078c0bf40218b2a030200dc0ad0f19004e147817702b1002e08585950026006c0108285007602ec5f980f905be0b2c0ef821f03e207bc107800b032a1cac38386ef008701ec0bf403b80760ad40cb8125057900ee14f8021050a042c047820f00760a9415681c3032a010c038878d0e2e1d9c02ac1e502fd010e0108285011e042c01d82a5054500ee010820f050a023c08585950026006c05d8bf302560af4019823d0386010c39587070dde07bc0ca807b02fe002a010c10b0026008409c8071010e042405d828900760ae405c805505aa023c16442d58026008409c8087017600ec14f40b98026008409c8087017600ec0fb8013004204e404380bb0076042c15680b900490b263988707057e1cb201dc2b5007504e608581c302720d7c3d242b983be01541a041398ea20b2409c82b9055602ec3814139857204e422584450a02024405c42c985920ae409c81e70752024c02d80b8859304e43c642c583c602641d442b9821604e4151c22502550a7e10f80b981721e3210fc10b03850536203814c841709d4041410b824e042c094878c82730aec0cb410b8e0609bc15e804302421c5c3d2828f021504d61058200808704e409a81df032e010c14281ae832f04e409a827d035e00ea0cac3610f4105fe055809503d102b610f80ac827703cc32786510c8e18040cb80c8811f03e40474137851a03b202ac24300a902e62e387c6815b1f0c2e587be811f165c1578bf280ab08dc116803b088a113c04780ad0f221dc43be86fd03fa03343c380b902561e2c2e18795055e107c5e3805481731df43b8879102421c4c02783dd0f1102b60098021011e021c3818751026e04d40f38079168e2de45be8b77005e0382047c127011e00942e787be811f08b401d811b024e10f4009844f00421e443b8877d0f161c4c0278789015a14dc29c828707fe305c0478cab021902b607d80b880df02545ca40438f1a0b14372403b8466010c14f878100de167409d804305420a7c152844b088a10f422784ff043e15a429b87c70ece04dc01d85410f7d01be02182a300de0a8438687090e1e0624139829f0e220a240fe82a50e3a163c3648129024a1c5437680f30c0e348a037c043054a01bc11e873680df010c150801b00420a8c05680f5053e0a240ca806f0252049416a82db057205fc37485c30dc10ae60fe858f0c1a062c15c406f81ea065402182a10036008415180ad053e004c092808705aa01bc39f86d505921bea16ac0130042021c39e86d30df20b260f18095068501be2c780f500860a240fe806f0c1a05fc37586cb038e0b5436f406f80860a7c144806f0316071c164419580860a84010858f053e0a2400981350e721db43ad875d0d9e09cc0fe82e1038e04943b186f5010e038c03c80dd03290b86150876b0b8604a43b2406f8f0a1d5c037877885b71e0c2e1877e8277087c09d41958bfe2dcc0ca8b7485ab07f407a82730b1e06240c586470c1a17fc0bf842b0d8d0b2602182a1054a0a8c3ac873d0e121ce43a586f1085617fc305817f0d9504ee28a8043054a0b24002813b0eb20ae63aa85c30e9d04ee1648043054a0a7c15082a3051204ec3bb87cd0e361e0c3b5858f01ea07f40c5860d02fe1ba209dc515000a0a94127813b0b4a0fdc2e1877b0a321eba09dc5150ee6146423287aa808704a410f80430b2e0ae409d87b90b7a1ef215cc043043e04a42ca85970f9e1f2c2e187ba827717242df87cc808704e400d813b0572099c07b846100850b2e09c813b04f60e741b9826685931dd43df85170f850b160f3875083db07f40f642c186ca10a215ec0130042021c10783ea843f090c39941cb8836072a05dc0f70b2a) (q (ReplayFast.packedGroup 6 0x4c40f388f280731ffc3ef80a1103d000e12e80030fd5003e5f380690361000e0078181036a000c12e8049021a09ec1158233054206341d280450d1200e2024c2a103de063413d8c3d00be12640cf823304560e4c1d280190073088c17b82668007003c0c0825d00060434092834f061608cc05f40038302003c61e842106d207bc00b825d00060a840c6827b007201241c981250019006e2ca8c1707fe006a152c33908f506060da8181041e09740194181801e060465781b50176097611e800e849b09744af401b803609320dfc405178906060c0800f023e02ca0c0c421001e060411581250466000c13d80b506d2106c15285b7002e0e8c0df425d8b92258205dc0bb11d1029646282c911b900ce47485c911d5000e0018033099e02920e6c467086506de18d831508d63162056c3750aba02b2055c1b7012a02aa0dbc89b0132220a0dac241001d067e2cc832b0001060615d800e821b047c00740bf83de063413d8bcb017d042e21a8d00820706d423981ae8157025c4a64027851e0794055400f801e009c06fc80b0163173c4164027801e009c405820f0b8e2064418841b015e33f42a887dd0ff62074102808186420284040402790161734417400f801e083c0428027013f0d24044c5cf0b9a284a042c1b70b8e173450b4027884202bc00780850255003e007836f004e027c0bb834908360a141fb82d50b4a13640a582db0111027e013800f06de06840db841b01bd009e007836f0b9e171c2e6802706222854509859708360fdc16a810b09b2137c45280c10492096c15683db04ca027c4f840278b9a171c00781a105c2285a007c00f02a608ec00782e1004e0ddc4d989a5135a25a44e18857080a0c842c780f3020601ec2ff86050ba219d41bd864c804f003c17081b7065e0e92007c3270b9e171c2e680b113e227ec4f28a1514260c841ef85970ac62664145810d060e009c437826f02a2229407c80910302003a013ca13060e285420d89f1004e305c12e88a509b20924040410d8ac62664142841b13e20c844fd897f05560434437820100f608243028515032f19d418485a2821b165c4f880f7017a0ffc07d825d114a0f6c2208197010102c62e685c705c20c5c4fa89e9142e02c429580b701f6133c43981cd040102c62e685c705c2285c14289e913ea0c5c4c1826b016222a4147816d02a21834439867307fe305c267816100e20432058c5c705c2173450b811b033e02c21a4c9bf0b9227020dbc9c30b7e27020bbc9c30b8626fa013c027015e0b4450b40ab82ee02aa058c98313fe21cc4b1826b0856079414686a0804f284c05e8a14801f03e413f8091034a0b1415780270abe003c642840f031e131405881b6842324dc055888e82a726fc1da89b2816308440a94027858a069404880b1001e009a1a2c1e511750c960f28848802b0fec00a42cb82ca04220cbc2cb032d0aae14283c506ea16941928c04833f107407c818d055600841d2842f033e0e82081c20b020603744d042c7850a149c1634205903a0d6440c41bf8ab2165c1a18205037e09221a1c435087210dc1028c4c868324e41da8930867b07944af432f87fe15540d6432d878a344a195c4e109b604ba193c35f06c22762178c953076a257a069cbcf05e2034a192c4df0a710c5e1ef83e113bd0c461af836113b50b862a883a485bf09d40a84271865e010a125c86b03ff0494021401187fe00420a4c09701a9010e047882504e226e4021889f051e0c5c305864f03fe21ac137820f02920aca066c0e3019a1804125832c8087048402142719372023c02183f1104a27844f6835b024e21ac03d820107d218142fa867502c2133c60282850292033c04b832483ff049c02141a1850a04ca03ac15b00e9062e04c8022811713c4045417f80ea0f02068c62f04d60a340c481a10315010e17080d1011e20940bf804318ae26e443589ed03fe052448c83a90126025c02d889e83ff173c50282df04e1010e193804310d6255c0ff891903e227b20ffc95710d6083c4f0820100f618144f685f5067d010e42a8933008623fc0f889aa808724cc42a83270086083c07c82af012206944d184f103fe26ac4b38405013209d401142df82b6024415181a482ff315c04783ff104a26e42e78a0502fe00460a3801082ff046c44f832712ae05fc0bec07104490046156828701ee165416882df01f6305c28f8527006e05940be84ef040a004411242df850e03ec12981850a3e0b7a0a3c15b035a051c16fc1650a9e0f02151c54b02c909c6107886b113e27b415189e0849b137c26c812e81a326e42e38a08808724cc42a888d0086083c4d1408f940e0344412824d011e04a40a4c32b1231023e1268129067a0934068882505be048447081df137209c444f828f024e21ac188889f055a27b418b8cb90bfa054430684f913c2180403a84e10292023a19ec825064e0342197c23d11c10cae0f389b8864f255c0f289b880870d8402140d1940e093409480d08617003464040d1849a0c9c06882df861626e2068c8250352049c09089b905be21ac19583ef05da32841aa89ed113e273c04b841105fa0342195c27113da227c0a889e0864f0c444dc43258242227a126c24d05c30094412424d8b9a0b84192824d14010c9611f88e08647333c69142e185c226da0f4c35b012e07a216fc28f05bd) (ReplayFast.packedGroup 6 0x2642019c2410035009e1d588208037006c2108033013e02f40138043058a024c06f829b030209d404884f1083e03e42cb82771a4601e42ff86050cf217d413d835f080a008c1a980cf017e0c7c0f380c702a5009e20180330842027c00d80bd053609d406f809109e20abc20f827b004e083c05f81190126008a013c03301be09ec1af8421013e006c05e829b07c609dc1d889bf03ce073c35e401b884200cc04f80a501f6305c2378027055a006c060804280370ec401382ad014a00cc210809f11d2015413b818d01e2006a02ac3b10066037c10289bf051e09ec0fa860b0c9e0392013c033040a037c02a80430302158c04589bf12be09ac013408b809207dc10280df0b9e027449b8095030501560528033040a037c210809f0116083c05f8361076226fc4af817d00a9022e07a80330092108404f80a501fe081406f89bf0026022c0f740f5884200cc04f80a5182e081406f85cf009e09dc1088937131205343088095053202fc31a8147031613c41c340b987c6037c4df827b04ee0d7c04b830c814b00cc612409d840a03d406f85cf131209dc108819b126d00ce08f823d10f208ac019823d030202741498998813b013c462403383c2303c01980a503c2027418b81c3009e06244358867017232bc1cd83fb09e218440d18862831306d40ff409d83c2092c092886e811727c448e895f10de06240a681e301f6305c4f2809d08de135c045424b8ac607841d8824a83c300cc0f0822b1116229418883f70172094a0f0c0a5006608ac0f089f1123a0c844cc41e181fe10841d8832301720fdc1fd81e1011a067c1b48079047a160c16e8b84864727b44ca891906430c8c1cd4317847a23a2188c2c91139029605281250fad02960528032861f20841648808814b08f418788250ac602e41fb80a510590c3e1d8882c806708f401941c9872a0722141c3ab1261072614183ab039207c4429430d83ce1af209cc39902710c261358052860321cc2e3885685e325a42e7897e827b04f44b442cb9366173c4fd429592fe17244c04293809e23a20dec1c31066086c42640e982b203a407a826b002607f40de419b8532066a06ec9ff01ba260a141c9ab075626a212ec5c512d1030617c84f90181076e14a828f1315022604481da81af09d406b401b8506006a12ac1db06a10946147825081a3095406841bd852606f2066c26f0199006e07b801a84a70ec444f409b849e026a128c29d053224ea0cdc1fd0335045e0fe8116849b219419441f383e6304211cc09102d213140b5422985a204aa0e4c8fd075623fa0dfc2e31229063e0f388b28317078c6464185911e1734453418381662a02034c927047601a2058c3ab030101a6126865705e100d601a8069023e24da01ac035023e01a44b44035823e060c03480b10316195c0c28421006a08e40dc403584fe00d20c5c18502b7056c0214183823e01a40c141858006047c0c1c11b10ae26b440581f1120100d615780f90122069401a8497031e060a0bbc4f31359022604283fb011102c603480b1023e05da058c11f00d2270c05880030086021432b815b875626ca058c15b0092021412e80b70162202a0adc11f0236215a086c1e3030902c60c484cf021902261c8808480ff100c20289ec80d3022403f8068811301fc04480b10b8e173c4c38805017a02444bb884f09e2101404c826f03e2008c47c820f12e104261af89748163022403f85cf0b9a2612044c07f0162022403f81090302195c2e783ab13f504260f28089050201fc15884210236173c082808d062207dc1b480bf037e2e02082c17903b50226044807f82b601fc0848803020a088a084c07f02b604244938105045104260c081c90212100c13785c713060244107897509e2062c4b741c9830204142e38657075627fa03fc1c90ff607240ad880302361f5c14087f3044605e405b807f103107260ad81c9124e0ac412880430cae0eac4a94251815e08a62e38962839308ec084823b11ee07c44ba4185831204320adc23b027b17344c0410982362132082c2af02b5034e0698301061a0c3c5b0410185f62daa068c3c907a204f425440c988120c2200fc601019204041df80d0802b005426b84dd0596092429281c8802b0fec00f8105002a14c427d810882ff13e40a54163855a094c0b1818504a205fc0b28229025d05fe28f8c2e82c710fc27d817e828f135c26e8162827b04f42db405180a2308a03ac2ad028e0f0c65985b709f201d2133c36f04cd0c260798b9906da00720ebcc3f064210440eb430787da0e3216dc4090045075e27881d68577151410d4051921e09b41468050855725fc2e189828543079441740498092130a0e0c2470105056e13f85970a5602dc0ad84d90381071e4bc81c712fd02fe05f89a48537215c2e7886e84f726b42e789f084ef24042e7891c84cf0fdc69882d484bb171c48041a38bba068a111c5c71061068e04b81a281430ffc60b80370141081645285cf111d07be4c485cf1331076e210817703b6173c50a41e1922e0b2447d41bf80fa01ec42241b587fe02e2055c867109213cc4394039815600e2024c0450091068e1ac81be833f0c9c102409f813e07820c0c00304e104ee2c2829a826309dc09d410d84ee068a05fc5cf13c9028614081730b4901a62e7895e80bf01f40f1833e809324dc0f18900808b)))) (q (q (ReplayFast.packedGroup 6 0x33c305864f017e2604063898319fa249c0f282b2817f024c4bd8803017a25a404c884d019e18343008201017e25ba063c0bd0b8225a205fc0b107ba083c4bc80e311ed024e40180bd12d2024c0638983100602f44b48099109a1834300820112de037c47b820f017d037e05e8969051e200c04c884d0c1a18044ba8097081a01e40f380e301aa25e41aa80b1100602f44b48099109a1834300820112de0fbc2148975043e0b8c4b540c7900602f44b48099109a02c420b80cf0c1a1804100896f19f20264426860d0c0208044b780b106ca031c4b540cf900602f40498968818f0b8c4ba40bf8b82260205ec1290161000e00181128177000c1db40b980060eea05bc003077902c6001897c814b000c48d40a18006278a04fc00310250276001812112f90266001812712f9024e0fa897480c727541fe899e80b721c42e5886e808b018c02d8044812316642cd812e80d332ec03484b30122048c4644091812201a4256807f025224da048c06909660bb443c88d711b623241ad81d68117022c41a807d1071022e03c807b115d01a615884ad00fe0bb420b84b305d6235c45d808b06aa0c4c46d809900d204740578091107a010c278826f05b501a600188bb11b602641a282b103f215c40598879171e2d2c04080310b0a0f5c034408b896612b403f88bb05da235c1a28ca100c20fcc475883d060a01ec30285f5067e236a03fc07f010902261f881ac810b0ab42fe407f854632e203ac24f04b100de01b89be80df0a843fe406983ca01ba031ca13137e170450a405d812e045a02dc5cb0b7a270a02ac8eb0b962322022ca170b8a270201dc33b054900de0f3891c806b000c131403385d6018a014c5c11151009e09380258042008e00180248043000c414401b82ee24da00ac20112dd004613f814501e20cac198400b83ce21f2001c4210036002c001808504aa004416883f912d1004600d800b0006108412a80850022171c11183f90602022405b83e304de27a4267808300f6181433a816113e9004600d800b0006108412a823b12d1000e008801b0006008400a80bd05a2221200ac0030022002c08d8184800700a411d80150052000c008801b004e2134442826f006a0244057816309e201fc4ba802312dd005600a802980060044005801b0842037c04f82f1040a0a6c1408035012204141f1826f04f613e427d80bf010605cc03d81970c09000e00180110016046c44740218022002c210809f017a0812001c0030476002c00d8968802b002c04540038022002c00d8421013e0bc4102829b0502195c01a809102f213e427d80bf02e6168c26780150286000a00ac00b13590046005801b0842043c008808504aa005411483f8802b006c008800b12d2108412a808505a21752008c02900660054087800b003604f401b8021109a004406340218036008401b896f051e00cc137815112e900de005801b027a005408780a48067005411d802680430084014c23b0029008600a810f0016006c09e8163004e031c05240158016037c00a835f04f50056210800b013e006c1788657002a02fc01082cb00660a6c01480b104ed00ce147800b01be09bc0a8827a8043002c00a8421013e006c1788657004200a4001c03300060832014c4210016027c00d82f101f6149460b80f7017e0a0406f8193029a0284073803700d2064417c81a70781005600580df0842027c10780150b9e0a3c13b81e700520a6c1128071057e09ea014c00b01710056210800b013e006c17882811852133c107865701be00cc014829b044a01c401d801500d100ce0058276805304341a08015802a0832010c34d001708cc005801b023e2212005c02103020eac019800b0ae2006c0e34021804e049401480210bfe182c00d8983009625d2014c033001615c400d805d038e0eac4bd40218036213469188f68017002c0c0801b076225fa005c125047a00a4013801b109a01e415581090066108416e8021001602341b48b850b0625fa005c027003621341558033001608ac20d83228067006c14a823f117d00a600d88f6804f006c40140218762230200dc01b0842008412a82430036008447685c711910086120823d0176006e04980330036108401081bb19fa01d40088163008602340cf8369004e011461281a501220b642a5816508a6162402a8b8500b607440b78b8116fe00a40f381be80ab306c43180791219011600d80330126008403a801102c633f402180270806011404884f1135a240442b89a504e6008e0e78022808b006c0198093004200446124027903a1fcc3eb88190286133c1d5816b10410086019801b019e02bc0218091034a14f416c8093055e107c07c8027013a081c0b484cb0042011409c8054819f009c04e80930066006c063c42101660994063820f033e0da407a8b9103ca090c45d40c784ca02cc210812b018e108c0674027812600cc00d80ff015e010c11c802681ff1f7404e80930066006c40e80ff0302068401340ff8ff6308c305864f051a09ac02482b2813b024c019801b040e027405280af00860b6405e82af0122069420f80f902d208e426580ff004300841b1811881ff072414140f5848607e2067c1f700922e42063cc1702e20892052cc251a360b840ad409d8066202a045c4210115024e01984210036022e12181b880ab23ec0e1892d03e2) (q (ReplayFast.packedGroup 6 0xe640188baf009a000c18980b6800701345cd802d0066177c62a800900062e841cc80e102122eac1a5811900b22e2a05bcbb305ce120c05c8cf5021900c6018800380062ee2018c2c3063200c42b88585176e0df40968687016d00c6161831909260094018804d023e12c41018033176e177c2f2850b18aa3064097811d021a02ec2448379176a04ec26283f101cd047e161831919f62edc1be812d0cbe306405d811d87322e82001c5790005046e1ad8020823305ec02b411789ba11dc2d0411390e61704438410f838205b205dc2eb017502e617580b8816f0bac05b410d85d60ba2084c2eb05c9041617584a680230d7400841018766004207fc3ad002103ee17e801081f30bec00840f785ea004207ac2f3002103be177801081a3096c0684035888600d2066c1e701990246048817481d7010c0a0808e8133026400840e7980a03bc2d040df82520092034c0690049034e1cc8397174d02be1928856813f0fb4012407381a60c74008406385c6004202bc31b015e0042009c05700230044009899e803f01ec23e40138252027a008c09f024e004400980de8023218403180110562083c075828d00e62054483801f012b1944072401f80c6083c4838601003e038c00a86571395018e04f8095004203d44c6801313a60044027806301ce004c10086050bea01ec4e981e5067e172c4e4406380c6027c07b815d13ad03de00882b100e6250409b890681eb09bc14580eb03ca0acc328860101e3080402740eb80222502009c0f7013e03ac00880131281039e2e589428023004401080e7051e0394327860b03ea271a075c06313ad039e04f81211125004607a889300c6275c4838021013e0ac420b82ad042630542db84f10a7a27544e385cb012e07d420889d30c2233f40d4854b0bba010c4c680d90436013c46a80110029018e07382b10b56018a073c09f01ce03c407a80f710c2027c1f88291041e241c40a8bed112601e420989c703ea025c30680d50c020d5407180eb027e272a07bc127013d03d6090809e81cf039c078c5c513a5039e090889301ce0082075c3c51981039e027802708860054135828f10c205444e34095824e2182032c1510041004e04a81a9131a218409080bd00ca0c2432886010856272c0e5808f00ca004c449409590c2110c03081410352263409080eb01ce248c43f8073028224bc18480130ca2010c3008095085624fa075c1bb0886050400a899f00e604840a081a9131a0c243288601085603ac3ed881100260f7402140eb8352263418486510c0210ac0908141003e03ac00982e1008503ae4488bd910f5039e0b1836681bf274c2e589d4813f008c04f401f81e609ac03c801e81af137413040cf93e6031e2e089f4817f0f3421440b189c202c2052c0a5119102c61678346815f0bd417e8100805722ec01588da8037006c4e140298052229a052c8eb0b9623a2050c8a500a3172c453404f816200844d280af13ca013c2e289e8809f2794050804f002a049c43189a504de089c4c7828b0b96279c1408121057222544a381e5017d013e103804f014a0282027c0150142013c028802104d60a3c05fc2b30c9e182c0b689d880a302bc4f280a10042079c0f2890d128e02fc4f482ad0426014205fc5c513c902c609480a0815f090c46b40518b96279a027c1211129008602787dd02420082027c0210252202c027883100a21714416405180a220bc01387d7009e20c42c7880b051e02bc010823110120aec41283dd1042082428a809d17aa1fca04ec1fd01ae0f9c0b381310611014602788310b82202a027c80b015e008420b804f104a02c441681a919fa154409387d700a202fc417809d1946208205fc02119e2093c67e87fb082e0fc415a8c05058e0d5406740b1809e209440580af0042009c3eb85cb105e158c04a830e809f008420b880b015e02c441685cb009e0ebc41788091042057407580470ac2156c02884f902ca0b340a58471071d01463f9880b00a21fea058c0270fae008420b80af0352202410d81eb0a7a20842db8085049e1fec09980e90b1a20ba057c0b1015e202a058c0bf106202c400a40bf817a20b401081291016031c01080150252202c05f8417017a20b41f882810572301429985310ff620841d7882508520d5406787f300a3014440e40cf8042105c10784d910320924040881c818f172c41740bf804202fc094880a817f008400a80bf105e02f42e5882c817f0fc410c40bd84760052058c0210b8217144178443105902be0948020814b04a44d2409d856207b42e585c1133a2664057823481330bf41fa4093814a024c090887c8127024c4808027108624643f98099046223ea04cc26f014a056430686010106243404c892105da06fc4834099814a0aec2e080150886247a049c1290149005600a809d1109005605e89690162024c4bd80bf12fe031c4c0801512f202542e28982812b0dbc1f88595082a0af416a826707b6131c1248ca2802b02c4063898107e2024c4bd84151006026442680bd12d209bc14783e708520d54067892703ca025415986bd0ca223dc300820f0029033e058809312f61054063898107e2026442680bd12d202fc067898308520d541f38803055a25d41098097061a23da067c25d12fd031e05f897f017a172c4b440bf812625ec4018099109a02f44b4826f051e) (ReplayFast.packedGroup 6 0x804018804e8067036c013804301ae100403180d90b5e14fc0278243008a21bc018c20f043e247407189fa801300240274005800a015c01880df000a004c1b38337067200ec107824303f600ca01dc03b048608c411d8059038a0b84075808501fe14f444e88bd0436230a01dc00500260d9c16b807f04860712019c03b002500c600280df048607e401980f8804b024401040058b12090c012806b01be162c1d28005038a00840778030814b035c0e2404d84de0132023c0d7008d024649081e7138502364fa85c51359016e02d885880ef229444785c5115100160218005011d00c60fd803101a501d60608074809b09e44e0403f81be041201dc0f900760082000c001004100ce05b8020805f0c5404840098042037c11d8231004e232400a88c5107a09ac10a40038006160c4744003893e03e42b88003072a0022001c49f0026000c10e823b093e004c02b800301ea087432b80df0149000e001803f0326037c021849f01f20e645a9802f009a00cc347403f804e000c24f80f900ae03040468077168e160c01f412987322e92089c11310ad046e06f811b13e5048e06f88c8823717044d64103815e040c602408b899e043a03bc08b00ed040e12781028187030c063c11b009d030e1aa80c701be04a402c8061004e013c010889910ce27d414e826f040217fc300860b0ca20f9406182b2818f013c06f811b025227cc0918991025603f4063412b823601b603689f282470084013811b10ce08042ff860b13e6172c0958059113205642e0808f05c227d207dc5290245026e248809a81f303ec07c8b5c826316541c285a0825f02bc60240f7983a015a048c0f70121029e06b807f014d04b6132802082570084027835b13e100462088010817300d400a4009801202e2087c01f0ce219dc3058609021d04a6027802106b626b2050c0a1111d01d606d8074824f037c4e04075815a02fa012c07500490496603802482470c1c0124121854e0092075c0eb0049047e1ee8024823b0ad4012407f80fe0092044c0890049021604280248233084c012406b80d6009208bc27d0049043615c80248217095c012410999e60092081c5fd004903f60d4802480c301840124005800a009207ac449004903be5ea802481c316e401240db882a009206bc4170049031620c802481830d9401240bf8852009205dc425004902be1f88024815b0fbc01240a7855a029a054c0a9008900a6014888e80270c64009409b897a026c25a40a9855a0302019c61900650046008814880df01bc0f28960802f02bc010400d802e0dac00b8129015210bc2b180ad074a15941b3800d0089005e06f8025082a005c21440b1897a026c25f40a9804a10545e3842f044e08b41108441192e0e940ee8012814f0b0404d84bc80eb124425e84b9171a162403a409b804a026c235846708d212bc0538cf316ce2d8c2cf857f1425029e25880fa813712c4077409181de03ec5af40878176008203ac06b010a02a2020c04113f901ce02d885680db27c42e589ac808327ec2e589b2807b137416b81170a5e085c23d4023819e26b200cc26f04da210a00bc563002e00941f88044802f155c196400d81ae33ca000c0190046049c02c8001002e003200cc0010046049c02c803d06160d3c03682ed0082021a006c023024e038405b80310002077c0068019036e0662006c0e10002008c02c807305da0032039c00100e612ac18d407381c200c401180890389010610781c4807b008c07080010082077c01880b7016200f446488eb0b9623a403f81c4807b063401e84e31a21010602c802301c2049c006401786ca0032007c4cf003d0036464804f118a20f443c88db05160a7a000c00d0002077c00b800f033a015a007c1df000200340708031008202dc0c681d9049e0ab403a81af013601cc007809109c6011204dc0e1016e00c40c681df0002003400b804103b2093c0d7810300ea016425e8c870136042c01a81548137038405b81df00620634000800d0082076412781af097a024401183ef017e3022048c23b0439010602b81cd1221003607080010082003404880b70062008c0ef84bd088e073403f891101f603bc5b48b650b5a23b2048c04111ba03e404880f506fe2d42048cb61018a2e0a020c04103be00c41b38337036501060ef80fd043a036c68880b6807700c40d98041016d003601180e1006202dc006828502660ae400c400d81c200040118367006202dc0c681df03e6339c27084db07960dc409781c5055a13ec12f8c2c8003008c0938059001a00041854019919223b42e288e88003003402c834f001a01640118c81003202cc04d80e1024e322c084833b014e13ec27c841703aa077c19a818d07de0214223810d0122000413f81ab0076161c1224001800206c40a78342821b038417b804300c6236a053c1c5050a30a204dc0e100b2008c0938109067600346458c81003202cc0c681df0136029c1568c2903890426006802301c2049c64583ef041e10a420b81c481cf03e407b8b96801b003402c80e6820b26b404b888e81cf236c04b8878801b03ec01180e1024e077c01880b701ee2d3c00680ef169900360c68339001e0034127839281c304a401140bb867a26fa05bc3451191016609080248063063c464402d81ee03ec5ad400380062d52004c68b0d3e0412001c0fb1742))) (q (ReplayFast.packedGroup 6 0xc1b3808d000a0022007c02f006202b404f80f68017037c4d680df051e09bc00580830c021944000808d00120acc08c8033055a252a005c04f041e037c004c06d000715c4000c0df004e0004001804500b6002402c80a10016013c007808500ca13c402381da801f009c000800300b609bc13c89c480170024005802b00c5002600089f08007000402c80031149001600e810b0025000e00089f100060024107801b099e0012004c03f0012000401b800b081a009c061824d137e0a3c04a4009800200dc00189bf123a0a3c030802b00210016010804e8007009c437800180b20004038802701be00b442b4001800a00044fa80050006016444c4003800a000c01a801500ba002a002c071009e009c0018035002a09ac03880010186002c02c8005001208c400d84cf003e070c43982bb1065002606f8395004a026404e80930b1e024441980c91139001602c8003006a0054135800100e2030c06f800b072a05ac0d084cf004a026404e801f012220ca001c0710002037c02780230006009c08980830bfe182c04b800e8007037c0008003004e044a001c071009e037c00080230076049c05185ff0c16270c025800e8003000412181df0011000612180df01fa000400280690016000c094400980e20022007c0590051002e02980710016009c03a803d00a601ac06f8043023e00d4170801510ce27d44f589150b1e003c02b400b807a01d4013801900a601ac003835501be010c08f803505c2005402c804f004a0a4403e804900160194421407d8b1e0264048889d106621f40078879045e222a012c873004a22a401f809a807b014c035803501be005402789ad007a240400d84cf004e215c13a801e807b014c06f804300d600f403cc02710ad00f601a8015009e00f406f811f13660b844e189ad020e17fc305804b00b2223a03ac05301be010c03580890aaa0e92035c05300d601c6015800480d7013c02980df00860b8402c8029004e044c026802d051e0194067405381be01d4029802700b5014e03a808f00a60294035405380a601ae02c80a080a7284c4df804d13e201142b1899900fa183430586010c9e028c0358071123a23a402981df010e0a5c0544053808a158c029899880eb037c021805913e226fc452828f014a083c03a8037123a00440308078814b26fc4f880970c1a1804027808300f3009c437401f80f22e1c00f409d8092024a010c10f0041001e003811c813704d401040118022008204ccc1b0041007e00f8020806f00dc010400b8016008202fc05f004102060038080812f07d4010409581aa0082048c1e90041022e0668020810b0bfc010404b80960082041c201004101fe06c802080fb0e6c010407b82da008203cc083004101ae0ab802080cf0394010406180f20082024c1e7004100fe04b8020807b01f4010403b80f6008201cc007182900ce0f280208063001c05f402d8042013c1f4807b111e26b401f802d13860a740a882df01720132016c02105c203f402189890222018c3088069056d004e00980b101360f04016401d800e02b40688061003a0cdc1998130803b007400980a7005b01240fb80988057001c090401d813e00f200dc0af0195003e145809c800f037c06280d7000e01dc00380c501ae00a401088a9111e0a44007804f041e21f400d86010129006e062800701ae00a401a8015004e20cc1e5842b01f62272007c0c5000e035c454858f005200d400a80db004e20cc44788990042010c200807b0402006c302889d0cea003c0b5401b81e60db400e8106800f006c06d804301ae00c412880c5025a057c30686010042001c01380bb006602ac100804f007600ac2598063004200e4018894b0236079410781f7005900ae06b8031005500ee01880bb018a04b4059831b01cd00ce06d804301ae00c412880c5025a057c30986c500720e5c154401b81b6010c06b803104a20314096815f0c261b1430885dd0c1a18040108039135a006c0198122800f008401c80310076001c4af403b81b6031401c8031025a0f9430885dd0c6a035c1288043008a00ec27981d3030e062c29f804f041e247201cc0d70062094401380c5080200e408a860d0c0201ac033802100fe21cc50a82010b96013c1078a1680cf008406b802710e6019c03fc0d71385019e03380db01ae00c40218963142e163405e80e904622672033c06b018a035c0188251080200e408a860d0c02019c10780f080d7031401380d7006209442008039022a182c32780b5016607dc0248b930036006415940318042035c01889f5004e035c01889c310e60a3c13781f502a21834027860100d60094490807901c6004410f89fe80d7035c0138873031a083c50b8303014601c403582d311d901ae06b80db004e21cc02180dd043e018a033c02701ae216c4d780210786083c065808b134d00c601080310076036c02189ad0b8227cc01a801500bb0aec02bc231132100ee06b8066806300ec02e829d02da183430080570062232202ec29d02da182c327805d01b62324072809280bb025c14e816d0c1a180430885dd01b6009c02180c50802029401a820f002a013c06c820b046216b40de405781b6018c021403b81b6010c031829d02da183430080bb01b6010c01d8031137e08b411b898900ba0052018c5c5006100ee259831a8063009c06b804510de) (q (ReplayFast.packedGroup 4 0x6000800900160014001826f1132013c041801f0c0a133c2fa801b024a040c084812f10fa0054070805f0116125c440817f1139001606f800c8007000c060800680070024001800101be002c0078051041e0012005c00301be002a003c0df0012000c00380a0801b000c00480a0801701dc004c00100160024006828f04de019402780ad012e182c327860d0c02037c01580310022005c2e582b3123e01bc02a8be5002a018c2158271023e004a00bc001001a002c004828f04de0194027802b0022083c00b85c51241005e001800b00120034147826f00ca013c107802b015a00c406f800480230a3c005800900c20124008400d801a037c015800b0012013c0108017099e13c400c806504d204bc026401985120a7401c89c2801b000406f800d020209c2006c00d023e26ca006c001001600344c482c9002a08dc46440178016002401f8411010a01fc123867d0c2a01ea005c0df00f20004004828f012e1714305864f00ce005c0e18027003221cc0058116802f00041478009012e182c32780670b8a009c00c88731086002c107801b021a031c02784d909be005c42481950102317412482708013002401388668033000c039401380060102005c287050a210a004c0df001200ac4d6800b051e2454027804901d90026007800b0002) (ReplayFast.packedGroup 0 0x16400480df111e002400080271065))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21814 : (runProg 6 (evenMask 217) (s21814,get4 s21814 0) p21814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s21814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4828 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1287 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2382,Z3452⟩,⟨⟨Z270,(R (R Z5231 u56 56) u120 120),Z270,Z270⟩,⟨(R u93 Z1533 93),Z6123,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2577 49),Z3690⟩,⟨⟨(R Z692 u16 16),(R (R Z5460 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u44 Z1829 44),Z6546,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2836 u103 103) u120 120),Z4156⟩,⟨⟨(R u92 Z1030 92),(R (R Z5648 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u44 Z2152 44),Z6974,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u44 Z3066 44),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1391 92),(R Z5954 u68 68),(R u92 Z1391 92),(R u92 Z1391 92)⟩,Z2435,Z3496⟩,⟨⟨Z320,(R (R Z5303 u56 56) u120 120),Z320,Z320⟩,⟨(R u93 Z1581 93),(R Z6214 u74 74),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2650 u20 20) u56 56),Z3800⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5505 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u45 Z1873 45),Z6654,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2976,(R Z4258 u20 20)⟩,⟨⟨Z1116,Z5718,Z1116,Z1116⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),(R Z7308 u75 75),(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,(R Z3205 u128 128),(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5096,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z6006 u68 68),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,(R u113 Z2512 113),Z3572⟩,⟨⟨Z360,(R Z5349 u20 20),Z360,Z360⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2681,Z3880⟩,⟨⟨(R Z906 u20 20),(R (R Z5547 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1972,Z6696,Z1972,Z1972⟩,Z3006,Z4330⟩,⟨⟨Z1155,(R (R Z5748 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u45 Z2312 45),Z7543,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3268 64),(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5153 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1494 93),Z6054,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2530 49),Z3639⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5404 u20 20) u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1763,Z6436,Z1763,Z1763⟩,Z2779,(R Z4030 u72 72)⟩,⟨⟨Z969,(R (R Z5582 u56 56) u120 120),Z969,Z969⟩,⟨Z2045,(R Z6842 u68 68),Z2045,Z2045⟩,Z3043,(R Z4392 u103 103)⟩,⟨⟨Z1203,(R (R Z5803 u56 56) u120 120),Z1203,Z1203⟩,(R u45 Z2331 45),Z3352,(R (R Z4784 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1315,(R (R Z5859 u56 56) u120 120),Z1315,Z1315⟩,(R u45 Z2393 45),Z3458⟩,⟨⟨(R Z295 u72 72),Z5253,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1553,Z6150,Z1553,Z1553⟩,(R u49 (R u35 Z2587 35) 49),Z3729⟩,⟨⟨(R u80 Z711 80),(R Z5473 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u44 Z1833 44),Z6554,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u49 Z2895 49),Z4194⟩,⟨⟨(R u29 Z1044 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2183 u108 108),(R Z7041 u74 74),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u92 Z3087 92),Z4530⟩⟩,⟨⟨⟨Z35,(R (R (R Z4894 u56 56) u72 72) u120 120),Z35,Z35⟩,⟨(R u92 Z1443 92),(R (R Z5962 u68 68) u74 74),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R (R Z2482 u108 108) u128 128),Z3505⟩,⟨⟨Z340,(R (R Z5309 u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1592 93),(R Z6242 u75 75),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2654 u20 20) u56 56),Z3821⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5524 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1937,Z6664,Z1937,Z1937⟩,Z2984,(R Z4276 u20 20)⟩,⟨⟨Z1134,(R Z5725 u103 103),Z1134,Z1134⟩,⟨(R (R Z2241 u75 75) u99 99),(R Z7390 u75 75),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3209,Z4652⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5111 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1469 29),(R Z6014 u68 68),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2516 113),Z3591⟩,⟨⟨Z369,(R (R (R Z5369 u20 20) u56 56) u120 120),Z369,Z369⟩,⟨(R Z1736 u33 33),Z6390,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2719 113),(R Z3982 u72 72)⟩,⟨⟨Z922,(R Z5560 u103 103),Z922,Z922⟩,⟨(R u35 Z1983 35),(R Z6723 u68 68),(R u35 Z1983 35),(R u35 Z1983 35)⟩,Z3023,(R Z4340 u103 103)⟩,⟨⟨Z1167,(R Z5766 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2317 109),Z7630,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3276 64),(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,Z5173,Z194,Z194⟩,⟨Z1500,Z6082,Z1500,Z1500⟩,(R u113 Z2550 113),Z3645⟩,⟨⟨Z531,(R (R (R Z5412 u20 20) u56 56) u120 120),Z531,Z531⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6444,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R Z2783 u120 120),(R Z4038 u72 72)⟩,⟨⟨Z984,(R (R Z5604 u56 56) u120 120),Z984,Z984⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6846 u68 68),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3047,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R (R Z1224 u20 20) u56 56),(R (R Z5813 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u45 Z2338 45),Z3359,(R (R Z4792 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4861 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1342,(R (R Z5865 u56 56) u120 120),Z1342,Z1342⟩,(R u45 Z2397 45),Z3464⟩,⟨⟨(R Z299 u72 72),Z5270,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1557 29),(R Z6182 u74 74),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2602 113),Z3741⟩,⟨⟨(R Z745 u16 16),Z5479,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u44 Z1838 44),Z6606,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u113 Z2934 113),Z4206⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2187 u74 74),Z7110,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u45 (R u29 Z3124 29) 45),Z4542⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z5978 u68 68),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,(R u49 Z2498 49),Z3531⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5321 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1606,(R Z6262 u75 75),Z1606,Z1606⟩,Z2670,Z3847⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1948,Z6676,Z1948,Z1948⟩,Z2990,(R Z4294 u20 20)⟩,⟨⟨Z1143,Z5732,Z1143,Z1143⟩,⟨(R u44 Z2248 44),Z7504,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3254,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z5134 u56 56) u120 120),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u93 Z1485 93),(R Z6022 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2521 113),Z3615⟩,⟨⟨(R Z378 u16 16),(R Z5375 u20 20),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1751,Z6412,Z1751,Z1751⟩,Z2754,(R Z3996 u72 72)⟩,⟨⟨Z931,Z5567,Z931,Z931⟩,⟨(R u35 Z1996 35),(R (R Z6758 u68 68) u74 74),(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z3031,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z1184,(R (R Z5779 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u109 Z2321 109),Z7761,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3317,(R (R Z4752 u20 20) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z5188 u56 56) u120 120),Z247,Z247⟩,⟨(R u29 Z1504 29),Z6094,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2554 113),Z3671⟩,⟨⟨Z618,Z5422,Z618,Z618⟩,⟨(R u35 Z1821 35),Z6470,(R u35 Z1821 35),(R u35 Z1821 35)⟩,Z2787,Z4130⟩,⟨⟨Z1016,Z5622,Z1016,Z1016⟩,⟨(R u109 Z2115 109),Z6893,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3052,Z4426⟩,⟨⟨Z1238,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1238,Z1238⟩,(R u109 Z2358 109),Z3385,(R (R Z4805 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,Z5883,Z1380,Z1380⟩,(R u109 Z2412 109),Z3489⟩,⟨⟨Z310,(R (R (R Z5288 u56 56) u103 103) u120 120),Z310,Z310⟩,⟨(R u29 Z1567 29),(R Z6196 u74 74),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2614 113),Z3767⟩,⟨⟨(R Z776 u75 75),(R (R Z5495 u56 56) u120 120),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),Z6616,(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,Z2962,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1107,(R (R Z5702 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u44 (R u35 Z2198 35) 44),Z7165,(R u44 (R u35 Z2198 35) 44),(R u44 (R u35 Z2198 35) 44)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5079 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1454 92),(R Z5990 u68 68),(R u92 Z1454 92),(R u92 Z1454 92)⟩,(R u113 Z2508 113),Z3545⟩,⟨⟨Z354,(R Z5333 u20 20),Z354,Z354⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z6278 u75 75),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,(R Z2677 u120 120),Z3861⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5539,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1963,Z6682,Z1963,Z1963⟩,Z2996,Z4314⟩,⟨⟨Z1147,(R (R Z5739 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u44 (R Z2266 u12 12) 44),Z7510,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R Z3261 u128 128),Z4698⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5145,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1490 93),(R Z6038 u75 75),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2525 49),Z3632⟩,⟨⟨Z465,(R (R Z5391 u20 20) u103 103),Z465,Z465⟩,⟨Z1756,Z6428,Z1756,Z1756⟩,Z2769,(R Z4010 u72 72)⟩,⟨⟨Z936,(R (R Z5577 u56 56) u120 120),Z936,Z936⟩,⟨Z2032,(R Z6819 u68 68),Z2032,Z2032⟩,Z3037,Z4366⟩,⟨⟨Z1196,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1196,Z1196⟩,⟨(R u109 Z2326 109),Z7846,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3324,(R Z4765 u72 72)⟩⟩,⟨⟨⟨Z261,(R (R (R Z5204 u20 20) u56 56) u120 120),Z261,Z261⟩,⟨(R u29 Z1510 29),Z6114,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2558 113),Z3680⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5440,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u35 Z1825 35),Z6482,(R u35 Z1825 35),(R u35 Z1825 35)⟩,Z2828,Z4138⟩,⟨⟨Z1022,(R (R Z5634 u56 56) u120 120),Z1022,Z1022⟩,⟨Z2136,Z6947,Z2136,Z2136⟩,(R u64 (R u44 Z3058 44) 64),Z4462⟩,⟨⟨(R (R Z1252 u72 72) u120 120),(R (R Z5843 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u109 Z2362 109),Z3417,(R (R Z4818 u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1293 93),Z5854,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2383 45),Z3454⟩,⟨⟨Z292,Z5234,Z292,Z292⟩,⟨(R u93 Z1534 93),Z6130,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 (R u35 Z2578 35) 49),Z3691⟩,⟨⟨(R Z694 u16 16),Z5464,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1830,Z6548,Z1830,Z1830⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u92 Z1033 92),(R (R Z5649 u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2156,Z6995,Z2156,Z2156⟩,(R u64 (R u44 Z3069 44) 64),Z4502⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4886 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1395 92),(R Z5956 u68 68),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u64 (R u44 Z2452 44) 64),Z3498⟩,⟨⟨Z321,Z5306,Z321,Z321⟩,⟨(R u93 Z1582 93),(R Z6218 u74 74),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2651 u20 20) u56 56),Z3813⟩,⟨⟨(R u80 Z813 80),Z5511,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u109 Z1905 109),Z6658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2978,(R Z4260 u20 20)⟩,⟨⟨Z1119,Z5719,Z1119,Z1119⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z7312 u75 75),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,(R Z3206 u128 128),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z5098 u56 56) u120 120),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z6008 u68 68),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,(R u113 Z2513 113),Z3574⟩,⟨⟨Z363,(R Z5356 u20 20),Z363,Z363⟩,⟨Z1712,Z6378,Z1712,Z1712⟩,(R u49 Z2682 49),Z3881⟩,⟨⟨(R Z907 u20 20),Z5549,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1974,Z6704,Z1974,Z1974⟩,Z3009,Z4334⟩,⟨⟨Z1158,(R (R Z5749 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u109 Z2313 109),Z7544,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3270 64),(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5161 u56 56) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1496 93),Z6062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2531 49),Z3641⟩,⟨⟨Z524,(R (R (R Z5408 u20 20) u56 56) u120 120),Z524,Z524⟩,⟨(R u35 Z1770 35),Z6438,(R u35 Z1770 35),(R u35 Z1770 35)⟩,Z2780,(R Z4032 u72 72)⟩,⟨⟨Z970,(R (R Z5583 u56 56) u120 120),Z970,Z970⟩,⟨(R Z2053 u56 56),(R Z6843 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3044,Z4394⟩,⟨⟨Z1204,(R (R Z5807 u56 56) u120 120),Z1204,Z1204⟩,(R u45 Z2333 45),Z3353,(R (R Z4789 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R (R Z4855 u56 56) u72 72) u120 120),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1327,Z5861,Z1327,Z1327⟩,(R u45 Z2394 45),Z3460⟩,⟨⟨(R Z296 u72 72),(R (R Z5254 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1554 29),Z6154,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49),Z3730⟩,⟨⟨(R u80 Z712 80),Z5476,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1834,Z6556,Z1834,Z1834⟩,(R u113 Z2921 113),Z4196⟩,⟨⟨(R u29 Z1050 29),Z5660,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z2184 u74 74) u108 108),Z7083,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u92 Z3093 92),Z4534⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4895 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5964 u68 68) u74 74),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,(R u49 Z2490 49),Z3506⟩,⟨⟨Z343,(R Z5313 u20 20),Z343,Z343⟩,⟨(R u93 Z1593 93),(R Z6246 u75 75),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2662,Z3823⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5527,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1940,Z6666,Z1940,Z1940⟩,Z2985,(R Z4278 u20 20)⟩,⟨⟨Z1138,(R Z5726 u103 103),Z1138,Z1138⟩,⟨(R u44 Z2243 44),Z7489,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3211,Z4654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5122,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1473 29),(R Z6016 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2517 113),Z3595⟩,⟨⟨Z372,(R Z5371 u20 20),Z372,Z372⟩,⟨(R Z1737 u33 33),Z6402,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2720 113),(R Z3990 u72 72)⟩,⟨⟨Z923,(R (R (R Z5562 u56 56) u103 103) u120 120),Z923,Z923⟩,⟨(R u35 Z1984 35),(R Z6736 u68 68),(R u35 Z1984 35),(R u35 Z1984 35)⟩,Z3026,Z4342⟩,⟨⟨Z1172,(R (R Z5770 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u109 Z2318 109),Z7680,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3277 64),Z4722⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5179 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1501 29),Z6086,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2551 113),Z3647⟩,⟨⟨(R Z533 u12 12),(R (R (R Z5413 u20 20) u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1818,Z6454,Z1818,Z1818⟩,(R Z2784 u120 120),(R Z4042 u72 72)⟩,⟨⟨Z985,(R (R Z5613 u56 56) u120 120),Z985,Z985⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6857 u68 68),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3048,Z4410⟩,⟨⟨(R (R Z1227 u20 20) u56 56),(R (R (R Z5819 u56 56) u103 103) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R u45 Z2339 45),Z3373,(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4863 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1348 92),(R (R Z5869 u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u45 Z2398 45),Z3465⟩,⟨⟨Z300,(R (R Z5273 u56 56) u120 120),Z300,Z300⟩,⟨(R u29 Z1564 29),(R Z6184 u74 74),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2603 113),Z3756⟩,⟨⟨(R Z747 u16 16),Z5480,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1856,Z6608,Z1856,Z1856⟩,Z2942,Z4210⟩,⟨⟨Z1095,(R (R Z5689 u56 56) u120 120),Z1095,Z1095⟩,⟨(R (R Z2188 u74 74) u108 108),Z7114,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u45 (R u29 Z3125 29) 45),Z4546⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5069 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R Z5980 u68 68),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,(R u49 (R Z2505 u33 33) 49),Z3536⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z5323 u20 20) u56 56) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6270 u75 75),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2674,Z3852⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1951,Z6678,Z1951,Z1951⟩,Z2991,(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨Z1144,(R (R Z5734 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u44 Z2250 44),Z7506,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R Z3258 u128 128),Z4692⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5141,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1486 93),(R Z6024 u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2522,Z3616⟩,⟨⟨Z406,(R Z5376 u20 20),Z406,Z406⟩,⟨Z1753,Z6418,Z1753,Z1753⟩,(R Z2756 u56 56),(R Z3998 u72 72)⟩,⟨⟨Z932,(R (R Z5568 u56 56) u120 120),Z932,Z932⟩,⟨Z2001,(R (R Z6767 u68 68) u75 75),Z2001,Z2001⟩,Z3032,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z1193,(R (R Z5783 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u109 Z2322 109),Z7810,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318,(R Z4758 u72 72)⟩⟩,⟨⟨⟨Z249,(R (R Z5189 u56 56) u120 120),Z249,Z249⟩,⟨(R u29 Z1505 29),Z6096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2555 113),Z3672⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5427 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u35 Z1822 35),Z6472,(R u35 Z1822 35),(R u35 Z1822 35)⟩,Z2807,Z4132⟩,⟨⟨(R u92 Z1017 92),(R Z5627 u103 103),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z2116 109),(R Z6903 u74 74),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 Z3053 64),Z4450⟩,⟨⟨(R Z1249 u120 120),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u109 Z2359 109),Z3393,(R (R (R Z4809 u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4873 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1381 u28 28),Z5899,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2420 109),Z3491⟩,⟨⟨Z314,(R Z5291 u103 103),Z314,Z314⟩,⟨(R u29 Z1568 29),(R Z6204 u74 74),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2616 113),Z3793⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5499 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),Z6620,(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,Z2965,Z4242⟩,⟨⟨Z1108,(R (R Z5703 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u44 Z2199 44),(R Z7203 u74 74),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5081 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z5992 u68 68),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,(R u113 Z2509 113),Z3547⟩,⟨⟨Z356,(R (R (R Z5336 u20 20) u56 56) u120 120),Z356,Z356⟩,⟨(R u92 (R u80 Z1649 80) 92),(R Z6280 u75 75),(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,Z2678,Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5541,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1966,Z6683,Z1966,Z1966⟩,Z2997,Z4316⟩,⟨⟨Z1148,Z5740,Z1148,Z1148⟩,⟨(R u44 (R Z2267 u12 12) 44),Z7540,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3263,Z4702⟩⟩,⟨⟨⟨(R (R (R Z139 u68 68) u75 75) u99 99),Z5147,(R (R (R Z139 u68 68) u75 75) u99 99),(R (R (R Z139 u68 68) u75 75) u99 99)⟩,⟨(R u93 Z1491 93),Z6046,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2526 49),Z3633⟩,⟨⟨Z466,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z466,Z466⟩,⟨Z1759,Z6430,Z1759,Z1759⟩,Z2770,(R Z4012 u72 72)⟩,⟨⟨(R Z959 u20 20),Z5578,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2034,(R Z6821 u68 68),Z2034,Z2034⟩,Z3038,Z4370⟩,⟨⟨Z1198,(R Z5793 u103 103),Z1198,Z1198⟩,⟨(R u109 Z2328 109),Z7849,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3328,(R Z4774 u72 72)⟩⟩,⟨⟨⟨Z262,Z5212,Z262,Z262⟩,⟨(R u93 Z1528 93),Z6118,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2574,Z3684⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5450 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u44 (R u35 Z1826 35) 44),Z6484,(R u44 (R u35 Z1826 35) 44),(R u44 (R u35 Z1826 35) 44)⟩,Z2831,Z4142⟩,⟨⟨(R u92 Z1024 92),(R (R Z5639 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u44 Z2138 44),Z6951,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u44 Z3060 44),Z4466⟩,⟨⟨(R (R Z1253 u72 72) u120 120),(R (R Z5847 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u109 Z2363 109),Z3422,(R (R (R Z4822 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4835 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1304,(R (R Z5857 u56 56) u120 120),Z1304,Z1304⟩,(R u45 Z2384 45),Z3455⟩,⟨⟨Z293,(R (R Z5243 u56 56) u120 120),Z293,Z293⟩,⟨(R u93 Z1535 93),Z6138,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2579 49),Z3725⟩,⟨⟨(R Z695 u16 16),(R Z5465 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1831,Z6550,Z1831,Z1831⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R Z1038 u68 68),Z5650,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2170,Z7010,Z2170,Z2170⟩,Z3080,Z4506⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1441 92),(R Z5958 u68 68),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u80 Z2470 80),Z3500⟩,⟨⟨Z322,(R (R Z5307 u56 56) u120 120),Z322,Z322⟩,⟨(R u93 Z1583 93),(R Z6224 u74 74),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2652 u20 20),Z3816⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5516,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1920 u103 103),Z6660,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2979,(R Z4265 u20 20)⟩,⟨⟨Z1132,(R (R Z5721 u56 56) u120 120),Z1132,Z1132⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),(R Z7337 u75 75),(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,(R Z3207 u128 128),(R (R (R Z4634 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨Z88,Z5099,Z88,Z88⟩,⟨(R u92 Z1461 92),(R Z6010 u68 68),(R u92 Z1461 92),(R u92 Z1461 92)⟩,(R u113 Z2514 113),Z3575⟩,⟨⟨Z365,(R (R (R Z5359 u20 20) u56 56) u120 120),Z365,Z365⟩,⟨(R Z1734 u33 33),Z6382,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2708 113),Z3885⟩,⟨⟨Z920,Z5554,Z920,Z920⟩,⟨Z1975,(R Z6713 u68 68),Z1975,Z1975⟩,Z3018,Z4336⟩,⟨⟨Z1160,Z5750,Z1160,Z1160⟩,⟨(R u109 Z2314 109),Z7559,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3271 64),(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5162,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1497 93),Z6070,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2532 49),Z3642⟩,⟨⟨Z525,(R Z5410 u20 20),Z525,Z525⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6440,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R Z2781 u120 120),(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨Z972,(R (R Z5594 u56 56) u120 120),Z972,Z972⟩,⟨Z2067,(R Z6844 u68 68),Z2067,Z2067⟩,Z3045,Z4402⟩,⟨⟨Z1209,(R (R Z5811 u56 56) u120 120),Z1209,Z1209⟩,(R u45 Z2334 45),Z3355,(R (R Z4790 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4859 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1328 u28 28),(R (R Z5863 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u45 Z2395 45),Z3462⟩,⟨⟨(R Z297 u72 72),Z5262,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1555 29),Z6156,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 (R u35 Z2589 35) 49),Z3733⟩,⟨⟨(R Z722 u74 74),(R (R Z5477 u56 56) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u44 Z1835 44),Z6560,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u113 Z2928 113),Z4198⟩,⟨⟨(R u93 Z1070 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2185 u74 74) u108 108),Z7087,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4898 u56 56) u72 72) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5966 u68 68) u75 75),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,(R u49 Z2491 49),Z3527⟩,⟨⟨(R Z347 u72 72),(R Z5317 u20 20),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1594 93),(R Z6248 u75 75),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2668,Z3825⟩,⟨⟨Z830,(R (R Z5528 u56 56) u120 120),Z830,Z830⟩,⟨Z1943,Z6668,Z1943,Z1943⟩,Z2988,(R (R Z4282 u20 20) u103 103)⟩,⟨⟨Z1140,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1140,Z1140⟩,⟨(R u44 Z2244 44),Z7493,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u64 Z3216 64),Z4668⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z5123 u56 56) u120 120),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u29 Z1483 29),(R Z6018 u68 68),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2518 113),Z3613⟩,⟨⟨(R Z374 u16 16),(R Z5372 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1749,Z6404,Z1749,Z1749⟩,Z2731,(R Z3992 u72 72)⟩,⟨⟨Z926,(R Z5565 u103 103),Z926,Z926⟩,⟨(R u35 Z1989 35),(R Z6738 u68 68),(R u35 Z1989 35),(R u35 Z1989 35)⟩,Z3029,Z4346⟩,⟨⟨Z1180,Z5774,Z1180,Z1180⟩,⟨(R u109 Z2319 109),Z7685,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3280 64),Z4726⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5183 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1502 29),Z6088,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2552 113),Z3649⟩,⟨⟨(R Z534 u12 12),(R (R (R Z5414 u20 20) u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u35 Z1819 35),Z6456,(R u35 Z1819 35),(R u35 Z1819 35)⟩,Z2785,Z4122⟩,⟨⟨Z986,Z5620,Z986,Z986⟩,⟨(R u45 Z2084 45),(R Z6876 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3049,Z4414⟩,⟨⟨Z1228,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1228,Z1228⟩,(R u109 Z2356 109),Z3375,(R Z4803 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1358 u74 74),(R (R Z5870 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u109 Z2409 109),Z3467⟩,⟨⟨Z308,(R (R Z5281 u56 56) u120 120),Z308,Z308⟩,⟨(R u29 Z1565 29),(R Z6186 u74 74),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2605 113),Z3763⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),Z6610,(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,Z2946,Z4234⟩,⟨⟨Z1096,(R (R Z5694 u56 56) u120 120),Z1096,Z1096⟩,⟨Z2189,Z7115,Z2189,Z2189⟩,(R u109 (R u93 Z3141 93) 109),Z4550⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5073 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1452 92),(R Z5982 u68 68),(R u92 Z1452 92),(R u92 Z1452 92)⟩,(R u113 Z2506 113),Z3540⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5327 u20 20),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u80 Z1640 80),(R Z6272 u75 75),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2675 u120 120),Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5537,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1954,Z6680,Z1954,Z1954⟩,Z2993,(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨Z1145,Z5735,Z1145,Z1145⟩,⟨(R u44 Z2254 44),Z7508,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3259 u128 128),(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z5142,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u93 Z1487 93),Z6030,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2523 49),Z3617⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1754,Z6420,Z1754,Z1754⟩,(R Z2757 u56 56),(R Z4002 u72 72)⟩,⟨⟨Z933,Z5572,Z933,Z933⟩,⟨Z2030,(R Z6794 u68 68),Z2030,Z2030⟩,Z3033,Z4358⟩,⟨⟨Z1194,(R (R Z5784 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u109 Z2323 109),Z7835,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3319,(R (R Z4760 u72 72) u103 103)⟩⟩,⟨⟨⟨Z250,(R Z5193 u20 20),Z250,Z250⟩,⟨(R u29 Z1506 29),(R Z6102 u74 74),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2556 113),Z3675⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5434,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u44 (R u35 Z1823 35) 44),Z6474,(R u44 (R u35 Z1823 35) 44),(R u44 (R u35 Z1823 35) 44)⟩,(R Z2809 u56 56),Z4134⟩,⟨⟨Z1019,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1019,Z1019⟩,⟨(R u109 Z2121 109),(R Z6905 u74 74),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3054,(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z5834 u56 56) u103 103) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u109 Z2360 109),Z3395,(R Z4810 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1383 u28 28),Z5907,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2421 109),Z3493⟩,⟨⟨Z315,(R (R Z5294 u56 56) u120 120),Z315,Z315⟩,⟨(R u29 Z1569 29),(R Z6210 u74 74),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2626 u99 99),Z3794⟩,⟨⟨(R u80 Z807 80),(R (R Z5503 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6622,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2967,Z4250⟩,⟨⟨Z1111,(R (R Z5704 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u35 Z2209 35),(R Z7207 u74 74),(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3158,Z4568⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z5998 u68 68),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,(R u113 Z2510 113),Z3550⟩,⟨⟨Z357,(R Z5345 u20 20),Z357,Z357⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2679 u120 120),Z3868⟩,⟨⟨Z883,(R Z5543 u103 103),Z883,Z883⟩,⟨Z1969,Z6684,Z1969,Z1969⟩,Z2999,Z4318⟩,⟨⟨Z1149,(R (R Z5743 u56 56) u120 120),Z1149,Z1149⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7541,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R u64 Z3265 64),Z4706⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5148,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1492 93),Z6050,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2528 49),Z3635⟩,⟨⟨Z478,(R (R (R Z5399 u20 20) u56 56) u120 120),Z478,Z478⟩,⟨Z1761,Z6432,Z1761,Z1761⟩,Z2777,(R Z4016 u72 72)⟩,⟨⟨(R Z960 u20 20),Z5579,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2037,(R Z6823 u68 68),Z2037,Z2037⟩,Z3041,Z4374⟩,⟨⟨Z1200,Z5797,Z1200,Z1200⟩,Z2329,Z3335,(R (R (R Z4780 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z263,(R (R Z5218 u56 56) u120 120),Z263,Z263⟩,⟨(R u93 Z1530 93),Z6120,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2575,Z3688⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5457,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u44 (R u35 Z1827 35) 44),Z6486,(R u44 (R u35 Z1827 35) 44),(R u44 (R u35 Z1827 35) 44)⟩,(R (R Z2834 u103 103) u120 120),Z4146⟩,⟨⟨(R u92 Z1026 92),(R (R Z5643 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u44 Z2150 44),Z6959,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u64 Z3063 64),Z4470⟩,⟨⟨(R u29 Z1255 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2364 109),Z3427,(R Z4824 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4839 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1307,(R (R Z5858 u56 56) u120 120),Z1307,Z1307⟩,(R u45 Z2386 45),Z3456⟩,⟨⟨(R Z294 u72 72),Z5252,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1536 93),Z6146,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2586 49),Z3726⟩,⟨⟨Z696,(R (R Z5469 u56 56) u120 120),Z696,Z696⟩,⟨(R u44 Z1832 44),Z6552,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2893,(R Z4190 u20 20)⟩,⟨⟨Z1042,Z5651,Z1042,Z1042⟩,⟨Z2179,Z7029,Z2179,Z2179⟩,(R u92 Z3082 92),Z4526⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4891 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z5960 u68 68),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,(R u80 Z2476 80),Z3501⟩,⟨⟨Z323,(R (R Z5308 u56 56) u120 120),Z323,Z323⟩,⟨(R u93 Z1590 93),(R Z6238 u75 75),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2653 u20 20) u56 56),Z3818⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z5517 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1924,Z6662,Z1924,Z1924⟩,Z2983,(R Z4270 u20 20)⟩,⟨⟨Z1133,Z5724,Z1133,Z1133⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),(R Z7341 u75 75),(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,(R Z3208 u128 128),(R (R (R Z4636 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5110,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1468 29),(R Z6012 u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2515 113),Z3589⟩,⟨⟨Z366,(R Z5368 u20 20),Z366,Z366⟩,⟨(R Z1735 u33 33),Z6386,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2713 113),(R Z3978 u72 72)⟩,⟨⟨Z921,(R (R Z5555 u56 56) u120 120),Z921,Z921⟩,⟨Z1976,(R Z6719 u68 68),Z1976,Z1976⟩,Z3020,(R Z4338 u103 103)⟩,⟨⟨Z1165,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1165,Z1165⟩,⟨(R u109 Z2316 109),Z7625,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3274 64),(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R Z5168 u56 56) u103 103) u120 120),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1499 93),Z6078,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2549 113),Z3644⟩,⟨⟨Z528,(R Z5411 u20 20),Z528,Z528⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6442,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R Z2782 u120 120),(R (R (R Z4036 u56 56) u72 72) u120 120)⟩,⟨⟨Z979,Z5602,Z979,Z979⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6845 u68 68),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3046,(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z1215,(R (R Z5812 u56 56) u120 120),Z1215,Z1215⟩,(R u45 Z2336 45),Z3357,(R (R (R Z4791 u20 20) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4860 u72 72) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1330 u28 28),(R (R Z5864 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u45 Z2396 45),Z3463⟩,⟨⟨Z298,(R (R Z5264 u56 56) u120 120),Z298,Z298⟩,⟨(R u29 Z1556 29),Z6162,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 (R u35 Z2591 35) 49),Z3738⟩,⟨⟨Z724,Z5478,Z724,Z724⟩,⟨(R u44 Z1836 44),Z6564,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u113 Z2933 113),Z4202⟩,⟨⟨(R u93 Z1077 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7108,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1448 92),(R Z5974 u68 68),(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u49 Z2494 49),Z3528⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5318 u20 20),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1595 93),(R Z6256 u75 75),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2669,Z3830⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5532,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1946,Z6674,Z1946,Z1946⟩,Z2989,(R Z4288 u20 20)⟩,⟨⟨Z1142,(R Z5731 u103 103),Z1142,Z1142⟩,⟨(R u44 Z2245 44),Z7502,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3237,Z4670⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5124,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1484 93),(R Z6020 u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2519 113),Z3614⟩,⟨⟨(R Z377 u16 16),(R (R Z5374 u20 20) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1750,Z6410,Z1750,Z1750⟩,Z2734,(R Z3994 u72 72)⟩,⟨⟨Z927,Z5566,Z927,Z927⟩,⟨(R u35 Z1994 35),(R Z6740 u68 68),(R u35 Z1994 35),(R u35 Z1994 35)⟩,Z3030,Z4350⟩,⟨⟨Z1181,(R (R Z5775 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u109 Z2320 109),Z7742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3283 64),Z4730⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5187 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1503 29),Z6092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2553 113),Z3651⟩,⟨⟨(R Z536 u12 12),(R Z5417 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u44 (R u35 Z1820 35) 44),Z6462,(R u44 (R u35 Z1820 35) 44),(R u44 (R u35 Z1820 35) 44)⟩,(R Z2786 u120 120),(R Z4126 u20 20)⟩,⟨⟨Z988,(R (R Z5621 u56 56) u120 120),Z988,Z988⟩,⟨(R u109 Z2110 109),Z6889,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3050,Z4416⟩,⟨⟨Z1229,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1229,Z1229⟩,(R u109 Z2357 109),Z3382,(R Z4804 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4868 u72 72) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1360,(R (R Z5871 u56 56) u120 120),Z1360,Z1360⟩,(R u109 Z2411 109),Z3488⟩,⟨⟨Z309,(R Z5286 u103 103),Z309,Z309⟩,⟨(R u29 Z1566 29),(R Z6194 u74 74),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2612 113),Z3765⟩,⟨⟨Z750,(R (R Z5490 u56 56) u120 120),Z750,Z750⟩,⟨(R (R Z1867 u68 68) u99 99),Z6614,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,Z2959,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z1101,(R (R Z5698 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u44 (R u35 Z2197 35) 44),Z7146,(R u44 (R u35 Z2197 35) 44),(R u44 (R u35 Z2197 35) 44)⟩,(R u109 (R u93 Z3147 93) 109),Z4553⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5074 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z5984 u68 68),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,(R u113 Z2507 113),Z3542⟩,⟨⟨(R Z352 u103 103),(R (R Z5332 u20 20) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u92 Z1643 92),(R Z6274 u75 75),(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R Z2676 u120 120),Z3855⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5538 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,Z6681,Z1962,Z1962⟩,Z2994,(R Z4310 u20 20)⟩,⟨⟨Z1146,Z5738,Z1146,Z1146⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7509,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R Z3260 u128 128),(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R (R Z5144 u56 56) u120 120),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u93 Z1488 93),(R Z6034 u74 74),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2524 49),Z3620⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1755,Z6426,Z1755,Z1755⟩,Z2768,(R Z4009 u72 72)⟩,⟨⟨Z934,(R (R Z5573 u56 56) u120 120),Z934,Z934⟩,⟨Z2031,(R Z6798 u68 68),Z2031,Z2031⟩,Z3035,Z4362⟩,⟨⟨Z1195,(R (R Z5785 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u109 Z2324 109),Z7844,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3320,(R (R (R Z4764 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z255,(R (R Z5200 u20 20) u103 103),Z255,Z255⟩,⟨(R u29 Z1508 29),(R Z6106 u75 75),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2557 113),Z3679⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5439 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u35 Z1824 35),Z6478,(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R Z2810 u56 56),Z4136⟩,⟨⟨(R u92 Z1020 92),(R Z5629 u103 103),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u109 Z2122 109),(R Z6920 u75 75),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u44 Z3055 44),Z4458⟩,⟨⟨(R (R Z1251 u72 72) u120 120),Z5840,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u109 Z2361 109),Z3413,(R Z4812 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4882 u72 72) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1388 92),Z5939,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u109 Z2424 109),Z3495⟩,⟨⟨Z316,(R (R Z5299 u56 56) u120 120),Z316,Z316⟩,⟨(R u93 Z1580 93),(R Z6212 u74 74),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2628,Z3799⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5504 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1871,Z6624,Z1871,Z1871⟩,Z2973,(R Z4254 u20 20)⟩,⟨⟨Z1114,(R (R Z5713 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7285 u74 74),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u64 Z3169 64),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5093,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1457 92),(R Z6000 u68 68),(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u113 Z2511 113),Z3566⟩,⟨⟨Z359,(R (R (R Z5348 u20 20) u56 56) u120 120),Z359,Z359⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6354,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2680 u120 120),Z3875⟩,⟨⟨(R Z904 u20 20),Z5544,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1971,Z6692,Z1971,Z1971⟩,Z3005,Z4322⟩,⟨⟨Z1154,(R (R Z5747 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u45 Z2300 45),Z7542,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3267 64),(R (R Z4710 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5149 u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1493 93),Z6052,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2529 49),Z3637⟩,⟨⟨(R Z481 u12 12),(R Z5403 u20 20),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1762,Z6434,Z1762,Z1762⟩,Z2778,(R Z4022 u72 72)⟩,⟨⟨Z968,(R (R Z5581 u56 56) u120 120),Z968,Z968⟩,⟨Z2039,(R Z6840 u68 68),Z2039,Z2039⟩,Z3042,Z4388⟩,⟨⟨Z1201,Z5801,Z1201,Z1201⟩,(R u45 Z2330 45),Z3351,(R Z4783 u72 72)⟩⟩,⟨⟨⟨Z267,Z5225,Z267,Z267⟩,⟨(R u93 Z1531 93),Z6122,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2576 49),Z3689⟩,⟨⟨Z671,Z5458,Z671,Z671⟩,⟨(R u35 Z1828 35),Z6538,(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R Z2835 u120 120),Z4150⟩,⟨⟨Z1028,(R (R Z5647 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u44 Z2151 44),Z6963,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u64 (R u44 Z3064 44) 64),Z4494⟩,⟨⟨(R u93 Z1281 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2365 109),Z3451,(R Z4825 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21814 ok21814)
