import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 11142328850567594852390) (lf 136347495694376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162573) (lf 1144024264971386952) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 882802293517877262) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 598025) (lf 139648916504616) (lf 598025) (lf 598025)) (node (lf 65424633258023) (lf 1080958476085887020) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 1130517864806744072) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028069) (lf 936849889374634040) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 963880277192015907) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 8855256909476329340980) (lf 2056363) (lf 2056363)) (node (lf 942147) (lf 138002669371472) (lf 942147) (lf 942147)) (node (lf 136905775325369) (lf 134154915053656) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88859811120685952352403462) (lf 1144052856904466556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 12214599734) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820872) (lf 81372987424776) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3195253) (lf 1335435) (lf 1335435)) (node (lf 132503030849709) (lf 9297942734051098345516) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898083468) (lf 1117004865827766348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 972874286468104212) (lf 17114718383) (lf 17114718383))) (node (node (lf 3020005381) (lf 107214061174830) (lf 3020005381) (lf 3020005381)) (node (lf 9076653869361651925142) (lf 9297969756748374245422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 1130531059214909452) (lf 8120901719) (lf 8120901719)) (node (lf 66528440148023) (lf 1098992670099800144) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1261056275651919880) (lf 1135019267223158860) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362592311) (lf 9150485879449511854132) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 1130537659237564472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2056435)) (node (node (lf 31338833158153) (lf 900818886352863272) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852101) (lf 109957605818432) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664621465800) (lf 1098975075229401096) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 9297978762848117375020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 16912449632) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 107762206408726) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11745222795) (lf 98962489376803) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023605) (lf 1144009971319963694) (lf 66524816023605) (lf 66524816023605)) (node (lf 778267) (lf 1130522263658627092) (lf 778267) (lf 778267)) (node (lf 136905775440055) (lf 7969930289725995352120) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1335331) (lf 17047249022) (lf 1335331) (lf 1335331)) (node (lf 175926223028280) (lf 9150548929844295155764) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443613413) (lf 16845946950) (lf 16443613413) (lf 16443613413)) (lf 14093884496544902529086)) (node (node (lf 1417261) (lf 1144014369366392872) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 16912449600) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 7969930263337716285448) (lf 62129722466349) (lf 62129722466349)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 94568939094056) (lf 4764917767) (lf 4764917767)) (node (lf 103916265447573) (lf 7896125292435443646508) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1144046255204073568) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 130852890460196) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 548928) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 9150548926545760272430) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 16845553686) (lf 2072797) (lf 2072797)) (node (lf 66528440393817) (lf 129755526299716) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125906229502117) (lf 138551552344160) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 1080963973643763766) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 1130537662727225452) (lf 7986798631) (lf 7986798631)) (lf 3482023)) (node (node (lf 130304007577765) (lf 1144024264971190312) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 112163608428616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091565) (lf 936845488912203788) (lf 139104396091565) (lf 139104396091565)) (lf 3391835)))) (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 1135039055815114792) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 9372081006510169096264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194347) (lf 1107982274886811662) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960357789828) (lf 918841537910636588) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 9298239971626505338924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1130534357481406472) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 12349472824) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870385950048390) (lf 1080973874818842696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 900818886352961588) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 138004548419692) (lf 1990885) (lf 1990885)) (lf 136904835801273)) (node (node (lf 127005875298439) (lf 963864884028997672) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466154191170060422) (lf 963870382258569270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487591464) (lf 792723703497785352) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16107577518) (lf 7527082324569524437036) (lf 16107577518) (lf 16107577518)) (node (lf 16040730823) (lf 9298239989218691383372) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946257) (lf 114359142055956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11610988683) (lf 963865983540813870) (lf 11610988683) (lf 11610988683)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 1130494775464869902) (lf 8120901705) (lf 8120901705)) (node (lf 69826975162423) (lf 1098997068146311256) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 221203) (lf 14362894422) (lf 221203) (lf 221203)) (node (lf 8523341879) (lf 7896125296833490157620) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 1130522266879852612) (lf 7047258181) (lf 7047258181)) (lf 14020088513050675216444)) (node (node (lf 10920724715757726105608) (lf 98962489376808) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933166948361) (lf 1144024264971190336) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 7674674271766769500168) (lf 15906726091) (lf 15906726091)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 11543248940) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 139654083887216) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367919587536) (lf 91270471270436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1006739465) (lf 12214362166) (lf 1006739465) (lf 1006739465)) (node (lf 4362543145) (lf 7896125293534955274286) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 1130537656821645332) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 129754720993336) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 417827) (lf 1080981571400237142) (lf 417827) (lf 417827)) (node (lf 614467) (lf 1144013269855109172) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130531064315183192) (lf 16443547813) (lf 16443547813)) (lf 140204511772910)) (node (node (lf 11068316684945203691532) (lf 6442975272) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 1135024762163740736) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824881924623630630988) (lf 8560262102494514708488) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 109962102112296) (lf 11208302727) (lf 11208302727)) (node (lf 103915996881045) (lf 9298077842039919706156) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 9372081028500401651824) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 1062946280223637542) (lf 2007157) (lf 2007157))) (node (node (lf 945853788350218387) (lf 6442999872) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1007679) (lf 1135002771931267118) (lf 1007679) (lf 1007679)) (node (lf 53332555800657) (lf 1130511269750145062) (lf 53332555800657) (lf 53332555800657)) (node (lf 66528306077785) (lf 114362497499206) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1026919682631049378) (lf 1117024657037197347) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 7527172402059630149686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 16846274670) (lf 15638257863) (lf 15638257863)) (lf 3244301)) (node (node (lf 130303739076749) (lf 1117004865827602472) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 9298077857433082495048) (lf 1679563) (lf 1679563)) (node (lf 130307497500845) (lf 1098975075497836556) (lf 130307497500845) (lf 130307497500845)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 1144052852273938472) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 136353133035596) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058031) (lf 101164599672846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13422895236) (lf 107213927219244) (lf 13422895236) (lf 13422895236)) (node (lf 135802102669479) (lf 9372080991117006307372) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004270019068054) (lf 1130481581190922252) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135041812513980596) (lf 1062957276011003972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825393673) (lf 13690830915) (lf 3825393673) (lf 3825393673)) (node (lf 8389107757) (lf 98962489475124) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 1441819) (lf 1990887) (lf 1990887)) (lf 9187586568371679461560)) (node (node (lf 1035927981061849222) (lf 819750793317302312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 1116992771199860790) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 91268592222216) (lf 136904835915977) (lf 136904835915977)) (lf 3391789))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 7717969971) (lf 8855247897879028072492) (lf 7717969971) (lf 7717969971)) (node (lf 13624729743) (lf 9372081008709192351820) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792662171728) (lf 6789149499130388987926) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13758472325) (lf 1135014320159031342) (lf 13758472325) (lf 13758472325)) (node (lf 66524279136309) (lf 9371765740242601426990) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354006221000) (lf 1130537656418992142) (lf 136354006221000) (lf 136354006221000)) (node (lf 113039213253971785714155574) (lf 15973351534) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1810581) (lf 16107044931) (lf 1810581) (lf 1810581)) (node (lf 17114325175) (lf 9298077846437966217268) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 1130537660042870852) (lf 7315693605) (lf 7315693605)) (lf 1139548161054703836)) (node (node (lf 3154485291) (lf 1144013269854748712) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1080976068271767616) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 7305793433487435923464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473729))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 1135001672419377196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755400) (lf 1080981565830070358) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1085498367650955440) (lf 11812503588) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 149534520999944) (lf 1080963977066709046) (lf 149534520999944) (lf 149534520999944)) (node (lf 136901614297269) (lf 9371864819434403758126) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056395) (lf 138000521674774) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363734) (lf 7674737355146901635140) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1466531) (lf 1144031966183538774) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 9298276004821570879540) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1130538760896692312) (lf 7449944167) (lf 7449944167)) (lf 1148555360443678910)) (node (node (lf 11068532865973856010252) (lf 139646432968744) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 138546787385408) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 134149546344456) (lf 132507057873069) (lf 132507057873069)) (lf 3457357))) (node (node (node (lf 13355835527) (lf 1335336) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759956) (lf 131952938975276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1130481580922486792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329300533) (lf 107763280150566) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 98966046916740) (lf 131954482479168) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548467) (lf 9372026949020989390894) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 1130533259983028262) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 13872496543863466033208) (lf 8560262142076933308496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368103) (lf 1144046257687216240) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 9298059833138968330294) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 792710509358055432) (lf 16040911015) (lf 16040911015)) (lf 3522833)) (node (node (lf 8707709976289488486540) (lf 786472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 131954818023496) (lf 1663115) (lf 1663115)) (node (lf 8855504637150434525356) (lf 101164465455116) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 8781442908838841073806) (lf 95669054717996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 8855401037858544992332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 792716007721582612) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 1144008874291871788) (lf 11476787339) (lf 11476787339)) (node (lf 105015642742935) (lf 7527082325669036064814) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 828739301008433164) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440377431) (lf 1098987172541661254) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 5972860937) (lf 112163273048140) (lf 5972860937) (lf 5972860937)) (node (lf 1548461) (lf 1144013269854847028) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 1130522266074546232) (lf 1925315) (lf 1925315)) (lf 1024123)) (node (node (lf 57727112241189) (lf 1116988373152940072) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 9372080996614564446262) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579048063176) (lf 936845488643768328) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 819749694476828716) (lf 16308936883) (lf 16308936883)) (node (lf 114362766901390) (lf 138552827412566) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507192107217) (lf 1107982275423682582) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3154239499) (lf 98966985769012) (lf 3154239499) (lf 3154239499)) (node (lf 3825655849) (lf 963865983540789294) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 138000521658388) (lf 761939) (lf 761939)) (node (lf 140204444672231) (lf 8560172056890246201400) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1237135) (lf 16912449603) (lf 1237135) (lf 1237135)) (node (lf 1441187619047702584) (lf 136351522422836) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 16845930564) (lf 15906709733) (lf 15906709733)) (lf 9335178535360133824700)) (node (node (lf 15772000427) (lf 963870381587218472) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 14362001472) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478765) (lf 107761266884616) (lf 68726792478765) (lf 68726792478765)) (lf 3178821))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 900814489917128748) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 9150666042126304673878) (lf 131955422757064) (lf 131955422757064)) (node (lf 7986896947) (lf 114360215797796) (lf 7986896947) (lf 7986896947))) (node (node (lf 149538950184968) (lf 109964249595968) (lf 149538950184968) (lf 149538950184968)) (node (lf 16644513974) (lf 136351119769646) (lf 16644513974) (lf 16644513974)) (node (lf 8389402717) (lf 1130531059885998102) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957162926262) (lf 8560226106682844512324) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274378863047984037892) (lf 136347495694403) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 918834384642506806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1130537662458789992) (lf 7986864231) (lf 7986864231)) (lf 3318163)) (node (node (lf 95119232770189) (lf 109957605818408) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 1144046255204073536) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091621) (lf 90169349013516) (lf 139104396091621) (lf 139104396091621)) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 131952334995496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 963864884700430380) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 138000521560072) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250566708) (lf 129753513033766) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5838921751) (lf 139648916504640) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 819754092523339828) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 101166881923128) (lf 942181) (lf 942181)) (node (lf 136905775554777) (lf 129756331606096) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30239724199943) (lf 1144050653250650179) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430052551) (lf 8855355989767643299894) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 792711608869699592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789)) (node (node (lf 25841409253391) (lf 117654187327528) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 8855401035659521736776) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 792723703900438542) (lf 1957999) (lf 1957999)) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 138546787385384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 9150666034429723279432) (lf 59928551661581) (lf 59928551661581)) (node (lf 110621361578709332567834670) (lf 936845489046421518) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 4899282953) (lf 139651063988264) (lf 4899282953) (lf 4899282953)) (node (lf 65424633159703) (lf 1116987273641721900) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1130522262853320712) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028021) (lf 972878686393663544) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429642887) (lf 963880282359513160) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065187498) (lf 9150404814656219037748) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106994141370981130044981282) (lf 138003206242392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905641238745) (lf 135254426697816) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100617059360903) (lf 810742494416699432) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 131953610063926) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205487820840) (lf 792716006916276232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326245))) (node (node (node (lf 1597579) (lf 3228021) (lf 1597579) (lf 1597579)) (node (lf 11879694508) (lf 9371729710346070769708) (lf 11879694508) (lf 11879694508)) (node (lf 14027415751) (lf 1135019264605683788) (lf 14027415751) (lf 14027415751)) (node (lf 9372026984762366017710) (lf 11812372500) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5167489029) (lf 918829992434565166) (lf 5167489029) (lf 5167489029)) (node (lf 9076626847213796245654) (lf 9371756733043346669614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 1130533258238197772) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975260759) (lf 1107999869354557520) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1261056277933637652) (lf 1135019269370642508) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362592303) (lf 9298059832039456702516) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1130538758749208632) (lf 1876069) (lf 1876069)) (lf 2056427)) (node (node (lf 57728185999397) (lf 918833285130780712) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 1080973869248479296) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449416) (lf 11812274184) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 9371765739143089799212) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 17046683744) (lf 5436448841) (lf 5436448841)) (node (lf 132507057856689) (lf 114359276273686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745222791) (lf 1116991674574110772) (lf 11745222791) (lf 11745222791)) (node (lf 3825639465) (lf 109962840309806) (lf 3825639465) (lf 3825639465)) (node (lf 614427) (lf 1130531059751780372) (lf 614427) (lf 614427)) (node (lf 136905775308983) (lf 114361557975096) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 303139) (lf 117654187327555) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 9371909858729212428340) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676933) (lf 972891874627551259) (lf 15906676933) (lf 15906676933)) (lf 14093884496544902398014)) (node (node (lf 24741897609229) (lf 109955995140136) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 17046683712) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792429645) (lf 8560226073697495678984) (lf 68726792429645) (lf 68726792429645)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 95668450738216) (lf 4765048839) (lf 4765048839)) (node (lf 101716973625493) (lf 918828888426643500) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 1144050653250650208) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 828759099599945766) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 1597504) (lf 14161191059) (lf 14161191059)) (node (lf 499739) (lf 9371909855430677545006) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 16845668388) (lf 6510338135) (lf 6510338135)) (node (lf 66528440393785) (lf 130855037943876) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125905692565637) (lf 139648916504672) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 1116992771199598646) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 16846258284) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 103915728511117) (lf 13690830888) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443769480) (lf 7896125307828606435400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057627309) (lf 972874285931233292) (lf 132507057627309) (lf 132507057627309)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 1144046255204073512) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 117661435084876) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 11812323342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 109960357789828) (lf 11543273516) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 9372026947921477763116) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1130537656016338952) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 891820490170613828) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675913) (lf 1135017070347386952) (lf 1543675913) (lf 1543675913)) (node (lf 8389140541) (lf 918833285130879028) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 138004682637422) (lf 1876163) (lf 1876163)) (lf 1121531563521933528)) (node (node (lf 819750800901554310) (lf 94564442800168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 8855401025763917086774) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 90169080578056) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3162487) (lf 1089541) (lf 1089541)) (node (lf 16107577516) (lf 98967589650476) (lf 16107577516) (lf 16107577516)) (node (lf 14027382927) (lf 9372026965513663807564) (lf 14027382927) (lf 14027382927)) (node (lf 62129856913489) (lf 118757188632596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472331) (lf 1080959579020197934) (lf 13758472331) (lf 13758472331)) (node (lf 35737953558581) (lf 7896026214343152943150) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 1130522263255973902) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975031351) (lf 14496956504) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 221195) (lf 1335392) (lf 221195) (lf 221195)) (node (lf 8523341871) (lf 918833286473154612) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149)) (lf 14020088513050138345532)) (node (node (lf 10920940896786378440712) (lf 1080962874132037672) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259970569) (lf 13690830912) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 7969822176946659196936) (lf 15906726059) (lf 15906726059)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 94564442964012) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 138555109113976) (lf 6510223433) (lf 6510223433)) (node (lf 1085498367919587504) (lf 828759099465728036) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435940877) (lf 100062001020963) (lf 5435940877) (lf 5435940877)) (node (lf 66524816023593) (lf 918829987938271278) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056413) (lf 1130538756333289492) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 130854232637496) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 1117010368419266646) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 9150666023434607001652) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1130533263338471512) (lf 15369543845) (lf 15369543845)) (lf 1148555360443678910)) (node (node (lf 11068532865973856059428) (lf 131948912050216) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 1144031961552699456) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 118756383326216) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 112155286634531) (lf 13355786375) (lf 13355786375)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 9372081032898448162936) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727597867123) (lf 1107982276497424422) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 13087014976) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 1144009971320225838) (lf 417835) (lf 417835)) (node (lf 12986944728738600517712) (lf 1130512369261789222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528306077753) (lf 118760544075846) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1026915284114751620) (lf 1117024662070427760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 7896107283534492270646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 1130538762775740532) (lf 15638257831) (lf 15638257831)) (lf 3408145)) (node (node (lf 6936768500368374268044) (lf 1135019264605519912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 9371864833728054919240) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 11812306956) (lf 139104127393965) (lf 139104127393965)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 6641611587432091074604) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 138552156323916) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114734831) (lf 107761669537806) (lf 17114734831) (lf 17114734831))) (node (node (lf 1006739467) (lf 1080958479508570156) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669463) (lf 6715425586424339398702) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270018969750) (lf 1130484879725854732) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1135043461982748852) (lf 13154779204) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5972877321) (lf 13691805772) (lf 5972877321) (lf 5972877321)) (node (lf 12685058221) (lf 1080962874132135988) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 2056368) (lf 1892547) (lf 1892547)) (lf 1121531562716496056)) (node (node (lf 8486322024707295297670) (lf 900815587817930792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1135007169977778230) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 828759097586679816) (lf 136905372803301) (lf 136905372803301)) (lf 3457325))) (node (node (node (lf 4630618117) (lf 3277175) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 9150395803058917769260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040681615) (lf 14362083414) (lf 16040681615) (lf 16040681615)) (node (lf 1657386792662138960) (lf 828759098526203926) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13758734477) (lf 1144009973803499566) (lf 13758734477) (lf 13758734477)) (node (lf 35737953558569) (lf 900815587818078254) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354006221000) (lf 16845488142) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204444672243) (lf 16376004724) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1548429) (lf 16107724912) (lf 1548429) (lf 1548429)) (node (lf 1564847) (lf 9371864822732938641460) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549)) (lf 1139548161054703804)) (node (node (lf 7181033515) (lf 100059853537320) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745161) (lf 1117004865827602496) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613)) (lf 3506497))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 1144008871808335916) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 1117010363385905238) (lf 14027432137) (lf 14027432137)) (node (lf 1085497268139327664) (lf 101166076067876) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1225023080049508360) (lf 1080963973643788342) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12416630964) (lf 117659421818926) (lf 12416630964) (lf 12416630964)) (node (lf 137453719142602) (lf 1130504671606538262) (lf 137453719142602) (lf 137453719142602)) (node (lf 9372063017957968363702) (lf 8560181070686570725444) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351717) (lf 131952334995552) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9372062981116543303732) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 16846094424) (lf 7986815079) (lf 7986815079)) (lf 3162371)) (node (node (lf 97318390292645) (lf 918844280247222312) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668971721) (lf 139646433230912) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127639757) (lf 792711609138135052) (lf 139104127639757) (lf 139104127639757)) (lf 3490125))) (node (node (node (lf 11208417415) (lf 1597480) (lf 11208417415) (lf 11208417415)) (node (lf 9002839869819446395028) (lf 136350985551916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103366625961301253300994070) (lf 1130484879457419272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936103172250681444) (lf 108862791794726) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 138549404860480) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 9298276001523035996206) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 1130537658029604902) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 13872496543862660726840) (lf 8707836094666878156880) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 30239724216359) (lf 1144046259834699888) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 9371846809433940754486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 6789032397843495747592) (lf 16577781959) (lf 16577781959)) (lf 3375385)) (node (node (lf 8707709974640019669132) (lf 16107044904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 136352864600136) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368015970476) (lf 107761535320076) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651726) (lf 783720899605282860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 9150548943038434689100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 7674521155976508391444) (lf 16040943791) (lf 16040943791))) (node (node (lf 909820592747806859) (lf 1144021519279570988) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1130504670935449612) (lf 6510288983) (lf 6510288983)) (node (lf 66528440377399) (lf 13288996934) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 5973155861) (lf 1080976071694614604) (lf 5973155861) (lf 5973155861)) (node (lf 16980091053) (lf 109963242962996) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 1130531062167699512) (lf 1925283) (lf 1925283)) (lf 1040507)) (node (node (lf 31338833174537) (lf 1135002771930857512) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 918844280247222336) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621465828) (lf 972874285662797832) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 7527091331768779194412) (lf 12282388627) (lf 12282388627)) (node (lf 130855844003982) (lf 139652339056726) (lf 130855844003982) (lf 130855844003982)) (node (lf 132507192107185) (lf 11812388886) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3154239495) (lf 12080021539) (lf 3154239495) (lf 3154239495)) (node (lf 8120639543) (lf 95663954591790) (lf 8120639543) (lf 8120639543)) (node (lf 761883) (lf 1130504671472320532) (lf 761883) (lf 761883)) (node (lf 140204444672215) (lf 107764488110136) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1564823) (lf 16913031292) (lf 1564823) (lf 1564823)) (node (lf 1441187619047702584) (lf 138550545711156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645)) (lf 2089087)) (node (node (lf 11745452171) (lf 100062001020968) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 786496) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930661) (lf 7674737322161552801800) (lf 68727060930661) (lf 68727060930661)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 9298059827641410191404) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 9372026971011221946454) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 118758262374436) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 112161125400640) (lf 1543675923) (lf 1543675923)) (node (lf 16644513972) (lf 138550143057966) (lf 16644513972) (lf 16644513972)) (node (lf 8389369933) (lf 1130533258909286422) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 114362363281476) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414891845003001860) (lf 136352529055840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 12214337590) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 1130538761970434152) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 130303739125925) (lf 1080973869248479272) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 1135043453861691456) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057823949) (lf 792724803277864972) (lf 132507057823949) (lf 132507057823949)) (lf 3359063))) (node (node (node (lf 1122313) (lf 131954482479144) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 8855401020266358947884) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 1130504670667014152) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028083) (lf 134151559610406) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 139651063988288) (lf 12282159251) (lf 12282159251)) (node (lf 2056383) (lf 7379517383576880857140) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 138001058758712) (lf 827459) (lf 827459)) (node (lf 136905775554745) (lf 134154378182736) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 56628540203047) (lf 1144050657881211000) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503794375) (lf 9150503894947532996662) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 6789041405042750504968) (lf 1908841) (lf 1908841)) (lf 3195173)) (node (node (lf 61026049810471) (lf 1117010363385823272) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132727140421) (lf 9298122893429356281928) (lf 51132727140421) (lf 51132727140421)) (node (lf 69826572574823) (lf 90169483231246) (lf 69826572574823) (lf 69826572574823)) (lf 3260771))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 97318524510375) (lf 139646433230888) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 9298239987019668127816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503521126143666995246) (lf 972874286065451022) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 4899282953) (lf 94562496806956) (lf 4899282953) (lf 4899282953)) (node (lf 93694038668630720082395158) (lf 1135001672419639340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 1130531058946473992) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 1062950678941237304) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429905047) (lf 963880277192015939) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 9297978767246163886132) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 138004279984232) (lf 1892581) (lf 1892581)) (node (lf 136905641238713) (lf 135255768875116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005875364007) (lf 94562295316520) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036103) (lf 138550679928886) (lf 14430036103) (lf 14430036103)) (node (lf 108807456308923179341512744) (lf 7674521149379438624776) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (node (lf 131953275027628) (lf 6715425585324827770924) (lf 131953275027628) (lf 131953275027628)) (node (lf 16040730827) (lf 1144026463994642508) (lf 16040730827) (lf 16040730827)) (node (lf 1974385) (lf 7674674278363839266836) (lf 1974385) (lf 1974385))) (node (node (lf 5167751181) (lf 918841538044854318) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651826838) (lf 819750793988456494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 1130537656284774412) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260727) (lf 13960085584) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1261056277933637640) (lf 1144026468625399884) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523358271) (lf 9371846808334429126708) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 16845832248) (lf 7315726437) (lf 7315726437)) (lf 2072701)) (node (node (lf 57727112224777) (lf 12080021544) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 1117002666804314176) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 7231952413996934955016) (lf 7449976939) (lf 7449976939)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 900814488306450476) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 136355548954736) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 118757322850326) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1171591) (lf 1144013272338382900) (lf 1171591) (lf 1171591)) (node (lf 66524279119913) (lf 900815589428756526) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608356753915930) (lf 1130533258775068692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 118759604551736) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 117660831187030) (lf 319523) (lf 319523)) (node (lf 565315) (lf 1116991671688233012) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1130531063778312272) (lf 15906676901) (lf 15906676901)) (lf 14093884496544365527102)) (node (node (lf 59926403964941) (lf 524328) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 1080981565829988416) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 8707800026287440527368) (lf 68726792429613) (lf 68726792429613)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 10939269160) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025317) (lf 8855355984270085161004) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1144052852273938528) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 882802295128490022) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 117653516083264) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 1080959575597514798) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 138000521805862) (lf 8523620447) (lf 8523620447)) (node (lf 66528440295513) (lf 134153572876356) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 125906229436549) (lf 139646433230915) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878649893058) (lf 1135007169977516086) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040927463) (lf 1130537662861443182) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 130304007577741) (lf 112156629106728) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443753096) (lf 8855355999663247949896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127590605) (lf 1044931879969292300) (lf 139104127590605) (lf 139104127590605)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 1135043453861691432) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 13690994764) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735783) (lf 7674674275065304383502) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 109960357789828) (lf 963864884029186092) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 9298276000423524368428) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270019068102) (lf 1130538755527983112) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135043461982863540) (lf 936856486444400708) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3825393685) (lf 1144024269602144328) (lf 3825393685) (lf 3825393685)) (node (lf 4094074925) (lf 12080119860) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 138005085290612) (lf 1876131) (lf 1876131)) (lf 1121531563521933496)) (node (node (lf 1035927981531652258) (lf 1116987273641295912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 9150548930943806783542) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803303) (lf 792724803009429512) (lf 136905372803303) (lf 136905372803303)) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3211639) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 9298276018015710412876) (lf 16040730767) (lf 16040730767)) (node (lf 62129722695761) (lf 90170020102166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552835723) (lf 1135002774548742190) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772813353) (lf 819750796135940142) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564376776) (lf 1130531059349127182) (lf 14564376776) (lf 14564376776)) (node (lf 113039213253971786519461942) (lf 15570698344) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1220749) (lf 786499) (lf 1220749) (lf 1220749)) (node (lf 12819292335) (lf 8855355988668131672116) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1130533261996294212) (lf 7852630117) (lf 7852630117)) (lf 114852565098911132447113276)) (node (node (lf 10920940896786378424328) (lf 1116991671687872552) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333810761) (lf 963882476215304256) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 1080958476085624876) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 139654620758136) (lf 7583965257) (lf 7583965257)) (node (lf 8892402629997261095088) (lf 972874287541846052) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435940873) (lf 100062001127478) (lf 5435940873) (lf 5435940873)) (node (lf 8120705081) (lf 9150503890549486485550) (lf 8120705081) (lf 8120705081)) (node (lf 1728715) (lf 16845537300) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 134152767569976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 1135024762163740739) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9298239976024551850036) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1130534362850115672) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 140204511772862)) (node (node (lf 11068532857727317475340) (lf 136347495432232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906181) (lf 131948912312384) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091627) (lf 127552476479496) (lf 139104396091627) (lf 139104396091627)) (lf 3457353))) (node (node (node (lf 10134610055) (lf 112161125400616) (lf 10134610055) (lf 10134610055)) (node (lf 6936804533563976614036) (lf 117659287601196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 2056219) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329415221) (lf 11812519974) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12147925139) (lf 131952334995520) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558540946620442) (lf 9150666020136072118318) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517712) (lf 1130522264866586662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528305946681) (lf 129755660517446) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1026919682161262724) (lf 1135039055815114819) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 900819987475267638) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577847527) (lf 16846323828) (lf 16577847527) (lf 16577847527)) (lf 3457297)) (node (node (lf 8707709976289488486564) (lf 1144026463994478632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 117661166649416) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167116) (lf 7674674273965792755724) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 7010555477762724118670) (lf 783720897457799212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 139651667968076) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735727) (lf 114358739402766) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9597722763) (lf 1080971124496269356) (lf 9597722763) (lf 9597722763)) (node (lf 100617327796375) (lf 810743594733699118) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 1130494775330652172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 1044943977013116998) (lf 2023543) (lf 2023543))) (node (node (lf 5973155863) (lf 963882476215304227) (lf 5973155863) (lf 5973155863)) (node (lf 1548469) (lf 1116991671687970868) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 1130511270958104632) (lf 1892515) (lf 1892515)) (lf 1121530463204868280)) (node (node (lf 31338833174565) (lf 963865983540641832) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 1144014369366736950) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 882802293115224072) (lf 136904835899593) (lf 136904835899593)) (lf 3506477))) (node (node (node (lf 2483200005) (lf 3309943) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 131955757547606) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792527921232) (lf 936845489583292438) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 918828891447050372) (lf 1144021519413788718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543159) (lf 918829986595995694) (lf 4362543159) (lf 4362543159)) (node (lf 16644776136) (lf 1130485979774369812) (lf 16644776136) (lf 16644776136)) (node (lf 136905775538391) (lf 16510222454) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1810573) (lf 16643981379) (lf 1810573) (lf 1810573)) (node (lf 17114325167) (lf 12080382004) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 13153894427) (lf 7852564517) (lf 7852564517)) (lf 1139548161054572732)) (node (node (lf 11745468587) (lf 900819985864507432) (lf 11745468587) (lf 11745468587)) (node (lf 99135164195684672269221896) (lf 1135019264605519936) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930667) (lf 7969876220142187741192) (lf 68727060930667) (lf 68727060930667)) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 7527172396562072010796) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948557) (lf 1135024762163822678) (lf 16174948557) (lf 16174948557)) (node (lf 1990771) (lf 107763145932836) (lf 1990771) (lf 1990771))) (node (node (lf 149538950201356) (lf 1080971125167358006) (lf 149538950201356) (lf 149538950201356)) (node (lf 136351858475188) (lf 11677728814) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810525) (lf 1130511268676403222) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968232630) (lf 108864805060676) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29140078370853) (lf 131954482479200) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9372080995515052818484) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567)) (lf 3187075)) (node (node (lf 97318390292621) (lf 13422362664) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013001) (lf 1117024657037197376) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127639725) (lf 6789041407241773760524) (lf 139104127639725) (lf 139104127639725)) (lf 3539277))) (node (node (node (lf 13355901063) (lf 10939531304) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 138550008840236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 1130485978969063432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250681396) (lf 114360350015526) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838659603) (lf 138546787147840) (lf 5838659603) (lf 5838659603)) (node (lf 2056381) (lf 9372062977818008420398) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098192) (lf 16845684774) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 13872496542763149099064) (lf 118761215164496) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 56628003282983) (lf 1135043453861691459) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 112162400469046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 7674476113383164837896) (lf 16577781927) (lf 16577781927)) (lf 3424537)) (node (node (lf 8707709976289488437388) (lf 16912449576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 138551887888456) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 114358605185036) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715618958) (lf 8855220876281263800364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 9371909871923351961676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 7969669061156398088212) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 7896017207143898185774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 1130512367516958732) (lf 66526426882121) (lf 66526426882121)) (node (lf 69827109511255) (lf 972891880533196880) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5973155849) (lf 1080976073842098252) (lf 5973155849) (lf 5973155849)) (node (lf 2072765) (lf 7896107282434980642868) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 1130533261190987832) (lf 1990819) (lf 1990819)) (lf 2072827)) (node (node (lf 57728185999399) (lf 819754091852234792) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 13422362688) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 1044931879700856840) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195187))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 819749696624312364) (lf 16308953267) (lf 16308953267)) (node (lf 130855843971214) (lf 16107044960) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507192074449) (lf 7674674279463350894614) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 12080930868) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542185) (lf 1116988373153087534) (lf 35737953542185) (lf 35737953542185)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315)) (node (lf 140204444672183) (lf 8560181064089500958776) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1564815) (lf 17046986878) (lf 1564815) (lf 1564815)) (node (lf 1441187619047702584) (lf 139650057355316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477)) (lf 69826975227999)) (node (node (lf 15772016811) (lf 1116992771199516712) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 16107044928) (lf 119311039013063) (lf 119311039013063)) (node (lf 68727060930637) (lf 8560181037701221892104) (lf 68727060930637) (lf 68727060930637)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 112161125400643) (lf 4764852231) (lf 4764852231)) (node (lf 134702322573461) (lf 9371846803936382615596) (lf 134702322573461) (lf 134702322573461)) (node (lf 12470512451469747699730) (lf 9372062999808240975958) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 127554355527716) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 112155286855744) (lf 5570224147) (lf 5570224147)) (node (lf 516157) (lf 139649654702126) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1130537656955863062) (lf 16980353229) (lf 16980353229)) (node (lf 2039929) (lf 8560262135479863541828) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414894044026257412) (lf 138549404860512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512599404548) (lf 963870381587300406) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 16846225512) (lf 7449927719) (lf 7449927719)) (lf 3416479)) (node (node (lf 130303739125901) (lf 1117002666804314152) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 1144050653250650176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823917) (lf 828759097855115276) (lf 132507057823917) (lf 132507057823917)) (lf 3424599))) (node (node (node (lf 73733) (lf 138549404860456) (lf 73733) (lf 73733)) (node (lf 65424767508519) (lf 9150548925446248644652) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 1130511267736879112) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641320629) (lf 882806693846089784) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429642899) (lf 13422362691) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 7527091336166825705524) (lf 1466539) (lf 1466539)) (node (lf 942183) (lf 138001864065092) (lf 942183) (lf 942183)) (node (lf 136905775456473) (lf 135253889826896) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88859811084653856798556166) (lf 1144052854756982908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 9298077847537477845046) (lf 13490512007) (lf 13490512007)) (node (lf 57731139051561) (lf 792714907404632072) (lf 57731139051561) (lf 57731139051561)) (lf 3227941)) (node (node (lf 61026049777679) (lf 1144031961552699432) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 9371909869724328706120) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 792724803412082702) (lf 69826572574767) (lf 69826572574767)) (lf 3309923))))) (node (node (node (node (node (lf 286727) (lf 3342697) (lf 286727) (lf 286727)) (node (lf 105015240155303) (lf 1117024657037197352) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 9372026963314640552008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 1044931880103510030) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9195012228) (lf 107213926957100) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407855654) (lf 1144008871808598060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1130533257969762312) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 1107986675215024184) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145159) (lf 109957605818435) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 9371765743541136310324) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 129754184122395) (lf 1925349) (lf 1925349)) (lf 136905641107641)) (node (node (lf 127005338427527) (lf 900814488306286632) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023044231) (lf 139650191573046) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751456828358694338600) (lf 82472499068936) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3309941) (lf 1597587) (lf 1597587)) (node (lf 131953275027628) (lf 810742495222071340) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027415695) (lf 9150666036628746534988) (lf 14027415695) (lf 14027415695)) (node (lf 62129856946281) (lf 101165002326036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121270128132100) (lf 13087653934) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 7527091332868290822190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 16845471756) (lf 8120967257) (lf 8120967257)) (node (lf 69826975162455) (lf 1062968271127281752) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1261056277933621256) (lf 14362001475) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4228309039) (lf 112162266251316) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349)) (lf 14020088513050675347516)) (node (node (lf 57728185999369) (lf 963869282075574312) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 1135017065582231616) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 7305739390291907379208) (lf 16040960235) (lf 16040960235)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 918828887084367916) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223437) (lf 138554572243056) (lf 6510223437) (lf 6510223437)) (node (lf 132506789224625) (lf 129752439291926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1433743) (lf 100066497396790) (lf 1433743) (lf 1433743)) (node (lf 8120639541) (lf 112161863598126) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 1130534358286712852) (lf 1810643) (lf 1810643)) (node (lf 140204310421687) (lf 127555697705016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 1080981565829988419) (lf 352291) (lf 352291)) (node (lf 581699) (lf 1135006070466150452) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 16846028880) (lf 16443547845) (lf 16443547845)) (lf 140204310388927)) (node (node (lf 59926403915789) (lf 117653516058664) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 1117010363385823296) (lf 119311039013061) (lf 119311039013061)) (node (lf 68726792233005) (lf 114358336749576) (lf 68726792233005) (lf 68726792233005)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 109955994943523) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 9150503889449974857772) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 9298276037806919712880) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 936845490657034278) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 10939531328) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 1116988373153349678) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 1130504672680280102) (lf 8523604055) (lf 8523604055)) (node (lf 66528440295481) (lf 8560226107782356140102) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 810742502000967812) (lf 139651063988320) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 918844288368394372) (lf 1144014369366474806) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577798375) (lf 1130538762373087342) (lf 16577798375) (lf 16577798375)) (lf 3195149)) (node (node (lf 130304812884133) (lf 1080976068271767592) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1062946278478807052) (lf 139104127590573) (lf 139104127590573)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 1144050653250650152) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 131955086458956) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 7969822180245194080270) (lf 16175194343) (lf 16175194343))) (node (node (lf 13422895238) (lf 94568939520044) (lf 13422895238) (lf 13422895238)) (node (lf 101717107859607) (lf 9372062976718496792620) (lf 101717107859607) (lf 101717107859607)) (node (lf 972895731106496662) (lf 16845438984) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1117027414004498612) (lf 1044942877501489220) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5972877333) (lf 13690830883) (lf 5972877333) (lf 5972877333)) (node (lf 8389107765) (lf 963869282075672628) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 138005219508342) (lf 1925351) (lf 1925351)) (lf 1121531563521802424)) (node (node (lf 1035923583015338118) (lf 1144008871808172072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 1080963973644025910) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404873) (lf 6789149491433807593480) (lf 132506789404873) (lf 132506789404873)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3228023) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 810742497369554988) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 9372062994310682837068) (lf 16040681671) (lf 16040681671)) (node (lf 1657386792662171752) (lf 792724803948953622) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11610988677) (lf 1135002771931029550) (lf 11610988677) (lf 11610988677)) (node (lf 3825655861) (lf 9150404811357684154414) (lf 3825655861) (lf 3825655861)) (node (lf 16644776150) (lf 1130533258372415502) (lf 16644776150) (lf 16644776150)) (node (lf 113038991888536552793096246) (lf 15839133804) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1548437) (lf 1597536) (lf 1548437) (lf 1548437)) (node (lf 1564855) (lf 9150503893848021368884) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1130534361507938372) (lf 7315693637) (lf 7315693637)) (lf 139104664527037)) (node (node (lf 1400875) (lf 1135006070465789992) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 112156629106752) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943787) (lf 101164197019656) (lf 16040943787) (lf 16040943787)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93091568025198314593337380) (lf 1116987273641459756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7584096337) (lf 139654889193596) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919390896) (lf 1062946280089419812) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435924489) (lf 107214598307894) (lf 5435924489) (lf 5435924489)) (node (lf 8120639529) (lf 9298077843139431333934) (lf 8120639529) (lf 8120639529)) (node (lf 2056403) (lf 1130494776001740822) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 135252279214136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400995) (lf 1144031961552699459) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 9372026952319524274228) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1130537661385048152) (lf 1892455) (lf 1892455)) (lf 140204511707326)) (node (node (lf 11068532865973856059404) (lf 138546787123240) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502109321) (lf 136347495694400) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 129751499767816) (lf 132507057873101) (lf 132507057873101)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 112163272884264) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 11543511084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 101166210285606) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147925125) (lf 131948912074816) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 9298239972726016966702) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 1130531060959739942) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66527500640313) (lf 134153707094086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9150485880549023481910) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 16846340214) (lf 16040911047) (lf 16040911047)) (lf 3490065)) (node (node (lf 8707655931444491223180) (lf 14362001448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 13422559304) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167084) (lf 7969822179145682452492) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651750) (lf 7527055302971760164908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 963882476886474828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 118756785979406) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 1135014320024813612) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418967) (lf 7379508373079091216430) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 138000521592844) (lf 1777753) (lf 1777753)) (node (lf 69827109511283) (lf 1062958375522631750) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 3825377289) (lf 112161125564492) (lf 3825377289) (lf 3825377289)) (node (lf 16980091061) (lf 1135006070465888308) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891)) (lf 2056315)) (node (node (lf 22542605918217) (lf 95663954444328) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 9298276005921082507318) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803273) (lf 891809492369981448) (lf 136905372803273) (lf 136905372803273)) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3342711) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 130855844004038) (lf 136353804124246) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507192107241) (lf 972874286602321942) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 819754099167117364) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 11677466670) (lf 66524816023607) (lf 66524816023607)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 136905775538359) (lf 7305793459875714990136) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 120958896734348) (lf 16644595832) (lf 120958896734348) (lf 120958896734348)) (node (lf 2089151) (lf 131953475846196) (lf 2089151) (lf 2089151)) (node (lf 6778560549) (lf 13154345028) (lf 6778560549) (lf 6778560549)) (lf 1139548160517701820)) (node (node (lf 11611234443) (lf 918834384642424872) (lf 11611234443) (lf 11611234443)) (node (lf 99135754491495030974873608) (lf 1144026463994478656) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 68726792478797) (lf 8560172030501967134728) (lf 68726792478797) (lf 68726792478797)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 109962706092076) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948553) (lf 1144031961552781398) (lf 16174948553) (lf 16174948553)) (node (lf 7986913395) (lf 108862657576996) (lf 7986913395) (lf 7986913395))) (node (node (lf 149538950201352) (lf 1135007169977540662) (lf 149538950201352) (lf 149538950201352)) (node (lf 136351858475188) (lf 131953073193006) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510321741) (lf 1130522263792844822) (lf 6510321741) (lf 6510321741)) (node (lf 9150697582724241866934) (lf 7969930296323065118788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 24741763391493) (lf 136347495694371) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953940561512800755778) (lf 900819985864589366) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274535) (lf 1130534363923857512) (lf 7047274535) (lf 7047274535)) (lf 3293443)) (node (node (lf 130304007577771) (lf 963880277192015912) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 1135039055815114816) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900154029) (lf 792723703766220812) (lf 130307900154029) (lf 130307900154029)) (lf 3244369))) (node (node (node (lf 13356032135) (lf 13087014952) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424645268) (lf 139649520484396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 1130494775062216712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724918087124272316468) (lf 127554489745446) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838659591) (lf 138551552344128) (lf 5838659591) (lf 5838659591)) (node (lf 1564851) (lf 9372080992216517935150) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 101166881374235) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 127557308317776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 56628540153895) (lf 1135043458626453624) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504384708614) (lf 918834385984782390) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 76974940848136) (lf 15503777959) (lf 15503777959)) (lf 3490073)) (node (node (lf 1433647) (lf 17046683688) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 139651399532616) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007367613317292) (lf 118756651761676) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 9150368781461153497132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1080976068271931468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 936845489449074708) (lf 16040911023) (lf 16040911023))) (node (node (lf 5167489035) (lf 95668450885678) (lf 5167489035) (lf 5167489035)) (node (lf 9076653869361651925158) (lf 9150395804158429397038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 1130522263121756172) (lf 5973401673) (lf 5973401673)) (node (lf 69827109511223) (lf 1044949474571255888) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1261038683465875464) (lf 1117004870861127756) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564735) (lf 900818887963639860) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 1130534360702631992) (lf 1597603) (lf 1597603)) (lf 2089211)) (node (node (lf 57727112241161) (lf 98960341893160) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 963880277192015936) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1062946278210371592) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 9150404810258172526636) (lf 16308920467) (lf 16308920467)) (node (lf 130855441318030) (lf 16643981408) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192074417) (lf 101165136543766) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1171595) (lf 12080144436) (lf 1171595) (lf 1171595)) (node (lf 4362543157) (lf 1135002771931004974) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 1130512368053829652) (lf 1007711) (lf 1007711)) (node (lf 136905775440087) (lf 108863999754296) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12751913102) (lf 17046683715) (lf 12751913102) (lf 12751913102)) (node (lf 175926223028284) (lf 8855401024664405458996) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 1130538759688732742) (lf 15638241445) (lf 15638241445)) (lf 14093884496544902529118)) (node (node (lf 8633859947400709554314) (lf 1135007169977434152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 16643981376) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 108860778528776) (lf 68727060930605) (lf 68727060930605)) (lf 3260741))) (node (node (node (lf 2617434119) (lf 131954482479139) (lf 2617434119) (lf 2617434119)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 1117024657037197408) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 129753378816036) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 112163272884288) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 963865984212058158) (lf 499763) (lf 499763)) (node (lf 1810637) (lf 1130538756467507222) (lf 1810637) (lf 1810637)) (node (lf 66528440393833) (lf 118760409858116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517413499013) (lf 138546787385411) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 100062001102902) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1130534364192292972) (lf 7986798663) (lf 7986798663)) (lf 3449251)) (node (node (lf 97318390243469) (lf 1135017065582231592) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 1144052852273938496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091597) (lf 882802293383659532) (lf 139104396091597) (lf 139104396091597)) (lf 3490135))) (node (node (node (lf 335881) (lf 138551552344104) (lf 335881) (lf 335881)) (node (lf 65424767508503) (lf 9371909854331165917228) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 1130512367248523272) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 891813893100847160) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 13423370312) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 819754094670823476) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 138001998282822) (lf 843843) (lf 843843)) (node (lf 136905775456441) (lf 129756868477016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88859811120682653817520134) (lf 1144052852273938499) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 9371864823832450269238) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 7674512142180183867400) (lf 66528037642281) (lf 66528037642281)) (lf 3260709)) (node (node (lf 11142112669538808283150) (lf 131948912312360) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 1080973869248675912) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 828759097989333006) (lf 69826438324271) (lf 69826438324271)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p28631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c1458204a0170534805435b868a14a41ad5045868e4112828cf8d09a6039c231504f868a0d6a826c7070961412e0a2817ea04b05142ab9024906f0c5c181419380e6053414d8192900f15541b940098aae05140bf878b0f52201c41b8008a093149c3748fca9e6705347995047818200a2822c46906e93cce1478f329fef15547fb500b8aea402a821c1dd060541063108f6aa07f0d3c03a848b07113dbe2728f6ea07b0fa4269503b8a6619da408c831102140e6302878b0f52205281bc04101111e9642987a505d940d632d86d0a06709ec8025031829a3cca817c03d011140b636182a2a0571b0c249436b869a0daa807c03d010d1eee3dd884100c6403a814c03b010d409e01d8088a0230f44808502584f605fa811c4cd0919408614982d8a03f07dc302426184c20954181501d87d210ea2b0c1450ac1406e2d285caa03308247a447898f121f2280bc55b06e51ace3598520a02b015c78950138cbe0c0a3fbc8410fee140a7c7c5ed0be21cbc7c747c1829a06423acc7590f8120ae357881f107e20aa1ddc5690776404629e859ea01f1f1c7d94fb7828a01542b0c5611f6d40362d385f0a0170a440c85009868a00bc1ad4ff388ca09e408446b19fe617b2356c1bd060513f635884fd0d59401e0178ff0a00b05142b1817ea00715ac7b14f13868e157c233837483c7003400e8f1283ab078c0ea8302a0033cd43e34fff87be12d23c4c7e50f113f067e087b89ffb145c311447d88fa134a7fdcff50b0d3fe62c38ff786e63fd67ce88009fe7145c3444ff1868a14cc1ad4fef8cb6151c2904fed896a0de42574feb869a3c4a7efc2831fbd0a962af846f06e90a8e15182f705493fa601d86d89fcf14ec382859e8493050c1244fe58d1208e42fb4fdf828a3f7a7f1c03f1fc301ac0464fdf8aae017c0bf427787b2023a139c27705e209ca7eec37909193cce03b8f329fb7184c3a44f3d866a3cf22ccc3c90a7a1662513cfd9162e0c445134fd986160c1c1848a349faf00ec043801701693d8635e8f609fab0af43494fd3829601140b34693859e0b2458a468d87d210e22fbc6930a121a322f9c5f70a0e17ca7e8c71909b602947c285c7039e3f3e4258793903a1e4a7e6c66f17811e5e3db87969f9715542c34fc98362080a7e3c5470d153f16196829c9f87141428386229f8320fc3e2837282b3050c01881c702b13efe06f80f08db3025405a46d58daa144436c41938aea064a41dc28910aa1e8e41d87a29f7b0d342a5836c9f771b4c368829b091d208642088209f233e443114fb9829e06dc0144fb784fa05fa7dac01b0a413ece2b18373868e0dca7d8c34700c60dd23bfc77f104b204c4124faf846a0c0a7d6c14d0ae214827d5c7f51001206638c88189f5301041b54fa78a421c8433084d29f4b15942cd4fa385da1eac42987a49093050c3c0815c908b0c8c19d475d908a1d743f484ee90732124378875f8ebe20e21acc34506b13e861a383709f3f1de47cec83f0f893e6e13e89b49f33050c0ac47278e321c9a7cbc06701113e363908f8c9f2b0d1429483a306b13e4e3b4877c9f2306d41814f8f83ae0c0a7c6c65d09a50926124852b006a056a7c5c529074e161a7c4c3370e9d3dfe7bf84ee9f0f1c7c366874c9eb70c8c7ad4f858622171c3954f83861613642718f8189e23dfe19f8f7d8fde1fc43d94f7b89b616f440c473789ba1cda7bcc3ef0e4618643a782f90b613dde38e87350e6e196c2a085208123052c01f854904ca05b2047c091001a023a7bac067011d3dce02583669ee31c7c359874c9edf13c43a28f6d9e1a1f9a3bac83b0ee93dae19a874a9ed314f41b24f678a7e16727b2c52b02b13d8e0a68f629e970d3c7a54f63851e06427b0c3310e953d260a6856b031d002635784f90b0d000600480011e913d7e11e83029ebb08d414f4f5b86160cfa7acc04b01e13d5e41f88009eab037c0844f53869a0db4229836a904f3d442c3480d907e20323acc759104d108e211848709a53d463bd88029e9f191c114477b90821dea7a6c65b0dad3d2e24083bd07111e0e07083028eb7012413580f0840f1d6c3c14205840e08141814f498a52161c797835a9e8f15142f847518e3e064c2b885750ea13d162ba81909e87031c10d4f418a2e1a2a79fcf3109e13cf638f86210e9d3cee0a6857703253ce62d981ca8ed320c43b4480b9062202a79bc71d0e6d3cd642087ba9e6715dc0c847db90a61f6a3c8c8470f213cc678787e88fbf1fc43ef47dd8ebe1f723c0c7c10fca1e023a5c71f0e953cbe3dd884110053c2e192832b156520262818f0b10113cb6337830f0e5121462d385ee902f205c31845a38a0a1b4a2d0c5a10a0a168a40dc56d0da5205e4288853102d1d863b0881a9e57053c0a883029e5306d40f84f278f0a20fc3dc4f2587da134a791c71d063617ac39c4f1586423c523b7cf1906751d8e3b1876e9e430c2c1848a5a8f3f211c3cf4f1f86a20d4c2694f1d846a3c6e0da831306053c6678787ac9e2f08a40f84f15845e0a22789c54706d51fd641f87848f6b216c19d87658eca1ed23aac7550fea140a3cdc81d0f353c4610188170f33214c3cc48198c621cac40c8f0f908e2112786c85310a13c2e41f87f489eb0cfc1a1c85110a61eaa1a0c34305ba0d02279c4f5096e13ca784c2b506420d02783c3ef086d) (ReplayFast.packedGroup 6 0x443e272910ea29f06c40e7472d8b8e136c396514d863a3cda8a5c4db0fdd45263418734a28f17e43a24fc583063f128a2c7570fb1450e2fb8f008ba317742e88520a257139c8955141864a1d0a89fc2bd108944f62a085ec8fbf1f7c23a483d8fc620f289dc2bd067544e62fe8744a26f08d413851358a860daa899c33b221b3c643954405a21a1012898c571031944be3fb87c6a25b3c343a2512b8d3a1d0a894c57f0c69449e1c18520a24b05cc14351238bfa205a890c449107d447e2f08f36a23b21343f184eaa237099c2fb4817902e1d1288cc49909e5445e7c6868ea22b09d417e81eca2271d7c42a51118d561d0a887c69f0e851f7e3ef8858a21b1f4c426510b8a9205a23e8c84b0fa210220b3c04902cd442629f8168a0eb0f1483a51078ac605f241bc68f0d1208d441b510581c20902881c63d0b39084e0378212a2031e943c781cea1ff01140b550fd8cbe090287dc0490a9209ac0b650f9808e0d9a1dcc3b906d543de0df8302a1eb145c283868ea1e7037c13180f0a1e3152c026836aa1df3cbc1ac50ed88f2134a210c1fd08410f2629e83c910253fae0258fea9027011c40950eb8862134a874c7090969439e131816ca1c7092c87150e58a6e0d62871c53502b543861c98372a1bf191c1e4859ca1bb0fac2d850db8ad2167286cc2350541064603b8190a1af1c241e985a0a1ab15dc0c750d383a60c0a868c4650965433e1ac8f2f0b09433602f827b2095432e1c880611ff143262a4816ca16742cc40150c7807e0232862c50502d5430e29f816a8f871f0c103815aa18300fc84a50bf8a6e3e643c0904ea17b152c0b650bb87aa023a85cc6470b3942de2a5816aa16b077c0b550b38ef6056a7c2c03f010d10862ab819f02f9106e20d84c90841084e1098f84a0db41b47e850b1865e0a82822c06120893d362ba8f4ca15f19ec2904f4d85363d32856c1dd215716ac04b50a989de1d4c3f44415882a0db2853c12d04e542960de8520a147133421d4ff98aaa14a47fc50a18b5e025e04b81bea13f3cbc2c0509d80d6021a84dc3fd1f2942660f28fd6844b07dc112509786620c0a84ac067010d424e3d78340a123150c2f6508f8a4a18b42c047c580be1f12846cf9d1f65422e3308462a11314a4377817ea10f149c37585869fa300cc7e850858c2e10f2841c5670dfe167a840c0411fc141fe01b8ff0a0fb08dc074507b80d2022a81ac5670dee40d2800d00106e93f061f484188b1715547e0458980d23e3a27bc58b09ee162283cc8010b0141de2a19062a0eb01ac7965073865e04fa838c3ed013541b67979048a0af4124294803720a3200c79a904ea09314a42c250338ade0e227f7cfb30f131e248024fd187fe3e527ddcfbb1f653ef626684389f771f2c3c5817c9f1f082c7c2c571031d3dee40886049ecb15dc1c44f2d8ad20e2278ac4c90871214e2a08f8e908f3c7c82848418aea3eea41fc7191ef520ce2ab905690630c447e8481d809a3ef23a8c14d0ea1204e1a6906c8fff019404347fd873641223fdc34d1fdd0a961a382a48ff3018c81947f182863d923f7c7191f091cb638c872c82bb050c0ae415b8286056a1abc34506ad0d761a2835c8fcb0aac78a4181828a06021bac34706e905f60a2817c8e831c6c3a047438e361d0a39fc71b0e7d1ede38c8f2c8e531c643944377868e0dda395c7190e551d1638d874486b70e9c1ad47718f6e1dc2262c7f109891f8e3f887ee8fa71fc43e947778fe21dda3abc7e50ead1f263f287c88fa320743e847cd903a1f323c6c81d0f191db640e876c8ea7211c3a942ed908e0bb23e7c8470f9d1e8642987a08fc3204c41947d790621f5a119c84104651d9e420876688bb20fc22e400b907e002a281c7ff0a051f663fe85028f4f1fec281479d8ff2140a262c7e309891d4e3f084c488bb1f6422e42ed8f4e0bb2119c79d0465002e3a9800a8eaf1d5c005501780ba405a837c067205140160319004a02b0e7480a41598a6205627edc71f1fb53ece0318fb28e6f1c7439b4249834609227b9c34d1ee53da61a68f689ec701cc7b14f4b80ea3d2a7b3c56b1ecd199e3908666837f053c0df47498e3e1d223a6c71f0e991d3e38f874e831f05340c7418d829a06320b7c14b02dd05b60a5816c82d3052c0b4416b829605aa0c5c14d03150d9e1a6836686db0d341b645b18e4616c239ac71d0e691cce38e87328e631c743984389869e0e22120c1510481118e1a9846282cf052c0b347398e3a1ce21b4c34d06d10d961a683649e8b01cc7a2503f8ae640fa801c0732005406603790189f0f0cc47c34f898e3e3e2279dc0771e753c8e26e8f22a0db103c1b4506b85fa0be414f50598052144c0c743718aaa0d1c7fd83709f530d347d44fab874e41620bfc557028a3eac0bf41f580d20534104818e83df07bc17981f4a0d3132421d50258c4e16021adc03706b53d5e03480868f0b15543c28f571f953fce1148f1b04553c761968f1c8f5301a4805478b8f521e2a3e2c19d20491e160a283470f0a1f140bf8ff306e9419e2328108a0cb00f47cb506387d21072830c0650111417e02083cf1f2d41762d38f06a0b704240088086a0b300dc7c58f2f06b5415e0ce86e70ac23eae7d585869e8b053414d8f449e9b1be47a65055899a1252829c14d052215d40c6420587d210da0c8c14d0322)) (q (ReplayFast.packedGroup 6 0x496292ed2371819496e03787c0a4b30c84556525784720c0a92ad22704e9494e1818f2b03721482928cf1f1f71434e4008f9d202d094e189825321a5492600f810888ef11dc5dd523f8cc214828f1c06508254086034818a88ef48fc23b92490b660c2c15483410f5a3c3c393872b0cd21354189871f05b208d419891f306063c7c81081db027e09d406280ef23c5492e2d9872b09b63032829c313026e095478d44778b660c2c15483410f5a3c3c39584b9096e1ec43b087ab0fb60b4482991f31f1230f45c086950d761bfc38085f90b4e18c461985ef088203e423b854306de0f6a829c5b306160aa41a087ad1e1e1cac26d84d50e3e0c4c79e822920a60cdc8f98f891e3e3cac37f85a71d5a1acc2a285e91ca206644f2523fa47e3cf41138eaf249630f2924cf3d0e3e0b6411a8331062a47cc7c48303204216bc09f8099813206fa91fc2a906821eb47878c3d247e0c2c924524f84a60c0a926c677104a1e9a925c5bf14dd49268aa8c0ca0a739b482991f2a48f0d043d8878d0eda1eac3cc8313248e307c4f28b77159601fc1908173035606a40a981ef03da02740d780d90c560802923c3410f621e343d68f0f06260c2c26d91550e5227fc5c78ae50cd201fc0b981a902a607bc0f682fd025a09d2922c6c70a4148862e39220a4871af48f950dd83724372920c7150e1e1654359476f86421dba91fc4df247b02cc91dc45320c548e618c80b303e148de185914b1062213c17292358eca0cfa919c32f060548c61548340a16b011485a522f8eca47f2916c4cd082d45562de9154a4570b241a052298a421b040c2829ea44f0bf40f952258b7e3aba911c1ef03e606d411446c18d6e1b042905221814a073a90fc12d04d94876304860f0a4142c611a90b0a4370c4c1108161036a07b290cc0a52315485e1bc84928c17182c3088520a42b0ad419c51238656448a909c38d1fed3dbe38d8f6ea0a30e4482851df8766477a8dbc557236d468618591a0832315dc0c8506d874641b2844c3a721113fe61c88ff8a307151c8c15139865644e283bc3e920ed40962a89024a3ab149c8ea51d38a6a474a870c05721c10f3629e83cca1bf14f486f442180aa108285fc039217d484601b904e88bb0d2c22e4233829208ca888c329222147c618b91f0a3bb01ac8ee50e580724392883c063220d483e1d490068e5b0c443964f4d89063d321dcc04b07710a9603082a4a3b7151c8ed50b7809a42da8bcc4e122f13d9603b8f64a41b1c7418e87390bca174c269845f0a41482e26b844509e144462739110a4131adc36091a4a40f139c192869d22d247f2902c3090671460e1b284df2305480e19980c7027d480674e81131c69121621b84d30ae612141c451ff89ca13ba83bd077083147f61668340993f327c26951fb820a41ca140cf0d0e8a1d0426082810f4947e624d84f2a3ef13bc8facf6d0e8547ce19b874ca3e31a0c39951ef8c263e2235cc61d0d721d228f6c04b226947ae2f58736a3d3115483151e7866a18543a546b38d721aca8f2c3371f121d3430686b2a3c703b47dc4413866e04fa205c40b0826134a8f0c541235d41462aa802f0a5241447e584a12002413a828c02f20a1180e2d28602a3bf14a480386e9213d47761e09026a3b7012c1b650258a4a40928ecc0390a6e413a844c19d21113d560338f54a3af37e46fe81971af11ac62a086b0a3ab154c36f8586a3a709340ad49a5849a26928e8c4530d19472629b91c8a39b14dc01c91cca39f019421c4fbb80c63eea8e4c039239147367f8824d0f85472e01c85371f313ed600e8fb4a3930d643c08f989f77158c7dd44158a86011c20a51c78a520d6279fcf3f0e5546fe02291bea38b01248de51c3809a46f28e0c759207546fe2a281e902d540462b39010a1b7190c29c90daa37b07848ab51b38a8e46ca8ddc0570f723e7487050d78c8e435a8dcc0b7087146de292819f0b09435603b90d4a357150c02083cb235546d62fc8436a3670f1c1b24f419e8217ba8bbc04922ed46c602b8374a35f169c7d651ad8aa61b942c351ab881a0da28d4c3d106d5167e28785f4879b0f34384859ea34f21241ac5039a07205f28d2c5cf0bb614828d1c353069e123a8d0c4d92265467e36181050921467618e84e122f23cdc33d9190a10b115c1bc80c72109466e19082850f470cf43d187ae8b5b1c8c2d684d2a333053c0a68214a32f03f40818028a32b12d4249517784d645da8c9c1bb043546462ec85cd0a41463e33f86870a414636272910f1eda13ba8c5c07f01b1462627184e51795461e28885050d1d443e194910ea30b13cc06a87718ee21fca8c1c5471fd60dac8c0c0b1026d07462668490839b074417081cca2ff415421f517d88aa40728bdc3e9083d3b9e76c8dc307263b9a806c63920193a0e73e8e830752364a8bcc31d0e694536270914ca29f0c248a751778a9205ba8bac385087d087635d874c8433087417c8218a2e71aec7ed511d8d7641023f7c4d7223a1fba8b8c5df082d45b630a916ca2df45bc59082b715f545be16082ab16dd45b619a874ea2d70cec8b4c3430e85459e3cc81fea2cb15d40c6516389b21eda8b0c1b11061457e23080e8a2bb01bc0c5515ba07e3d9414f515987e2026a8abc54502d53ff62888ffca2ab136c39551539ca23abc0b4c54502d1454620484bd09d5) (ReplayFast.packedGroup 6 0x23c05c82c905a24b0a05cc2430b76023c4f8800300fe2fbc05c8c4306621b3495a40b9896605d405c8c6282eb12a46e540b986624a52001c30b24b24af419c87ab0f5a1ec43d78f0d0f321e84787876d0f1a1f343ba8191252e0b644f886a5011e2b5403f86dd1e1e1c6418981c1048606cc46588cd16da08c448381751e9e4b2c2be80d701b207f405c81f90e8a1d0425b84c10e561ca417686570d5e20b43b382330fee000c2db80a69e9f368c6e68f4f0c86371c969844316ed241e96681aa8463139c24f8743024e0494075846f248a2ddc26d84430e56036420183b483671b743128173035606a40d981430a564b344838230a59b364479d818d031636fc282800d07220dac6dc4adfa2624b32352c07f15be0e2c36e86250d4a232c46692d11712139c3a187450d4e1a8c2ff912503fa034406b809d08022ddc26f85e32475100626d84010e5544960d581a90a5641e2352c38b0dba18948888173035606a40a1852b036608c4968894284631a943a091250c0208c483c46a58d4a1aa483cc75520f106ce0d985ff04014b4e05984df20c54a5e4f8807f252d4b2e5b683ad0886049c9658b7695bf2ab488892d115bd223e33487290e4e135426d85b3111d4a5e95e8daf20424a5c73752d18b2e12ac22b837907c60f6c020808700ce0314963cfbd091d30068b28f3b031601cc2494191848616ec047925906164af419c87b10f1a0644963807f23de2bac5ca8c0102e606ac6c691311e7606340c5915d22fa365c282800d06d20e446ca52cf811e364c962c07f010227620c8c2430b76023c92c830b257a0ce43d8878d258a4b1c03f8190a59703ac922419186264b2c5758b95180205cc0d58c8f1b220644898818d031645746df8505001a45f41c883691b714b3679d915d08794b2e38f833703263e241298d910c7e4b266c581991b994b1e8f78a04a58b4af4960c2430b76023c96092c380fe36ba960c9d9257f02046d752a7846a49fc78e8721254d48561909214a57b0b2415a89baa5234a445c952bb88ae023a95cc30b0e514ade366874aa56b184c3a552b3859a0b2450052b18d0645e2957c4c10e8507660ec83029e87185c7a152ad8bc247c2955cdeb0192382a954c4490bfa18c2143c2870e814a9e11a8f1d065a1c8c914521fa43e0722952c0c91b5d4a8e2cb83e2a5430274052813709be308a8f2cf890c0e479294fc3e9083e48ec8785289a29e0c243c89288a4e349c4136529d86f20f722d7c5af01314a6e78f8f76a533054c137529795aa05cc5c04193866e44c40c98748a52b184c3a752938bbe1cda948ca0302e62ba2947c37908794a3621e9031043d4a1e30b9286a517131c266841ea5131eb419f5287818e45f2942c15124c54a0e4ff915513c949a63109268a5031c8c0dc8302a4ff0c4c0b0868504dd49f626f8c0c85030a04100527b8ec6035a93cc5bf0362072a922c0b3248949d6189830304da057c7dc4751818a1d42242d17d07d203142425271845a1e92143c2eb03f60a1a936c2371e35411e0619046a4bf39d4721827b1d8546060779180a43f054c13645bb988647bc2dd41d98626076490f5241862617740b081f2a47b01cc0c7516786463d6c0d891670f55485e34482708eef03b407780288e8f1eb41a045bb88ee2cd462192750eee3e2418591f30b76496419f87ad1e1e30f48aa8747044e485c93847478e3e1d1c61e82290616496419f87ad1e1e4554744831312a6137c0598f1f026e03b40778a1b06063ee41be80c523a1286e18982fd04b207aa2ddd1f30e8e1c7c3638c3d0b76089c91e884f0eca3d6c50d92370b7e485c757523d861645549399217871617cc42885230a8a0d7c29c926c8b7708d41898f2b060606e4114856d07163a2418592170b76213c3b28f5b059a2b9a90bc31304de09c40b081311e3e14822ddd1550cd21fec39387290b76135478f852102c214ec936477798861ddc7c44f7181da118a628c46309a51d4605f80288327064c3a8806f0825255625592168eef49d423b8b350eee310a467c073027d223e91e8c0c8eef0e2c44785230a16143428385950d0a497c92086bb0d7a125c3bb82271d12255493592370b7e254c757835f0a8a49b23bbd25906160e2c189816105e609cc0758777067e1eb478791550452233a4a9c2b516ed233e29181ed0a8649b23bbcae518a22e3c4aa8f5b01f21dda447c8cf10a2089c19b91f31ee215b44a98eaf0b7e186444749538c32254a93bc1730566398a467c3130e3e0cdc8f98f2b1ee215b435d86bd0c323ed42908027119e251408482b501f238fa93acf3d18850bce17e82f304dd3c9638f813f02623c92939ceaf1d1216fc1668a829e4b465c2448f24a4e33abc74485bf147a0adc541526f8472199a8e0d1c120fd22461378271009205aa447c88f11221482936ce511d123a4c75690e50072068c3e1477782461ddc3d9526b856a28f24aac2b5171d254e4a989550a41307e60f9237150149a619a874924cf06d406392031e8a087a7b5c6bb1ed5305e6289155182d49961f785b0a4c708dc0145261836a0c4c26f80b31e3607cc12c8136a4bf1a14386524589be04da330c31509be3cac78f852104721984181925f09a51b2e36592448ec71d8c3d9447798862cd48f78476a4bf0fac1f681bea14b3cac8528302a187011486152598646))) (q (q (ReplayFast.packedGroup 6 0xe0c5800325620b6419790428317062c001825b03b2088497148cda2b2187c014857d830e087a135d18f0052062408092aa83b3000c18984e103b2062a12dc00309c2062c189833303b3447c114418b8316000c38e831325e63c6c79584e1259a097412d81371e3e1c7427081d90baa06d40ea926d208e15f48c781870429062e97980030e3a138496681d90bc223349799247031635da0ecc31304d6076417e825b03d909ae18981ef04d604da966c4e10e3a0c4c39c92f905fa4bbc9668272a5df0c4c12c92eea5f30c4c18181db04dd491e9238003229a178446652f78e3a47cc7c4856d2535491e97989c91576062c92352b3a56627241678bcea5eb03246c95247a48e2d7a979c2f905ee000c18984e122f2453497892cd04d94bc6189826b25df07a409b52ed8ada1252821c71d062613848bc914d04ce095c8218136a5d7099c09b52e99b4639b40cb8e50a5cf01fc6ce8d8903323632972c0f324050756189815f03a94b8e18991eb0e3a13848bc914d0baa0794429825d026d4b862b88622a5bf15ac2cd52dd8152026a96dc37b0879000e0018bbaa4df117c35a867d24dd4b662e892650a414b5e1f4924aa5ab42546474b91818e087a5c4cb910d3a2e22966c12d03d536ee1c88dbaa59710d424952ab846a0a728f1c06723c506ce03f81b325554b260858ccca583368c711810b1c754ad60878e3aa55705cc6c64c61a556368a0c5c18b00de08d447388eb031e15d463082a09aef08d414e88e711d635da6e9c751027d35e66bc8dd3019e380a952c4c9087d233e63c8cfb034e3412037c06f119d4a5e6bc8d7101963662941c3e9087d49d6268843ea4c333ec672819b18f1492e1bc8436a48f05cc15c8e62a46b01fc9648d90a43734946ae81a7191d457618184d1013544962ba806f031d416e9528df0a0a7159c3694f4f865644aa7a1c259060538c61f384089c0b114c4f24de39cde36440d08e489aef0404630c0fb18c1062e0c5915d119d31861898c211f7200a418180a909a204e404d4c218626057c077826c982f05cc15c8d8e971f08d435e829e8afb02bc2be4acb80ce042219aca0300fe0cd24b1c0731f1d06ce03381b292af38c4483c06720b521de00881088ee7061410b46a580d21f022bec313025a02a4931826c88a3378c6cd80c91c090cd694886a484ab1e843b94003800631020e9c2291d11000e19a832506161144154833d0f5a3c3c3d58f0d0006074c0da83130afa0b4461e915504aa01fc43b8875250626ec92280b32222031c90183e901de241c4fc425586660c4c12a84cb191e255c09b80ef111f4254447425586260ccc78d8255248a30322bec003066a0c94185845105520cf43d68f0f03a60b6478e89f100fe323c61e91550af9255e057906f111f1ffc09f482da46a213a228c1d3105a223c95e8451254e0b2443a488f905a0c2c19a832500060cfc3d787750f5a3c3c0e98c3d22aa223c03f92830166031c6f880c91c21241e04d9196911f0ccc6928daf011e223c6068f1b04720c4c795924524c203ac80785e90bae049c00e8521092e164438a482d86160cd41928003067e1eb478781d3256630f48aa89f1258615f66068313248a03bc84a9202866b15f415482430b76074c1858003011e0d043d68f0f120e0cd48aa89f100fe3cf46128c8f0166137c1999052866b0b4415483410f5a3c3c3d587a106160c4c6308b8f0e3e0cd41908f1b045a0954922882d2081241e2be82430b76023c0e982d91e3a2fbc4f887d78106323a2bec2430b76074c2be92c1257a114478e92a70e3e258a2bed2b3120d14c603f928283a7255c154830b0fae000c192833f0f5a3c3c3d587990e3208a40e982d115ca14c403f857d132e26ec0d785fd050114c657291550626368c8108e6d1596491429880ef201e0be484a81b295974a0c565817316ed2b964ff8ae5171e2b9e03f81730d4b368c8108e6c83a71f5c001822912ae0b640e981f993e2023c35241d383f2074c118c07f13e1074e1858325067e1ec43b687ad1e1e1eac78683131b4608c40e98ae718a62566273913883f327fc572807f03f2368a4abc0031199241e5f784b501723b12466c3130452344c74492b3257a114419782351e560c0c93f81b90d820a8408080fb24ea03bc7dc482d8d2a1aec14480f9182d1f5e00182430b76023c114876793e21a9603f8da28afb000c11483410f5a3c3c18585312496491a298c313248a02cc13181ea8953177490d4451859221da001c00304a708840da823386663d0a0eac0af03d506463618175820a0a82001c003188102e62548c3e8007000c4f880b905a201fc1648190817302e44f8800303aa023c03f84b517de05d461f41d595aa0e2c959830b064a0cfc3d68f0f046a189418981c1048601fc0c8832f03f2323c6d1830304a607540eb8d8b1aee373c018853102ba1df43eb84571b8e100422841f986160c9419f87ad1e1e01fc1c587b10eda0c4c0fc8231861647ec05b80c5201e034406b9245080230320fcc32f00fe0c2c192833f0f564acc3d8878d0eda1eb47878f0d046a0c4c0e9895712b2314c27387430e8a1a542ac86a30bfe44940b881fd054e034406b9095080200f49228c2083a7481c61941b380ca04fa0c8c235062636bc6928e89065e0c0c0e9826d01de3d5c84a829c817327c400182430b76) (ReplayFast.packedGroup 6 0x31c57281af1062382c066864b9d4a08ce962807f1c09086644881531b46480c0478333062a04e4033909520de382c4fc900f002200fc6f580cb05fa04dc08482751d4a131c25586fb078212320ded2870466031c9018617037a08648018f630c9614142fa48919ee2054c00190a71f8a08d47e1832d062a09c407780ed025a42ac2858890a15700a482381bb22b9429e7e2892f046a0c5419686ad175e25827e2c32d029a466409c92aa9f8704047e24f719ee24af47444f7196be3a2479cc2b913913c962a085ee82cb03bc0b282729bcf1ed43a24187842e03bc0769047232608640c38028842f053c0a682169af33a1472581c71bb9341e136878f02d532662a285ee975f08d4342867d24511ab639186ac8c37186c30f852095d3040407d802895cb031c90189f900e60852542c72124ad27e610d82150ae21f0248cc317229116ee03f89c8836701fc4c5415383661c7418b85bb02a51d9e795848482a706cc00183170e3a054c3b38235065e24641814953a52e35e406480cd1bc124662708317229a45e485592ea8ecf2b5497192cd0366138418b8153229a45e42d98267026e02749448bba890b13848a692f70b4e3e220d9cc41000606cc111832f046a0c546898303035e24645378767246e49f41978315090a223a48cc22314962724418807f175e368c19a888e890b03bc01d813688ef478c044433589be0c548c041f98e921c7c24241b3866a064c19b8003062a088c0fc8a8515d2280c9488b9300fe06cc6c6900f20524a846ed41f98006054c11183350e76090c23b81f8866b054c16c800304460cd456a800302a624640d892cd04460aa438c831112a6272450289bb06721eac7868281222217f44fc8ae525a207e262fc08f1b45254e56a8003123206c4111831512a601fc4188da316ee137c60f80c5184b403c8148136983f023c2298ea51c161a34065837d205237aa4a9c00315aa088c5734919844628f4573898a8b47196c2d1868891d71184269485186120cfa396c43b087a0fbc8934191865e0642330cf1f09be24620bac78f21fe09b20a9c31502a61c7c0ba85bb89c2453419b8f891e56169c97b4175988205d426f815300063e248f9856d066e1c7c18a86190cc20fa428484d30b7608d47c38f710f1d16ee0a9873b04861cb42dd800310a105d60a980030e5a05d411385f311d6490c9398c3c91d7000c0a9872d02ea089c475923712a63a22475ce89059a4bfc935485184464af4967478f84da1524138472d82a6000c55d8175044e1cb47c491f3066e089c52588e711d61c7c26f878f10a214242a0854507d209cc26980ef01da118c3a88f248f1f2f449128bcc8e5b292c5e88bcd0b7e0c440d88719062a17cc5d78d07014a1cb49108de70cd21e3c096930104e105d68f7815380060c540a9914d22f216cc341817517a62bac5438c6306460b3490287ad0f22453c0528c252526089c744417582a645e4341800302ea089c4b0d2b31d1105d60a98ad5000645342d98bbb064a0c54949917902ea29bc90287ad0f22453c0528c0c82eb1a0c959415398862b54195871b18be000c18a8961044e3a246888c9902ea06c4184833f0f561eb43d28791220208b490f80a504de09c40a98131039616cc60f929f1845307e18481b102a6072c2d99279253e307a0baca8524d63d6c11a832f0f563c340ba4c9997a2292c5e685fd24e23f0c758496195aa317c5dd800314de0c240d8832b0e360c5494c895d12c24c1419c87ad0f22326404e80a52542308c07780ed0262115479c875120ee08e49794c998f220c5488081c91932054c85353058592280a94cc1b1000648dc94c82231d114a66184817b0f5a1e4416489e51e7208d495e4f3989be0c54137921f02a63ce48f4525180ea042262fcc5f18853f3e25a8ec498bf31040018ad514de3f3c92882271d124a645e682cd18bd4a662df92710a823aba928c66903621cb4188832b0e3649440bd87ab0f5a1e4478787290e4e49f425d85b30f4a08b460691e9243f0c5404e812d243d494647588e7175e137c22a83e91f1a494494c90770d114a6626f83e91f1a0c5409680b10ea208dc13685490d1149461f48455087618249284fcf80062b5453786851f9e089c61e92718b7e17f475788511d613f3e33481b10e5a0c449388fcf02f61eb478787290e4e13542d991e918193f3e18a88eb11ce2ebc26f813701de03b47e7527186220cac38d81b10cd20c5404e812d177605ec3d587ad0f223c3c0e4872902a612ec9385233846a48ca880c79125320bb23e9c26f0a8a22423cac07f1405130e0e791010f2a130c3e98408a5f715144285145a5f61caa140c32b0f320a020bdc325067d05e60bd817922890a1e1938f0d0f420a1c3d2417595022a1c19585fd12b21d040ba8a78a53308b494c81c882eb1a540ba411f80fe047a981c6bd05414c0611682350f4a0c9c5af52ffa4862a0a327c2230c9d3f3e3a88fcea5fb01fc4cb52fb896e1d127e7d17d0d0a19f490e472d86221cb47e79220a5f3041409f52f3a43a45f2977c5730da54b8e0018a6ea59b0c9c1958b94a55305c40ff52a388ae4a8a928c4550876183c29091a50a8e105a877c40321dd35ee0678d7aa48f3ecc75f51c18bc2453278dd031087d35de32b91c084b7265c4ff89e5255228120ecc0b701a9062e08080fb24a1)) (q (ReplayFast.packedGroup 6 0x1e8a325cf1f247e134a317c2bd058a2f3a2ddc5e70d021cca298c0e5051b198c120428185623b3212dc1551391091e3da91108467444c37941c58b220f8205dc319248900266218c6300120c6400180bb0e3a13848bc914d0a8217540e281b506660c0c795865f0666480c0638f1f01ca148430d91810481071605d914d0b6600248bc84e123d61c7400182291e3e30f40d9832f038a368c2dd92fd064a0c1c19f85fd0f623ac43b08ffd23c2096c3178219833e39b20e2c319111e38140e541c385b63a2205dcc3d0012000c05d81c3038a16ec3ca8325060e0cfc3d68f0f0a61071619981b50632480c10c82d3150634946d78303111e3814072803f1c4e43f40e24219818e480c19981b5063208646478303051a0a546d7821f24ae0b0c2fc830f2242279210cd2030202031c19981b50632223c702906f002a004c01f813703e6132c181823d051a0a5c14a821f0c36150429c870d233237b40e2ce53049a3b320e1c0bb00120fd40e185bb0f2a0c94183833f0f561eb47868f0f018e0fa411992d3043210ea0e1c0090176000c26f8319248a0fd419981b52406031c1f48e0501be323c1818f2b25f2198426986650bd2090430d8295043d02ee61e8009000608a405d832f03670b4c7b840bb845202ec0d98da30b761e5497e83070bfa448403f89e483670c644478e05015e00fc71181ef1ca207ac12685ab227a3aca05dc31907ea02cc9228deb1c0a368c067864a8013318c5e68003001202ec2709179214e4532004cbcd060e0c9419f87b10ec21eac11580030176138418e9179229a4c1c340867b1ca200244c582bd1d121c147568199034a39b46d18069184900260e185b30dba08ac6898155001206cc4cb40098f323c3438d85fd03620a0400441c393fe055454040bb860e0c9419f87ad04561c6c0018c3d14de344405d8a0302aa39448a98e0d2216059c0e28eb31c46091c17640bb9e1e34442df91530e4e093405d8e23038604b46f54bcd979a318a4acc959201d429e2a090a6979b000c4e4822b179a292c0aa91530b6616fc8a68bd0a60f442c0b48732a60b403c01e8958a14f1a3c28b90a71f194c060fe8e6ca5ff0b547444251860e094297cc319016649141f484d3083e038c7ac41b386663cac0d952f7809207aa517c307061228ba97ac10524054bce0f28226a55f0c2c89042879e1a1c6c9578286a5d7040c1c28078a5c70c1c19f400983620022967c30b0e554b3634a870aa58b1ad422f848ca57b1ad435f85d09e373c6c81352b788c203a417f84d29f4f15cc7d34f038d3a3c0a959c44301b14a860d8830d05d948e62f1923892b300640784187830e10ea226c00f003e03c2100c4ab08b1072e057813681771e441768245039500262fe89590e82080410186310c5e02ec2268008a3d70c6c8f55299863619ec39a529786360c0a3d1c2ab0f454a462a285ec85130abc144528d895e120c92e474b8a421b2c30e874aa4fb19942308240a4f30c946f343c1878202228cdc22f0556466a939c6910e1949c622c8438a4d70c3c8aa5257a4ae2d1a92ec42d027d495e15f8bd0a453141431150bd81f242f2912c325243f0b0419e51e38f563c34895473186420c945ca46b38d6613743985199857e0b1c5e751938bf2087a8c0c185043d1cc62f286810e61457619892b6a15f137439b87350ba61794857515b8ad214828a4c4dd0bbe47a22d7c65b230e1b4a108c2110b5d45160b88200a24f05c414250bd86521aac41d91109e8315047a050ab83da3ce6022853f02d938366f58fd31ca1381601e888e9bdb36bc8078e2698c7000c59a47e58202456a3d1c7a30fc9314e190833c9713013485e4a638ad61c324fcc53b0d150ab61568aff057a2d7a156c2ad05662c424b3c1f103da19e602290c88ceb19d45c48b948ceb19d463186a118ad19d634f86ab18a513e633c84f90ce9256e6f68da9019238324a2c309039521de6ee92f51bfd1d1e78d8877016909ae295815a8367031c9018f1f0c3638142f885a90876211c0c3c43f06f211620a9c309039d000e5dd81b3229a45e433f83170e3a054c1998f2b00061a1c3418187106e13841358267026e02740d792b30b66121406391fb14c60c240e787910e8d09ae0a981b30e3a45e434383330cfe1a0c0c3883703760c5c11a86ad00063cac24284e102ea2eec09b80ef01da3ce413592f912ce256c9038944830f06cc8bc86832566000c16c818704563a220c3c1b322f21a0c16c800302a60c5c94991790cfe453438e83331e56138406392030c2e3c7c8c889f9026e097407780ed030e42ac3228075087927e630b81751e3627e2880c5a9087d27e617e82f7251a19144fc50ff862e1f4c39c50a787d217c27e2c271009209ba79ccf1f208d05d609681749e37005c00680b49d9f1b547674e05a4060fa421f84d3090e211a60fc03b20f52b9622b858f06f60f7a05cc0b917dd2a0e95e8f3916bd29e678d821e94c7292c5418a87240e29e2448c5bf1ac506ce0d98c408463031c90183e90c42410421d928308a640fa0d9c003036608c41154831837602ac838423182a64a1c971925d177506f61bc92c6836708c444881b30006054c1968da3018e480c0de888f183e41bc01f80410be637ac7288e931d5e071c2018a62843316cc2fc91448367224416c800302a608643ca81b30666) (ReplayFast.packedGroup 6 0xc94790916a8e832dc48f88afa82ef3f8429e85390a7e165429186ff0dee1bf45cf8b9d120205dc4d08bfd05662bea0bbc9010dee1bfc2ca853f0a7214f47f08b9d0616148c34a8905057a05dc75d8ecd1d92394c19283450cda16f42da8143227643943d587b91e1a1d542fd8740920b26d41558ebb1d92394c2de85bf239105de4808fe10ace1bdc37f85950a7e14e429e8b9d0a460af47448ebb1d9a3b2472983450cda16f42da814321ca1ee47ce8755163a39bc0bb890508ca2daa58ed25b206245947088ebf0416405c7654905832e158c6d790751d7d24062ca86bd17ee1a5437b86ff0a46165429f85390a7a3f8437e8b9f173a1b0c35e8b1d06160c9472389d71202241415e913b1d763b347648e530f5619b42de85b51e1a43943a087b90bf61d52723c595173a1a548b44b1d964a45a458e4b9f8a46469c5cf8b571386090c15c8bfc973f270c3618235173e49fc1378a4526c216fc77f8eed1cbe11a47a28e46a34f090c2918bfd056a0b2434a89b50d861af44eb916913c12ff675d8ec91ca616f42df8039234d2dae5b586c30d7a2ff25b5cb6b0d762dca8b4c32509ce45a40bd4fe19fc2164c4f982c917794d3e034902e9fc33f842ca859317e13f869b186f70dfe14fc13985950a7a1bf47628ebb269e00f41c783a91d7e3f846d753638b262cdc2ca859326c62fc2995c4e5265645029b2cebb0496395272bc53d0a7e396c72a8e57075241d46c553638b2627cc2c98bbd0dfa1bfc2c9853d0b2a14fc9b182bd1d8a0e3c1d493650dee1bfc76653659b5e394c75f824d00d640bc7135363977a0af475d536185de0bc481f8f6505394d7e0aa82c31c953bee77d8db8a6bb4d746c581951b5d4d766f18db91eca0e3c6df535b8896111c5f253598b2a023a727c1a11c9d39ee01c878102ba06541258e7a9ce7395c73981951d7d47d627291f4a6af00e412588489df739540d08eba94ab129452a4e799cb23b6c73c8039109321241ae4e799cb23bec1258ec29cbf3b2472f81951cf14d563619030a6a73b1472d81a11b954d3e9a79351823a0ea475d534f9b7236bc1c78d87822a36fc81f8d86a69b023c6e5534b87264d260888eeb207e39123c0c78106b94d1e3bf84f89caf395c1c78e54a17b08bc85e5345861647fc8fb87e90fe63c3c3b292b90dc60cf29a1c30b0b7e4434428532d8d064cb29a0c6310ec21fb299fc33d15032a043d9521f860e487a892c4e3093213ba839d12520e54cf619591f6a67713644fa4485863a12125c7c2d1171d499e1999266a0a3015c82845bb863616ea8e9c03523a51e160318784a41b13849064f3f89b23cfa99cc3150eee4a1413a4fff9fda3ffa99bc4a5173944b61948aa49d1f139489684ee9b9312047474ab1864a0c8c1908ab09b6b36d41d18dc8a0b3053482c53358fce3c348874ebd89a210ea747c07507113a2e2bb852094bb129452e4d979b2e3a3c1cf83ab1d153a566d283911b4d3a3e74783931d293ae675c83931d79434e8699024a66740947fa90e0a6631a149985113a2260d9a998c1610a994b6629081b925b14cbe2728f809b3b443c5ba4d979b3a36541c88d96a65b0c5c39c532b9ef221628fad1f509e144b689687e6a65313948a050739e8a41cc8b25327a262063c1978101027d4c96272832506123e02991c4e5064a3e02990c4f3263f3df41a0531d803e004405a531b864a3dba98cc4d1086d4c5e0408124a62b0eac76b5309919e4c22251ca0f09462782989c4d717554c465d28b57231a2ea2987c4d7158d4c2667f8c791a0a4c2467e530d89b224ea0bdc30b02f54c2e2a285f4a613015c7fc4ded862a1ddc9428deca5fb111c22592f9894e2f9a94dc53b0a7e09ba93dc4d91781498e34f86ab178d495e2729255864a3dfa929c49b1771493e192882ca493126c61c5113809a444a922c4d7122547de27291f698a3137420b4239846e0bfc11c8c5084e30c54942827104de052c3bb523f89be105a1b4c369002614822cfc5050b3d485e2238b9aa3c30c4c929519985b209ca88ac313222946062a18364a0c300fc830425f84be493a84bc71f046a425a8a9c13901d144f625384a513b9444e189804700964952885c5510b0942be1c4851108c5429e25384a517e541be26c92b8a0b7136426b8bb497d3112c5f44ffd862a3cac93183029ef31f8c2784f719e320d02759c5e308aa4b4a71bc4c9086d20b6185882d2571383e7078bbe9c43129c5df4e0f89462e72706c0a52309381628b81be9bdf136426b8c129bdb04dc01484c701d1318e266843e8cb709c432d878e979b38dc6cd810b1c412a063f184f29407126c2538c3693ff49ec1a0478f8f1e485a4f2c4e308e1265e24d84a7178d20f67078dab019237ba359c6f1107a13ca00bc0172491174e35c86b30ba63de2359d0af0d660bbc3a64297852e04fa4c5c5410be105a685b81691fa6106a4b0c5390a821c32447c4e125351a2e2a4868a8f6b31043378b348f473b0c6f880cf1b5d1e561f48453082d0ab62a48690852f0a5c181420d819237d20d9c2ad137626a415589c88013002410680030f2a490c0d9479585b625823b3c4af1d551c9e3808eaa8cc70cdc38f831d0ecd083600483371f1247cc38f8229045606d41068319060604fc00182968a630cdc921821d02110a5e14b85308cc3416c708465f8642)))) (q (q (q (ReplayFast.packedGroup 6 0xc0417d82ff1a36362c5b580751e9612046ad90330aee1f942158d5719de087c656819b04fa07f44c84d878e421c7c2b98d869ce310ac6584d8b9b16346a734c02f213539963918721069e3a2a730c4671f41395e2418e56800b16dc00287f69cbf414402b81170222330465a8f4d19961b9c7fc4e578e421c7c2ba829b0db53956390871f0aea1b42727c04921e5391e390871f0e0211fa720c7210e3e4bba71fc39120fd389e390871d1c4d11fe2b9847f0da138b669886e91a5134fe29483ab20111a2e69e86df1a7d0996390871d04ca1c1c3454e2b8e421c74156c2650559389e132868a96d70e2c81f8b6a9c271c8438f86d10da6119413c8788974b1a746b742b1a2de2d5c58482b1174938468788d3b1a811e263c484f89bf71c8c390834f22b537ce02281df0db137a61cf80571fed32663228c989bc71c8c26884cb1a66349c1a78fa69bbf1be43444dd9822e33126e8c40306b1373e8788d389b43044466d4c998e461c7464c4d9f8e461c743128627190e32660f08c989b17044466c4d8788fe1b6a6c0c5250c4e160a69dcd390726323a60fccd3022634625fecd250dce35ba5fdc4ab09192f2637386e51a312e7e2b78d0a96d734ec695839319092c7629485271a61241603490c6920311142de8f3e909314a41c88fca8f7f155c2c3478184c63f4a3bfc32509b24d123a0c32304070cfc17082028def17f47b746a5862216fc79f4679856e314a32ac3d5204d106e1328678877f0efc32a8dbe878b1bf40bb83c50836012c020855d8aba372c08d8d808abb047408b8e2a8a67378c0cd81951b15106e1c586fd0a66023c20d453386ee055c2b3838b0b3a191c0bb86fd077e157432a903f1d260ea429946559daa0ea4775455d82ae159c2ce86471b45106e20d8db91b960e846e3441b88360ebc1d48eda88373b7c1d28ef4878b1bf40ab817706ee0f141c5841b2692372a299c1111c89106e1c581570dfa05dc1bb83c5023a361c0bb43c587160dac1dfc3bf1b960e4c76f43bf871e0e746dc43778716023a12cc031049605720bbc1770dfe055c12c8daf008246a212cc6fd0dfe3b1412c81770dfe159c09c8e111d12437c0668ec286bb077c85b41778dfe3a2437f86fd1d8a0f146d7817704b3044c71f422583be430a0bbc6ff06ee3b0c75d86fd1d8a1bdc76683c51b5e483c3dc8f9d02ee055c2b386dd06ba0f742cb834f1e8a39bc1128ecb086a0334708422580aa3aec7628ecd241e1efc41287b90fea14cc2fc855d044a394c0a583bf048619dc32a85210232389c8e2804904d20964932816b05f24a021dfcec31d76442479c81e11be2106c76483ff0c52303a1aed03f06ba3afa1bbc1570ace191c2ce86ff1d761bf476286f71d9a0f146d7920f0f723e740bb83bf1d7e0ddc27c8e6f02263d1471f43779b5e483c3dc8f9d06ed08960cb90bf02fa070411243c582ee1bdc37f86fd1d8a3aec76681570ace3a241e28ec307ae42e21e2c533078a119483a8ebf08d238fc7a28e6f0d4a1f1c79a83571fe248441fe80391c4e3b248e28e528d4b41d492343c58a660f1475f86a506ae1ee47ce84f91cde3d140348e3f201e043c71346a587ea0ff41ff8ec9213237c21e2c3c5011d13e62b18fb086ef11a471f835d9e8a3ecc73741778dfe3aec37e8ec502ae159c1c583a11d8642e47444157a6b2020e29e86fd01063b7c37e80831b961bf437f859502ee020c9a58ec48107020c0bb8fe10a7a14e429f85230dfe1bdc36e815726a20d746e88d8b1b5e00e4125934721c50d7637f853d02ee4d446dc415782ae373c1d48ee082af4d442df85bd1b1636e48e580390f01020e0bb853d0a7e165437f85670dfa1d040418efb26a60ea41c7935d1b161b0c0ca8de31b7e01dc3e040838dfa1bdc29c853d0106055c76f87411fc214fc2918e5b1e023bfc01c824b0b7a16fc42441578e82020c7f0853d0a7e165429186ff0dee159c0ab85bf06ba3b9472a9365032a3a4c7389019183e16247a286a51c2637cc7718e410d860164018907502ba3b543bc84690ab63e741bb435d81063f840ab85bf0b7a1d040bb853d0a7e165429186ff0dee159c37e83a1071e39e427c86c30d4a39cc73d8e49207e477421584291bb237ec716805f1cc200cc13d81fd0aba0d74793818089f30e3c29190751cae4d5c777415782ee14f429c853f0dfe159c7708e5f071e01a43e08eed0d8641d2041c1770dfe4d640ab80831b5d055e9ac8157056605dc29f86ff0dfa4d4c15c849f17921b0c5b2415782ae05dc29e853f0a461bfc37b86fd0dba4d6427c47598072057227ccefb26a60ea46c58daf1ba200e415e84f90efe05720abc5930a7e0704480822b02ee3f8429e85390a7e165429186ff0dee1bf436e81571d4e3a447428e4f071e06546cf8e971cd24d5483a415782ae05542e081c7163a24143ac8e9307423aaa3accea10eb23a3258ece83034236546d0875986ba1d6427c4905963a0d7448287bf1d52209427c4b1d9cfa377c0ca803b20f63992482c38f06ba1efc41284f91d3247746f4490184563942159c539229905de2ca8b9d0b2a275437b86ff0b2a14fc29c853d02ee0acc15e87418b2a1bfc04792c28567148c36e8b1b23e224144ef82b312021d02482cecd1d76394c01c84f90eb2413a480d1f10d2a1b0c35e823517f6302493f84e70592) (ReplayFast.packedGroup 6 0xd5c3398005190d327e112890512c602146428bc980fe2752482c695099e0dbc24a84ac9067352c85a8c9e8dcf001c312855f044a0dbc0428d390dce352468c8bc90a5220cc2c08ced10023e741528cd71aae35dc0d38905190535de6a48bc90d2a1c4c4ee4d57a1820f82373c16d1a72001c6bb85290c4a157c0428d250dce20cc0d3858110023e741528d57191d35de312855f010a41244008f9d054a35dc669896321c231ea6bbc0850abe189482488011f3a0a9429488331aae43846474d5792c60ddc667483380c620ca66dc03f1a5214a42af80850122353c36f85811006200479a8f9d1c7e0a9466090f319ad307e0ef841e84171c8c38f820b25c1281e6438c9918f1258e01f83d51f2d001e00382251aba354c6b48d391806344c5038d63010a1c8c38f89630a0a188c0fb820b19ea3eec0cf90bb191d258e2948085183e42d46538403238e1ee479a8f9d10060a947e58ce119b6355c4b18cf49aaf067c96a4cdb8e461c8400a803f1f5a32c6647819f19e9307e015803302d6301e0ef8ca698071a5442f826517f9281e64c8d12800f05b400386270cab301c6894007844a001c282816d1aa6021432a8cb104ca307c6018a0707aa486a658c55f044a021442f8b1d1806281c2c083d5100632c490d4655844a001c282816d0abe1a5404286dd0caa2c743868581100632c679a8bf9188b35b469c8e3f19992fe602490e68cab1b741b78225000e14140b68d530d2a17e42bc855f010a1c8c38e90fb04ca34e46668d250a5200dc2c0880310023cd47ce8359054a0fd467085ed00e6358c2018ca70caa486c72f8c8e8b3734740d38c8686ef00fc1ea907a82db08946ae4007844a1c8c390814b0b36001c2908fb502da3574132855f068e021438f8c1f17f214941bb4c1f8d2a2ff25fcc26521f608941b78bf9261232c464c8dd91a392fe600a8bf882db052c39087230a4200540b68fb50abe08941b78347010a1c7c42f8d5d163a0ddc60f8c4517f232c66438c992611311638f8085068e157c112885f163a0ddc1218263044a217c0428c44983f1c7c04283470abe089442f8b1d06ee090c60f8263188b358c64c8cb919fa35dc68643778c4e0ddc4b584ab1211307e1b7822510be01ec9848c079932358a5fcc3d50119001e1128545000e358c3138d5c800f08942a4885f0a8a148c2af8085000e35542c088011f3a0a9480b8cdb027232ba003c2250b36152442f8085000e31142558bf090bf3574301c6df1ad9001e2a485230b3608940428d5d0b4a157c1a3871f0b0220047ce880d054a405c00387550cae3374658806d10be1a8c603860314160f540fb8c8b031e25a60cf8cf290bf2fe48d883d51915001e2af858110023e7400388068b37157c34a822506de0d1c04284cf1a9234a424685290b3615142a48d4b1a9e189c2d286570dbe160440188010fee3e740a28969054a33b43888f6319ad166e29480850e461c8438f814b0a420ddc6a58c991a050dde31385a510be25cc4a4869d0d4641e2112c37707a614fc112859b183e39e4267836f0d2a12346818d571a19307e1b784cf0d2a123429f87230e42052c2c885211a06119c494459b844a0ddc1e98d8b0a7e1c8c390814b0b361644290807b1a1e1bfc60f8f4524c221ca60fcc1f0ddb0474681459b86ee0f4c29f8e79044a1c8c390871f0296343c2b386d30da214848d182931a06343449b86ed1d1108961bb83d30a7e326432382250b36159c73c8e11099e0dbc2468d611a96355c7824e1186ee0f4c29f8e791b1632643238fa50b36159c708854f25be0d1c2d28e851a6234a46748d330a5a051480a8657225d3a166a9853f0c8e166c2a78e7b1ad93a0e0cd8fb69cf746ec9074e798e421c743444e11810a34bc6a68d5f1ace00bc29790150f8e3cd47f892111aca43ec6634225844a191c64c83771b1614fc3918721029616442908e1100fe21ea64fc403193d39ce69c90071ad9384638e893b1ac6367e2de891293b7367c43743779b16021438e871f06ee344c64c8647044a3d9c03f89e113be276c4e985fd1b3f16f47dd8cf09a1727844ed85fd13250dde29f83771a16191c11284589b17323c1eb906106de14fc1bb92749aaf1b842338c3686ef15948814225995a13442658c99044a107a042c377010a0e2c7084cad89a2132c20c91bf082d0d7626884cb23860d7420e4085810a0e2c6e7482f8d5e16947bd882e88ff1b74390871f1a52320423f8d3299031b7437386df1a2a389c69845cb8b4a189c2e549bd9a5a326467e481584fa26f2042c14b0e421c8c1a78cad0a4215bc2a784cb09a23e9c732808507460e9c1d58529068a0e2c7f18c83190231dc6468c89085631c40fe805b18f205146cf8c99190e1694302880f102a1fdc3c5865702fa322c0ce826518f532b604283a3074e0eac1c587e51fc632023f2c5490a8a14a41a282fb05fe10ac3f2805100ea01dc0358c7518ee320c6438c8b18e2155c2148c890b4a07f40c08c8d1c8e0a746c34181828a195c14185030f1606023f2c2f509961f940248045026d1f960468c8e810b0d540428c8507163f8a1aac14b0a7e37ea042c3a9074a0d541c58d451a921f945b58d8b19b2391c6ad903119de0a0c18082fb085210ac6ab821f195a07f404289909b17391c17d82ff054e480c86a4b6b890212b23f2c07b0716)) (q (ReplayFast.packedGroup 6 0x12429f8057237e01a685a8d0880af328c8de8c96800b0ffc87d800500d2023c0968c9b194a328463786eb00ae484c4244069800a00041b783df07fe43ec024808700a204b464d8ca519421bac7fc4067a052328a002c00106de021400289d4800f000465689e2800b001c1ef4001810a0014033816d0aaa000487d80910dba01a47c58fab10023e748228cb5022a332c7a28fb3196d04562aa8e6080d3000400290fb197a01a40878cd480d3000400290fb197a430408c8c7c800305b42aa8067000a125c112836f010a2c740008e2d0b0e20047ce904519aa125c0428d5713a90006002849702da1554033822506de021400089d507c200fc00380690ffa1ba44008fab1f3a411484a8cb480d31554664835b0f723e740b3400182da001424b8067044a0dbc04289d507c243042aa849706de133c24789ef08d2334c37780011ff1019e1128d5d00ce001424b836f0e421c7c26780690dba1ba43728091191635ac0cf884119e502462a48e7880d315540338005010a01a463e819f19d233f43fc8c991a5e34b481288011f3a40548228d331e8a3352034c0690aaa0894002849706de019c1f087210e3a02441568225000a019c24b836f07c215540348091022a16cc2a28c9917f2281c08c8cb8822b344c002855500ce04546b08e7b190d04560028497044a019c1b783e10aaa045408d89691915046e04284d109961c745fa811b0b7e16f452b8c1f17c1046e8ef8c8e822b00143fc8c8f0aaa021408a93331ac904562aa91df0c4a189c1058d688123233c63d8c99033e166c67380911a42477c31286270416347a048c08509a2132c2a490b5083e024464d4069844a001424b836f00ce0f8404284d109960aa40d3819d0dde233c63e8c77140e32640348549216a107c637809188062f82034c2a9092e0dbc1f0811517e631d47a2871080cf00141128085007e019c2a490fb1cf202440b586dd00d20994294811b1976067465b8cb9193216240ef8cc5198e324c812803321dd09960428225000a00fc03385491cf2024403485550dba34544de819d19d233f42c48d2f204a20047ce904519aa3d147308d328237019c0488d2502360012034cd1b212a045466c4067800a0894033806904ca430466c4265822a346a034c007198643040878cd880cf001401f80850aaa2c740338d3100d2059e822909519b901a604287c70f923cd440292111992001c690819d0dde33cc6868c990b1235848128d6480cf01a4033816704ca02142aa8005208a1f1c79a80071889099600280850aaa41143e48805099e0dbc24b80f3091e1ba439082fb0e3e0bfc14e86db0ada09940ce8d1f19f6409464c8d1c84cb0454673416780d200fc0b39095199e06746694167807e001404281672182333c0318007196a162c1ad406784ca0014112806682cf425466a40678dd23e141b78497099e12340338cdf08ce059a132c36f000a125c267848d0dd2089423481678e1630da034c0691f090016042800502ce09940b683771a5234646a886eb0a4e069c0ce8c8319da340c2ba8c990b1207d46a58d4d21a632aa293cd190dd635442938555210e200c4008f350fea3e7471f8bc91982320c3e28ced1e8a432c66b47c580c61f140bf84f919ae09e42328f5486ef05b41328167010a0ddc1ea8821191e34942aa908710023e745e48d3890430ddc1ea8167044a486a1bbc16d02ce08946928821033a486c1bb8cf4904305b413281671a4a1bac69c85270aaa19a400280850e3a1c7c17f858713be27844ec88031002136499e91f71e6a3e744c98329188a2f244da8049191e3f0c04447f98c82082a132c005044a1c8438e82651a9235646ad85491bbd099613285291a7109960b3882110021fd47ce8d5312b2348469889051792322c4b18cdd0ff209925e4c55521c1256600285490e421c7434486f91add20ce26884cb099e326441948219aa6155404287210e3a35b42a488210b0e1b7434448218a92059c00287210e3a20846ef8d229043069c0ce882121f60ddc6468c731e9a043463a4905834e0674645826586ee33ca0b3cd5304ca35b400281671add208685d8c7685af1c8438f857505221b4a0b3cd530e02089404287210e3e059c16b8555120a1b44369846509060a444108ce9196e333c83f8061200124162ba8cf51aa60214112870102ce0b5c410cd5304ca018c04288070dcf1f1c79a8c4485af34ac661907f0f723e7416b85751f6633ba16bc7210e3e1b443698465052213e467741678e02089404287210e3e2fe413181670a4614142a282d70da20a4423290bb0dce34ac6428d5519de00bc27c87c71a0a3cd40ef835908063282373cc8f19ea067c709455f99621612003c03f04c62562002c22506de001c31286e7000a157c6a48cdb07c1157e00286e7000e18942af8225010a09941ea8d391042321464585290dbe160440188011e6a3e7471f82a518e6393c63a4821800e34e41128d5d00ae157c04285291fee2082002c6e7000e18942af8225010a354c13280051a56320458e858110023e741528cd512c619cc63e48218c4a021460185808ce746c423284ac800b327c2948625120a258c132855f068e02140028bf91792322c63986df213e41fa002c529010a14142a28f63000a322c6b08cf320123cbc8db40058a52195c36f858110063cd44108d3f209e) (ReplayFast.packedGroup 6 0x42208cad019a32bc6f98d08807f00bc0198441195a46fc08d803f07fe325a01fc033088232b4046402f80661104656809100d20d540198441195a059c000802f00f601a41aa80330882019c1f28cad010a1c7c2948f950f723cd43fa8803007e27b408a82250416189488541158a5200fc0348001010a0454678855700aa1efc82582790d3e361c78241158a5200fc0348001010a052c73285491ac247547828e471cae368468e403f80d200040198441195a021401f81a7033e046c68e8cf11c56391c03b8f8f1ac23c146af85530dbe18ac2c0406780d20d540008033088232b404284d113a600fc08d8d55033e33c486a80771f1e082421d403f80d20d54000814b1a0a34240cf85451cca3392002c62920350006000800506aa00fa002c001000a00fe63f803f010e00cc22084d1239d00160198441195a04540f08005190e046c63c400580d600141058067000a082c6af8033086a032c657420b869e00cc2208cad0e461c840a5854502362e7c2904005806611046568005012334b4046c11b19f900160428551006618ac294808d000a16044018f351fa201ac2208cad00ce46fc08d8c96800b0d3c0198441195a1c840a586dd0122082c37486e51ac235ac11280050ae61742105c34f0e461344265814b1a96353c2a286df1f4e3542046c06b007e02320f0c1150066110465681679aaa046c6824115822a059a0b6cf8f04123af2046c3c30119059e0b385b3069e00cc2208cad010a1c8c390814b190a322463e85250c5a15bc1fe85210a92322c0b681e1211e200c79a835683c332142ab855318ee323403b8f8f2016233c32989e682db1b7c37486eb191a320c7238c7a82cf00cc04285a50c5204546428c7d0a4a15441fe8c7902ce31bc8368fd10f721ef479a880b1006172484780cb18e205b463b820921a905b663e8345028a06743aa8c7b0cd638ac6454167806617e42208cad1be63af208ac03f213900ce034803306aa3572019c03300d300046a040338066351c02bc4291ad100ce6a386550a4a15ec04285a50aa2015c08a803300d233f463c8cfb119e0d140b6811119a21bb438f83bd09022784433903f13ae1fdc3518d0e80d3351c019811500ae154432a86270a4a021438e8c8f02da3cd40b381e1077a01a40d389df1b9e00bc00391c70b8e301c4c341e18caa14940008085029607840d3858510021fd41058d310a9239946f18e8319d1082e042802f238e04746a785491065078668a8d191a420d6c87d8cba82cf351c32a81150066015c647816d010a059a034c6550a4a021417a82ff1a2a001c0348c9a82db154431385a50a4a0214401880f0b0a46dc0d3820b19cd00ce08a80570aa2195431385a50a4a0214019880310023cd43fa880d1a2638ac105816d18fa322c003907f18de0784639420ba03e43520b6ce2b1e6a1954292808502da10846748cf3000e41fc64a8cb703c3077c3c0416d9c56021473881679e6a19a473940338caa149404285810dba389c1a78655010a1c8c26884cb0296059c0b686e91ade3e9c72382d719da46dc019847e82db322c6b591b705ae33ca0b3c6dd1c4e180a08ac0570aa219543138525000202146938cff18fe04540b38f35100646dc2c08ceb0dba0b5c713868a82cf02140038c9d03be106c7e98d3d04c641fc65f41158aa2189c292808505ea0bfc68b81a72092200c79a8007193a01a60ef81751fa5015e0008d41007e01ac1e0403399060ef43f240058e461c749854001822a00041b7872309a21c7c0f080050aca00cc3118037818e10e2019c63f1a25001669c803307fa0ffc0028d55237e3282002c26503c234e401983fd07fe00140008cad06de0214268811b006e35546518cf103be42d46f9819d1fa615246578d1d04c61b9c02b403383c234e40008cad006601a468282251aaa14bc042820b19de059c6f98527194101a60198001195a0dbc042806917ca0f7c01f87ff02d901a60f0803304ca082c0008cad044a00141b784d10c5a33c40cf8c8700d210e2132c00106ee0782019c1e1000232b41568033237e046c650853f04ca32421bbc36f09a210e4132c21319ca00140cf826480670ab40f08005000232b41b784d10ca600dc1bb853f006637cc64a819f00d231ba019cca91922067c0198c708a7f0dbc26891b886ef0dbc2688ca1008a077c36c8438855b18940f08d3900020dbc04284d1055a00dc1bb8d5519de14bc293c7bb000d0dde268836f0002078401b8d3901963f4479a88031a7214a42aa8085196601a42af42ad800232b408d8d1284cb01a463c42258e461c7494841e186de000498c416d8002059e1b784d10871046e391871d0a8a07842fa4069807e1ffa02bc05d100d00de1098438800b34e40008cad068e021439187210e3a1c7c0a58005006e015c29780690a7e04541fe89d313d621bc43589ed06b214843dc854f0b2215942b3858f13d2279c31485b51ace1a5c3aa41158002351a034c057000a000465680850e3a01a42aa89f513c616f482b40699a8a0ff44f140578002351c0008cad010a015c08a89d510e6046c0348d5482371c8c390871d029646fc2a28ca10a42163c2f6411587fe278a02bc005000232b42aa808513c6112482b4005800200146a3403383be3f5a003c0331ba10016666800707fa0ffc02b800480d314fc0348ca280af))) (q (q (ReplayFast.packedGroup 6 0x1494285889680470c7494980228a271d9423443d38a4a142c28987b30fc647fc27983d30c05144e1a082c910fd142e19284e506a313643734027804e0d3c1a884f3088210da27bc44f09e512162378d6e84170c94185820a812314a4048447f804e3e221e9c4410d2d0f0e2729138877b113c1bbc32b0ded0d7670593011d610d5e27283c286a7115c9254289877a443a101c49706ad059e3ae872a82370c041e94037872e0ec46d84027925e046c01b84d70406237a011c027002a008c18e84e1256247042cd4037806e0d4c272816709e1080e01b8353023617e4922931a806f0d4c2728289023600dc2fc834f06a2111c30b88a506561d1442b885b0f361d9421c80b70406237a1a9c03723de23ec01b91ef02362494223835286b70b2498f435385123a941a9803723de046c49284d709e21fcc3b287e91e1e0a24013801d002a0d34011863b06823be41ad82a908fe08840ef888320b2021c2994353806e47bc08d892505120d3c1a8834d06a6138c4a88439016e111c76d8ea5027218ec2478ef9092e100c8c24289806e47bc1a7834d0c7a19041ae8457051224321adc35b229a26020b3c0370bf21f9c786816686bb046c01b863906ba11042fc931b06ed0d768a6860286ab11042fc931a843b0ca47b7411b823600dc1a8834d043a48fc31d8ea485130a246cb421d88aa00da0f0c0811b72142c6df411b86a20d34220923f08820d341a8803706ba16cc2f184df083202748f781e10236260444b8617116223dc19292888237136408d872a83c311041a68351006e16cc2f184df083202748f7884310963c343c981e1113623ec8a792871169078601b85f909ca059e3a283250656185c450411b86160c444434037823600dc38f85c8823724bc0f0811b090a00dc38f816723e624bc0d385c90a4a0d5427b8ef8823700dc242821d0235142e1c88dcc843b1464285821d0be10d561aa896f112e17044914485890a00dc49781a702ce47cc27bc3372519121601b892f0d2e059c24b851f090a13dc3108036833f0c8c19f40378a32144c311819f006d14c69a084f287a700040f6419f833e0f4c2e4845887a7114c1e943e585ba45521e9c92f0882059c24b85f909e61f9c3f687f31e1a1d843b28525125e4914220868b07a613943a2817b05ba23c448088de87a725cc49282ed8b7a18c20cfc92f0882144c28c862303ee059c2fc850b069e007438e82f5060200046a08ce307ca14c422c92450bda0f541e9868b1ac6323c6ae8355034a07b443d8f8f13b5059e2fc892f02ce11040cf852505da14c4301868b11c60c2c376881912651bb66cf89328d1723dc98d89808a63149422084531216243426c8f6f064a23620cfc92f034e1c7c2fc86210b92149447184f7094e25ac48f92af12ed059e1a7835306a210e409c848f0a6224bc1a6819f02ce0f743458ef48d2f0d441a684df01661062298c92f0a32144c0d38623006f0d3c1a88036843b13742f741e1889e1a5a0d3c8e30c56087408d84d5066e07842278531027e04c405b81a70fe6194c3b28341023a044408b8e1c834f069c27189288ca71fb43b680d68a63087438f85c90a6218ac013801d02121af479e87490bf213dc924830b2242244a298c51f09090786013801d043a194c7c4811b09aa18ac24b81e10fda1db42568531066e0d3c1a6813f016e113c92e83df00f6035a10ec337043a490c8f7894911e2046c26a88d50642126c27188f10a4a25bc373c30b1efd1b7e27186d989363dfa34bc447123907860f084f287f30fe4854468b889e112c484466b889e4d6a32ac39f1b65194e37e91f289ef13dc49d462d9efa0cf2315c3370439180e26c84d71245172626f8f1e8b6b177c8a6459b816a16122c7c31b223d162e0aa8e4a86bb13741ae452f8a5e3ae46d6458581e204da2afc7ad2409149e19285268a970c7409b453f846a0cc4981452f9d2a0e7c1d58eb68a4f0c1c8f192248a4b1c742708f1e89ef244c45388e3088e2a047ad447f9db6100c6fa446986164852210c30b24a9106e19291f687cb0e2c1a78d41069a007400a80891a75069e0d384ee87af0cc45c743c3888e13c21e0c0f3021604fc05b80d2877b3db427543778c2e3dbc19588a086bb0d441a6917086b724948a5889a86af0bb447f435586aa24742e3889486ab16f42df888885db00541c5801d01120d341a783be855b0eac6dd4289803a00540444265828e05241764263845e0a220f0c1e109dd0896192833c84170b2419e41e189ca138c220834f06a2254421b8613089e25220d3c49b1251067e253849b129505b6253893682cf007400a808682371c7c78f411587ae191c2d040919fa20e8c84f408d8a0a143c2f840858a56161203bc41523b604da034c3110b7e136439540078a5e001a01fc5a7245217b2017c039209d0006017803f000220741ae8d0080cf1afc246404d88d2338201fc001009a152c7a9402f888200040178d128067111c613402f86ba2072000c033088201a401f90d500ee05b403483551a0a052c034803f1cca15242919031005e0d54000807b0066110465680850c5a33f41fe8e691e6a200c6868067119e0a4468785530dbe1602033c9d309ee47541f286eb1a1e391c67d403f80d20d546ae8d39010a000401780330c5a39a479a8803236e33d2017c03f006600bc69683ff1946) (ReplayFast.packedGroup 6 0x131440080dd08da117208ec06f011e323c08a8ca70002338c69c85370072017c6b7872309a2132c38e83f5082e43940f290db1e6a35744018553219e47543128f251ad904560678d4680df34e40378d5d0756016a037c0551aa643a4028405580aa34e44ea83a900b7023c647405580be016c2bb85691aba01bc02a83b3191e041e0208f9680ab017c02d85770ad201bc67a8055020e323a037cd6f1aba1b9467a849705f60bfc2678ce109220a9c2358283171a043c14d870a80b7125c02f8d6f0002338c267806f1aba14ac02d91ad10021fd408a8ce109223f7c7b28cf4822b017c037805b00a2041c64780551ec633d202ac00119c635bc6ae852b235a200c3bd802d02b6090c40087f50aa6125c02880550232412c66682791fd61c2c16a410780ea40da02dc05f1ade01bc6ae86e50aa6125c02884cf07660eb46478d4700d610a48d5842b071235a46b18cb309223604799880119ea1fd40fe805b02f901be00a87230e4214f42908869094a21d202fc05f13aa40fc67080511c8e354c1a6810f1999017e02882a900be35740bb82d719ea391c6a985730002338c083806f032e0eec6478d131a72045429241078e461c840358fb5191e14f41d48d3880df005402882a900be35740bb8e471aa615cc391872100de323c1d483af1a72351c29e859908aa0da2037c05100be35742b9800119c60bd417f8fe7205e35b466682751349017e81f8ce100a2391c6a9800119c601bc64787a919ea06642ab805f020e0eb41d38d471a7210a48d5842b1ad2358c65985a50c4e07f481c4107a07e3384028806f191e1ea467a805f0002338c0cc806b0a56041c3df817f100609e43bd8e410df635b48e98528820f014481f8ce11c8e354c38e86dd0dd235b4087911b199901be81f8ce100a2391c0898d5280a334940478c8f00de041c0f18d5d00a204746a0903f0c4104760008ce30a560684016839f1f9604744018d530ef6055a028c00119c6078c6ae852b00de041c0288d25011e323c0d08d6f0aa609241358d41073e3f2c0888117100233846668f9d01be419c8d8424983c635bc125870d1aba34940008ce3011e323c0d08cf51d0614643c383ab0ef634e4124829b9fd63332135c1e31ade092c389806f0aee3cec6e492028497078c6ae806f020e023c6478d250002338c1258d412062041c692800119c6323c0d0881519e9092e29581a1005a0e7c7e58b6f055e42ca0f1cd25011e323c0f1811d1aa5078e03781e31ade1bf42d041e380de0144692800119c6023c64781a1005a078c3818d6d21c61de43fa8e8319ea15ac3e041e3802a3494301806f020e023c00087230e420bd417f85c904de2c8458188c304fa09fc67a8ce10ad637242908d410a7a34ea083cd250dba041c2d08d6f0dc617246b641078dba349438e871f1aba1bac5fe85a31ad901be03781071a8215dc0478c8f1a4a044408e8ce11b92354a083c01500de05343918721020e35742b581e30a41041e692808f191e041c31041578b36056a083c5550002338c295808f191e0e7c0378d2503420a6c5fe8fcb023a20046a98f9d0ce501be13c8d250002338c0478c8f034200b417d871f05fe33d414f829d207e350480287870ef6438c08e8d6d1aa6166c241815b206a14ac6ae40519a4a0004671808f191e068401682fb0e3e0bfc028827902ae01bc67a829d020e01d46a090050f0e1dec871811d1ada354c81a859b04d63572037c2fb00dd078e692800119c6023c64781a105ea0bfc29d853d253635b469d824b1341055e17d82ff053e01cc15040519a4a023c647805100e61882028c01500a2006c692872309a2132c67a81e31ade15846a080751b0e39047d38ce11aa6055c38a854704f635748448d388ac333d42b181e31ade34940008ce3011e323c0d0802d0e421c7c08e8d530ac235b487187790fea441c8668ce100da120c65986db03fa15b46b445618e3a1c7c37c85a283c733d40288d250002338c0478c8f034200b413e85610f0e1dec8718d6d0d1601d46a081e31fdd1a2e692808f191e18860888ce083c7078c69d45c98e421c742e446038002338c390871d0486092c6b6870313f1172629d86888b431c8438f90528b370004671871d0486092c6b686f90bed14a68178ccc879300540a687230e420e6c1c78d5d1a7215ac29e8520872b0004671839507360e3c6a38d5d1a720f248d58ca702b2358a1e2c56d0e421c7c40d86db08ca0dd41cd83c51ab9146617d82ff0d2a0a7c7cd434d8002338c1a68d250342065428c45258742351a1a6c0150002338c3918721099e344c0478c8f034a065c6ae8cf520320534801856b19663384290853d1a72147c86b86471aa60d341d48d6f092211ac5f6451f819a351a28ccc8f269e33d223fc00119c6435c0478d5d034a323a0fcc61303f10f762278f80869f0e0c8bf434d8b42159c041859c839b05540e642039b4e36b41cb8da8834f069c16382bf1399069e4cf82cd135905b69298bba804711047bc401d8d3a450200ac92f0a4a238c011816d034e250419284e50406125c1a7801d002a0d3449d930d0616021c1ee84411f01008e01188e2804f113c990402380460b3498f802687a748bc3f9402391c6008c1e9847f12f50f4e0d38940804724dc19284e507a6146418488511efe1ecc3f184f3089e4c3401189328a33)) (q (ReplayFast.packedGroup 6 0x435c28f8cb280b700bc0168d5d00a20004671805f079a15ac67a819700b5017e00a80351a8200b46ae802f00a214f48418d6f069a33340008ce30e461c842678d53091a119c02f89030a4215ac67a8197191e01047cb810f19c1017e6a9802d1aba14f401a8d41073a3ea4647402f805a357401a8d4100a2133c017805f0dfe1c2402a848d1aa6020c1ce838f191e041c69c405f805e00b46ae80351a82014438f84cf00be01bc0308d53073a323c8088a0f0946123424e8c5680c300b46ae8051006a3504017806f0a7a1c7c26790831ade0184670849508de27f2037cd39071a0e3c6a381151aa5017e017802d1aba00d46a08051099e017c2b385a1009a0a4c24783cd00dd017e017802d1aba00d46a08051099e017c246849500c201be13b8d3a80c3417c6478399022a351a02fcd6f00c200bc01a8d4100de017c041cce11ade0bec17f83c919ea0a9c14189b880df0184017802d1aba00d46a08051200633d44fd869f200a1e1c3bd84b11aa60e741ca8c8e80c300b46ae80351a8211940268d6f08ce017e2588d52809b1c8438f85670da100be0168d5d006a3504028871f009a119402a802f19ea39544f08ba513b9015637f87091ade119c6a9402f802a00b46ae80551ad215940268465006a35040008ce30e461c8438f886913c21484291853d1a7200bc3c3900504f21aac36d8d6e80ab00b46ae80351a8217e4689805f1f7501360168d5d006a350402889d7009a35a42ad80550f961e2c02b8cf500c605f4689805f83ee134438f8d0b0c8e10da02bc4cf20061254247870105ad015627c837519ea01848018ce0809b00544eb802d1aba00d46a080510002338c3918721099e15944348fe70a4235b4291853d1a724734666802f0f8e13e467a9003269e125404182d6805f3cd4017402d806a35040008ce30a5601bc6a9839b005a35bc23386e500aa0dc2016c0510002338c0168199034a33d43d48c8e805b015c6b480351a8201bc6a9839b00a21c7c04282d719ea384c282802d0daa09e4149804d0f1100b601a8d4100ae35a40378d53073600046718555099e119424784f91eea017c0168c8e810b0e6c2aa800119c614ac36e86fb0b0e35b440188010ef63e748e99045202e33346708cb301be0a4c0368785021233d423287a92362323a02bc0351a8201bc6a9839b0aaa01440008ce30e421c7c267808519ea15c402b884105221ea437d86db191e35b423281a523623fd43fe408587360004671852b0332018c0428d6f235a3fd4789408580c60004671819907361554295856d1c261b743df817f100209e47ce83c480df016c02880570e020b5c67a8055006a35042aa800119c600b41cf8e130a0a15b46b4805f21a246c202fc00119c61c8c38e87c70f921dec40287f1010a070431286270bde358a02bc055006a35042678d6f011e323c1cf805719c2125423789d680af00d46a0808f191e0e7c0008ce3005a35bc02a85550a5615ec1a381430e3a1c7c02b8cf51bd23f2c36e885f00de09e402f90050f12358c3c3878b0d3a1a643bd8503181216e43f8406f806a35041cf800119c600b42aa852b0e3e01bc08e86a101ba46c47cf8f98823b1e2434e8b7281bb07042bd885f0dba0e7c0008ce3005a1554295834702861c74350869b23621f1c3e4877b0fee20140ad85b9010a090c6b186251e8101be38e871f18121a7c5b8405f8e421c742a0868880af0004671852b006a3504028871f051e0e7c2aa89e1136a1aac34f8ffb236101560008ce3034a016a01ac0510002338c26884cf00be00d402a8d5d033206946898cf5191e16247b28f330aee07d4248847f0875015601a834d199a017c6b780510002338c17a871d05fe15a47f38d6d04ea093402a8d39167622f458d8dfb0a72358c02b8d5304ee1f5a02bc6570a6a1b8481d8b391052164c1038b370b7e1d6202ac015199a00046718d6d049a0bfc17a82750e461c8429e88bd0a4100d602880551aa601bc01a8d5d0ad20f3201ac06f01ba00d46a383b12102323a01ac05100aa354c037800119c614ac02b8ccd006a1dec401877d1016017c6b784291ad2055c207811d194d055e2a9800119c614ac2bd87230e3a46cc42f85831b0218948488d62823b0004671852b07ea10346b181c70b95015e0008ce30a5601bc02a8d5309a2132c1dc85431ee6358c1fa811d194e10740e381590efa202c2e58056823b01bc7b980dd081e351c1d88c8f00d6409a06ec00119c614ac03780551aa6017c6b7805109a2132c06e811d19c2055c01a8ccd0772150c7b9812d0839055e3bc877b0fea200c7ef91d519ea35b40a685471cc900d60008ce3006a1c8438e815b23a6090c6b687071f8d047602a8d5300de017c6b780510002338c6e484810a0a41341dc8d6d199a47547a891d281bb023c647811d19c24b240378f730856103c06e411d80de01546a98dc90a0a10ac40980dd99660324653406f80aa354c02f8d6f00a234e4037808f191e037408a8d5d023a2dac670411d8aa6000467185370072042c66684b50dba161c4018f350ef60d648e580a5025a329a08ad0d71a2503766898d47011e323c0378d3900aa354c02f8d6f18da1c8c38b871d0e3e045465389df13c204744e983fb07fa0fdc6b181e50b3e17d42f990db130e37242a0863b1aba452c6708d6d1ad2213432b91d50e7a) (ReplayFast.packedGroup 6 0x12860cb85d2828308a48f7814086b70c647954141927a0094111814d0026006c0a088f3113e219419584a111b6136c4738087088e0d5c03f8f6f0fda1db406b81fd1b2105060128223028221f44ae84a11242135c1ad83568283088c2b78141094302cc2f184a0828305ec3d68f0f0f563c3418582230c4a07040a085eb1146245c436885d09b24ca48378583078a156432b852d0bfe202480d45eb82f61ecc3f184db06ae24aa2e9c087191d174622393228b97113c35245c98626425a2d8c775212512860a7814b063207ca14cc4d907890a562cb802c84671a7489584a1046506ee14c82950605036e0a5802903760184862818e8017036c02c800a8b4308ec8af459f898e0de478a8139091d166e1108f288b33136433788390f6d162618e87328b0f0044006810886230c447b8872a8b07139419282c91bcd15de14d920284f30b4413c41db8002076a1bac4df06e90076272801c855b0e8c1564569855e42f212cc53504b11476109851c87ef00441fb453f85a214fa17ac5370eb1046e17a811a8ac7175c86e45618002338a0bcc14502f1145638e888e850f0c9c143426b8a2a09aa0bac31502e9155e00b874684f30cb413c41f988aa07e22a5c3232511148e8c091128a3b15c4993435984920d6227cc3070cbd12c6183919a85270cc4149446b862248820bfc2d102fd097e000825e882303149754283847a199a13ec31d1e4617ac05980bb21f6488a128c1b52471054631684ee82671c7494b408b855608bc12840258e3a009418d8f2b0116009418d851b0a2a053c0a58333065e04f409981510c46155c13e81f30b6617ac14188f9113e23b41aec4e522450a0e0458283127a1394891835d09ae246a1aec4e522461582141c08b1166228c44e88ab09ca135c2b1427d86660cbc09d813d02a2022c1ae851b0a2a188c8a684e122f24bcc48c827d05061bec744435d8a361454311851d0da645349798283829a39b471d8eb506ba0a0c44e4151a3820092099c02523820022045c025063613e2012c0250026008405a808b02664a4a045c46b0666004c0108025016a0fa4235813502661c7428d851509f204f431184d32146104439b40258e3a12c426e83e92292009420c8453063a146c28a8013029e006c0a884f906060ccc09e82270c46022c2bb40258a1a004c7a984b109ba418c8bc84dd0e3a0fa4269850d0026053c012851d02a21cbc181846306d604f422e44b18962088c199846a8963004c00d808709c2152c0a6814b0a4611ac18f8337027a254c220858309624b9c8eb80c91b1a36240ca856910ee1c148bc458390ea2194430886d11020c2426b932e8ad3006c807856887370de41cd4577829a052c1ae92e910c515ce04392e88adf0c9419188b28ad30b6443b456188d60cbc2b088d08ac7113c2b0c4f10fe6156e3b28f088aaf110480e8447089e246a2aad2cb0e91154e13a870704d914f6155852986161dbc39445259e624492291c32f08d514861b780f308e5147e26c84ee8a3313943a2450389b220b227cc71f066e3caa236c4e10a9509f623688b7057e231a13dc4f904f609f4719427b850609ec73144f99d0e09ec71c44c58e8a18a427844b1829a052c6ed8d71032e375a251c5ed03e50cee425884f0f261d940a982e506751276449914b12351236155834084c71aac1314485866622b223fc84f0eca4b8a236c2af056a22e2235c71d063a3caa1e4c3c90681045e2e6874f05de0be479b84c90b6104360868d851c7a045c70d410d821a35fc0888e24821b04340858da888cf035c3b884f0842f086c10b81e288bb0de48e844179efa4b8a207c44b09e5103624d84ee87f7118407e849087ef007c00c8014879b1b24362805a87933df427743c58616443419f43bb86f2123a1dcc6bb0cf6079c3a443ab864a4b8a060c1b5015203048ac439f8ec603621cec4e1229a45e41ca898a83cf187430c805a83b7076c0f3830284f709fc13d8e6a84fb38e413e8e2e87373ef47ee439586364a642dd8f370baa016a1c7c56d1e6e169c02f43898b4e15bc02d437586c202c420c42718dae425c3684047808e10541b685470e71005600a827086e3005499c4369802a47821acc01525b10d3600a928485ff00546f642d7802a3ff2150c0150eed0a7e00a85d2853700545744293802a1d2a148c015257909e600a8bae84ef005430d426b802a2332125c0150e59092600a921c840f00546e941f5802a1d420f1c015208d071e00a90a4834300548f2417f802a4a9a0bec0150d95059e00a920882b300548d74157802a174208ec0152419045600a860a820f005436040dd802a465a042c0152339020e00a919080df00548d24063802a463a030c0151f71017e00a8f7680b700542904029802a00a202bc4d909ca059a02acf93014d01460288055145216f451840558b8e16fc5964051966228d42e08b4c809b00f409b40359f460cea017d2a10f5900b60008ce300a200d46a0802d1aba00bc1a68ccd00b634e429b805f1aa60e3c90887b91f3a015c67a806309f23c4c2328055009a35ba02bc051006a35040168d5d005e017c6a9834d199a0004671805b1a7214dc1c792110f723e740308c8f2006015c3d48ce1090a2fb2030c2a90002338c0cb901519ea35bc0bb82d680bf00bc0168d5d00a20004671808f191e065c67a8d132032))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd261bc83e908a610da1a3cf0d0689005600a892c85d3114c1f4845d09a60dd423081f485c7139c93c429f81ba04fa0d6c0dd040d025623f92ce802b00541a382e9012a24e41a484a511fa06b42a184e906f2114c77441ad894a0d241a588e111fa139438d8325053e24c422783dd09e20b8c0d6434586f21d143a185f90d2a178a14fc345068e16d4042804706fe3b5204ac93f002a0ba404a8938835b06b43f440b5863a186c8c1841508d9025604a834a816302ac0588028812b138438e829f22f2453435c83950cf61a0424e83b909a6118c00f801101c602d4236406d89be0fa4229845d06ea492c036802903ce025483b434b894e24d2188c5bf06210ba6174893f002a129c49a88e1002a126c49382e9069647bc498840506160cdc38f84d90d761d242fc88190b0616cc445862d12210d2e49f844f0bdd0ba617480150693126c49342e9802a125c25284a705d2136427284f10fe61d942e942e98882113c47e89351262111c2cb891107d20de492582e7a58a0f6c1af8248802b00542fd892d08e6238426c834b06921c6c27290a905c613bc3f48f0f0e521fcc3b282e723ee140427f84fb05d21dfc234882b0ced11ce00a8927127217ec49688e108e647ac314461b80963fac89a858888e7139423980470c3518a64458309064a139419f87ab0f663c343f1874509e617e4220844b25ae23f2313c38522fd105620a85888c3343ac24a45fb802a18a431386190bf6257a30cc0150c52189c30c89750cc625e230cc0150c52189c30c897f11ea0b3401391ef12d9189e31988e5129e189c4a1464b86420542319c93f11c224d449682cd09b2009c31987ad0f5e1ecc787875f0fc64b3c27985b3088224c47ed86130d2a19242bd86f28c670c2c33c833d063e1d34366929511a518a600a8619127e18a447a88e911ca18cc8b988ee8c671aec3a485f9066e1c7c22785310b6616f42df88dd0c5a2212314c62912be253435d917312da13dc3f387f30f321d943a485f9208222bc3a080b723f63c2446b462d816602ec18c84df07d24b4c94f84d3083e49740f984610096040c0304629925a18ac313c62723de251a313c4f70fd21fcc787876500d23d6c44692691151188623080fd01da41f230cc663127d150e496847389ae244200ac92d08e60054470452589b214943db401581e603e430c854309b223244888939065e0c743108935002a16d44984015804e0aa415f813f018a02fc45f83350d060052310c2cd004e4a4c498461b868a0d2c1a48d371a6a42a22a1c4e311920cbc17488bf09c60d2c1a384ef0fce1fcc3ed876513ca1a542a1461989c60d2c1a384d709de1f9c3f987db0eca279434a88e111920ba419788bf0a8748c486c42e9860e0afc1a5834902a20b9c17490a888e724b41a3834b09c611cc3ee87eb09e613bc26c84d7122224e418e9293089e24c2023c31d09c2011c236804b23b60db42a185888c171c1c39a46038d2a47ca2fdc66312c916c62d89316880b0d141a4830b09b610122fac69509f303e427c45ef866e4a5449845ed846a0642202c5bd080a45522f5c3f107b60f8c02080dc8bc7408c92545d382f62382093c07f0586049a2bfc12d25ee03c22bbc1e3027d15ce25393208adf13cc3b8918a806b0c9438d81b1061200d229bc1b505e208ec0f6859b008a00a2299cbe91845146e7ea81a6859f055c0f841ad86920d2c3a941ab897212dc34e847083030abc15a8b1480731ed461f40218072008202cc57f00fe0b3c8948633024a035c0d681ab0dea1bcc2d285fb00b214d40c0451589ae0d5a0cdcda3033639b2286cc0517fe46845d144c58f661f8c3d58f0d064a139426c84c5053112862d39100893b15042d4805a8027004c2bb438980260e220f3c01303cd0f3600983cc871f004c1c7439580260e521cec01307390ee600983b886e3004c1b8435980260d6217fc01305fd1216009864a8543004c150435b8026145214fc013053d0a6e009829a8527004c149429180260a4213cc01304f109de00982768497004c125424980260922103c013040d07d600981f483c7004c0f141a1802606820bfc01302fd05f6009817c82cf004c0b341578026055a08ec013023904560098114820f004c08340dd80260372042c0130109020e009808280df004c03740638026018a0a6c0130ff5017e009805e80b7004c02d4029802600a20a5c1db02d500868ec85370f85006e8098734802721c4010814d0026006c0a585728233043c08c8d82860b135c16bc3072645065e2538f7e832b190c8a6414f8a6639bc72981971b5d05060ca8e76804b3b1c73781991ca500860a080210c2e05340a78333172100860a081f7004a0024010887d0ade25f4182848505ad0c160a6801300360d6a16bc8f31e560c140a6814f09ca0c9419f87ab018e3c348a3821e804305041998021029a004c00d886505ae3cac1adc561094233d216bc31904550086185800909b20504012814d0026006c199856f00420d6c043856119ea323c0cb88810bc621e2010c3330a361434009814f003600842f7849d02f6174c4b8889911220b5a24ec30b09b21eb478792cf093a16fc44c85e3889e4c8a24ec7ad1e1e1eac786830b09b212744b884e5064a4c8c3a284410bf2031c80e45d3868205ec15f88c48b070c2c26c844f0b7e20622b7cf3d0281) (ReplayFast.packedGroup 6 0x25493c86710cda17ea1abc325082e0d5a2a5c51517550c6e255831a8a03135c60a44a986161742142c173050911fe30a8f6a8637115c1a2430583ea040c172c0dd00c217ba038c07100510a065ad8b0d1f9a0a0211bcb0b16262c5c11b8a9484a31a7c41d910e848b006400680f081c317e4298401f803e038487b41db8542286c0db813280cb19fc031824915ca4b6c1bd8fe900ca10dc23683f10541037e23f8214802b30cc03e80150b6a076c5dc824501be094428a8c0a84a30c943f9876510a20d041668a7c81bf076c5dc8245002a01f406f84471815037e8a685b325620b9419292b109ca094427887f30eca0c143f487cf229a16cc8bc84e10e3a480c06f8e31108d0c169718b2884a3135c60540dfa40602142c692b122f20274236917701be03c42c3803d030a48d4128898885cb0b94128854b15a50b965308305145909460528c0a848b01f43318c3a83b701f48e0801480eb02bc01440158012140461a807d002a2ee431681db048a138438e920307d2031c26980e7108e16242d98c3b09ca0c9440b85f9250610ec03a8453215d0916536861b10a21eac7868c3b07862b4a0edc24503b629ec62d85e31831076e0ed81cf1815076e5308a7f0a2a1fcc3b28341059226220e7c309089e135c05285c103b6482c25e84090faa1d943cb81ce83b70c243f487f30f221d940e7c10905ca2142084c0a50b82073a00ac00900fa076c13e866f0c660054084864d04a2196418384fb18ba306c26b932284a31c7478e8250821313842be810900270c6c19981b50c521c7406080c72406004c0dd80af043e011c236827700920acc34085e70a99042631981b5066604cc270871d018e480c0728109159643f412080730b12199410a821f09a6079421282d30952256a2bec333036a0c6c38e932d150a179c2ea805b066606d4063920304ee15f42e940158c6607dc38e8bc5175a2f2c8c484d709e21fb43f5876d0f1a1d843ba875f0ce62f1c4cb8015138d19ce26b84f10fd61dd43398b0f240603cc4e3925300fe0b0c0924673866606d40bf8b5d043a17e40639203043e01cc2e9466fa4d2076a32fc5e70baa016a0edc0090452076c2ccca030ecd076e316859900fa18cc270831b0cbe19cc337832f05a208d434181db2659197e30d807d0cbe2b8c33c8a9d060e4c8c26b91eb159119e63418f23159214543f9876506820b244ca465f80fa19e48f5865e8cf301f4270932d0b660d7461d41db83b609ba2ccc07d0cc61662337c61b0c66316c59f84e5060e3e0426b91eb1831197e32f866f25c5197e5a1865f165119ce62d8b8b1e121ecc8f587e30a2a3062337c7ab1e1a0f0c61d465f89ae0dda2ccc59909ae47ac5d6465989f62d02326cbc509f63162319d1eb048909461288a03004d18b6331807c8c370c9430d45fb8c0217fc2fd901a8c0b13642788f312295160e30288110b0513de33b882509ed18a63908f5e8bf7202c2c145c586263c5a02cc0cf191d005600a8058801700540054583802a1e722a8c0150fb113de00a87a6889300543aa43c5802a1d5a188c1b70535094616682b5171908de2fe85bd089220fc31882e105ba3c420a9c1b108d5052633e8685049104a604092b280fb30cc61c8bb902a608dc223812900f904ae110825082534a1c605407d862247bc1e284f70f561eb43d887911e1e1db4569801509be136496785b323d202742e285b920de3c341858719064606c40e48143187613943a28743032e17e43008657029245f43d38129025602dc3f0916701a201f435744f79eb605ec57143c58382112c2238441061613645648c1d17c60c8c7ad84e505321eac0cb85b31e1a306c3a285970bf205e6111864c80fb01f40bc4311a3de0c447598a6c8623005422384d91592307448a83231eb6139492782990f5614b478687450e8618042ff80050cae202211bd1ef061613649918c3a82b70cbc09f85fb0536134418092dc82a7140461c8bb9078a136499280a118b648dc60c8231046d028627d84d926860c442c180690b7e0b9416482bf109621343c987610fc6054c4a2863509ee0284295815b0aa21294413423789f613649928c3509b24d0c2c18323064217e411b8ae289530b2415f89a6878b2ee461c83c5095218a418584d90c5918a6934823114c112a618584d91e7a18a418591550772213c3b28341059227f21e2c3c5095118b631483b9187512a661a8ad306463d6c14c87b30b661f8c27b84a514da302c05984df24762fb21e2c30b09b212a41e28629a646316a1e2c4d90b7a0ee41e2861b86462b8a254cc35061613642de84fb10320f142fc8323064208de3a48ae10d7a2aaa10dc5f91f11085e11081b506320ccc2548a8503aa045410d821701da49b411b84cf22a50fde19a8315046a0b4489b8fc307ee0a840f188308c0f129498b45fb8536062c2f7c3f125b9178e26b93248ba749b478e81088b332f2c55c83bd178915ce25382c70b3109c65428270848b113c2238c1882930054786832b03621e943a287430392052432c8601048a49322a1cec51b5e42ec7614501889e30d227fc1570a6d13d619284f5227113ee166857288ff039423f44c5898a3d6a274c30b09b24c8a273c3231f0111fe039810888e7165c796441582ae0d642c98648880b19a438843b9898a05ea1a5c6bf0d6a016a08bc607022d)) (q (ReplayFast.packedGroup 6 0x182c22c866b0b66179c2ea834b087a45e41ca8ec31c863b6c77e8703070609fc27e8ef71dd220d41c887c9054910f624b84f30fe61d940828139090210f42fc853117b20b3c1a0414f89c2053c1ca835387061afc249414f808e470427080fd020604e41a98417072a053c1c186bf08b2164425443fb894a2fda1c9c4fb1899042e085808f1b8d0dfe1998576859f0ad415f8b06852f13cc3b880d8829f45342ea85e722f213842c7839506960fec0a78493070e0dfc1a9866b082e07ee77a8e430226371a0a7c5d50e3a0414081813b027243f41a98853015e105c4a9405f80be137c05980bb23d60fa4759829724060ac40a7846103f6134c016834906f24bb4311414f892e0fa40788f59007a01247e0841f0882114c2d985e90bae13cc01684b50fd21fb426990ed06963c3c3b0845f0d22016c167857b0e1215ac0a7933b138a4b3c31a8a0886bb3aec6d783931d7d0b3e38682a903c23c2c286835d004e2aca158c3e90562118426983bb00590ac616783e903ea3d6401e80491f82107c229842b0bd2175c0168493077e0d2c24285670d9e15d416a82b1246a44f476242cf87d2117401684d308be11847ac841f0bd2175c02d8383250615b4249429787d203f409c80f11eb2117401e8fc1083e00b422084230bd211f42699283077e117c2fc82771e163dbc26c8bf4841b371c1068e1483f716b42b141c5820604e406e81a780c241c202fc4e50e36017c25d84d7262637bc5938325060e0afc97192790f5617e40d380f3020a04ec09c8b75045e12c43d28171035e07ec10f8ac6834f13949018ac709ea47046074095899a492a02fc1c1034e017c0e28105027604e414b80950a962adc3f387eb1e1a1dd41e18bbd010e02bc272832b0e8a17e408280f306364cdc16780eb082a1204169808f0aba20f2043c10301fa01840434415863210fc95283f1026e0d5605780dc859f0b3c090429781fa04142728319036a094c04380af05a6080434a9267052e17e42a58f6d0e7d0806100848106f20e0c38787130a76167214bc1b524ce0a5c2fc8cb3194e032c98d420184020c0c12090fd0a121444962870d09561672100c4cf17f600b20e2c05f0382480c0e291fb027e025418f8ab7053a0de479d808f05a6271403f8c1716b5071690181a709ca02dc0e2854b156e1f9c3f6832b1e1a1db41e18bbd0636080406b82cf80fe02044e1423fa5520a9a0e2c1a700be071409e92030382025411f82290d8602bc18c82cf092e124481584c708be0e0c86a813702ae0a9c0249226859f0c9427284ef0a163dfc3f983070eca09f691589ae847f0704901805f012a0c940d381c5027a08fc13e8379085619ac752427d8d8640ac24a84970956133413e423f8d8602bc9018319047e0e0c86a82a705fa08f4167423f8d8602bc00884e5063240ac24a8497098e13bc09b87f30afe1d9417e92310321071690184e5038207d423081c50a962adc3f3832b1e1a1d143a183c30bf21a541fd849509560e0c218842b005a134c09880e9047e10545de42018896485a0e2c4610c3602541bc8431047600b4269813101d1021e07e831901ba03c405481370992026a02fc1a706321c7427080472382017c08280fd020604ec09c8353015e105c23680492446179c2ea80870452254c2118459040212ac0e2408789c206d409992992209017e8e092030452017c09f82f7063e0a741bc808708b2023c0578952853b139414e854b0fce3c343a285e30e85021e1c2837906a6021c22c846112a604b4074429d8c36318c1aa8fbc80bf4704901822909c20c6402f845f08c207d4057846d0afe012417e81b92446179c1a5805b07060a74249832506560ca430581911549017e38e84d30c320fbc02f42018c46016c9628201087912a681183e124e10a7635f838320aa0a7220bc0af073700f4236435381e200a4054846c853b1afc1c18493092e12ac13ece8f08b246d211bc1b903e5069e1cd854b1c421f9c3f48f0d1e1e069c13e810523f602dc16d9203156e0cac1e1933d1d1e08dc34a85f90546435424a9195050313341a94237846e2f5c3db8bd484fb388416a8281095214f20d3c39b1c4245e413e829d23f616bc0d3851b082d069e00681a6853b0b6c8bc918704fa138438e813d027203140c781a703ea118487584950b5e08ec14e41a7a2f2461c0c782db09c202bc236900f0092163c0a78229034e3a2228dc46101fa17bc1fd441781e2185423685f901523a3c18f829e873713940e083250736189c04a81050a360d043d587b31e1a1f8c994874523fe13c434a85f9092e110497e81d12495025619284e5082e0c1c1ee80948c5b117c33346278736146c16d84e10b1e074a30dc48f092a125c34a841a8c2b03c423680a900520374313439b89ca146c1a087ab0f663c343f1932923fe13c434a849725fa1104063839a84fb06d419991790c2a04cc87e80fd240504ae095827c80eb02a403a4615863206d4196862922f245342f3868e8bf7129c62645ef9fda12522f1c6950bf245fa2e8d26f0afa1afc307834e8afb055c1ac8593266115662ac830b20de4b3c1ee8657105d0a0616a8b150bee0a0229ecbdb1bde46345b244a984861c942fb8281177d105e6f78b3b09522c9a1abcf5b1e122c1202fc6bf00bd0256183832509ca37bc1ab890f16ea2b1c60982ab0a7a) (ReplayFast.packedGroup 6 0x15b40fd860902920bf413a814d009e01ec0a78447182a125434a861b267a2ad20a7c65309e5052618c8a8524820d62087c15f063204dc26383bb029e059201fc62101fa0c6409b846d23f604fc17b82f922b2043c25a8fed1e2a4a9422b803f0b89043e18c8137098e11b42478491070a168c17f815f04e903f618c8137099611b410b837f1e3a057c07e92228193019c01180590c4203bc1bf810f096a07d47f6820723f60be418f9159054205246f7829d182a111c06483d5082241cc0c69131069d032670a8df50192371c1ec902105b23b0c92f8e751dee06744e041498c420c648bc875b03d607cc2f08228821f016431080ef03ea008c02c806723f604fc17c915905420e14249848f18c6117c40d406780460164310831900ce043c2558149029e07d40af8165811e013a0a7c3192306148a0a4c4ab027e0ccc02683650291043e18c8067026e131c02c80230c42123c248816503ea0de4215815f029e0bf40f982910cd6043a0b2c319026e131c248848f099204fc17b82f90136053c1c282fe829f0c640af8c210df609d2033c0590c4203bc0fa806709563dcc011805902931744047820c80cf016431080ef03ea019a085c0011e85019e01180590c4203bc1bf92b1063204fc17c804d06da019c17f85d1070a123c631803f1e2d019e04d81d107e60d2a026c2f902c2490411481ea8047016431083190272017c011848100ce12d402681370992042c0af8f1501130f541e3804e80cf008c240805f0272016431083190956019c09b84c90216057c20a843908b205243208639222900ae77382ad0caa3b42011c05f027204ec081810500b2188418c80890046019c09b84c90216057c01581b5042e07cc07ec6b1233100ae02c86210272017c18c8067026e1324085815f0056040c09d80890046090c0e080fd0bf637dc70b8e5b0126032c0648ef51b963aac0208edf05ea1df43b480a708063bfc32281ec81fb017c03380590c42040c09d81390112008c6f7810501fa38840868df71c2e053c0648379269903f602c86210272017c18c8067026e1324085815f020604ec0448def064a053c1bc838301fa0bf413a91831eea013a07ec319150a0642033c059009b04e407e402380b21884081813b0272017c0448def020a0c6493780fd026e1324085815f004601340da821714f207cc2fc82770b661a140b2853905521c2c245843908822f0c1a087ad0f623c3c3b092cf0c6231a2026c6210272017c18c81370992042c0af84c724de04ec0ea841500ce07ec0a4857d009a148a0fdc623007e08da011c31900b2017c3108103027604e404480fd026e1324085815f24de37bc08284e503f606d453c81f30bf209dc34285390e161a54245873f0872008c42c41fb80b2188409c805f063204dc264810b1bde04ec08281d5029e0c9408641d582be0c6409b84cb099249bc1bc838303220bf413a868506d106460af831903aa07cc0fd8157007e10ea0a7c31900be04dc2648415087217e42208f6e821b0cac896410b82060374030809a81fb03bc085408988da03bc8bc806104ba04ca02fc0a906a9016602f808909be02cc05d91eb1786053c07e9203021a12d422982e91f82351c65383cf00b104361f48497095600b4269845f08c211ec7ac917b1f8217a42eb844100b61a4427987f30eca04349188a632059053e04480bb0166137c15880fd811202ec059805f020a03f409c81c5178600f41c8408980be02245e185fb029e0e4c2238b3302c70afc1a0414f8f661f8c27984471829042e08180fd05c9022602f8319029e2f0c0448497095600b424284f30fe61d940b19203021a1b0c8fd817703ea02bc0c88137098e12542158e290216390a0c8d1fb095600b4361817703ea02bc0629203063204c4024861908be48c40c882a305fa07cc7a4896124e507ee322845882ef118411d86190262457a0b1c319020a03f409d8483021a06d412982d30401043655892e306ae2a8a044c05f17860c640b18089015e05dc086848503f604dc263848f0856043e77a8e29021e390a0fdcf73007a07ec2158394821b0de4086902b059d05de04480af02c6017c5e1831923f60b3c086808f02ed07b601f818682ef47ec1f0410d80220de41dd8493098e05dc15281368113058c02f814f17860c640448135025a02a413f802d087a47ec09f82f705f20b3c8af8029070a124c24792c702ee318c22c86410c7207b4864810c887b07d423090eb091d09fe90183790776124c81592c508c21afc0fa82cf258e318c0bb84570c46141c348810d85a61c52044c16300be2f0c18c819b233e0eec2478385011210f4098848505a609fc215810c890b112c2238bea887b00b487583e185a609fe16783fb1079066e26384610b09058e13f808f063204e404380af07c204dc263827f020a017c106825303364b1420a8f1500ce055c1ac864102c607ba0cdc319015e04dc81f8f3b090a10f432382d30cc2066c4fb4485a0d2254c31f843d85a61c4a1f0c27f0272021c057810500be2f0c8328390872b0efc5fb439185a60b3c330420d88b219ac106427f8272021c057813b01fa041418c8379009a4b14120928104fe0a9409b8415098e132c0338f90854b3d6401e83e084ff16442ca805a809b0de422b859f009a4a8a0a7c6dd00be0c6423284e12382011c0a784ab229a))) (q (q (ReplayFast.packedGroup 6 0xe2c1bc8139091210947368e9b046e3ecc09a87c718c237ac79a83cb000e3a4a172c0230c562ac41138d131d4a11641bc84ab258a0b948a69179063a138404686830d0212741ce900d030e134c2d5813d03dd0b962f98eaf05ca135c173c2e7039e48dc9928c6885cf135c173932326360c2c54485fd14410b9e54585bd15210b9617288510f5a3c3c17382e99bde4c92173cc2b00d230c2172ca6514d629a42628a16859f13ec61342b394722d945ac916115490ac61918f5b10a20a72152c4fb185d0a8e26c84d705210a7627d8a8c852313ec616428d97be2b045299161176d05be150846c803f138418e803b1fd207d423688eb07de007a022c16f00920114236403b80760e6a044c4e501121d1213fc67b0d02092a13acfd92645060e0da8182834b06947284185830a3962139c13920a909b63358459096a3bd2096c075025a457a12ec6bf0af107ae05d80b303d509662d385650c6e188a11ec4a7182108ee6fc8e07033237f20c2ce6703323a7a0c1c183060608f40c284fe846f1c7c269421389ae3042106c13903de0a3424a40ff81fe1682100c44708964bf42428b69231a2f9a0f8d0ab03e1067674e8e8d075236620a0c44f185100960128141033a068c7244141828239720fdc0dd092507ae0f58bf903e215140f541ef899e49f418141ed89a2492c016409b805201d404d41e989b2135c56741e788be49f4940805a83bf0d2c146928083b307648fd41d587660e9c6d9407b981201ec1bc84ab2545074e2538bdc838b383c98841ad87b601041f141a7898e48b20cdc44708961214299877f17cd063624b83448303184c1a44177a1e207ba0a7c3e908aa10da0a6c4ab08aa0de42cb82e7069102b67c4833724b901360fa804d015a00a20a4c4df05d1034e7c98258809f3ef424a4023809e18ac011403f87d200fa043c7792395013e0a4804f00464704069849724d2053420991fb00be021c06482d5082e08a443b414d89c21c7c09c843d015e11b4024855523820c6436286c90301034e0a491c123d6034c077c44f088e303a069c04f02921384011871f01a6104c8fd805f010e032416a8417107a11f42418749084a256a069c4f30fda1db40a491eb008e008c02780ef09c21c7c05b80c50272053404e80af025a01d4069843d08c24adc03d8619084e3ffc15983cc829b008c0278149029e11b409c83372382138438f831922ba1b340bb861d0c32053422f80490303197c911414f804604e48f58047066e03bc270871f0632032416a814f0e92186430e925d08be066c02d8ec1082e0acc7ff414fa3820c6436286c9079a197c2c48549244503be2ea90f50b11013e0a48023066e18848f58047029a02bc0af80ef082e013a0a6c305040d03260a780c903222d8a0a4c14923de008a0a4c0231f0e05247108181029e0cdc7c491f30d8a0b3493481e7035a069c19182990b6618840b0818d029906060118f8724d20b640e94033889e00ca0a7c0c90389052601183370292053c0c080c90e9a1b340e2c2cd057e2c0a0c0c14f0292008c01391ef066e1d3436682d50e3e3e24762847b0906104c92e84331d86134c22384df181d0596557846915e5053e0a48023066e18840b2814f24d21d3494a86c51f12079c0c68161059a069c0d6832303020a620d6c2b5172d069e15a8aae829f008c0b2862102920cdc013874d252a1b145c18f890642079c0c68161029e319c8d081818b6605320a7c023066e1d3436292951f12079c0b08621031a05240b2802717060c840a685b30bd246846148447029d059619b915d0d9a47ec0828079842601e20a4c023066e05240b28bbf0e9a1b340c080c9032106062fb818083230b1c57c41819f0e0b547664165977e3f34586414980460cdc31081490e9a4a543668f890bf2056427987ed0ec206040c6816505762d845b282ed16b1063605480af035906065ed8bb305da2f520b2c14900460cdc94a8159029e1d320acc44f088e2ec20a7c0230d8a3e240f3816124d21b3434a8337252a0c6427987eb0ebe1bc4334822905b20bcc0f5414d8632488a0a4c62100460cdc0598335038a081a087d2e5024503f616885ec81930aec0c04089a636043203cc235054d01662f485d700b501360d38028804701643108023016602ec19a81c5011204fc17c907105420e1401180bb00b202cc0448621066a071409f82f920e20a848fd804d06fe032425a808f180201e2064c02301121172026c023016601643108335038a0dfc05d84df063249bc044813f05f2013483882a101920e041c3836b1f6a175c1f5841e8193008c05d8059016602243108335038a04fc17c907105420c641bf804d05f649bc26f83e908ba4a0c269836b2516056404784108113016401183350c4207d2033c6831e4500fe20c91ed0839008e02c86210632008c01f8135025a02a4057802903ea081c8fd82f7063e019c04480c9237e4532044d1fb070a0b643c7865b08be1252033c38500ce37bc14e80890882121425592c681130e14044849301fa077c75592b51c4503f613a86fb04d9022625590f90112174422c40c985b209b2044c13f05ee154c0ef8ea480cf49bc341932d0bce175432f81e906960e1c139860b092500fe01180590c420c6403380c908da04dc6f784c701fa00fc05b813d03ea057c0878497096a3fb404484951c6e) (ReplayFast.packedGroup 6 0x66a04ac00704d20a0400d824b0522008c2208379021a04146f78c1504ea186c2fc8094821b09a4140801b051a092c148800708820adc19e818d09b207a46168c3116fa0434534418d8f661f8c3d58f0d182a13940c691fe851b0c241858a6884e7129497c424b800e47bc077401b85ce001c220801b22f2021433d86810d7e0e0c307824b04e610da0f5c31903d5026e030809a83230aec0c8425186520942050c44f0141052e2a2814a84d30fd4146410b84d2042a131c32904c50c6e011801486030c2419d426b83c609aa0c5c3010315098e07c8262860b0c741ad42e7800e0b9c33542ff80761ffa00dc007051a006c0dfc44b17c101961918321154d006e173831d09c2019401183790e3a45e48a6918721ea1764041835b222e19741f88495037e04ec00d42e786f2001c220802322f2453482e898a856f0b3415a8b7a80cb001c2208064854b136415242b389b20c2c0a842a58616065a148c323064a2b4213ac27518210a060038447175506b625583790b2e4a8c14081ad0ffd01968a685cd0bb213842c79179008e0192146c447000d0a061bc84ab0b2e10e42f581bc84eb129c7474063862e018c39a41df89ae303a0ecc5bd259d071636181de82230c8c173404597ae0714528401f83d22b3c51081cf264a2bbc8f78af6800f04440038045003e13a460a401f8222001c02284e9004648dc53b40078222008c00f8045000e0a7407e8def04ea313a0d1c6052296171c25e87d08223007c0118045051a13945d58053021318145e0405380462922022cf87000d007e00f8109008a008c029832509ca001c07e930f09e21fcc3b292e3264a284a029c663003e01140118ad11446001c052810523f61b0c4aa80b707f64612022c01f0cc604240118045064a139400391fb017e031418d930f09e21fcc3b292e3153e284c18482e4808b13ec57a401f8e3a008c0ec86dd000e0cbc08291fb01fa1b0c00f84e1063a011c30c84cd022202148a685050c1e0e0c2c68353008a10dc30586451c76368c7498e9b1d5a3944744805303463fe2088c955044e116471a8d99240204443058e8083b3008c08481d909ca001c8fd80bf018a0c6c14087b30fc613c427984a704250a0619182cf25c613ec51941d98046198c0848291059e0a943d8876d03b104263318109156a2b0426b84e509e21fb43b68023142a07660ec80068213198c38e8023000e0cbc08291fb003e4c4c023828101fa1b0c4aa933709e61fa43f687910eda042404283830b1a078452289c324322e6a084c2b3056e0bfc186810906ee2e8c0528128821306c40848bd885030c1427080b70e3a0c7c5db84e506563dbc8fa84670bf21a54040861905022e6a18fc4e1016e1c7418f871b09ca0cac7b791f50bf21a5430c8e21008e0d0c22b842b23290d0e22f84cd08b610dc1c184790106350c76b83f91de50c7e0e98e0d14a50c6e18e871d246605bc856914c860b1c748a691790a8217c428b85ab106d076605281d885670acc58c42ff976e0ddc5d842e996c20ddc5b342e78b8e0a62172c4a7059a4cfa167c32310a10ade526837714a50ace1bb8b1285132f541bb8bdc843b0c5c3438732838b1704318410d856e443c1a180ad86122112010c4a709ca0a22003c023000e0084056821d05660294167810d03890b5e25282d70251071639d84d70a2a3dbc3f685f90eda035405b8129038a115c94742d789ae1dac3b687cf0fda4542167c023000e0084056821d056602948f781d30ade2742159c0ad0042001c5d98b59094e47bc5db933509e508765278a39148e129c26b918d23de294a056c00722e600840118a4917861c6c272810d015a2eac26b80a50a2a1f9c3f68f0d0eda0c6c0948ab316ae06c4958914d161216cc10e40ad821a1394524905b09e21f9c3f68f0d0eda0c6c5d580a50c0a04a45d34021804600840568ab1054621443d987e309e617ec99284fb04250a8e14882a30a2a1fcc3b284fb1e1228fa151c4fb14cd0a76151829d264a0a9491b84fb18d50a7614e84e9052313ec54740ada3de001a03dd17318622a445cc8309014a0ad419c87b10eda0364094807a8043001c8b98ab1004600848b980ad09ae083499282d7046f4ac4515420d89ae29dc18480a510a23e043d684bd0f9e10242d9914c815b45cc60a84e5015a21443d587b31e1a1f8c18d84f3032712945f040ad89ca28ec78487ab0f663c343f1831b14aa13ca010c00722e6008c05684d70042145427493250fe6156c5204021a2e62ac426b8193061248dc05288511f022bdc5cc87ab0f5a1ec425e84bf098206c43c887cf0eda101c3d281c9243204a41178020832745cc09ac02314ed02b60118c1509d20ba45344007804604d40c981350046001c113905b05663a94056828d021a47d47b7869f157a17f45ea40ada3e602b42418e211d5504d6011820d02690876117830d0985083638e82271d4a11648a69179063a13841bc808d0d0619ec1ce849d094216ac475813d041a0c0a09ac023000e18ac113905b05663a94146821d08b204348fa85f906f212ac34a9023092604e40c340078046089c1728007026a064e38e82271d4a11648a6917906f215042f884a121ea02fc0628139027a0a8400f92c0826b17cc1518eaf05ce0b3c15283b90521001e3318023044e17cc7528eaf08b202b48f98f890326)) (q (ReplayFast.packedGroup 6 0x31c9018a8500e617e413b8f6f05ba24042dd8b6480e706d410f8a7900e613442e940e186320b4411a8c2124fe0cbc94081071eba436403980fb00ea018491981330002128a060c007002a462424d84d700ba022428a87e71e1a44443f48f0f088e046c5b08af905d249ac5528b65036a0ccc0639203018204cc2c380e5005243f40398589043e16cc070411b800e462402e808902362adc009805d000e4624044811b156e14543f48f0f0242272c4cf926b139d04860da80070112005424d832f0a2a1fac3ba8447063201fc063920301e6040407d8121024a01d407582c3026e2c4c58b84cb0b7a06ec8c985308237135c08ac3bd1779022600380150a2a1f9c786911116b6022418c82d1046a308493f832f2502041c858810101f6018491984d10272026a044c007002a14543f38f0d2222470424d811516ca2be4129851509ae1f9c7868447154a02240c989b2822b0c64197811b036a088403b86290bba055c08a877282372adc5868007002a135c22391c102362f020c1c78301e1046e24d832b1d1e064c4e24077844206d419783190b36046c054818306060854061853680bb0c640e08007002a126c22385150fce1fa47868f0f03fa064412181a309c245e48a680770cfe4bc432f84af04da3b7c72d854f07160bd43bc837b1f3a3bac1b980f700ba391409c8e168347005488884d70936068c1008b6100422d941f291f684033c742578d5283470894106419183fa001c00a85150fce3c3488887eb0ebe111c24d84d7034645e48a686690bce08040c881b50e3a0c641978629106d080624d82010419068e0fe8007002a14543f38f0d0fd23c3c10b912b05ba111c0038015093646240d189cb1202273a10bcbd5162a49ac5ed420d85122af20fec00703fa14543f38f0d042e005424d84af041a08967a78ab6841b111c77a89cd00fe4aec6e541fd83fa08348bc419180422d8c0c886f0841b19a42f080070632005410681b50442259a106c5150fd61d7c3f38f0d09362efc100c69d1e9e1bc41638a9483fb14543f38f0d04a6001c00a81fd162a3d3c54a41fd800e00545df8f4f0a4a2afa0d1c1a300fe0b6c2a141f794221fbc4c741d385720a120dfc0f900f506a635587de832713bc3f48f0f061e1ca427587eb0eea1fb43c6807f024e0b0c233824d03fa06a209aca1d22962bba084c2d10d0649fc7e2810705364362010d2630d3a2d8a003c007026a44740108109026a008c13a819303ee45e49588669021e035419e87ad0f3e043c5ba8a5f164e08bc127815513c5064e010810904ea07dc011828d032637bc0df84e503a506fe1ee8c0e832700840118109051a09d40fb80071bde480c84280f303263dfc2728b7f056a06fa0fbc32506422dfa0e7c2c9057e268a06ac2bf01a904d60038f3d026a0c74270871d0042042413a82b7000e0ccc01181cf22f245342a085f10a2e1ab42d488eb0482095c11e8ec508fa480a0e7c021021209d415b8023000e073c2539203210a03cc0df81f705be0c241288a3a83ef08943d58f0d1b39073e010810904ea0adc0039203210a03cc13985b117cd066e893821e826b001c79e8021004604241468275056e001c90180f3026a066c84281cf03a730c453580a11855073e25383250efe0504172419b894e0a340cd81bf8b622faa0cdc4a7064a1dfc5f482e4826b00840848023051a09d40038c2d16f6299c61784d901420c842728f8104024214613410f86120c1c514410980422eaa06ac2b515f901ee03f82b90249014e24584810e1500860038f3d088e014c010807b026a073c624407b80a6135c272832509e21fcc3b2885104ea014c26b84e509e21fcc3b28023000e0a8c784802309ca13c43f9876508ca07dc98d932b0fd23c3c36e807b09c20eac48c8a2480f70c942728f0901a900860298023000e008403d8275021202948a6820d0b660c8416b8268821304d403dc02100a6008c26b85150fe61d941d59325046e09d426b8053264a008c151402180a6008c00392f50042042491b829d17320c8403d41098042001c011805325ea135c5488a43061611a412587b30fc64b4452e84f28043014c26b932500a614543f987650fd61dd43f48f0f09ae4cac98d832509ca001c01192f503ee119401086dd24064b4407980d5056a11a43038a5a81ab1564520402184960c2c52080211519014e2238bc30212014c05284d70a2a1fa43f687cf0eda1d8490c80d51395042622384d7000e043c0848085229a18442d9805303361fa427884e5037d066e26b87cf014a10241f38187818e0e0c21f410980a6066c2728108821f09d4011800709ae061c1408b6717ba074c15d84f30fd61dd40878bdd16ce0aec0e984f30fd61dd43f6876d014a0ccc1e09317210a2ea2140c27509ae2efc0108b5a83372f7c052819a84eb4bd40034269a10a2dca0cbc4e5064a065a125c24b151e290c19082e48497139419284f105ca1fcc5468513147d061e5298a4f004228e206ac5c10812035431883e7016e17e40c341e9865a3eba046c4e1229a023403141bf88fe2f0a0d6cb51229628ca0d1c2c30d2502661088f070131066e26b81a2831b2bcc8a58a1e821b129c56c40ff8ae248f2077c10501fe081a04ac4a51585006e2528bf0800f001c13481bf0036001c22081ad01dd006e14082690496006c003809504e6) (ReplayFast.packedGroup 6 0x138c29282a506462a62046cc2d1eb62b32044cb0b176614945da40838936038427984d9028101e616382cd161501a608b8f8923e61834363817d01060872031cbb100d2291a030c2d1046a01e42e481b924fe19f41494051894e0b341e4400d801a003c60a400d801a003c003801516ea007624d84e506521aac08d84b923ed003600e80c10e3a138418e800d00a201840444051803a003c057849b00a2018c0e7802680c70c9424d84e5165a0c1c15f81df02a1003605780c1001e007418e84e10e3a45348bc8669065e043c11a92330b5602340318853001a07740c5904308da076c0c492aa821f126c0878121026a0b34013413580ee2cba090cc270a4e2cb2087c49b17662c2c34e82c702b21aca07fc7db25ca11d2060cdef003a001c03e800f01c21fcc3b280c1176a48ac4f540c1801e126c06083b900a103062728bb1084230a200ec01d0a0203fa00ec0c101fe12dc26a800f000e005400e8919010a470459380472626043c1d582bf24f21ecc2fc87e323f211042258be115ca0bfc96d401d800e003c07f80c1002a126c1098047095e4c4c166801d064a215442c82330fba1f8c2bd81ab22320dbc1cb844107b62f8208dd11101f206a203dc25500f503fe003800f01fe307406080e10fe61d945db816316664ac48fe8c2e81ff0304007805101fe4ac4057849b08361a7460840ff80a20c94272800f2382043c36c80ae8183003c60a8051001e001c00a849b0a16304a057c007002901460078baa803f4ab400f40338936142a00fc3170d0647c416882350fa5004e189832f05a208d489b8fc504de4a0493f810b020e0302007c4d7000e03fc0098f3d0026003c01980af000e47bc331801509ae03843f48f0f0fce1e6424d84e306823c2415f811b0242111400f832309ce0b840288133859e2902028c6bd0e9217e42988051228a0f5a090c135059e2a2208dc1d91eb604d2057c4d7000e02bc07fc7b30fc6038400a40af800e004c007803323de005405786630936138c26b84ef0fd23c3c07f8109a4563c244df40af8cc649a424d84e309ae13bc3f48f0f01fe02bc0728b3a815f0afc9718323004e02ba07fd26909ae07647ad8ad681cb1af429f83d701fe1d22070c4e3081900ce009866309ae001c0078013002a126c27184ef0fe61d943f48f0f01c2039479e8341059a00cc158818c81cb47bc00940e1801e004c26b8007002a126c27184ef0fe61d9493491ef23fa1c7c07080e502c9038691580e081cb2bb4915802701ca0afc54f40e19eb62832057d26915dd01e62e482d100ba0bca022c32325c5003e00984d7000e111c007801509c6126c27687e90fda3c3c3b0866323de111c03c914b0436011203cca51149a086c176400f8026198c03c400d801e0034057816e80f30c6c00991ef1f1217e45e084d70936111c27184ed0fda1d841768bbc80e70c9c0e9405d8e3e0c4c91981b7066208d4940816102be05f414d874900f2104a009c07300ba001c00a844723f21fcc3b2922b0936138c00980e106820b340fb92b1141d01ce02e8007002601cc00a844723f21fcc3b28341056a2e1a039c05d000e005422391f90fe61d9491587e91e1e126c009810900e605fc100407389ae26c40398077857e009a039ca0b00ee01cc2d992cf1421042602e8007002a111c8fc87f30eca48ac00980e115ba3d6c27d8a0f00c22842070c05d0026038415f8b3c81c301740038015088e4c7c8fc40db8936054204dc323059e4b8c51b40738bc201da030c235065e04cc0db831325020422009c05d09ae001c0098447002a4cac992869d0d5601840398a3f0136111c0038015064a3e0a04dd2b1148101ce003805d0026018428a87f30eca48ac00a84d7088e4cac34e932500e6026c958898c813708d418a84d726561a7434a80e105a20cbc8588f5d01f6040406d8a1880e714543f9876509ae111c995869d264a3d6c53a92b114e5018628a87f30eca48ac26b8447263617e400a932b0d56018404d8aa90666031c0399202813714543f9876509ae111c00a932b0d560ef47ad8b83238226fa030c3150a2a1fcc3b2922b002a135c223932b0d3a08d4030809b0e3a138407282d10d064cb4610826f065e052a072cf1d1331026e00a84d7088e14543f9876524560184995869d013605fc0bd899a8137005424d832504023e0c57940618a2a1fcc3b287e70f32135c223932b0d2a0c940cf82e106820aa411a8c21062a0cbc8588f5d01f604040b8806103fe48cc05b84d10135036e356827904de44dc7e280db02150226341808926590386546820b1319030618890b08027017426b84470a2a4c943f987650756004c91589828027039402e85150fe61d941d584d7088e001c00a932b0d56126c060801324562672009c5150fe61d941d584d7088e4cac34e80e1002614543f9876507562a6c28a87f30eca0eac26b83bd166d03061d580c104f9039602e85150fe61d941d584d7088e4c9407291c11455039602e80e5061614543f9876507562cea072c05d09ae001c00a849b24ad038691589ac8183135c8ff87f30eca0eac3f48f0f064a13940ec830b02a20b244d5405d80ba2f0a044d23305a216ac7a382f280bb14543f6876d088e017452492191389017626b8007002a462418c805d0112111c28a87e71e1a444406080e116c20ba455281b50666)))) (q (q (q (ReplayFast.packedGroup 6 0x313c8f782270b31019e04d831b0046003c39d84df01760cd407684af140607d4285815b0daa3c0c033409b80c2088c2cc4067803a2e5a030c0070027188419a800703ea117425a90a71d56089c22a917d0c760512002c005002604cc54d40058026003c8f58005089e004c099806100ce00548fc87f30eca198c04d40678c562cf2030c4e509ea0c24515401380c20014227806701fe0c6c06d849b23f2009c3f482c91e1e41bc3348a9b0026264207fc067000a01840508a1880cf001403084d90616113c99180a1001e0c8c7ad8f830f660c6c3f1814714ee005438f814914ad0186002800f00c22a84227832307d2019c18d802309c6126c8fc80270fce0aa415a8f0d0f322c1426f80bb063244e41978b550e3e1af47b084d30bf2038c07f862908c5019e550844f144e019c0cf871f0f661f8c0a391f9164603f60a4801480c3001456d80fd02120c6c030849b004e0ad45c2410981fa1c7c191844f001e0c5408487e70fe61e643b288511e120d0452082a9212e1af47b085f901fd04260a391f9002a05245fa40fd889e003c033831b09c647e43f38f0d2272313a033c6250646113c1138ea500ce2a44229885118121ecc3f1814680cf113c75284e5227213d442c87e308a6051c7904005800a042407e800f029a2cdc26e82d1046a1a0c03390fe829b00140848c4701fb003c2da8b3b001e03f403e8adb05a2490c0a687e70fe63c343cc87652456067c1708a110646138c1978745265217e434a8f5d02e207fc05b917c829b0c8c24d82d124860cbc07091f90972313c22083e9029a1eac1678eb314e905362718f0d0fb61d1499485f90d2a10dc29090d8821300140848b37188e04ce019800e8213042400781330b6a2a82099c00f00662b6a08dc45503ea05148be868d0bb60e22084c00f0212046c3f987651e120b3c58291eb1449046e0078109028e04cc271849b01c212e42da8b05023647bc5aa4133802a16d40a68b22821300cc099815f0fe61d94084415f893600cc0708b851e121ebc3ba81bf267504ce01980150636057c3f987651e1204ca0afc147006605345fa403389ba2462002c15f00662b5c191800f07ea136439286dd1eb6140c14c87ab0f5a1ecc78687990f221f8c070800500fa0c6c07e91fb14622d3c05b8f610bf23f22019c16102be490c0b78aa300660c94272830b09b21c9403e831b14264c9419f8f7f0882112c3d58497068e2a5a0b7c72501fa01f424d816f064a2b720b7c4e306a105860b0815e82cb0c8c0bd41618646490c00783f509b21c9436e8f5b0a060a643d587ad0f6616cc78687910fc60384002807d01fa137c0b0415f82be2e0c00783f502be1c9406d807d0c56036c18d822708d21eb415a832106161c6436e8d1104ca05940b78af082cb036c18d822708d21ecc3f187ad0f221eac78684d9056a14a419091a1000a2b9c505415fa3de2ac40af830b09b21b7c007872502ca01f20bdc2cf0f561eb43d9850305323c343c887e30009059614c85b302c9036e27183210616136415a80da82df1394190830b09b24684629852924f214b43d585a51e1a4ca432b86a90b05059619a862108aa05120a3c4a5081d051626f83e903ea47a421c838501610016296830b09b213943a2932909e218042ff86570cee207c41184491016051c0a28143000a459c06581c882bf1364392815f15262c047ad800f0f661f8c070807d23de05345838afb094a142a0afc15f166e0ad4190830b09b2468462985290f561ecc78687e309b2038418d8a9b06421364392800f01c2137c03e8a2b0a5a16cc36e85b902c213943a293290c02195c33b881f117611220b0c14d23d22c9404e84a50102112c14b415fa3de2cda0accead0432368a0a5cda91b5a0e8c6d24135826a05060a081d500f105061d083ad075e36da09acdb51b81046601c8ecc82272f3408c8e19022635f2041d181010504865758b9502e62812057c5f9015d03567c6862c819303540648b44821f0ad40874117863a4c1a087c325048d03fe0d7914520d5035631782c11401032616589a8815f02dc7e440ad878a1a9c3518550811b073415e87910abd00be19182ab045e00bc0564089855608bc01a4083903a07ca03cced91de20ea46e1406985b607a416c40659d7637c41ff8ec280a3032497f400f801a198c028800d001e001c03e849b00ca01a45da82b5004e47bc6144069801e0144003807d00ca136407087f30eca11a45d540658936138c5be8b590a3e1fcc3b2922b136d018e0068663000e005424d84e300a20034007806515fa2cc458584d90616018a032c0150936138c03280f9055e2eac1838321091a05443d584b90fb6180c23a406596fa2d6426c830f01aa009c0a88b7922da0192031c0d50c950146006800f000e01e400a8051256201a404187f30eca2eac8fe808880a3018c6f78007001a005407087f30eca138c007924300a2022691589e880c701e46f78007001a005407087e91e1e08d4198871f001e2ed48f7806300c23fcc2cc4079801a198c03c408389360384279844f03bd01e60069243001a003c0038015011201e404187f30eca3cf40464079811201e404687b31bde1f8c07040798112126c27191e70d2a02bc03c8051068212e407f87aa8183138c26c8050815f30b4597851f057e4c7a046c08d015e2cc40228ace815f) (ReplayFast.packedGroup 6 0x38400a80e70142018c5f840e780c6295a057c01300f60afc33180af002a003c1a087b30fc6051c0318bf4815f126c01380af263e0382026d1ef0636013426c807b001e02ec07582bf0936038401387eb0eea049c4f9404d8cc6008c9248243009a003a03dc07b0c56004a03dc16d002a138c12191ef177a003c026807b01b7172c524407b8cc62f02026c4df01b60cdc38f8319017602cc12280e3009a118c8458f59007a19943a48fc125160c0c229842d03ae039a009c663002601ec076800f04622efc007871f15b23d6c3d987e3028e05245f940ed80f6004c26c801501c21fcc3b28163177d01ee00986030ae5004e6258243001e129c16380130e3e3e1c0a482d51f9d004e0078231066e2f0418382c7094e003c26f801509c6036c3a6845b0d2a2b6c0cf80270f56311c3ed8613002611c2036c1c126be182c036407380f601ca073c4ad08a1039618384f481bf487c78c916281a70c1c89f4083a1f2020a033d28700cd030e24b8140817b187c0c340b9865e03ba053d0a7017101f659d85cb166d01b60aa822b1c990176272805c80d728c451a83b9146d01a61f4911680c7137c06d845f0e3e0fa447586bb00da255202ec32502a101665388a1909ea29da02ac2bd0b15014626c8a748067126c61d4007801e090c00292870486001479e8243000a001c019823506660c541fb86ad04f100ce1fa8243000a0ccc02c8335006608ac0e081b5016602ec076826704c2078c2b08cb3194e35b404980310a6a01540ae4033848600140738015000e016424d80330e123aaa019c007006601641548243000a039c00a80690936014419a833300c61ffc02e8159041e097a034c1b503d5018e02c80690486001441880e7002a0cd400382a90066126c03e837100a2017484a806b0e4e018a028c4e326760144277407d800e0164121800501ce01a419a84df216e05ac8ab80e50e161e5425640518fe61d94271834100a101a6121800501ce0054003870700f9017675681a51b450166121800506660c5419a805d036a02cc05d8a85021603b4911826b00b1017619a8243000a039c121800500ba08ac1999203120e037c0ba8c6080bb0c5405e80c305420172003c00f000e090c9438004800f090c00280c7001e090c002800701fa119418a83f5066608ac0e081b523d602cc05d84af1406042c6a98e171bee396c0f98ff300d2024c01885e91fca3b1405380d31e0103f600384650b31037e17e80de800f090c0028015000e039e1998621066a078c418829e81cb142428286da81b71c7c81e40c180de47a2057c4d9188d02ae1b08fc08017002c71a409b88a612b200bc4d915b5001600b8005156d005e00b8005161901f624d8eaa80cf435428e814e80c738ec74d846f1d6901761a68d068033113c62340178032005c0338023001e0cdc38f83e909be02ec3a684d301da422a00bc019000a0cdc38f8017004603940078315066a0fa426f80b30176134c076816d047207d42318207060614249288acb0d1a47447a984ad083e075c2284017801e017433191ef002e137c1f483150e3e14fc16890971ec2211c17990a125f64a7a00bc3e90e3e137c2698315066e08e41818017082608447c4401781ce005c702846280bb47bc11383370e3e001c3108149066a0fa426f81f5266e11dc103847d053e02ac2284051930a272c2e589ce8043126406d4019800a003c00c8033001e388402884af0b6a47ac0574019801e2f0c19a802100c6017403e849b0656003c93d8e8f0bf2137c19a831507d21154030917d029e08e400c80ed08e604dc09e813901d2133c18190ad0c91018e5e1927b02290086028802080c307d48be402180c201f44cb800f24f60cac99e8e8f0d2a00842fc832f046a45f409c814f21aa0a9a030c05100fa265c93d933d077a1a745ea405da4de188408d405180460182009c36f029d00160288a9b00a2001402e80ff15b2004c8f782cd094e0302009cad9001e0b3425380130b6a009c00a920715e10176028800500ba018c8f7809b0636126416680c1804e2b5a04dc06300cf47bc11380610b31018e031831b15ba12643bf8ada80c7018c0308af7018201f2031c061240e01f202ec051000a2bcc26c830b00c60cdc8f7874d15da3e2422785f90c3a20642df8a1f00460c4c18d827109c63e0c27883210fd21fcc5578f0f0eca017483783410cd20aa41794063800a0144579830b09b22bd4272832507ba2bb40318eb3001d018e579850b00c2280a028c06700c600140338051013616d459b844f09f502be1138eaa81371c74191800f0b6a47ac5a58a33089e21443d987e3028e47e407e8b2080a3019c191800500a20c6c04d83d30265026e5a882991f0616cc220844725a62cba028c00500ce026c513819f0f661f8c0578133002a3e1c088822700a104ce27184990a3e2cea088c0070302137c0fc40af944e003c05784d9167502be0cf87b30fc6051c3d58799064644940cb8015146e2c9422e80af0691026e513819f0f661f8c3d68f0f146606b45a88b2f09b2026c0a380e116a62c8400a871f029104262da800e81b71a748fb406781b6019c07fd1eb001d036e0028067001e16d411380130b31026e088816480cf001404d806706460c6c27180db0046313c8f782290b31026e033832300c201f4271809b01b7136418586d88137)) (q (ReplayFast.packedGroup 6 0x1afc37e86b50012055c324402f895600b2010c003026a3efc1dd802d0879003600691ef001100360068003001200e4023802100760b6c017403b814e115c842837909c21c7409c847d251e0fc406e803b07be09648a6402f8012008422b908506f20e2c0068039008e01b40018465009e03140818ae507be06540c78cf71cfa39fc67c801d1b26398c79c807f1f764234725807b01121e2401780868207013c17f8038809f0024010845706f200e4270831d009e0e3c94740a788ae138418e929d007630943ff81030379008605384b500721384004806d000645e4762914d230e43d416a85d9060a0414010403980da000c011c2db00450036001814502921c7401c800c828b0fa400184b5014e002422a81450bbe02d462841458072450a0a0c003017900de1b181a68057050401582ad006d05060158141074a0e346de41419b6e0e64769413588c203c2061d18102ed02be0d782eb033501b603682cd058e000c058406d81860afc00180ae80ab032402a806d24ee0402099c06b02e603fa095c30b2265048626f8fc0800300040904039800200e2093c00103650476000873082330004541411580024962088c001119504360008aac8217000457f410980022dda080c00116d903fe0008b5e81fb00045c940fb80022e52077c00117dd03b60008c0c81cf00045c040e580022b52070c0011881037e0008c5481b700045e840c980022e82061c001179d030600088c0817f000459540bd80022cd2058c001162102be0008b44814300045a3409b80022d2204ac0011479022600089a880fb00044dd407b8002272203cc001140901de00089f080db00044ec406b80022aea034c0011879018e0008bd280c30004632405d80022baa02cc001150d015e0008b1e80ab00045624051886243b2022c001188500d60008a6e806704d4061803300f20e9476e403387624c52013c0011775008e00085f7023100860e89116803b364c74080cf1bb9006e0008a4b04b62c4200cc001145d005e00080c9179e2c4416289c8802700045d08a59163e01544ec400980020022007c6b7050500362fb8d6c800f171c05283012295000e0008002800b19d4000c00f001a00149438001000e003c00680130936129418d8015167a2c6c51584e500fa1c740a44013802e0004003800500320c9400987f30eca214400d802325ea3c24512401b8032005c19280130fe61d94428922b0002001c007800d000a005400e802100d6006c51240218002001c007800d000a04ac28589ae8033005c0078001000e2d3c01382c91361005e00380011619004e000800709e6113c59b4001801e00340009287000900060008307057e003c00684df000a004c27292790bf2005c1f49203018e0d2421d9283005a108a00bc01309ca00041d587b30fc60c9415f800f001a001400a849b0ad247e415980170036006200bc44f1705004e00080130046005c0078c4914ee0284627401780260014007800d000e4bd401a401380020afc0078033001e009c624400180020014007928700190006009801709ca000424d831b01b62ef2000c01709ca004c18780570b66001c007800d000a2ef42e58a4906360c640da80b3017607cc2b48b5b00920004196818280270014007800d250e004c01080151782001c007800d000a00d6199831d0e3a137c1f48149240602f447584d3016a040c08e90fd0162117c9458541038d008600980170ad22d6a009c00500262f0424d8465000a003c006801b8256031c9018831020203ec14d80b1007608ac228809b12a5005e0078bc280274bd400a4005801e003401085b50036001400b8ab7060e0afc009805d0936043404a92d100290086007800d002600d400a831b044e008468981488043006c01081471585008600d8021000900d600d8ad7000a126c009801b089e13cc010c7f30eca0eac55b40138026006e02284e50042051c007800d0656001400d803509de038400a804d0bf2146442d876507562e749688e20809b1154102838500d100d6007800d003616d47598455008a1394010814707d20cac00284bb09b2014493d8bf503620c341678089057e0dd43d58b8524f200d47868799065e17e41168743203a018434a80b701f608fa00dc00f001a0fa40228005009a125c24d80150036114c0a4924b08ba0dd41bc87230c4615b405f81fa8037139499b80e50035013602284e50042003c00684df000a090c27784f309b2113c6238bbd063a47ac08b830700b2089c026806d13e5008602284e506561f9c78687450bf2003c00680631d6616d48be80c500d2008400a4069829e115426f83e903da23ac1c184d30162117c0604021808a139419587e71e1a1d142fc800f001a053c8be80c5000a1fcc3b283ab24f611543f48f0f08ca00845e0830f0e562efc2d9847302f1018e02287e71e1a00143f9876507560f0c5de404580d2001403184d9001e2f0c19180df008a31343d987e3028e03845fb92d1187501a6031800f1786312419180a1089e29dc7c1831a80c7003c0318109189d018e0078c4f0e3a003c006800500d200540a48c49001e0fec002844f00c613ca034c00f09362f0c03b8c4880c71fcc3b2804517850136007800d09be45e48a685e500d1004e56e800f80260014118800e802747bc026807b002602bc15f800f09b20d043d987e3028e) (ReplayFast.packedGroup 6 0x1433480d10b6617e405b80350b2e41a485192db02b6003c1ac80430092012c2a6402b860e0c3c06d4011804e00a41a087af0eea01fc01d80a5013a27fc05b9243002217e4197813f01e6011c017845701d641a409b831900690046013800580520b8c0224001800201ec044807d091a1eac3d0800d002a098c27c860300f100060068009002a0b4c014800104a6480c06389070aae1982000c02b00220b4c002800108ae02c407f806b006608bc039401180fe189400880f301ee03e407a920301fe042c0888109021a136c06987ad0f6247bc787876d01f64b3c06c91690b8616dc04f80a3015900ae1698029088200ac00280f901cd00ae1299203018e241c2ab802a800b01fc169802915be000409989571b1d000603f862500221c940148115007a1ebc3ba8047024a125c8f7862500220c2c01480050b2e000407d810922d2136c34a8405249d0006087809b000212c200bc0170385013602c807902aa026a023c033005a049201ed2e306720c2c050403b873e0d0201cc38b0b0100de22180ee8067127c077402f8592047a016c08101dd00ae4ad802b1af63752002c0051d9d00ae06680cb1ae5007e1ef802b01dd004e3928625002245342f08035229a007c2d985df004e490c076804d014a004c05e402980520b2416180b0805301ec15f808880434a1c1114011802201a48e080270282198c07391790cd245342d9811d25c61eb43cf808b01d611b401a809d0027023403b401181fa036c00180a1002215a403085f523e5004606f800d80060034008800925a2008438e831d010a16d423691c122f202d428783830b1a183c12e8f1b022e4c74009809700520c0c87e828b044600e2014c009001a0084042860f0d7e0e0c09d813d22fd004e0108003001200348e0811725a216d4008846d1e3602141c1860f0b1a02d48bc914d018e4bd413f82d3009e19140094021801247bc00180210666480c06392f5250e094c30b80f30232009c00c811d06721eac3d687a10f22039c05780e101da11ac01a4021801a00248f792d100060084016802901de00ec0408319005e10d421491fb006604fc17c8083006e023c1698119029500de12c863f03e100ce016800d00124b440148003004247bc077803b005e10d4214860f00be37240198f69011e0142019c60f1b9210a4047803306ca151c029402f80420204263800d00124b44001802f020a017c09c8f150c8218f40618046805f00bc24784950e021b0c8b2808f023200f43208202805300240168021001a47bc9688011000603bc01d8319008604dc05c836700be02a401b805511d6134c014845f070a09242c9804680ab13342178425005e023c015403780220c6409b82fb09a2015a016c00d00124b4402a802d006d015e008804300be4adc1034055800602f4070802101da003400491ef25a203bc01382bf060e020426a84c900ae110c07280452266493c7ad89ff00aa19a43d587b1016e04a43e691fb087e100c073836f045e0ed41db8287092e15ec966405780ae01ac19580628077009c01d8057864a0c8c02e40378042000c01b84d300b6015c0828027022a00ee05e8027057e00ea02bc021001a00248f792d1000601bc04e80ef004e015c09480ec80df0084006800923de4b440088003026e0bbc09f80b701de0204013805701ae110c076405b87e2004418c8043026e037402d8385086204b417b829e80b7004405c800d00124b44001802f01de0d9c023c08f009d00de00884cd08c200dc0238319008604dc0fa917500e9011e2208003001a00248f792d101de0204013805701ae02dc6318487008d015e00c80558eda1ec419f804d864a0112023c003001a002496880ef004e00642208081002210ac8fd813f022a0bbc09b809d01b21db43d8833e806f0084006800925a203bc23084cd0022428c21b81f508f2121c01b864f00870c640e54037a30200dc0478032806f190c04781128043002422a84df07d20034968802d009a23ac26986090c1e117c037805b006e046a008c011065e000c16980208077009c00c83390f5a1e4407080e501da054c01a402180220cbc0018245004240bc01d403d8232364c04080548077046495f80ee805f123c37e8494804300840064011801a0044010d2d1001100460778009005e0084025803d077e0034010803d009600bc01d80430006011c0198051018e02040088d9b1b82190c111844325a603b2008c00d004200f4017804b0076011c0198003008601440638431070600441d0819d1aea190c11192d31b8a100c0764011801a164c01080430092012c01e8011000636543218223063207140f9835902620bf406a4051a3f60b4c08c883d12b60e841d78da4808f10ac09f8131084500ee14a8081190631f41d38c84805f0034255802d001a12ac24b802101d6000c01791fb027e03cc240804700ae032401d810102461dd43d7848c808f47ec006804b007a011c0f0404f85a6046429740478e1204641ae402f8262014401780088077015c15f80c8805f04bc09c80c70042010c0248003048a0034017858d0e121bf42c9818f092a40b422f81ef0232079c02d82230b5609ec6bc8094805f00342558021009600f401740399b2e004a017c1e101dd0086001844d001a3efc0788135053e480c098812f004200bc269878321d6186421984270132))) (q (q (ReplayFast.packedGroup 4 0xb6c00280cb1c0e0b4c8fd80150dba254c26f90630c4a176c0d08167009a382403b86a7047602447ab83611c01007e6ee8e81019637fa00ec0010022003a009c00109be001c00680ab0272000426f8023026e0bc4008800d000e1ffc00e8419099a03a40f182230026007c1f68070803f001400f401d80021ffc09c84df000e0034008802308da04dc17882ef20c60d7c0108013018e00a400e82d3000a044c38080090ca2147415340218456088c2e782090042009c09382d30f45008e000800d0046001c26f906306c203c407193050049009e08382a6804b102c6a38c8f019e329a011c00702420002009c06d00250086036802280270b6c00e401180023acc004400d800e000426f800d016600fc05d400d80020034007c021045500360168c5e800f000422a80088003000c0068000800b165c00440018052005403b807f00020b6c0768005011e00cc2598daa800b00a403b800105b6002422b807f002e36bc00283d100822e247ab8024800b3b0c75d806507fa3f5c0f28ec8800300540008029000a02c405f800901821b7400992430142026c26d830b064a45a435186a705c6493c09585a50b8613da002c0ed00ee005400080090026038401480130056004401383410f621db43d68f0f006e1104921807f09b6001c95c84010e56) (ReplayFast.packedGroup 2 0x440b48e51001a00a400f82db000a3a7c29580310046387c16991fb002a1b740a184df20c618942ed81a102ce013475180770d4e061401c828f00162002010c0130002001c00e801102d23944014801f05b6003400280090042379403b819900ce376a010c013003a00340008007002205a47288029003e)) (q (ReplayFast.packedGroup 1 0x6c0148019000a02740068017009a165c1928077067201fc3d8876d01a202dc03391d125ce0df481440058012007400380211bc2004c70180930002) (ReplayFast.packedGroup 0 0xc0008011001e00248f780010012004400381691ca2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28631 : (runProg 6 (evenMask 217) (s28631,get4 s28631 0) p28631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1170 u24 24),(R (R Z5409 u84 84) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1940,(R Z5782 u112 112),Z1940,Z1940⟩,⟨Z2805,(R Z7108 u24 24),Z2805,Z2805⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4310 u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1375,(R Z5499 u112 112),Z1375,Z1375⟩,⟨Z2224,Z6000,Z2224,Z2224⟩,⟨Z2983,(R Z7635 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z555 79),Z4565,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1497 93),Z5594,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),(R Z6464 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3088,(R (R Z7831 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z962,Z4732,Z962,Z962⟩,⟨Z1800,(R (R (R Z5688 u42 42) u106 106) u112 112),Z1800,Z1800⟩,⟨Z2649,(R (R Z6763 u64 64) u128 128),Z2649,Z2649⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3843,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1231,Z5429,Z1231,Z1231⟩,⟨Z1976,(R Z5808 u112 112),Z1976,Z1976⟩,⟨(R u103 Z2833 103),(R Z7231 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u8 Z259 8),(R Z4380 u96 96),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1409,Z5519,Z1409,Z1409⟩,⟨(R u12 Z2252 12),Z6080,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3009,(R Z7664 u24 24),Z3009,Z3009⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4614,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5614,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),Z6524,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1003,(R Z5342 u84 84),Z1003,Z1003⟩,⟨Z1829,(R (R Z5712 u96 96) u112 112),Z1829,Z1829⟩,⟨(R Z2679 u84 84),(R Z6826 u24 24),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,Z5452,Z1304,Z1304⟩,⟨Z2030,(R (R (R Z5845 u42 42) u106 106) u112 112),Z2030,Z2030⟩,⟨Z2876,(R (R Z7361 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u103 Z342 103),(R Z4449 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1426,(R Z5541 u96 96),Z1426,Z1426⟩,⟨(R u45 Z2305 45),Z6208,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3034,Z7705,Z3034,Z3034⟩⟩,⟨⟨Z830,(R (R Z4672 u42 42) u106 106),Z830,Z830⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5640,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3233 u64 64)⟩,⟨⟨Z1095,(R Z5362 u84 84),Z1095,Z1095⟩,⟨Z1851,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1851,Z1851⟩,⟨Z2750,Z6856,Z2750,Z2750⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4254 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1345,Z5475,Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R Z5865 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),Z5574,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6292 u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3055,(R (R Z7762 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨Z927,(R Z4704 u112 112),Z927,Z927⟩,⟨Z1751,(R Z5659 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3335⟩,⟨⟨Z1134,(R Z5381 u84 84),Z1134,Z1134⟩,⟨Z1868,(R (R Z5754 u42 42) u106 106),Z1868,Z1868⟩,⟨Z2775,(R Z6974 u24 24),Z2775,Z2775⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1180,(R Z5413 u84 84),Z1180,Z1180⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨(R u103 Z2816 103),(R Z7116 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4336,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1383,Z5504,Z1383,Z1383⟩,⟨Z2231,Z6016,Z2231,Z2231⟩,⟨(R Z2993 u106 106),(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4576,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5598 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R Z6476 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3098⟩,⟨⟨Z982,(R Z5321 u84 84),Z982,Z982⟩,⟨Z1815,(R Z5693 u112 112),Z1815,Z1815⟩,⟨Z2653,(R Z6794 u24 24),Z2653,Z2653⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3849,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),Z5434,(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u103 Z2009 103),Z5812,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2843,(R (R Z7271 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z281 78),Z4399,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1413,(R (R Z5525 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u12 Z2262 12),Z6120,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3017,(R Z7670 u24 24),Z3017,Z3017⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4652 u42 42) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1566 29),Z5619,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),Z6544,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z1010 u24 24),(R (R Z5347 u84 84) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1833,(R Z5716 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z6831,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1321,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1321,Z1321⟩,⟨(R u8 Z2046 8),(R (R Z5849 u42 42) u106 106),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2887 u128 128),(R (R Z7500 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4487 u42 42) u106 106),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u12 Z1430 12),Z5553,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2315 109),Z6224,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R (R Z7726 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4680,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5646 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6632,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z5368 u84 84) u96 96) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1856,(R Z5741 u96 96),Z1856,Z1856⟩,⟨Z2755,Z6863,Z2755,Z2755⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4274 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1350,Z5479,Z1350,Z1350⟩,⟨Z2198,Z5871,Z2198,Z2198⟩,⟨Z2946,(R Z7573 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4535 u96 96) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1476 29),(R Z5579 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2446,Z6412,Z2446,Z2446⟩,⟨Z3066,(R (R Z7775 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R Z931 u84 84),Z4709,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,Z5663,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3375⟩,⟨⟨Z1140,(R Z5387 u84 84),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5759,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2779,(R Z6979 u24 24),Z2779,Z2779⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1190,(R Z5417 u84 84),Z1190,Z1190⟩,⟨Z1966,(R (R Z5799 u42 42) u106 106),Z1966,Z1966⟩,⟨Z2820,(R (R Z7127 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4352 u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1395,Z5508,Z1395,Z1395⟩,⟨(R Z2238 u111 111),Z6032,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z2997 u106 106),(R Z7647 u24 24),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4595 u42 42) u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1509 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3102⟩,⟨⟨(R Z986 u84 84),(R Z5328 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,(R Z5699 u112 112),Z1821,Z1821⟩,⟨Z2662,(R (R Z6817 u64 64) u128 128),Z2662,Z2662⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1267 29),Z5439,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2016 103),Z5816,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7321,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z291 78),Z4416,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1417,Z5531,Z1417,Z1417⟩,⟨(R (R Z2292 u76 76) u106 106),Z6160,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3024,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3024,Z3024⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4659 u42 42) u106 106),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1592 93),Z5623,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z6560,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u29 Z1044 29),(R Z5351 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z5721 u96 96),Z1837,Z1837⟩,⟨Z2731,Z6839,Z2731,Z2731⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z1330,(R Z5462 u96 96),Z1330,Z1330⟩,⟨(R Z2051 u39 39),(R Z5853 u112 112),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2891 u128 128),(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4498,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1443,Z5558,Z1443,Z1443⟩,⟨(R u109 Z2325 109),(R Z6248 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3046,Z7733,Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5650,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6648,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z1121 u24 24),(R (R Z5372 u84 84) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,(R (R Z5745 u96 96) u112 112),Z1860,Z1860⟩,⟨Z2764,(R (R Z6882 u64 64) u128 128),Z2764,Z2764⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4286 u42 42) u84 84) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,(R (R Z5490 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2210,Z5960,Z2210,Z2210⟩,⟨Z2964,(R (R Z7596 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4540 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1485 93),Z5583,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6432,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3075 u64 64),Z7797,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z936,Z4718,Z936,Z936⟩,⟨(R Z1786 u39 39),Z5670,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),(R Z6719 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3399⟩,⟨⟨Z1145,(R (R (R (R Z5398 u42 42) u84 84) u106 106) u112 112),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5770 u42 42) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2783,(R (R Z6991 u64 64) u128 128),Z2783,Z2783⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1197,(R (R Z5424 u42 42) u106 106),Z1197,Z1197⟩,⟨Z1972,Z5803,Z1972,Z1972⟩,⟨(R u103 Z2827 103),(R Z7176 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4366,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,Z5512,Z1403,Z1403⟩,⟨Z2248,Z6057,Z2248,Z2248⟩,⟨Z3002,(R Z7657 u24 24),Z3002,Z3002⟩⟩,⟨⟨(R u12 Z580 12),(R Z4604 u112 112),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5607 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2516 113),Z6508,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z993,(R Z5337 u84 84),Z993,Z993⟩,⟨Z1825,Z5707,Z1825,Z1825⟩,⟨Z2675,(R Z6821 u24 24),Z2675,Z2675⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R Z5443 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z5841 u42 42) u106 106),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2869,(R Z7341 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z303 8),(R Z4426 u96 96),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u12 Z1421 12),(R Z5536 u96 96),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2298 45),(R Z6188 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3030,Z7691,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4667 u42 42) u106 106),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5635 u42 42) u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2549 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3209⟩,⟨⟨(R u93 Z1077 93),(R Z5357 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1846,Z1846⟩,⟨Z2743,(R (R Z6847 u64 64) u128 128),Z2743,Z2743⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,(R Z5468 u112 112),Z1341,Z1341⟩,⟨(R (R Z2082 u72 72) u112 112),Z5857,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R u49 Z2908 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4516 u96 96),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R Z5569 u42 42) u106 106),(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u45 Z2332 45),Z6272,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3050,Z7742,Z3050,Z3050⟩⟩,⟨⟨Z906,(R Z4699 u112 112),Z906,Z906⟩,⟨Z1735,(R Z5654 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6664,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3326⟩,⟨⟨Z1127,(R (R Z5377 u84 84) u112 112),Z1127,Z1127⟩,⟨Z1864,(R Z5749 u96 96),Z1864,Z1864⟩,⟨Z2771,(R (R Z6958 u64 64) u128 128),Z2771,Z2771⟩,Z3697⟩⟩,⟨⟨⟨Z139,(R Z4298 u84 84),Z139,Z139⟩,⟨Z1360,(R Z5494 u112 112),Z1360,Z1360⟩,⟨Z2217,(R Z5984 u24 24),Z2217,Z2217⟩,⟨(R Z2972 u42 42),(R (R Z7626 u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4550 u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1490 93),(R Z5587 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),(R Z6451 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3081,(R (R Z7811 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨Z953,Z4727,Z953,Z953⟩,⟨(R u103 Z1796 103),Z5676,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,(R Z6736 u24 24),Z2626,Z2626⟩,Z3488⟩,⟨⟨Z1160,(R (R Z5403 u84 84) u112 112),Z1160,Z1160⟩,⟨Z1930,Z5775,Z1930,Z1930⟩,⟨Z2787,(R Z7083 u24 24),Z2787,Z2787⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1172 u24 24),(R (R Z5410 u84 84) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z5783,Z1943,Z1943⟩,⟨Z2809,(R Z7110 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R u8 Z160 8),(R Z4312 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1380,(R Z5500 u112 112),Z1380,Z1380⟩,⟨Z2225,Z6004,Z2225,Z2225⟩,⟨Z2985,(R Z7636 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u79 Z556 79),Z4566,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5595,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2505 49),(R Z6468 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3092,(R (R Z7832 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z979,(R Z5314 u84 84),Z979,Z979⟩,⟨(R u103 Z1808 103),(R (R Z5689 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2650,(R Z6767 u24 24),Z2650,Z2650⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3845,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5430,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u103 Z2004 103),(R Z5809 u112 112),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2835,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u8 Z260 8),Z4386,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1410,Z5520,Z1410,Z1410⟩,⟨Z2259,Z6084,Z2259,Z2259⟩,⟨Z3011,(R Z7665 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4616,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1555 29),Z5615,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6528,Z2522,Z2522⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1004,(R Z5343 u84 84),Z1004,Z1004⟩,⟨Z1830,(R Z5713 u96 96),Z1830,Z1830⟩,⟨(R Z2680 u84 84),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,Z5453,Z1307,Z1307⟩,⟨(R u8 Z2043 8),(R (R (R Z5846 u42 42) u106 106) u112 112),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2879,(R (R Z7376 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u79 Z343 79),Z4458,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1427 12),(R (R Z5544 u42 42) u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2310 45),Z6212,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3035,(R (R Z7711 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4675 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5642,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z6601,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1101,(R (R Z5363 u84 84) u96 96),Z1101,Z1101⟩,⟨Z1853,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1853,Z1853⟩,⟨Z2751,Z6857,Z2751,Z2751⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4258 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1347,(R Z5476 u112 112),Z1347,Z1347⟩,⟨(R Z2133 u106 106),(R Z5867 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2934 113),(R Z7567 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),Z5576,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3056,(R (R Z7765 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z928,(R Z4706 u112 112),Z928,Z928⟩,⟨Z1757,(R Z5660 u96 96),Z1757,Z1757⟩,⟨(R u49 Z2591 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3337⟩,⟨⟨Z1135,(R (R (R Z5383 u42 42) u84 84) u106 106),Z1135,Z1135⟩,⟨Z1869,Z5755,Z1869,Z1869⟩,⟨Z2776,(R Z6975 u24 24),Z2776,Z2776⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R Z5414 u84 84),Z1181,Z1181⟩,⟨Z1956,(R (R Z5796 u42 42) u106 106),Z1956,Z1956⟩,⟨Z2817,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4343 u42 42) u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1388,Z5505,Z1388,Z1388⟩,⟨Z2235,Z6020,Z2235,Z2235⟩,⟨Z2994,(R Z7643 u24 24),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z567 12),Z4584,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1504 29),(R Z5599 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),(R Z6480 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z983 u84 84),(R (R Z5322 u84 84) u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨Z2654,(R (R Z6805 u64 64) u128 128),Z2654,Z2654⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3850,Z35,Z35⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z5436 u42 42) u106 106),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u103 Z2010 103),Z5813,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2846,(R (R Z7277 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z282 78),Z4406,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1414,Z5526,Z1414,Z1414⟩,⟨Z2276,Z6144,Z2276,Z2276⟩,⟨Z3018,(R (R (R Z7672 u24 24) u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4654 u42 42) u106 106) u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5620 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z1014 u24 24),(R Z5348 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1834,(R (R (R Z5718 u42 42) u96 96) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2714 113),Z6832,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,(R (R Z5459 u96 96) u112 112),Z1322,Z1322⟩,⟨(R u8 Z2048 8),(R (R Z5850 u42 42) u106 106),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2888 u128 128),(R Z7501 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4493 u112 112),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1431,(R Z5554 u112 112),Z1431,Z1431⟩,⟨(R u109 Z2316 109),Z6228,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R (R Z7729 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4684,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5647,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6636,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z1117 u24 24),(R (R Z5369 u84 84) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,(R Z5742 u96 96),Z1857,Z1857⟩,⟨Z2757,(R (R Z6868 u64 64) u128 128),Z2757,Z2757⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4277 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1353,Z5480,Z1353,Z1353⟩,⟨Z2199,Z5872,Z2199,Z2199⟩,⟨Z2947,(R Z7576 u24 24),Z2947,Z2947⟩⟩,⟨⟨Z459,(R (R Z4536 u96 96) u112 112),Z459,Z459⟩,⟨(R u29 Z1477 29),(R Z5580 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2456 u64 64),Z6416,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3067,(R (R Z7781 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z932 u84 84),Z4712,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1762 u106 106),Z5666,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2605 113),Z6704,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3393⟩,⟨⟨Z1142,(R Z5388 u84 84),Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z5760,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2780,Z2780⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z5418,Z1193,Z1193⟩,⟨Z1967,(R (R Z5800 u42 42) u106 106),Z1967,Z1967⟩,⟨(R u103 Z2821 103),(R (R Z7136 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4354,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1396,Z5509,Z1396,Z1396⟩,⟨(R Z2240 u111 111),Z6036,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z2998 u106 106),(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4596 u42 42) u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1531 93),(R Z5604 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3103 u128 128)⟩,⟨⟨Z988,(R Z5330 u84 84),Z988,Z988⟩,⟨Z1822,(R Z5700 u112 112),Z1822,Z1822⟩,⟨Z2665,(R Z6818 u24 24),Z2665,Z2665⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3855,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1278,Z5440,Z1278,Z1278⟩,⟨(R u103 Z2019 103),(R (R (R Z5838 u42 42) u106 106) u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7332 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4418,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1418,(R Z5532 u96 96),Z1418,Z1418⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6168 u64 64) u128 128),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3026,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4660 u42 42) u106 106),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5624,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u29 Z1057 29),(R (R Z5352 u84 84) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1838,(R Z5722 u96 96),Z1838,Z1838⟩,⟨Z2734,Z6840,Z2734,Z2734⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,(R Z5463 u96 96),Z1335,Z1335⟩,⟨(R u103 Z2057 103),(R Z5854 u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2892 u128 128),(R (R Z7521 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4499,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R Z5566 u42 42) u106 106),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6252,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3047,Z7735,Z3047,Z3047⟩⟩,⟨⟨Z883,(R Z4694 u112 112),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5651,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6652 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3317⟩,⟨⟨Z1122,(R Z5373 u84 84),Z1122,Z1122⟩,⟨Z1861,(R (R Z5746 u96 96) u112 112),Z1861,Z1861⟩,⟨Z2768,(R Z6889 u24 24),Z2768,Z2768⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4288 u42 42) u84 84) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1357,(R (R Z5491 u42 42) u106 106),Z1357,Z1357⟩,⟨Z2211,Z5964,Z2211,Z2211⟩,⟨(R Z2967 u42 42),(R (R Z7604 u64 64) u128 128),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z512,(R Z4546 u96 96),Z512,Z512⟩,⟨(R u93 Z1486 93),Z5584,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6440,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3077 u64 64),Z7798,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z941,Z4720,Z941,Z941⟩,⟨(R Z1788 u39 39),Z5671,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z6720,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3432⟩,⟨⟨Z1146,(R (R (R Z5399 u42 42) u84 84) u106 106),Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R (R Z5771 u42 42) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2784,(R (R Z7000 u64 64) u128 128),Z2784,Z2784⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1198,(R Z5426 u112 112),Z1198,Z1198⟩,⟨Z1973,Z5804,Z1973,Z1973⟩,⟨(R u103 Z2829 103),Z7180,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z244 u77 77),Z4368,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1406,(R (R Z5514 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u12 Z2249 12),Z6060,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3003,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R u12 Z581 12),Z4606,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1535 93),(R (R Z5610 u42 42) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z6512,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z997,(R Z5338 u84 84),Z997,Z997⟩,⟨Z1826,(R Z5708 u96 96),Z1826,Z1826⟩,⟨(R Z2676 u84 84),(R Z6822 u24 24),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),Z5445,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5842 u42 42) u106 106),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2870,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z4441 u42 42) u106 106),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u12 Z1423 12),(R (R Z5537 u96 96) u112 112),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2301 45),Z6192,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3031,(R (R Z7696 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4668 u42 42) u106 106),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5636 u42 42) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3211⟩,⟨⟨(R u93 Z1082 93),(R (R Z5358 u84 84) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R (R (R Z5733 u42 42) u96 96) u106 106) u112 112),Z1847,Z1847⟩,⟨Z2745,Z6848,Z2745,Z2745⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,Z5471,Z1342,Z1342⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4518 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R Z5570 u42 42) u106 106),(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u45 Z2337 45),Z6276,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,(R (R Z7747 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z907,(R Z4700 u112 112),Z907,Z907⟩,⟨(R Z1736 u42 42),(R (R (R Z5656 u42 42) u96 96) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2587 49),Z6668,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3328⟩,⟨⟨Z1128,(R Z5378 u84 84),Z1128,Z1128⟩,⟨Z1865,(R Z5750 u96 96),Z1865,Z1865⟩,⟨Z2772,(R Z6959 u24 24),Z2772,Z2772⟩,Z3716⟩⟩,⟨⟨⟨Z141,(R Z4300 u84 84),Z141,Z141⟩,⟨Z1368,Z5495,Z1368,Z1368⟩,⟨Z2218,Z5988,Z2218,Z2218⟩,⟨Z2973,(R (R Z7631 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u79 Z550 79),(R Z4552 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1492 93),Z5588,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),(R Z6452 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3082,(R (R Z7816 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z954,Z4728,Z954,Z954⟩,⟨(R u103 Z1797 103),Z5677,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,Z6737,Z2628,Z2628⟩,Z3489⟩,⟨⟨Z1161,(R Z5405 u84 84),Z1161,Z1161⟩,⟨Z1935,Z5777,Z1935,Z1935⟩,⟨Z2792,(R (R Z7094 u64 64) u128 128),Z2792,Z2792⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1175,(R (R Z5411 u84 84) u112 112),Z1175,Z1175⟩,⟨Z1945,Z5784,Z1945,Z1945⟩,⟨(R Z2810 u39 39),(R Z7111 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4327 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1381,(R Z5501 u112 112),Z1381,Z1381⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨Z2987,(R Z7638 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z557 79),Z4567,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z5596,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z6472 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3093,(R (R Z7848 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z980,(R (R Z5316 u84 84) u96 96),Z980,Z980⟩,⟨(R u103 Z1809 103),(R (R Z5691 u42 42) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2651,Z6771,Z2651,Z2651⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5431,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2006 103),(R Z5810 u112 112),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2840,Z7240,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z263 8),Z4388,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1411,(R Z5521 u96 96),Z1411,Z1411⟩,⟨(R u12 Z2260 12),Z6092,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3012,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4620,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1557 29),Z5616,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3158⟩,⟨⟨Z1005,(R (R (R Z5345 u42 42) u84 84) u106 106),Z1005,Z1005⟩,⟨Z1831,(R Z5714 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z6829,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,(R Z5454 u96 96),Z1316,Z1316⟩,⟨Z2044,(R (R Z5847 u42 42) u106 106),Z2044,Z2044⟩,⟨Z2882,(R (R Z7382 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4466,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1428,(R Z5546 u112 112),Z1428,Z1428⟩,⟨(R u45 Z2312 45),Z6216,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,(R (R Z7717 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4676 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5644 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6608,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1105,(R (R (R (R Z5366 u42 42) u84 84) u96 96) u106 106),Z1105,Z1105⟩,⟨Z1854,(R Z5739 u96 96),Z1854,Z1854⟩,⟨Z2752,Z6858,Z2752,Z2752⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4270 u84 84) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1348,Z5477,Z1348,Z1348⟩,⟨Z2189,(R Z5868 u112 112),Z2189,Z2189⟩,⟨(R u113 Z2939 113),(R Z7568 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4531 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),(R Z5577 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),(R Z6404 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3060,(R (R Z7767 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨Z929,(R Z4707 u112 112),Z929,Z929⟩,⟨(R Z1759 u106 106),(R Z5661 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2602 113),Z6692,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3339⟩,⟨⟨Z1137,(R (R Z5385 u84 84) u112 112),Z1137,Z1137⟩,⟨Z1870,Z5757,Z1870,Z1870⟩,⟨Z2777,(R Z6976 u24 24),Z2777,Z2777⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1184,(R Z5415 u84 84),Z1184,Z1184⟩,⟨Z1962,(R (R (R Z5797 u42 42) u106 106) u112 112),Z1962,Z1962⟩,⟨Z2818,Z7120,Z2818,Z2818⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4347,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,Z5506,Z1389,Z1389⟩,⟨(R Z2236 u111 111),Z6024,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2995 u106 106),(R Z7644 u24 24),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z568 12),Z4588,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1505 29),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R Z6484 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z984 u84 84),(R Z5324 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,Z5695,Z1819,Z1819⟩,⟨Z2659,(R Z6806 u24 24),Z2659,Z2659⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3852,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z5437,Z1254,Z1254⟩,⟨(R u103 Z2013 103),Z5814,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2852,(R (R Z7319 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z283,Z4414,Z283,Z283⟩,⟨Z1415,(R Z5527 u112 112),Z1415,Z1415⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6148,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3022,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3022,Z3022⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4655 u42 42) u106 106) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1590 93),Z5621,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6552,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3183⟩,⟨⟨(R Z1015 u24 24),(R Z5349 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1835,(R Z5719 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R Z5460 u96 96),Z1327,Z1327⟩,⟨(R u8 Z2049 8),(R (R Z5851 u42 42) u106 106),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2889,(R Z7505 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u8 Z360 8),(R Z4495 u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u12 Z1432 12),Z5556,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2322 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,(R (R Z7731 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4687,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5648,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,Z6640,Z2574,Z2574⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z1118 u24 24),(R (R Z5370 u84 84) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1858,(R (R Z5743 u96 96) u112 112),Z1858,Z1858⟩,⟨Z2762,(R (R Z6873 u64 64) u128 128),Z2762,Z2762⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4278 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1354,(R (R Z5488 u42 42) u106 106),Z1354,Z1354⟩,⟨Z2205,(R (R Z5950 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2953,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u78 Z491 78),(R Z4538 u96 96),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1483 29),Z5581,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2457 u16 16),Z6424,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3068,(R (R Z7790 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R Z933 u84 84),Z4715,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1763 u106 106),(R Z5667 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2612 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3395⟩,⟨⟨Z1143,(R Z5389 u84 84),Z1143,Z1143⟩,⟨(R u109 Z1906 109),(R (R Z5768 u42 42) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2781,Z6984,Z2781,Z2781⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,(R Z5420 u96 96),Z1195,Z1195⟩,⟨Z1969,(R (R Z5801 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2822,(R (R Z7151 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z221 65),Z4356,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1400,(R Z5510 u96 96),Z1400,Z1400⟩,⟨(R Z2241 u111 111),Z6052,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2999,(R Z7654 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z575 12),Z4597,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5605 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2514 113),Z6496,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3104 u128 128)⟩,⟨⟨Z991,(R Z5334 u84 84),Z991,Z991⟩,⟨Z1823,(R Z5701 u112 112),Z1823,Z1823⟩,⟨Z2668,(R Z6819 u24 24),Z2668,Z2668⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3856,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),Z5441,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),(R (R Z5839 u42 42) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7335 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z4420,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u12 Z1419 12),(R Z5533 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6172,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3028,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4663 u42 42) u106 106),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z5633 u42 42) u106 106) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R (R Z6565 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u93 Z1070 93),(R Z5353 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1840,(R Z5723 u96 96),Z1840,Z1840⟩,⟨Z2736,Z6841,Z2736,Z2736⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1336,Z5464,Z1336,Z1336⟩,⟨(R u103 Z2059 103),(R Z5855 u112 112),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2893,(R (R Z7530 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4500,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R (R Z5567 u42 42) u106 106) u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨Z3048,(R (R Z7740 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z894,(R Z4696 u112 112),Z894,Z894⟩,⟨Z1712,Z5652,Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3318⟩,⟨⟨Z1124,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1124,Z1124⟩,⟨Z1862,(R Z5747 u96 96),Z1862,Z1862⟩,⟨Z2769,Z6890,Z2769,Z2769⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4294 u84 84) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,(R (R Z5492 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨(R Z2969 u42 42),(R (R Z7611 u64 64) u128 128),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4547 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1488 93),Z5585,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3078 u64 64),(R (R Z7802 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z943,Z4723,Z943,Z943⟩,⟨Z1789,(R (R Z5673 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6723,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3434⟩,⟨⟨Z1147,(R (R (R Z5401 u42 42) u84 84) u106 106),Z1147,Z1147⟩,⟨Z1924,(R (R Z5772 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2785,(R (R Z7015 u64 64) u128 128),Z2785,Z2785⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1199,Z5427,Z1199,Z1199⟩,⟨Z1974,Z5806,Z1974,Z1974⟩,⟨(R u103 Z2830 103),Z7181,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z247,Z4374,Z247,Z247⟩,⟨Z1407,Z5515,Z1407,Z1407⟩,⟨Z2250,Z6068,Z2250,Z2250⟩,⟨Z3005,(R Z7660 u24 24),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z585 12),Z4608,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5611,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2519 113),Z6516,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z998,(R Z5340 u84 84),Z998,Z998⟩,⟨Z1827,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1827,Z1827⟩,⟨(R Z2677 u84 84),(R Z6823 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R Z5449 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R (R Z5843 u42 42) u106 106) u112 112),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2872,Z7345,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4442 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1424,(R Z5539 u96 96),Z1424,Z1424⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3032,Z7699,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4670 u42 42) u106 106),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5637 u42 42) u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3228⟩,⟨⟨(R u93 Z1083 93),(R Z5360 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1849,Z1849⟩,⟨Z2748,Z6850,Z2748,Z2748⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3939,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1343,Z5472,Z1343,Z1343⟩,⟨(R Z2107 u42 42),Z5861,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2927 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4519 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1468 29),(R (R Z5571 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6284,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3052,Z7748,Z3052,Z3052⟩⟩,⟨⟨Z908,(R Z4702 u112 112),Z908,Z908⟩,⟨(R Z1737 u42 42),(R Z5657 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2588 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3331⟩,⟨⟨Z1131,(R Z5379 u84 84),Z1131,Z1131⟩,⟨Z1866,(R Z5751 u96 96),Z1866,Z1866⟩,⟨Z2773,(R Z6971 u24 24),Z2773,Z2773⟩,Z3719⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4306 u84 84),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1369,Z5496,Z1369,Z1369⟩,⟨Z2219,Z5992,Z2219,Z2219⟩,⟨Z2976,(R Z7633 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4563 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1493 93),Z5589,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2496 49),(R Z6456 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3086,(R (R Z7817 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z959,Z4730,Z959,Z959⟩,⟨(R u103 Z1798 103),Z5678,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2644,(R Z6752 u24 24),Z2644,Z2644⟩,Z3491⟩,⟨⟨Z1167,(R Z5407 u84 84),Z1167,Z1167⟩,⟨Z1936,Z5778,Z1936,Z1936⟩,⟨Z2796,(R Z7095 u24 24),Z2796,Z2796⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1179,(R Z5412 u84 84),Z1179,Z1179⟩,⟨Z1946,Z5785,Z1946,Z1946⟩,⟨Z2815,(R Z7112 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4328 u96 96),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1382,(R Z5502 u112 112),Z1382,Z1382⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨Z2990,(R Z7641 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z558,(R Z4571 u112 112),Z558,Z558⟩,⟨(R u29 Z1501 29),Z5597,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R Z6473 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3094⟩,⟨⟨Z981,(R Z5317 u84 84),Z981,Z981⟩,⟨Z1811,(R (R Z5692 u42 42) u106 106),Z1811,Z1811⟩,⟨Z2652,(R (R Z6778 u64 64) u128 128),Z2652,Z2652⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5432 u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u103 Z2007 103),Z5811,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2841,(R (R Z7247 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4396 u42 42) u106 106),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1412,Z5523,Z1412,Z1412⟩,⟨(R u12 Z2261 12),(R (R Z6100 u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3016,(R Z7668 u24 24),Z3016,Z3016⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4651 u42 42) u106 106),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5618 u42 42) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1009,(R Z5346 u84 84),Z1009,Z1009⟩,⟨Z1832,(R Z5715 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2708 113),Z6830,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,(R Z5455 u96 96),Z1317,Z1317⟩,⟨(R u8 Z2045 8),(R (R Z5848 u42 42) u106 106),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2885,(R (R Z7391 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4470 u96 96),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u12 Z1429 12),(R (R Z5552 u42 42) u106 106),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2314 109),Z6220,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3038,(R (R Z7722 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4679,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5645 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3255⟩,⟨⟨Z1114,(R (R Z5367 u84 84) u96 96),Z1114,Z1114⟩,⟨Z1855,(R Z5740 u96 96),Z1855,Z1855⟩,⟨Z2754,(R (R Z6862 u64 64) u128 128),Z2754,Z2754⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4273 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,Z5478,Z1349,Z1349⟩,⟨Z2197,Z5869,Z2197,Z2197⟩,⟨Z2942,(R Z7570 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4534 u96 96) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),(R Z5578 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),Z6408,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3061,Z7770,Z3061,Z3061⟩⟩,⟨⟨(R Z930 u84 84),(R Z4708 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1760 u106 106),(R Z5662 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2603 113),Z6696,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3373⟩,⟨⟨Z1139,(R Z5386 u84 84),Z1139,Z1139⟩,⟨Z1871,Z5758,Z1871,Z1871⟩,⟨Z2778,(R Z6977 u24 24),Z2778,Z2778⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,(R Z5416 u84 84),Z1186,Z1186⟩,⟨Z1963,(R (R Z5798 u42 42) u106 106),Z1963,Z1963⟩,⟨(R u103 Z2819 103),Z7121,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4350 u112 112),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨(R Z2237 u111 111),(R (R Z6028 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z2996 u106 106),(R Z7646 u24 24),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4593 u42 42) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1507 29),(R Z5602 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6488 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z985 u84 84),(R Z5326 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,(R Z5698 u112 112),Z1820,Z1820⟩,⟨Z2660,Z6807,Z2660,Z2660⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3853,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z5438 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),Z5815,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7320 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),Z4415,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u12 Z1416 12),Z5529,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6152,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3023,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4656 u42 42) u106 106) u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5622,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2528 49),Z6556,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3202⟩,⟨⟨Z1042,(R Z5350 u84 84),Z1042,Z1042⟩,⟨Z1836,(R (R Z5720 u96 96) u112 112),Z1836,Z1836⟩,⟨(R u113 Z2720 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨Z1329,(R Z5461 u96 96),Z1329,Z1329⟩,⟨(R u8 Z2050 8),(R (R Z5852 u42 42) u106 106),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2890 u128 128),(R Z7507 u24 24),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4496 u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u12 Z1433 12),Z5557,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2323 109),Z6244,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,(R (R Z7732 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4691,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5649,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z6644,Z2575,Z2575⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z1119 u24 24),(R (R Z5371 u84 84) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1859,(R (R Z5744 u96 96) u112 112),Z1859,Z1859⟩,⟨Z2763,(R (R Z6877 u64 64) u128 128),Z2763,Z2763⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4280 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,(R (R (R Z5489 u42 42) u106 106) u112 112),Z1355,Z1355⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨Z2959,(R (R Z7587 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u78 Z502 78),(R Z4539 u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1484 93),Z5582,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6428,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3072,(R (R Z7795 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z934,Z4716,Z934,Z934⟩,⟨Z1765,Z5669,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3397⟩,⟨⟨Z1144,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5769 u42 42) u106 106) u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2782,Z6985,Z2782,Z2782⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1196,Z5422,Z1196,Z1196⟩,⟨Z1971,(R Z5802 u112 112),Z1971,Z1971⟩,⟨(R u103 Z2823 103),(R (R Z7157 u64 64) u128 128),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4364,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1402,Z5511,Z1402,Z1402⟩,⟨Z2242,(R Z6056 u24 24),Z2242,Z2242⟩,⟨Z3000,(R Z7655 u24 24),Z3000,Z3000⟩⟩,⟨⟨(R u12 Z579 12),(R Z4602 u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1533 93),(R Z5606 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3105⟩,⟨⟨Z992,(R (R Z5335 u84 84) u112 112),Z992,Z992⟩,⟨Z1824,Z5705,Z1824,Z1824⟩,⟨Z2671,(R Z6820 u24 24),Z2671,Z2671⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3857,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),Z5442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5840 u42 42) u106 106),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2867,(R Z7336 u24 24),Z2867,Z2867⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1420,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1420,Z1420⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3029,Z7688,Z3029,Z3029⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4664 u42 42) u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5634 u42 42) u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2532 49),(R (R Z6567 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u93 Z1076 93),(R Z5354 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1841,(R Z5724 u96 96),Z1841,Z1841⟩,⟨Z2742,Z6842,Z2742,Z2742⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1337,(R (R Z5466 u42 42) u106 106),Z1337,Z1337⟩,⟨(R u103 Z2062 103),(R Z5856 u112 112),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u49 Z2895 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4507,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5568 u42 42) u106 106),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2331 45),Z6268,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3049,Z7741,Z3049,Z3049⟩⟩,⟨⟨Z895,(R Z4697 u112 112),Z895,Z895⟩,⟨(R Z1733 u42 42),(R Z5653 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2579 49),Z6660,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3325⟩,⟨⟨Z1125,(R Z5376 u84 84),Z1125,Z1125⟩,⟨Z1863,(R Z5748 u96 96),Z1863,Z1863⟩,⟨Z2770,(R Z6947 u24 24),Z2770,Z2770⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4296 u84 84) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1359,(R (R Z5493 u42 42) u106 106),Z1359,Z1359⟩,⟨Z2215,Z5980,Z2215,Z2215⟩,⟨(R Z2970 u42 42),(R (R Z7622 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4548 u96 96),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1489 93),Z5586,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6449 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,(R (R Z7807 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z945,Z4724,Z945,Z945⟩,⟨(R Z1791 u39 39),(R Z5675 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3437⟩,⟨⟨Z1148,(R (R (R Z5402 u42 42) u84 84) u106 106),Z1148,Z1148⟩,⟨Z1925,(R (R Z5773 u42 42) u106 106),Z1925,Z1925⟩,⟨Z2786,(R (R Z7021 u64 64) u128 128),Z2786,Z2786⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1200,Z5428,Z1200,Z1200⟩,⟨Z1975,(R Z5807 u112 112),Z1975,Z1975⟩,⟨(R u103 Z2832 103),(R Z7230 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4378 u96 96),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1408,Z5518,Z1408,Z1408⟩,⟨(R u12 Z2251 12),Z6076,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3006,(R Z7661 u24 24),Z3006,Z3006⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4612,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1553,(R Z5612 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2520 113),Z6520,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z999,(R (R Z5341 u84 84) u96 96),Z999,Z999⟩,⟨Z1828,(R Z5711 u96 96),Z1828,Z1828⟩,⟨(R Z2678 u84 84),(R Z6824 u24 24),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1299 93),Z5451,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z5844 u42 42) u106 106) u112 112),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2873,(R (R Z7352 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4443 u42 42) u106 106),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u12 Z1425 12),(R Z5540 u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2304 45),Z6200,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3033,(R (R Z7704 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4671 u42 42) u106 106),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5639,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),Z6596,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1091,(R Z5361 u84 84),Z1091,Z1091⟩,⟨Z1850,(R (R (R Z5735 u42 42) u96 96) u106 106),Z1850,Z1850⟩,⟨Z2749,(R (R Z6855 u64 64) u128 128),Z2749,Z2749⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3958,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1344,(R (R Z5474 u42 42) u106 106),Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R Z5863 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4520 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),(R Z5572 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6288,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3054,(R (R Z7753 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z926,(R Z4703 u112 112),Z926,Z926⟩,⟨Z1750,(R (R Z5658 u96 96) u112 112),Z1750,Z1750⟩,⟨(R u49 Z2589 49),Z6676,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3333⟩,⟨⟨Z1133,(R Z5380 u84 84),Z1133,Z1133⟩,⟨Z1867,(R Z5752 u96 96),Z1867,Z1867⟩,⟨Z2774,(R Z6972 u24 24),Z2774,Z2774⟩,Z3722⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4308 u84 84),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1370,Z5498,Z1370,Z1370⟩,⟨Z2223,Z5996,Z2223,Z2223⟩,⟨Z2979,(R Z7634 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z554,(R (R Z4564 u42 42) u106 106),Z554,Z554⟩,⟨(R u93 Z1495 93),(R Z5593 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),(R Z6460 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3087,(R (R Z7826 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z960,Z4731,Z960,Z960⟩,⟨Z1799,Z5679,Z1799,Z1799⟩,⟨Z2646,Z6756,Z2646,Z2646⟩,Z3493⟩,⟨⟨(R Z1169 u24 24),(R (R Z5408 u84 84) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,(R Z5779 u112 112),Z1937,Z1937⟩,⟨Z2802,(R Z7107 u24 24),Z2802,Z2802⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28631 ok28631)
