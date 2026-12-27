import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s22782 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 16643981379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 17046683744) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 1044926379994775590) (lf 16711885015) (lf 16711885015)) (lf 1040507)) (node (node (lf 909820592747806859) (lf 139646433230876) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437512784544503578646) (lf 1130534359494672422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7852630117) (lf 3375389)) (node (node (lf 14429642887) (lf 11543511084) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 1153011673687425032) (lf 1564855) (lf 1564855)) (lf 68726792429645) (lf 3473761)) (node (node (lf 8486322024707362447522) (lf 112162400469046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249052440094493458444) (lf 6125057705276382412822) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16980549861) (lf 783720896249823267))) (node (node (node (lf 2483134469) (lf 1116987273641295900) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 1130538755527983112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126021967398977738) (lf 130854232637488) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 2089087)) (node (node (lf 1171471) (lf 963862685005905960) (lf 1171471) (lf 1171471)) (node (lf 136901614280873) (lf 16846094520) (lf 136901614280873) (lf 136901614280873)) (lf 7047274535) (lf 3457321)) (node (node (lf 14966513807) (lf 95663954591790) (lf 14966513807) (lf 14966513807)) (node (lf 1876173) (lf 6125057699778824273932) (lf 1876173) (lf 1876173)) (lf 1135037413527748780) (lf 3162479)) (node (node (lf 101716168335525) (lf 9372080996614564446262) (lf 101716168335525) (lf 101716168335525)) (node (lf 52232104501263) (lf 1153056754604359702) (lf 52232104501263) (lf 52232104501263)) (lf 140204444672243) (lf 963865988708352046))) (node (node (node (lf 1543626759) (lf 100059853537308) (lf 1543626759) (lf 1543626759)) (node (lf 16308953267) (lf 1130531059349127182) (lf 16308953267) (lf 16308953267)) (node (lf 17114587351) (lf 140753998102576) (lf 17114587351) (lf 17114587351)) (lf 17249059064)) (node (node (lf 1171593) (lf 9371909852132142661672) (lf 1171593) (lf 1171593)) (node (lf 1548459) (lf 1130531063778312272) (lf 1548459) (lf 1548459)) (lf 9076870068535266164902) (lf 3391803)) (node (node (lf 88255274414894044026257412) (lf 11677728814) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789254) (lf 828752500919402510) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1990771) (lf 3187075)) (node (node (lf 3154485291) (lf 17046683712) (lf 3154485291) (lf 3154485291)) (node (lf 1990867) (lf 1107975676205858852) (lf 1990867) (lf 1990867)) (lf 9372063017957968232630) (lf 1116991674574110772))) (node (node (node (lf 7305658333200028598407) (lf 13422362652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 1130533258909286422) (lf 101716973625493) (lf 101716973625493)) (node (lf 106994141370981130044981282) (lf 140751985573968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 945853788350218387) (lf 810742497369554988) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107765) (lf 140754334580840) (lf 8389107765) (lf 8389107765)) (lf 1117020816129425576) (lf 3457357)) (node (node (lf 30239724199943) (lf 9371864822732938641460) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638077641) (lf 1153051256509267982) (lf 15638077641) (lf 15638077641)) (lf 13724936103172250681444) (lf 136350381572163)) (node (node (lf 59926672416805) (lf 1117010363385823310) (lf 59926672416805) (lf 59926672416805)) (node (lf 12617996332616565440534) (lf 9002947946860493013028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 136905775325369) (lf 139648916504640)))) (node (node (node (node (lf 1335429) (lf 963862685005709340) (lf 1335429) (lf 1335429)) (node (lf 34637770711055) (lf 139654889193596) (lf 34637770711055) (lf 34637770711055)) (node (lf 761939) (lf 118759605190694) (lf 761939) (lf 761939)) (lf 2056427)) (node (node (lf 24740957888517) (lf 1135043453861691420) (lf 24740957888517) (lf 24740957888517)) (node (lf 101717107859607) (lf 16845832240) (lf 101717107859607) (lf 101717107859607)) (lf 1908965) (lf 3490077)) (node (node (lf 153933104447496) (lf 139649520484396) (lf 153933104447496) (lf 153933104447496)) (node (lf 2089151) (lf 101164196954120) (lf 2089151) (lf 2089151)) (lf 13429720636300764741676) (lf 3162467)) (node (node (lf 1384489) (lf 1135007169977630774) (lf 1384489) (lf 1384489)) (node (lf 14832771277) (lf 972867689532129302) (lf 14832771277) (lf 14832771277)) (lf 9298276040563618513076) (lf 94568939257900))) (node (node (node (lf 1122437) (lf 819750793317302300) (lf 1122437) (lf 1122437)) (node (lf 1369121227842879528) (lf 137998104920076) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8389369933) (lf 118760543928368) (lf 8389369933) (lf 8389369933)) (lf 115457101795695841518534718)) (node (node (lf 1216014781350232070) (lf 1144006672785080360) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 136351858458792) (lf 138005085356148) (lf 136351858458792) (lf 136351858458792)) (lf 7986798631) (lf 3457325)) (node (node (lf 319523) (lf 112161863598126) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 7674584201973245181964) (lf 1630279) (lf 1630279)) (lf 69826438291535) (lf 3482023)) (node (node (lf 128105521160359) (lf 1135019264605519936) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 7674593222366639472676) (lf 1712209) (lf 1712209)) (lf 140204444672215) (lf 1116988376039227438))) (node (node (node (lf 4764917767) (lf 100062001020956) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 81372115238932) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585320401457348688) (lf 140751448506448) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195139)) (node (node (lf 14026907785) (lf 138549740404776) (lf 14026907785) (lf 14026907785)) (node (lf 2056383) (lf 1130538760359821392) (lf 2056383) (lf 2056383)) (lf 57731139051561) (lf 3375425)) (node (node (lf 99517145063557) (lf 139649654702126) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 8560027918612425900046) (lf 44535120453641) (lf 44535120453641)) (lf 7986896979) (lf 3416479)) (node (node (lf 15772000427) (lf 13422411848) (lf 15772000427) (lf 15772000427)) (node (lf 1777875) (lf 118759605174308) (lf 1777875) (lf 1777875)) (lf 2039929) (lf 100066497511478))) (node (node (node (lf 9740205152082650513412) (lf 1135019264605519900) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6936804533563976614036) (lf 90168208261156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1876131) (lf 140753327816812) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 3557007381) (lf 100067101294636) (lf 3557007381) (lf 3557007381)) (node (lf 12685058221) (lf 1108015258960576620) (lf 12685058221) (lf 12685058221)) (lf 1117020815994978472) (lf 3244369)) (node (node (lf 88859811120682653817520134) (lf 117659824472116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012041) (lf 7305649324896429572116) (lf 15638012041) (lf 15638012041)) (lf 13724936103172250566708) (lf 10939269148)) (node (node (lf 90673421238059478307651620) (lf 16643981390) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110881943) (lf 1071975469576732708) (lf 122610110881943) (lf 122610110881943)) (lf 136905641238713) (lf 13691543628)))) (node (node (node (node (lf 1335435) (lf 1144006672784883740) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 137997836484616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810635) (lf 1071975469710950438) (lf 1810635) (lf 1810635)) (lf 141304224719085)) (node (node (lf 11610988683) (lf 783718698434543656) (lf 11610988683) (lf 11610988683)) (node (lf 135801968320663) (lf 138004279394352) (lf 135801968320663) (lf 135801968320663)) (lf 15906676901) (lf 3227941)) (node (node (lf 237595) (lf 98967723868206) (lf 237595) (lf 237595)) (node (lf 1441187619047702576) (lf 1044936277747367944) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 139104127590605) (lf 3342691)) (node (node (lf 26940786663433) (lf 9371909859828724056118) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738445) (lf 118757322522646) (lf 14832738445) (lf 14832738445)) (lf 66528440279127) (lf 11543085091))) (node (node (node (lf 11074183301) (lf 95663954444316) (lf 11074183301) (lf 11074183301)) (node (lf 7717953587) (lf 1130531059214909452) (lf 7717953587) (lf 7717953587)) (node (lf 2072797) (lf 127557845188656) (lf 2072797) (lf 2072797)) (lf 9445881521099734106302)) (node (node (lf 11745222795) (lf 9150485872852442087464) (lf 11745222795) (lf 11745222795)) (node (lf 1007677) (lf 138003206422598) (lf 1007677) (lf 1007677)) (lf 15638257863) (lf 3309875)) (node (node (lf 1368227) (lf 11677581358) (lf 1368227) (lf 1368227)) (node (lf 98530627489893313900199942) (lf 140749837533196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13503516619794991923246) (lf 3277173)) (node (node (lf 128104447385737) (lf 136347495546944) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513254010252525640) (lf 1153012775078117412) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 136905775308983) (lf 819754099167117364))) (node (node (node (lf 11208302727) (lf 112155286831132) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950764670996) (lf 1130533258775068692) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 193520556802128) (lf 1108015263054217324) (lf 193520556802128) (lf 193520556802128)) (lf 3293443)) (node (node (lf 1204243) (lf 783720898397323308) (lf 1204243) (lf 1204243)) (node (lf 1126004373065187498) (lf 138004682965102) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 13282128667113555558440) (lf 3522881)) (node (node (lf 125905692565637) (lf 7896026217641687826484) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 1153011674090078222) (lf 14564270279) (lf 14564270279)) (lf 16309182643) (lf 3359103)) (node (node (lf 8633859947400709554314) (lf 117661435084876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777813) (lf 972886382169604132) (lf 1777813) (lf 1777813)) (lf 206716307161192) (lf 112161125400640))) (node (node (node (lf 13490266249) (lf 138546787237916) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 140754334023716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990891) (lf 9076870070726705397868) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 1237015) (lf 1116987273641459756) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1130538762373087342) (lf 1564735) (lf 1564735)) (lf 15906726091) (lf 3359063)) (node (node (lf 127005338443943) (lf 138550545711156) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302214667) (lf 101165002260500) (lf 5302214667) (lf 5302214667)) (lf 16980549875) (lf 1335324)) (node (node (lf 130304812884133) (lf 14362083414) (lf 130304812884133) (lf 130304812884133)) (node (lf 118211661586583) (lf 9003056033251550101540) (lf 118211661586583) (lf 118211661586583)) (lf 141303956054201) (lf 139648916504654)))) (node (node (node (node (lf 872488965) (lf 918828887084204060) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 138003205914632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056415) (lf 1153051258119880742) (lf 2056415) (lf 2056415)) (lf 9445872513900345131196)) (node (node (lf 13758472325) (lf 98967321215016) (lf 13758472325) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 138005219033136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 3211559)) (node (node (lf 10478164998020038606860) (lf 7896026214343152943150) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 1153049057083326472) (lf 614467) (lf 614467)) (lf 1135037413930598572) (lf 3309929)) (node (node (lf 57727649128485) (lf 1144014369366736950) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028331806791) (lf 140751985098774) (lf 61028331806791) (lf 61028331806791)) (lf 69826975031351) (lf 1144008874291871788))) (node (node (node (lf 1006706695) (lf 963869282075574300) (lf 1006706695) (lf 1006706695)) (node (lf 12282405043) (lf 137998239137806) (lf 12282405043) (lf 12282405043)) (node (lf 8523620447) (lf 140753058463792) (lf 8523620447) (lf 8523620447)) (lf 141304359002361)) (node (node (lf 11745222795) (lf 9371864816135868874792) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 1130537660177088582) (lf 417835) (lf 417835)) (lf 16040911015) (lf 3408183)) (node (node (lf 29140078370853) (lf 117659421818926) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 6051198666989325418510) (lf 127008023060679) (lf 127008023060679)) (lf 131407344877742) (lf 3342711)) (node (node (lf 1044928033423917192) (lf 786496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 118758262046756) (lf 1728595) (lf 1728595)) (lf 140204310323383) (lf 963869287243235380))) (node (node (node (lf 13355835527) (lf 524316) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 137998776008726) (lf 134702322573477) (lf 134702322573477)) (node (lf 827427) (lf 1153049061244076102) (lf 827427) (lf 827427)) (lf 3514795)) (node (node (lf 10134659219) (lf 9371729710346070769708) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 1130533264412213352) (lf 4362575901) (lf 4362575901)) (lf 136904835915977) (lf 3227975)) (node (node (lf 1368103) (lf 918833285130879028) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 140749837549582) (lf 128107132035271) (lf 128107132035271)) (lf 66528306159669) (lf 3506559)) (node (node (lf 24741897609229) (lf 138552156323916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269854691476) (lf 972891879727824932) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 141303956299993) (lf 548928))) (node (node (node (lf 80396297311661228071944203) (lf 1135024762163740700) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 65424633258023) (lf 1130517866820010022) (lf 65424633258023) (lf 65424633258023)) (lf 1876069) (lf 3375385)) (node (node (lf 47832446984211) (lf 9371864818334892130348) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309039) (lf 738665108900970504) (lf 4228309039) (lf 4228309039)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 100617059360903) (lf 100060793143350) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 140747420860436) (lf 1679437) (lf 1679437)) (lf 16980582645) (lf 139648916504604)) (node (node (lf 1062944631225090188) (lf 138552827412566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191327264458147414166) (lf 1153056755543883812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445854497302812229816) (lf 136350381572192))))) (node (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 1144050653250650208) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885001) (lf 1098969576328527910) (lf 16711885001) (lf 16711885001)) (lf 2072827)) (node (node (lf 1155085) (lf 16643981340) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 1130537658029604902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7852564517) (lf 3391773)) (node (node (lf 14429905047) (lf 1144008871808598060) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 747672308155727880) (lf 17114325175) (lf 17114325175)) (lf 68726792429613) (lf 3490145)) (node (node (lf 8486285992611741450374) (lf 9298077847537477845046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027432139) (lf 738672805482364950) (lf 14027432139) (lf 14027432139)) (lf 139104664461493) (lf 810742501865848876))) (node (node (node (lf 2483200005) (lf 1135001672419213340) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622125) (lf 140754333794312) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510321741) (lf 134152767569968) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118)) (node (node (lf 43433863536651) (lf 92365419708456) (lf 43433863536651) (lf 43433863536651)) (node (lf 101717040857256) (lf 138004280049768) (lf 101717040857256) (lf 101717040857256)) (lf 7449927751) (lf 3506473)) (node (node (lf 122058542596238) (lf 11677466670) (lf 122058542596238) (lf 122058542596238)) (node (lf 1679493) (lf 738667307924226060) (lf 1679493) (lf 1679493)) (lf 1957999) (lf 3285391)) (node (node (lf 92919941079177) (lf 13422362688) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 747687701318516772) (lf 61028197523471) (lf 61028197523471)) (lf 136905775538391) (lf 95668451147822))) (node (node (node (lf 2617368583) (lf 918834384642424860) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 1130534357884059662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827031) (lf 118760544862278) (lf 1827031) (lf 1827031)) (lf 17249042680)) (node (node (lf 14026924169) (lf 11275075624) (lf 14026924169) (lf 14026924169)) (node (lf 2056381) (lf 1130533262801600592) (lf 2056381) (lf 2056381)) (lf 1908841) (lf 3473723)) (node (node (lf 99517413531813) (lf 1144009971320225838) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121478) (lf 7305649321597894688782) (lf 126458200121478) (lf 126458200121478)) (lf 7986913395) (lf 3219847)) (node (node (lf 90068884478223274941366282) (lf 1144050653250650176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728659) (lf 140748494602276) (lf 1728659) (lf 1728659)) (lf 9150697582724241866934) (lf 1135006073083625524))) (node (node (node (lf 1122313) (lf 112155421147164) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 1130534358420930582) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892581) (lf 9076861048134287851600) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 1130534364192292972) (lf 4094009373) (lf 4094009373)) (lf 1049465172316979368) (lf 3359055)) (node (node (lf 56628540203047) (lf 963869282075787316) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399305) (lf 6125057704176870785044) (lf 14027399305) (lf 14027399305)) (lf 13724936103172250681396) (lf 94568939094044)) (node (node (lf 59926672416781) (lf 1135024762163740750) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248672278) (lf 9076734923155465437220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141303956283609) (lf 1117002669690388552)))) (node (node (node (node (lf 1138823) (lf 92365419511836) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 1130481580922486792) (lf 61026049777679) (lf 61026049777679)) (node (lf 1007709) (lf 1044936279760633894) (lf 1007709) (lf 1007709)) (lf 2072701)) (node (node (lf 42333143932933) (lf 1144050653250650140) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802102669479) (lf 138001997414448) (lf 135802102669479) (lf 135802102669479)) (lf 15638241445) (lf 3522845)) (node (node (lf 18790662164) (lf 9298276000423524368428) (lf 18790662164) (lf 18790662164)) (node (lf 1441187619047702576) (lf 118756382998536) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 139104127639757) (lf 3195235)) (node (node (lf 26940786663461) (lf 1144014369366589494) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906513101) (lf 8560027923010472411158) (lf 15906513101) (lf 15906513101)) (lf 2023543) (lf 94568939372588))) (node (node (node (lf 10000375941) (lf 918829986595848220) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381414440) (lf 138001058463756) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241755165) (lf 140750776483888) (lf 6241755165) (lf 6241755165)) (lf 141304358953199)) (node (node (lf 9961593105863866925062) (lf 900812289685913640) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516157) (lf 138005219573878) (lf 516157) (lf 516157)) (lf 6912794663) (lf 3359023)) (node (node (lf 352291) (lf 9298077843139431333934) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 972867688861040652) (lf 47834058006599) (lf 47834058006599)) (lf 61029808201775) (lf 3178869)) (node (node (lf 128104447402121) (lf 1144026463994478656) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 972868789983297572) (lf 53331750412365) (lf 53331750412365)) (lf 140204444672183) (lf 1135002774548742190))) (node (node (node (lf 4765048839) (lf 12214255644) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 138001058529300) (lf 64324987297813) (lf 64324987297813)) (node (lf 193520556818524) (lf 127557845844072) (lf 193520556818524) (lf 193520556818524)) (lf 3219847)) (node (node (lf 1712269) (lf 139649252048936) (lf 1712269) (lf 1712269)) (node (lf 1466539) (lf 140754334384208) (lf 1466539) (lf 1466539)) (lf 66527500509225) (lf 3408193)) (node (node (lf 125906229469349) (lf 9372062977818008420398) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 8707601871202370748430) (lf 57729259986953) (lf 57729259986953)) (lf 16577896691) (lf 3441021)) (node (node (lf 11745452171) (lf 13422559304) (lf 11745452171) (lf 11745452171)) (node (lf 2007251) (lf 1044936279626416164) (lf 2007251) (lf 2007251)) (lf 66528440393833) (lf 100066497658934))) (node (node (node (lf 11342520455) (lf 1144026463994478620) (lf 11342520455) (lf 11342520455)) (node (lf 9002857885867424759972) (lf 137999715532836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1925351) (lf 140753998905462) (lf 1925351) (lf 1925351)) (lf 3457291)) (node (node (lf 12147925139) (lf 94563235004460) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 1130538762238869612) (lf 16980091061) (lf 16980091061)) (lf 1925227) (lf 3162451)) (node (node (lf 88859811120685952352403462) (lf 9371909858729212428340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668971721) (lf 7674584206371291693076) (lf 128107668971721) (lf 128107668971721)) (lf 139104933028083) (lf 10939383836)) (node (node (lf 90673421238057828838834188) (lf 16912449614) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135804250415303) (lf 1108004266595762212) (lf 135804250415303) (lf 135804250415303)) (lf 136905641107641) (lf 639011)))) (node (node (node (node (lf 1335443) (lf 783720896249823260) (lf 1335443) (lf 1335443)) (node (lf 131403384971407) (lf 138001058430984) (lf 131403384971407) (lf 131403384971407)) (node (lf 2056413) (lf 140751985229862) (lf 2056413) (lf 2056413)) (lf 141304224719037)) (node (node (lf 13758472331) (lf 783718700582027304) (lf 13758472331) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 138004547862576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2007269) (lf 3260709)) (node (node (lf 10478020865789331144716) (lf 9371756733043346669614) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 175926223028272) (lf 140749837500424) (lf 175926223028272) (lf 175926223028272)) (lf 139104127590573) (lf 3178857)) (node (node (lf 57727649128487) (lf 12214599734) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480269) (lf 140747555078166) (lf 15906480269) (lf 15906480269)) (lf 66528440148023) (lf 11544059948))) (node (node (node (lf 1220741) (lf 11677319196) (lf 1220741) (lf 1220741)) (node (lf 3691405331) (lf 1130534357749841932) (lf 3691405331) (lf 3691405331)) (node (lf 16980353229) (lf 130856380121136) (lf 16980353229) (lf 16980353229)) (lf 9445881521099733975230)) (node (node (lf 1171591) (lf 9371846801737359360040) (lf 1171591) (lf 1171591)) (node (lf 516147) (lf 1130531063107223622) (lf 516147) (lf 516147)) (lf 15638257831) (lf 3391797)) (node (node (lf 1400995) (lf 1135002771931119662) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 972891878117212172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773485231) (lf 3309941)) (node (node (lf 128105521160329) (lf 138546787237952) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513262256791076936) (lf 101166076002340) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 140204310421719) (lf 98966985769012))) (node (node (node (lf 13355786375) (lf 5235015708) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 1130534358286712852) (lf 101716973740197) (lf 101716973740197)) (node (lf 843877) (lf 140753327554668) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 1543675923) (lf 783720899605282860) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 138005085618292) (lf 1548349) (lf 1548349)) (lf 108807751456828358694338600) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 819754094670823476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 101164599607310) (lf 15638012103) (lf 15638012103)) (lf 9224480056519836713138) (lf 3383707)) (node (node (lf 1417261) (lf 13690994764) (lf 1417261) (lf 1417261)) (node (lf 16443449493) (lf 8560181053094384680996) (lf 16443449493) (lf 16443449493)) (lf 141303956300021) (lf 10939383872))) (node (node (node (lf 900812293645844612) (lf 139646433083420) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424645268) (lf 137999849750566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1925283) (lf 9076897092324469669996) (lf 1925283) (lf 1925283)) (lf 3162383)) (node (node (lf 5838659603) (lf 1135001672419377196) (lf 5838659603) (lf 5838659603)) (node (lf 4362592311) (lf 140754334629998) (lf 4362592311) (lf 4362592311)) (lf 15906726059) (lf 3490135)) (node (node (lf 100616656707719) (lf 139650057355316) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772262603) (lf 118757188304916) (lf 15772262603) (lf 15772262603)) (lf 139104664576181) (lf 548892)) (node (node (lf 130303739076749) (lf 1117010363385905238) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 9076843009546522525732) (lf 122609976533143) (lf 122609976533143)) (lf 136904835801273) (lf 1144031964036055126)))) (node (node (node (node (lf 1409359877) (lf 94563234840604) (lf 1409359877) (lf 1409359877)) (node (lf 1071952929991475342) (lf 1130531058946473992) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728715) (lf 108863999754288) (lf 1728715) (lf 1728715)) (lf 9445872513900345000124)) (node (node (lf 13758734477) (lf 7379517376979811090472) (lf 13758734477) (lf 13758734477)) (node (lf 101717107974313) (lf 17181925424) (lf 101717107974313) (lf 101717107974313)) (lf 7449944167) (lf 3227943)) (node (node (lf 1237135) (lf 819750796135940142) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 9076861008551869251592) (lf 680003) (lf 680003)) (lf 1067481769849749676) (lf 3342697)) (node (node (lf 57727112224777) (lf 138550679928886) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523106831) (lf 1153049058022850582) (lf 44535523106831) (lf 44535523106831)) (lf 65427854778423) (lf 810743601377476654))) (node (node (node (lf 1543577607) (lf 12080021532) (lf 1543577607) (lf 1543577607)) (node (lf 12148170899) (lf 138001058480142) (lf 12148170899) (lf 12148170899)) (node (lf 6376054863) (lf 1108015258624950320) (lf 6376054863) (lf 6376054863)) (lf 141304291885304)) (node (node (lf 11745222791) (lf 11274928168) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558540946620442) (lf 1130538759688732742) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16577781959) (lf 3424567)) (node (node (lf 88253503491431971867082756) (lf 9150548926545760272430) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126458200129735) (lf 6051207674188580175886) (lf 126458200129735) (lf 126458200129735)) (lf 139654017663150) (lf 3424633)) (node (node (lf 1044936279962468488) (lf 138546787385408) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7718232147) (lf 1044925280483147812) (lf 7718232147) (lf 7718232147)) (lf 140204310192311) (lf 98966986031156))) (node (node (node (lf 11208417415) (lf 136347495432220) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 138001058545686) (lf 103916265447589) (lf 103916265447589)) (node (lf 843843) (lf 9076861042636729712710) (lf 843843) (lf 843843)) (lf 3547567)) (node (node (lf 12013707411) (lf 6715425585324827770924) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 1130534363923857512) (lf 8389140541) (lf 8389140541)) (lf 136904835915945) (lf 3293511)) (node (node (lf 30239724216359) (lf 12080119860) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 972891878251429902) (lf 128107668906183) (lf 128107668906183)) (lf 68727597867109) (lf 3539327)) (node (node (lf 59926403964941) (lf 139651667968076) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 8560226089090658467876) (lf 1761367) (lf 1761367)) (lf 141303956299961) (lf 136350381572160))) (node (node (node (lf 9597722763) (lf 1144031961552699420) (lf 9597722763) (lf 9597722763)) (node (lf 34638307581975) (lf 138003206160422) (lf 34638307581975) (lf 34638307581975)) (lf 7315726437) (lf 3408153)) (node (node (lf 12282159251) (lf 11543363628) (lf 12282159251) (lf 12282159251)) (node (lf 8523341879) (lf 828752500516749320) (lf 8523341879) (lf 8523341879)) (lf 1941613) (lf 3375457)) (node (node (lf 127005875364007) (lf 100062001102902) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 140749837598740) (lf 59928551710733) (lf 59928551710733)) (lf 139104933028021) (lf 900812295390167080)) (node (node (lf 1062952877763674252) (lf 139652339056726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798002144061571222) (lf 101166210220070) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9187586568371679461560) (lf 138549404860512))))) (node (node (node (node (node (lf 1138821) (lf 1135043456478969976) (lf 1138821) (lf 1138821)) (node (lf 61026184060967) (lf 138555109113976) (lf 61026184060967) (lf 61026184060967)) (node (lf 136354006221000) (lf 140748628820006) (lf 136354006221000) (lf 136354006221000)) (lf 2089211)) (node (node (lf 24740957888523) (lf 16912449564) (lf 24740957888523) (lf 24740957888523)) (node (lf 11437512784544503480342) (lf 1130538757541249062) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15906709733) (lf 3440925)) (node (node (lf 963870385950048390) (lf 136350985551916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 828753600028393480) (lf 1564847) (lf 1564847)) (lf 68726792233005) (lf 3514795)) (node (node (lf 8486322021408760414342) (lf 9371864823832450269238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906480331) (lf 7305649325995941199894) (lf 15906480331) (lf 15906480331)) (lf 16980549813) (lf 819749701120606252))) (node (node (node (lf 10000343173) (lf 1144008871808172060) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622121) (lf 1130484879725854732) (lf 35737416622121) (lf 35737416622121)) (node (lf 8389402717) (lf 135252279214128) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902398014)) (node (node (lf 43433863536647) (lf 11274813480) (lf 43433863536647) (lf 43433863536647)) (node (lf 136351858475188) (lf 138004548485228) (lf 136351858475188) (lf 136351858475188)) (lf 7449927719) (lf 3309867)) (node (node (lf 1335331) (lf 109962840309806) (lf 1335331) (lf 1335331)) (node (lf 15369609349) (lf 828752500785184780) (lf 15369609349) (lf 15369609349)) (lf 69826438324303) (lf 3309935)) (node (node (lf 128104447402149) (lf 13690830912) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 828753601907441700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905775538359) (lf 11678277678))) (node (node (node (lf 4764852231) (lf 100060793061404) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 140754333843470) (lf 1482805) (lf 1482805)) (node (lf 2089183) (lf 140750777417798) (lf 2089183) (lf 2089183)) (lf 3162371)) (node (node (lf 1712271) (lf 1144006672785342504) (lf 1712271) (lf 1712271)) (node (lf 1564851) (lf 1130534362313244752) (lf 1564851) (lf 1564851)) (lf 66527500754985) (lf 3506491)) (node (node (lf 95119098552453) (lf 136351119769646) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 7674584203072756809742) (lf 1646665) (lf 1646665)) (lf 7852679251) (lf 3375485)) (node (node (lf 11745468587) (lf 1144052852273938496) (lf 11745468587) (lf 11745468587)) (node (lf 16309215443) (lf 891813892295540772) (lf 16309215443) (lf 16309215443)) (lf 9372063017957162926262) (lf 1144013272338382900))) (node (node (node (lf 2751537159) (lf 13690830876) (lf 2751537159) (lf 2751537159)) (node (lf 103915996881045) (lf 140754333909014) (lf 103915996881045) (lf 103915996881045)) (node (lf 1925349) (lf 140753059381352) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 1946329107) (lf 7527091331768779194412) (lf 1946329107) (lf 1946329107)) (node (lf 8389107757) (lf 1130537662727225452) (lf 8389107757) (lf 8389107757)) (lf 9150634525732254580904) (lf 3457359)) (node (node (lf 88858040197222780681601030) (lf 12080234548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 738671705970737172) (lf 15638143177) (lf 15638143177)) (lf 13724918087124272316468) (lf 95668450738204)) (node (node (lf 59926403915789) (lf 1144031961552699470) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248573974) (lf 1153035864822644772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141303956283577) (lf 1144024267454660680)))) (node (node (node (node (lf 1335431) (lf 11274616860) (lf 1335431) (lf 1335431)) (node (lf 91276186993368266130636814) (lf 1130485978969063432) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 104576584825608356753915930) (lf 8560226090190170095654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675216444)) (node (node (lf 42334217805837) (lf 1144052852273938460) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 138002668585008) (lf 135802102669463) (lf 135802102669463)) (lf 16443613413) (lf 3178789)) (node (node (lf 18790662152) (lf 6715425586424339398702) (lf 18790662152) (lf 18790662152)) (node (lf 1441187619047702576) (lf 1044909887320358920) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 139104127639725) (lf 3260771)) (node (node (lf 22542605918217) (lf 963870382258569270) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432077) (lf 1153011674626949142) (lf 14027432077) (lf 14027432077)) (lf 69827109511255) (lf 963864889196724268))) (node (node (node (lf 11074117765) (lf 95662746484764) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 1130517865075179532) (lf 1466419) (lf 1466419)) (node (lf 8389369885) (lf 118761215098928) (lf 8389369885) (lf 8389369885)) (lf 141304358953183)) (node (node (lf 1216014783430647814) (lf 7896107275837910876200) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 499763) (lf 17181925560) (lf 499763) (lf 499763)) (lf 16040927463) (lf 3178801)) (node (node (lf 417827) (lf 9371864819434403758126) (lf 417827) (lf 417827)) (node (lf 56630687948871) (lf 8560027917512914272268) (lf 56630687948871) (lf 56630687948871)) (lf 69826438094895) (lf 3195253)) (node (node (lf 101716168319113) (lf 117653516173376) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412361) (lf 8560036937906308562980) (lf 53331750412361) (lf 53331750412361)) (lf 136905775440087) (lf 1144009971319816227))) (node (node (node (lf 9597689991) (lf 1135007169977434140) (lf 9597689991) (lf 9597689991)) (node (lf 11363464594523139899412) (lf 1130512368053829652) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1585320401457348688) (lf 135254427238518) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907)) (node (node (lf 1712265) (lf 9372080988917983051816) (lf 1712265) (lf 1712265)) (node (lf 2056371) (lf 138004280311912) (lf 2056371) (lf 2056371)) (lf 13282196222757368004680) (lf 3440961)) (node (node (lf 99517413499013) (lf 9372080992216517935150) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 9002749776382260445198) (lf 57729796874249) (lf 57729796874249)) (lf 16577880275) (lf 3506557)) (node (node (lf 15772016811) (lf 13690847308) (lf 15772016811) (lf 15772016811)) (node (lf 1728661) (lf 140749837729828) (lf 1728661) (lf 1728661)) (lf 206716307161204) (lf 1116992774085738550))) (node (node (node (lf 13490004103) (lf 117653516173340) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 1130517866685792292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1990887) (lf 9076861061328427384936) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 12147925125) (lf 963864884029161516) (lf 12147925125) (lf 12147925125)) (node (lf 16980091053) (lf 140754334613612) (lf 16980091053) (lf 16980091053)) (lf 7449976939) (lf 3277139)) (node (node (lf 100617059377319) (lf 12080382004) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769480) (lf 8560027921910960783380) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16712114419) (lf 117658683621404)) (node (node (lf 130303739125925) (lf 17046683726) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441649815) (lf 140751985213476) (lf 119311441649815) (lf 119311441649815)) (lf 141303956185305) (lf 639043)))) (node (node (node (node (lf 729663413244969092) (lf 819749693805658140) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 131403384938639) (lf 1130512367248523272) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827027) (lf 1153049059096592422) (lf 1827027) (lf 1827027)) (lf 141304224653533)) (node (node (lf 112711552835723) (lf 95668786282536) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925158) (lf 138004682096688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443547813) (lf 3309861)) (node (node (lf 10478164980977407000588) (lf 7527091332868290822190) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223011888) (lf 1044953869933412360) (lf 175926223011888) (lf 175926223011888)) (lf 139104127393965) (lf 3211625)) (node (node (lf 57727112241161) (lf 1116992771199860790) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 140749837615126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826975260727) (lf 1116987276527599660))) (node (node (node (lf 1351813) (lf 1135002771930857500) (lf 1351813) (lf 1351813)) (node (lf 7717969971) (lf 1130537656284774412) (lf 7717969971) (lf 7717969971)) (node (lf 6510338135) (lf 17181638704) (lf 6510338135) (lf 6510338135)) (lf 9445881521099197104318)) (node (node (lf 11745222791) (lf 918826689403387944) (lf 11745222791) (lf 11745222791)) (node (lf 516123) (lf 1130533262130511942) (lf 516123) (lf 516123)) (lf 16577847527) (lf 3424565)) (node (node (lf 1466531) (lf 1144009971320078382) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 140751985016844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140203773452463) (lf 3162487)) (node (node (lf 828755251310133384) (lf 139646433083456) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027432137) (lf 891802890870849572) (lf 14027432137) (lf 14027432137)) (lf 140204310421687) (lf 918833290969448500))) (node (node (node (lf 10134610055) (lf 117653516058652) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 140754333892628) (lf 101716973740181) (lf 101716973740181)) (node (lf 876645) (lf 140753998643318) (lf 876645) (lf 876645)) (lf 3449251)) (node (node (lf 3422724115) (lf 95669054717996) (lf 3422724115) (lf 3422724115)) (node (lf 4362575925) (lf 138005219836022) (lf 4362575925) (lf 4362575925)) (lf 13282196222757367775272) (lf 3162439)) (node (node (lf 8412526037914533249156) (lf 100067638165556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512009) (lf 1062927584633159694) (lf 13490512009) (lf 13490512009)) (lf 2007157) (lf 3408255)) (node (node (lf 26941055131685) (lf 1135019264605683788) (lf 26941055131685) (lf 26941055131685)) (node (lf 1810581) (lf 9002902910864219226148) (lf 1810581) (lf 1810581)) (lf 136905775554745) (lf 10939531328))) (node (node (node (lf 1138699) (lf 14362001436) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 138001058676774) (lf 1499191) (lf 1499191)) (lf 1990819) (lf 3211535)) (node (node (lf 5838659591) (lf 112161729380396) (lf 5838659591) (lf 5838659591)) (node (lf 4362592303) (lf 140754334679156) (lf 4362592303) (lf 4362592303)) (lf 16040943819) (lf 3359067)) (node (node (lf 127005875314855) (lf 9372080995515052818484) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 1044916484390125588) (lf 13758980235) (lf 13758980235)) (lf 16443662517) (lf 136350381572124)) (node (node (lf 846771849111306380) (lf 1144031961552781398) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804116066455) (lf 1153049058962374692) (lf 135804116066455) (lf 135804116066455)) (lf 9445854497302812360920) (lf 786467)))) (node (node (node (node (lf 2483101701) (lf 94564442800156) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260750) (lf 1130534357481406472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056403) (lf 14497022000) (lf 2056403) (lf 2056403)) (lf 9445872513899808129212)) (node (node (lf 112711552835717) (lf 100066832859176) (lf 112711552835717) (lf 112711552835717)) (node (lf 136901614297269) (lf 138001998348358) (lf 136901614297269) (lf 136901614297269)) (lf 7986815079) (lf 3309863)) (node (node (lf 1564823) (lf 100067235512366) (lf 1564823) (lf 1564823)) (node (lf 1679561) (lf 1153051256106614792) (lf 1679561) (lf 1679561)) (lf 1135037413930401964) (lf 3195245)) (node (node (lf 57727649128457) (lf 139650191573046) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028331806735) (lf 9076861016248450646038) (lf 61028331806735) (lf 61028331806735)) (lf 113039213253971786519593014) (lf 819750800632234030))) (node (node (node (lf 2617319431) (lf 1135006070465789980) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 1130512367651176462) (lf 16308936883) (lf 16308936883)) (node (lf 8523604055) (lf 140753326932016) (lf 8523604055) (lf 8523604055)) (lf 141304291885304)) (node (node (lf 1171597) (lf 963862685677174824) (lf 1171597) (lf 1171597)) (node (lf 1564861) (lf 140754334302278) (lf 1564861) (lf 1564861)) (lf 16577781927) (lf 3506487)) (node (node (lf 88255274378863047984037892) (lf 9298122879135705120814) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117661167575174) (lf 6125057700878335901710) (lf 117661167575174) (lf 117661167575174)) (lf 139654017630382) (lf 3449251)) (node (node (lf 1044936279962452104) (lf 16643981376) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12470512451469747699730) (lf 1071946878650023972) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9372063017957968363734) (lf 12080021539))) (node (node (node (lf 13355901063) (lf 138546787123228) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 1130512368188047382) (lf 103916265447573) (lf 103916265447573)) (node (lf 843811) (lf 1044953874765250640) (lf 843811) (lf 843811)) (lf 3383707)) (node (node (lf 12013723795) (lf 810742495222071340) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 1130537662458789992) (lf 4094074925) (lf 4094074925)) (lf 136904835899561) (lf 3342663)) (node (node (lf 56628003282983) (lf 1144013269854847028) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125705) (lf 140751985033230) (lf 119310502125705) (lf 119310502125705)) (lf 68727597867061) (lf 95668450910254)) (node (node (lf 33538393350181) (lf 9372081008709192351820) (lf 33538393350181) (lf 33538393350181)) (node (lf 65426781003847) (lf 8707800041680603316260) (lf 65426781003847) (lf 65426781003847)) (lf 136905775456473) (lf 138549404860480))) (node (node (node (lf 13624254603) (lf 786460) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 1130531060959739942) (lf 65424633159703) (lf 65424633159703)) (lf 7852597349) (lf 3424537)) (node (node (lf 14429642899) (lf 1135001672419491884) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 7674584199774221926408) (lf 8523341871) (lf 8523341871)) (lf 68726792478797) (lf 3408225)) (node (node (lf 127005338427527) (lf 12214337590) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162573) (lf 9076861015148939018260) (lf 59928820162573) (lf 59928820162573)) (lf 136905641205941) (lf 963862690173468712)) (node (node (lf 8707709974640019669132) (lf 16643981408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798001593970114710) (lf 936839987327270950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445854496202495295672) (lf 139648916504672))))) (node (node (node (node (node (lf 1204357) (lf 1144052854756982908) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 139654620758136) (lf 61026184060943) (lf 61026184060943)) (node (lf 778333) (lf 891813892429758502) (lf 778333) (lf 778333)) (lf 2056435)) (node (node (lf 42333143932939) (lf 17046683676) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015777091751) (lf 140754334040102) (lf 105015777091751) (lf 105015777091751)) (lf 16443580645) (lf 3473693)) (node (node (lf 1543675913) (lf 138550008840236) (lf 1543675913) (lf 1543675913)) (node (lf 17114325167) (lf 972868788104249352) (lf 17114325167) (lf 17114325167)) (lf 13429788191944845590604) (lf 3539297)) (node (node (lf 8486322024707295297670) (lf 12214452278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 7674584207470803320854) (lf 13758980237) (lf 13758980237)) (lf 16443547829) (lf 94562295316515))) (node (node (node (lf 11074084997) (lf 810743593928343580) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 1130494775330652172) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321693) (lf 17181376560) (lf 6510321693) (lf 6510321693)) (lf 14093884496544365527102)) (node (node (lf 1215997189164187654) (lf 1116985074618204200) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 136351858475176) (lf 138004682702958) (lf 136351858475176) (lf 136351858475176)) (lf 7986798663) (lf 3391789)) (node (node (lf 303139) (lf 918829986730311726) (lf 303139) (lf 303139)) (node (lf 125358017413252) (lf 7305649320498383061004) (lf 125358017413252) (lf 125358017413252)) (lf 61030076637231) (lf 3342703)) (node (node (lf 101716168335497) (lf 1117004865827602496) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 7305658340891777351716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140204444672231) (lf 11677491246))) (node (node (node (lf 2617434119) (lf 963870381587218460) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 1130494775867523092) (lf 29140480991253) (lf 29140480991253)) (node (lf 1585320401457348688) (lf 118761215950928) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3187075)) (node (node (lf 1155209) (lf 136350717116456) (lf 1155209) (lf 1155209)) (node (lf 1564843) (lf 1130537660848177232) (lf 1564843) (lf 1564843)) (lf 66527500738633) (lf 3350935)) (node (node (lf 125905692598437) (lf 138550143057966) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 972867688995258382) (lf 57729796874311) (lf 57729796874311)) (lf 7852679219) (lf 3391869)) (node (node (lf 11611234443) (lf 112163608428616) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 936849888569327652) (lf 14430134419) (lf 14430134419)) (lf 9372058511608756486326) (lf 100066497396790))) (node (node (node (lf 4899282953) (lf 1117004865827602460) (lf 4899282953) (lf 4899282953)) (node (lf 134702322458773) (lf 1130494776941264932) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990885) (lf 1108015265201700972) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 1946329093) (lf 7896026213243641315372) (lf 1946329093) (lf 1946329093)) (node (lf 8389107741) (lf 1108015258624950299) (lf 8389107741) (lf 8389107741)) (lf 1117020816129196200) (lf 3178833)) (node (node (lf 88859811084653856798556166) (lf 1144013269854961716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270217) (lf 828752501322055700) (lf 14564270217) (lf 14564270217)) (lf 13724936101522781798452) (lf 100066497314844)) (node (node (lf 90671650296583557193433100) (lf 786510) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311441748119) (lf 1044953871812460580) (lf 119311441748119) (lf 119311441748119)) (lf 136905641238745) (lf 13690830883)))) (node (node (node (node (lf 1204363) (lf 1134999473395925020) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 1130494775062216712) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1827037) (lf 1044953871946678310) (lf 1827037) (lf 1827037)) (lf 14020088513050138345532)) (node (node (lf 9887797121270128132100) (lf 7379472340983537303592) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 100617327796375) (lf 16846094384) (lf 100617327796375) (lf 100617327796375)) (lf 1941733) (lf 3195173)) (node (node (lf 18790645768) (lf 7896017207143898185774) (lf 18790645768) (lf 18790645768)) (node (lf 175926223028284) (lf 140746615554056) (lf 175926223028284) (lf 175926223028284)) (lf 130307900154029) (lf 3309923)) (node (node (lf 57727112241189) (lf 117659958689846) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611405) (lf 101165136478230) (lf 15906611405) (lf 15906611405)) (lf 69827109511223) (lf 94568939520044))) (node (node (node (lf 1155205) (lf 963865983540641820) (lf 1155205) (lf 1155205)) (node (lf 3691421747) (lf 138003205947404) (lf 3691421747) (lf 3691421747)) (node (lf 1810637) (lf 1044949469739221040) (lf 1810637) (lf 1810637)) (lf 141304358887647)) (node (node (lf 1171595) (lf 109962437656616) (lf 1171595) (lf 1171595)) (node (lf 499739) (lf 1130517868967493702) (lf 499739) (lf 499739)) (lf 16577798375) (lf 3244337)) (node (node (lf 1351843) (lf 963865983540903982) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 101164465389580) (lf 47834057990151) (lf 47834057990151)) (lf 13503584176538450182190) (lf 3228021)) (node (node (lf 128105521160357) (lf 639040) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750395977) (lf 9076545771971115532324) (lf 53331750395977) (lf 53331750395977)) (lf 136905775440055) (lf 1144009973803499566))) (node (node (node (lf 10134560903) (lf 1144014369366392860) (lf 10134560903) (lf 10134560903)) (node (lf 11363716799950764785684) (lf 1130531059751780372) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 193520556818512) (lf 17181638840) (lf 193520556818512) (lf 193520556818512)) (lf 3260675)) (node (node (lf 114358739894408) (lf 6715398563727063498796) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056363) (lf 138004548747372) (lf 2056363) (lf 2056363)) (lf 13282196222757368004648) (lf 3506497)) (node (node (lf 125906229502117) (lf 819754092523339828) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 9076536752677232869390) (lf 14027399367) (lf 14027399367)) (lf 16577880243) (lf 3539325)) (node (node (lf 15771984011) (lf 1135019264605536332) (lf 15771984011) (lf 15771984011)) (node (lf 2007257) (lf 7674737337554715590692) (lf 2007257) (lf 2007257)) (lf 1693419988264583272) (lf 1144014371850010678))) (node (node (node (lf 11342520453) (lf 639004) (lf 11342520453) (lf 11342520453)) (node (lf 9002839869819446395028) (lf 1130531060825522212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1892515) (lf 1153056760107286632) (lf 1892515) (lf 1892515)) (lf 3195149)) (node (node (lf 98966046916740) (lf 11543248940) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551150149804) (lf 1130537662861443182) (lf 138551150149804) (lf 138551150149804)) (lf 16040960235) (lf 3293523)) (node (node (lf 96218610196615) (lf 136351522422836) (lf 96218610196615) (lf 96218610196615)) (node (lf 5302231115) (lf 747678905225494548) (lf 5302231115) (lf 5302231115)) (lf 136905641320629) (lf 10939531292)) (node (node (lf 130303739125901) (lf 1144052852273938510) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804250415255) (lf 8781695104366632828964) (lf 135804250415255) (lf 135804250415255)) (lf 141303956185273) (lf 138549404860494)))) (node (node (node (node (lf 1089541) (lf 94562295316508) (lf 1089541) (lf 1089541)) (node (lf 855780147877691534) (lf 1130517864806744072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827019) (lf 9076861025044543668262) (lf 1827019) (lf 1827019)) (lf 9445872513900345131228)) (node (node (lf 11610988677) (lf 9371729708147047514152) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925142) (lf 138005084799024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876133) (lf 3162407)) (node (node (lf 10478164998020038606868) (lf 819750794927980590) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 581699) (lf 140751984984072) (lf 581699) (lf 581699)) (lf 1135037413930598604) (lf 3228009)) (node (node (lf 26940786647049) (lf 1135007169977778230) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806795) (lf 972891878788300822) (lf 61028331806795) (lf 61028331806795)) (lf 65428660084791) (lf 1135001675037114412))) (node (node (node (lf 1105927) (lf 1144009971319816220) (lf 1105927) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 140754333827084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510338127) (lf 1099005860212703280) (lf 6510338127) (lf 6510338127)) (lf 9408965512754617893054)) (node (node (lf 1433743) (lf 112161460944936) (lf 1433743) (lf 1433743)) (node (lf 1007679) (lf 1130534361642156102) (lf 1007679) (lf 1007679)) (lf 16040911047) (lf 3359031)) (node (node (lf 1351717) (lf 963865984212058158) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 9076861010750892507148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139654017663206) (lf 3252619)) (node (node (lf 1044936279962468516) (lf 14362001472) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027423944) (lf 936838887815643172) (lf 14027423944) (lf 14027423944)) (lf 140204310323415) (lf 98966985883700))) (node (node (node (lf 11208351879) (lf 6442975260) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 1130494776001740822) (lf 99517816152213) (lf 99517816152213)) (node (lf 942181) (lf 140751985492038) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 5570207763) (lf 9297942734051098345516) (lf 5570207763) (lf 5570207763)) (node (lf 4362575917) (lf 17181925592) (lf 4362575917) (lf 4362575917)) (lf 13282196222757233557544) (lf 3211591)) (node (node (lf 8412526040113556504708) (lf 9371765743541136310324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013063) (lf 118759604994062) (lf 119311039013063) (lf 119311039013063)) (lf 68727597867123) (lf 3441023)) (node (node (lf 26941055131661) (lf 1144026463994642508) (lf 26941055131661) (lf 26941055131661)) (node (lf 2007189) (lf 1153030367264423972) (lf 2007189) (lf 2007189)) (lf 141303956300009) (lf 1335360))) (node (node (node (lf 1006739467) (lf 1117010363385823260) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 1130512369261789222) (lf 30239992635415) (lf 30239992635415)) (lf 1089999768121016482) (lf 3244303)) (node (node (lf 5838921751) (lf 9298077842039919706156) (lf 5838921751) (lf 5838921751)) (node (lf 8523358271) (lf 140754334695542) (lf 8523358271) (lf 8523358271)) (lf 16040943787) (lf 3391835)) (node (node (lf 127004935774343) (lf 918834384642506806) (lf 127004935774343) (lf 127004935774343)) (node (lf 128656552321162) (lf 1098959680723877908) (lf 128656552321162) (lf 128656552321162)) (lf 139104933028069) (lf 138549404860444)) (node (node (lf 1062952877763674276) (lf 136353804124246) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9076798002144061571270) (lf 9076861023945032040484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854497302812360888) (lf 786499)))) (node (node (node (node (lf 1409392645) (lf 11543085084) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 1130537656016338952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2056395) (lf 127555697705008) (lf 2056395) (lf 2056395)) (lf 9335178535360133824700)) (node (node (lf 918828891447050372) (lf 9297978760649094119464) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614297257) (lf 138002669437008) (lf 136901614297257) (lf 136901614297257)) (lf 7047274567) (lf 3326247)) (node (node (lf 1826967) (lf 9371765740242601426990) (lf 1826967) (lf 1826967)) (node (lf 1876169) (lf 6051171644292049518604) (lf 1876169) (lf 1876169)) (lf 9298226494919463764140) (lf 3244397)) (node (node (lf 10920940888539839889416) (lf 9298276005921082507318) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 43435743043599) (lf 1153051257046138902) (lf 43435743043599) (lf 43435743043599)) (lf 113038991888536552793096246) (lf 95668450885678))) (node (node (node (lf 4764803079) (lf 1144013269854748700) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 1130517865209397262) (lf 12282388627) (lf 12282388627)) (node (lf 8523604047) (lf 140753863868464) (lf 8523604047) (lf 8523604047)) (lf 17249059068)) (node (node (lf 14026924173) (lf 117659019165736) (lf 14026924173) (lf 14026924173)) (node (lf 1548467) (lf 138003206504528) (lf 1548467) (lf 1548467)) (lf 15503777959) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 9371909855430677545006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126457260597382) (lf 738668407435853838) (lf 126457260597382) (lf 126457260597382)) (lf 1144045712696983726) (lf 3539321)) (node (node (lf 1400875) (lf 16912449600) (lf 1400875) (lf 1400875)) (node (lf 1761491) (lf 1098968476816900132) (lf 1761491) (lf 1761491)) (lf 9372063017957968363702) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 139646432968732) (lf 13356032135) (lf 13356032135)) (node (lf 134702859493557) (lf 1130531059885998102) (lf 134702859493557) (lf 134702859493557)) (node (lf 942147) (lf 1098997070293794896) (lf 942147) (lf 942147)) (lf 3178761)) (node (node (lf 14161207443) (lf 7896017206044386557996) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 1130538761970434152) (lf 4094074909) (lf 4094074909)) (lf 1117020816129425608) (lf 3391821)) (node (node (lf 30239321546759) (lf 112162266251316) (lf 30239321546759) (lf 30239321546759)) (node (lf 14564335817) (lf 9076861011850404134926) (lf 14564335817) (lf 14564335817)) (lf 66528306044981) (lf 10939293760)) (node (node (lf 26941055082509) (lf 14362001486) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426780905495) (lf 8781587017975575740452) (lf 65426780905495) (lf 65426780905495)) (lf 136905775456441) (lf 139646432968739))) (node (node (node (lf 11476787339) (lf 138546787385372) (lf 11476787339) (lf 11476787339)) (node (lf 11437260579116744491030) (lf 1130533259983028262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7047258149) (lf 3490073)) (node (node (lf 12282159239) (lf 117659287601196) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 972867688592605192) (lf 12819292335) (lf 12819292335)) (lf 68726792478765) (lf 3440993)) (node (node (lf 6715398561535624495238) (lf 918834385984782390) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285802504266) (lf 1153051256911921172) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16712114357) (lf 11275624488)) (node (node (lf 1062952877763625100) (lf 16912449632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564384969) (lf 118758396264486) (lf 14564384969) (lf 14564384969)) (lf 1024123) (lf 16644333688))))))
set_option maxRecDepth 524288 in
private def p22782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12cc2568ba917be2f646bf80690cce1be434e8d8302cd33665ec84791a0d13ae5ed8cd909d51c2e3a1870b08c1364609881848e6b1cac3a087349b1f12c41a9848909c91c9636d85310df21c9266ccbc719b236365d48d8b83222eda66cc4b319b236265c38d7517b113ae5ed8cc109d5361e277851a8a5f0a2c0c244eb97b614bc5d48d6b09d535ee277853889d72f3c27585419afe2f62275c4ab025200fc18b80691a22198433486670e861b1c37c870b0dba1a7419a8d6d02ce08042a08be30b2e118427585271af51506255812902ce080418b85409b0b0f6c13a81048a5f2f6c2978d6b9b022f1a297cbdb096614bc2428d85178d15062578d6b08e2150423085270a722f7a6c2c1a909c114be5ed8cc10a5d360e1028bb69b0317bc5f24d7d839a0b426b8c4b106b60cfa297cbdd17b62f3c2978bd89adb04a425581689ab712cc66c47279ab62f7a297c03f1afe01a433486c70dba0c5c6b88ba90a5e2f8c6a88b87096633645e3452f807e35fc03486690d8e1c9c6b88ba90dba1774297828b178d14be2598131030e08045f28d6d0a5e128c5ef862b193514be18b833507b61704310862b17be13b42974d71807e35fc0348d711af935fe00d8d729afb2f8c2558129062e198433486670e861b1c37c870b0dba1a7419a816902ce165c100846109d613b46bdcbdf1af312b429c4d719ae235de5c38d75820e35ce1e88b6a9ae312ac094803f062e0fbc5e3828d020a034406c8b6b003601a468886610cce1d0c37c86490d3a00040b380a302362d126b7c20302cd35b618b85c31a560f6c5ef84a3066935ae18b8129095605a419a827507b6170a6b4c0d10209354e6a9869e9acf17241f784049acb1be434e4d638be22f926b0c12902d235540b3827517c608041f4c4b50c5634ac238853e87cf0fa41f384209abf33fc3894d5d840a059a6adc62b17c935662df853308ed32c602f8cb09aaf0efc1fd4d5584fa34ea6a9c6c70e36133a6a8c4a707be0cd26a7c6f90ccd353602780729a9712ec02983409a93121c2f484e49a8f010403b80009a7704a469d4d45840214ea6a1c1290406059c0538d418d3634fe39b86769a7b0fb41a04d3b8942011c0b44273829203b4137c273057e09ba651c05f194534e61b08d378912137a290c0d901dd147629084650a391aa639486a89a6b127c269421183820842699c49702ad0f361e684208927124c2c44d3185fe0a4a697c6c70e35171630286030c7917062e0846d0b8934b625e81868eaf0a043ab86bb8e7a1aea695c4b50c5616fa694c3c10aa5349e38a872d8e861cb2692c133038e0052688c03f1a21348e2558333862e0cca690c31700960cd2398c7230e61347e11c82d09a3b04c425c84769a3714f432f4d098692342268cc1a7097201440c1468f80d21a3c3a186609a2f1c5c357c7370d5d345626881671a2714f43894d0f8e821ab2684cd091a1e01a2373ccff0dcd344618b833300d21b54687c7410cbd34361a683471429342e23b86070a9a1082684c31702521a5c36a81690b260cd2683c36509bd341615d86c90ea61afa681c2f50619340617a830e8e970b64187473b8e96173432ac6550e7533fe3a086d4827b049c09e4cfd8ce21a4267dc5850c350e061b78423070133e622283090c6933c6678844a99ef181422085bb0c65333617a8ccc8ae316042b8847699eb0b94282860e99e71134678c31119df1c0c38286ce99db13bc6744ceb8c0610c42bc861e8c3b10cc30e4ce98c06186c30e854b091a11da673c12f004e125413181ad02a9192e000864b0c91339627a837699bf017466f44158c0a168431984150aa5338e226862719c31d4437d467d8e7a19f266fc3f509760d0a66ec3070c6d336e24581a509c5336609882890352061266bc49b09a9335623f813c99a709041684cd1885e0e52667c2390529333616d831099970fb41a14cc98e821c4a663c0d9020918de3028636998b04bc01a801499870efc2104cc186a632ea390c7410e4132fe24b8035064d32f63a1868e86af0fb41ab833c86b30d6465dc4b1067d32e61f683570681036e06d82d0996f124428d4cb589de14da659c605030e12e425e8636996312fc19f4caf897a0612656c131030d32ae0e2821c995312fc1a14ca7826212fc0c346718e6e19c2371c7530dc51c7e39b871e994b180c30e4ca3897e0612378c7530de11b9634186fc8caf195c37246a78e921a9a650c7470df91bce38286f28d7b1bcc38286bc993f1ad439e86848c63181431842e18aba0b843064c9d89de1462274c4b50a6d139e273846309d1326e23684710a6d326623184650a6d325e189874c992b020c27d8c8e992712d42df4c8b85be322a648c133026a0b42647c1c503f5323630182ed0a2a187a368c5ff0da1322e2ff842d0aba1832644cc7b061d321e36586838e921a0a642cc7b0619320e0a182e903e91ace3a486b2990308e463fc1c505d20b4263ec111085a045a63dc7470d95197632e86f107c51c2611782808da310b4306453d8e821a5a29dc53b08d614f232dc65b0da1191e323870908c11aae3a986aa98f30efc1ec47478e921d1a3a8c7530ea131de04181fa8d130ba40fb465988c21c4c3a0870888a30c4418ac7510ea61b22189c6590d110aae18a82ab0625113e088842705b2045a203c451080e113a63ac2f30625) (ReplayFast.packedGroup 6 0x1a7e0258d228c3b180c30e435780ba0d5a34bc05d197119262598cda8aa7181c2a941d182660742319c6050c6518d63028634830704c40c14181826206020abc12f02ad0556097815482a704bc0a9417f826205fa27cc60909f1186e301861a8c33180c30c46178c06185a121c1350485187e301861e8b3f0b9c368445f80b632ba1f9c05b1ab50fc61818cf687cf181467c438d80be329a1aec43319190cfe022804b167907fe1c68326830f0b2c1638294830b061c5e78185008a167a0c3c18706ba0cfc0ff8bc6867f061c1aa8ba9030e0d7402783e7067a0cfc1f883f308c612dc5ef8da908be167e6c58b4488bf061c1f384a1025229b4021820b02ce1a5c3a086ad00520c9c2178421176e0e1c1c28d37045107fe0d3866683f307e416081fe86bb061c22f805117b2167c1ae81848b3f061c5ec845f00a22e1c0248bcf06bb12fc1ae833e88bf2e1c5d48bd9030e35940c383e7008e06143938be3094209f45db81931a761a7c363871b0e72332459485cb17c2117c34c87430c92167c1e98b6a9653361426783e68b3f061c09480d3018e3204594445f87ce117c6a8859e9993061c1ae805307b60cf2651c1931a292f9625b833e8e4f0d741f58d4a830b0f9c0c28be50e4e0d145ec83cf17c2172c6b3472797b22edc3938be3030a35441f347279b0a2f1c5f281850b920f9c5e7849f030e14bc1f7828d175217040c98d150e4d2f960c285c907ce2f3c24f8317030e2e1c6518b6b01a62f1c5ec8cc909960f3c5f085cb17c62f942978ba9025203040638b451652007c6a38651176e1be434e8d7699932edc5c38bd91b0a2f1c0c283e7030e33245d4852f17c635462e58da699932f3c0c285c91ac22f920b4c49f02d2332469a4185830a2eda275c48f09d506160c383e7179e06140c9849f018e03045948b4500ee350a640c01f1a8d133617f8c80830b061c5d48051030a0d140148073034e2f1a0c2cba907ce2f3c24f8bc7030a1b6c37c871917b20f9c6c284cc830b061c2978be3034e01440988bcf062e35445c38289030a05fc25c8d6317bd36161f3847d1b4d35de1f38d3b04ea3692297c051034e14ba6b0c3e7093e064c68a8bdf1ac235dc36ac6c70d3d05a609483170d2e1b540b48d85066936a60c98bb69b4b04a40b38201040a0fa45ef4d8b8182061a6bbc3e7093e1c6c2684d158252081468a4d139a2613426b9c02906ce35326b1c201016e2d146ce83a30db234fc0564d5f88823372657c131052232ba6aecd5f09a114be098852e87ab321c18543cd87aa0f320c3c187176d34be09481689a5b016c09882911a59199e0988666830f2f640c38d63178d2bf60948d5c830f061c5ec8afd19462dac69783ed1aed34be5ec818706a21012651c3d117b1199e1448ca2830f2f6457e83e7033a2f3c1a58187178e17842f58be317c2369438c86f90cce35ca0c3cbc7179e0f9c57e834b030e06746978b8707a22dac00d825d17c6362c6d28da7879e2f826d2c47d0b9634d26c5c03f07ce0d2c6c5452f897a14ba6d1c4ef0c5614da0c3c3e7098606f46b183e7098606e46978b8700b6061c339c4bf1995061e1f384c3037a34bc5c381b915fa2f3c6d283ff1b4a00fc1f3834b0512016c0988a6d020a003c00380d901ba2dac6d186690cbe047408d86c70e822d1436e86731b3a2f7c25c81870402029c03b8b29054a31fc18e809e9b4b00fc1f3834b093e0c5c20283db066a1b543a0865f1ae735cc6d1c03f07ce0d2c0ce8d95803601a26b3cd6717c5364e1a8833e9b1706746c0c7191aeb1be433380689953017c6544d2f9aea2bf25edc6691a5e134222ccd2f0cd10f9e5e38bdb1b020f9a1adc05d06b50f9e5ed848908b20d145ed83e70962137a6c4c42f07b135fe1a2833e9ad7017c19f4ce38872338a69bcd9516511c763a1871c87cf2f6c6b583e697bb00a40d5807287cf2f3c5e383e717b119de3a0867287cf2f6c1f381b308b20d142738bda87cf2bf45ed845907a22dac5ee84b317522edc0c88107170e126401f8129095a2f7c10281670d361cdc33b8489068a0f9c0178b2902362d1403b80a687cf06441f34bdd97b611641a28d3687cf12ac01f8a6d064e10bc1f38387070a2ca45ee81e302362d141018d6f1a1f343c11443e787ce10126bbc107170d1afe01280728a831d4c35f82ba88b311642a0805315fa01746c4454188b22f3c2a08bd900a22ea40268b45176e013c5c380c7165235cc069801f1b25150622c8bcf1aee2ea42558afd1afe2edc02a8b45006e06446b786970e82197c2a080689adf04a40c88d6e9aff2bf45c38bd91afe35dc5e78ba9006e362c03484ab062e19a433386c70df21b7434e833501ee35b26bbcafd1aee2f626d0c3a31b1a36726bbc05b1aed367e29c84710b85367625183a30665366e23885389b3304c4651445988b22bf45ed8bc706d206cc6cbc02900e536560f18bdc9b27012c094831700ee080c6a386490e8619d40534d8d8156360e69f86d89ae3106c20b83f69acb03045a24d0f9a1e1a5a275c02f09d5097614682a684ab097412a82d09a7b13b4284435b89620d6c69e4d07862e09f46a88d6d19b3359436d44eb87260c9a1c8c391070e108222ccbdb09d635ac22c8d8d08b2062423c84b309c111666b584588b43168423b445988b235c45ec445988b2114c5e7803f19b2)) (q (ReplayFast.packedGroup 6 0x365c0c2816b008201441a08189034e2f141cd806f018e2f245e58caf0bcd02a607580e08083010405486e7168219345a340a98082130c0b580d100c606140b284d5062e0e6c022833f170222ac0638b2100ee067c351867f015219d469f86d906660cc422e80f30c96007c087433f89aa06141cd816b018e0cfa26ac04117c606140b58165178a2f5c2f784e682cb06240d9816507362e940228753176505960d98be3178901060b580d100822cec59e8b49008e128459f819302ca22b407b8d2f168e101429e85c909a905960208b43036d01060b580d1030a320438780c700820e6c5e98ba7176a2c9c0b287028083135c02088ab02ca0cfc5d68b21093e01dc19986d91a7e02a2387cc8102d603440c281890e1e0e6c5e98ba7176a12845e7853d0e26134423e8bd5079e2f42387c4d7008206dc0c4806f018e1c3c39b83310db233fc3748713067e2eb424f8b1f876213441bc8ca28e6f0f7c58f833f175e1784202470f97a62e9c5da8b27094201dc39444d7970a0e6c5c541ab8406059a0b5c18502d606ac59e805106822f745db41ab81a205ac59d81ab030a135c387864d02d62d02387c0d102d62cec0c281ab09ae1b9e0d98b4089af2edc5a480531a96128401483cf169e01cc5a6827d0b96062423e8d531a7505ae0b5805117ba135a326c5f309cd135e0b58051068200a403981a7178e06120b5c1ab02d6135c2f9840489af2e940d58c8102d603445b180c7171a2d2c0c2839b062e2d8c1e88bc3025201041018b2516ce01dc069801f09ae02aa19bc02909120c9a0b5cc81035603440c28b6d00822fac0948bf11712031c39b86e702ca01dc1018317073602ac69f86d90d360cdc0b580f90c9a007c1e8870e97132fc40c281ab079e2e240688b6d0082031c39b86e700ee080c3948167073614f45e9871308fa133c657c5c908092fc625084ab17a52fae5d3834717592e265f8834717a91cde5968347164d1ca61018736835706140d58b89168d06ae0148051068201cc0d58728971306140688bc919021ca45c48489036601040638bb9165601dc6538bd107362eac5f584ab04060f7c0558d83066d329e25785df09c9328e23c832697172e040218b8517162e0c0c98752991b2f2c5d281931765135e69f864c89ab1c4c229c4d708a61352640c05306792f8e029870c97c311140914bdf86ea02025b6cb8b068e2e12591c2cb05311d0e328869c81a300a4068433f808a2dac36c8d3f015202b403b8203164505965e98ba703262ed2068c04f030a0cf40688073031206ac0d98bb3174a2d045e284ab0086080c1cd833e81a3013c039804f067a06140c48165018e03440d38b4117962f141cd85e70b9210145e440d1831206dc068874307362d0e5a384050be22d423a1cbd316862e9c3a18bb4870f01f41c38ce482cb0624027833d030a2edc5e386e7034e031c0b2839b17a62e9c3a1cb270e07128403b8702867f059c34d8d3f015601dc0638b2481a306240688743067e17242028b1e8e872e8c5ef8b6d0e8609d4663433f867e179c5a4433f867e1d4c2f38bac97bf0cfc18b8b3f17462c8c094869f16da01dc00f86dd04ea35a43294165976e1b9c0688347067e2eb40b28b2c97b3127c1994bcf8086080c2508166978f2f2c1a38bc4976f2d241a38b429753172c26746e7976a0d1c5dd43b3893e0ccc37383b2970f010c10181671a8202b25b6c69f16d333645364b638bda10125a5c4050bda2f5a59cc39b02cb080c03b84ab0e6d03465a18b2700ee2e9c5da82030086034405580d91a7e041434d827502c92c7e19f8b4717722eac3a9c4ab04061c8e391869e8bcf127c26a87130e2e33fc3748333076201141bc8b1f06fa2d2c26ec48f064d116e26e85dd0bce154c23b40d1976a2d0c5d38b69164e04a41018043003e01dc05586751a7e1a6c0b2816704ea116c08280d10c951d2669385648e870cfc5b28b3916c61d065b584ab04061c8a39ecc9b0b791cde0558d4102cd1ca65e8834717cd1c8e36e86d502cd1c4625c81828e1f2db41a38b68868312fc1a0470d89620d02254c4a91a111c1625a8d588e07010c6a146f98942328a37bc13119651bd601e8d6e8ddf012c68346ed824e3352375c5ff19e91b4e3018cfa87030eac1c041178222045a0a0c127028104ee093813a827f049c09f411982220462089c11102250456088811482d704a40b541658252059219ac3170669059e09481668c53180431446258c021892311c6010c450b862ff82e08c1b17fc3064331862e0cc219bc317066d183e2ff860e8c4f1804313468b8da61a2a363c7050e0519fe382867e8ca71b1c32946698d8e19a2358c6f90d61194637c86508db71be436d40798e5201e2370c7290dc11a8639486a08d6b1cf435a46c18e921b02327c7490c9d1b7e3a486de881b1d4c20646b78ea61ada352c7230d491ba639b86e88cdf1d0c33743bd8e820ef2322c7410c89118638884608d8b1c3c23046c38e1a1182206c6f508191b0637b840c877b1bac1de46b18dde0ef2352c6ed07790aee36282ba8cd71b0c15d464f8d820aea11bc6b1046d070e35281c280f319ac03c40018c9e0002326c64d0001191632280008ca3194400046538ca600025b5c4ab00960e6c1994b45896e0cea594c0451b3929b60258d6c8e7304bc699471b82623462368c6071a51) (q (ReplayFast.packedGroup 6 0x1d02447c47f16751d063868bf680fb01f467247298d960c3a391c6af045119ce24f834b003a11fc38d45e789ee074224dc3450912138a05fc345069635ac62d402b98e22cb40158c6d017e2cdc2f3867317ee30ec23f849b0e822cea390c019007201a2339c6730cbe14f46388b2d008e2c6c3908c17007a01d461d47218ce6353c38c85e718e200ac636849b165a134423c847d006a31cc628826303420552333c1a10ccd19ce3908b9d008e2c6c3918037007a00fc60b8c5b0ce6319a391c5e7008e2c6c05f8b3700322cb403447218bce011c58d80bf166e0064596803b00d2319c6a787190bce31c40158c6d09362cb459584d08e372f6c03445e78e36179c5ce471b805631b40238b1b069a318c1a58c5b06ae319a2f3c04716361356633810707a22df205fc02b18da011c58d80bf069a0d2c6318c5b18ce198c23183d10d2e193222acb2d008e01a458d40bf8bce2cb40238b1b017a2d7c01c8069017a2d7c05f8c5b18e200ac636849b165a197c6a787210e3230ec268845508f21354331839d18c51c460238b1b020e2d9a386c1a118a119de10586e68cdb364c63345e798e202fc62d8047163600745fb84970cc6318c2f3839d017a2d7a331c34f005d179e0158c6d008e2c6c00e8bf700362df41eb8c7308fa02fc62d8c7109362cb426887170dd20ec41bc8cbf07a70d4463340bf98e200ac636849b165a011c58d8329007e02fc688801700362df43318c63050e179c23e836d07a631ca05fc3a307322d7c05f8c628cc7011c58d801d17ee125c017835f18cd0a1e24d8399167900ae015804716360a1c62d8663094b0d24252466398e20a1c62d84a3008e2c6c01f8c3b165a12243318c17040a1a8c0b38c630d3a0d846a7802f00d2006459b466398e20a1c62d84a3008e2c6c0158b2d15d6015c3368bf70cc600745a28c628cdb00d4055466389120d840178b3718762fdc0fc81df111e07fe0d48c50805f00bc0ff44a5818a318a1acc03b007a1c8c5ce42878056016466040ab834a1c4203ac4a515f900ae61d8b2d18e2011c58d8b5f0072081c6288bad0cda14f467f86771712305c25981a906b202ac03a8077166e2ca462d805f1b32060c143821d038a1c6c015809f06f2032c631870d00d20ec437486628e372d7c6288047163631c461d866d0a7a2e2460b83f30c990d661ce83a318c6316c02f83588cdb31445d68047163630ec01c8b2d18e2197c33680690e362cdc03b8ba716fa2d3c0838c5b173a128c1d183f30e52305a5d3c71b166e0d145d6848900662e9c1938bf706f2077c047471b8e36316c5a78bb596fa2ebe1e88c66975b011c58d8017003a006c5fb8b7d174f06bc2458b8b84c20552594c71b16512e2625286f4970b017465d4b818bd231ca5b6c4a300322d1227cc37309f12dae11c82968e3700bc38d470d808e2c6c1a2834918b6319c6c7805f0e192d9e08d8b9c8e1b10043864b639a36059a5a2c3991a212cb65968b4518da011c58d8c3b0322065c60b8c5117ee0fcc018864d8c9a2e721b5c5f306d6139a5a7c0471636041c5ce835b18cd2d36023810716352d2e0838b9c9693011c58d810718a209845be4b45808e2c6c0ce8c3a967312fc0c14b2d808e2c6c5968bf7032e30ea38dc04716360d141a4871a965b011c58d8c51165a305c0c88c3a965b06240238b1b18760674636848b07e605545ce82610c9b041c5be4047818e1934038864d031231440d38c1718762d145ce8047036631b425081ad17ee2cdc01081df0dda1a3429e81ab16be01340b3820518e232f438a8b2d17ca316c39e80c318c51cf61a384d08c9b1cf459b8c670c9a2ce4014836700e52ce661d803700a601440268c5b182e2ce45af464d9876319c628802906ce01cc0288c17032619346364b45966e319c6b98c5118ce30ec0c481ad0366069c5fb8c6d182e11fc0ef84a116761a343488cbd0a7a1abc38a8bcf16be030c63184d104520d141a3820518b631c41f68b4496870f6c2024b3d9aba0cca59dc02103be04f2596cc67165711f41e78c72964f12540aa4b258452345c2294b21804e01ca58fc2e9191d22ae02880728ea712b42714741997a1c5426843b387360eca39ec0cd18c51cde02584ab15f91c8e60b83f318a11c6e631848903fd1c46259848b1b22060c0aa84cd02a51c3e24b81548e07125c0a946e7894206540b346b98cc2197c65e853d027e04f40b38d2f05ba091c0e082f90c9e1ae414046a38956012c10283990e45179e24f834706661b6467f86e90e262c7a10ac215097232b21aac2150e210cfe1808296815b15ac23b404186aa02b41b48040815b02b40208345030a0cfc1cd80450d4614bc06385e717e62cb4253807706661b6469f80ab04021c6c5f782071775179e19f80410d4602b41b38185073601141a2849f06661b6469f80c717722cac03b85e701562fa4100871a8d4701041b38bc88cff112c36086fc8bcf011459482071b1914c625e81828483090436844d7839a11da26ac2070a61117612f82a8815b02b41aac04106ce2d1a1a0c4b50e7902b602080ad06ce2eaa056c041068a0cfc0c28b6b0db234fc022839b0682080c056434180820d9c5dc433f80820d9c1aa8bd086630c0c168416b9936171a0b2c4b70685034602187408083010402880d11b2e069c5a040d1808201445ee804100a2) (ReplayFast.packedGroup 6 0x134259cc42d05ce183a02fc05f16712fc6216860e87670d1c1d94baf80322eba5b6c34916d92fbe1028d0f00e92fae65f838b03f52ede0f188d48d230fec6404363891e00a41b18bb68a431a442904be989de35e25f1c6390c352f761cc83b097b733f40474bd5891e2f5237cc04b0df1223e25a8da28a4306644474033806614825eac38b1b0d2f4e01f833497a313bc68e4bcb891e2eda5e4c46b0a352f1e0a681f4978b123c1af8bb787160c9a272c3650be613925dac077011d2ebe01f847b033a0d2c24f871a8e4711ec0ce834b093e2f6c39046918e461a425d6c20704512e9e2598182973b10041fb46d388620bac3694b89811a04625c0c4251912183a5bec2f304fe0c3c35dc6bb0d9913d630484f508412d9e213838696bf03f40808014969f10e43008111084e1b025a6c5730b0611da5a5c43903ba338422541dd85f607725a4c6e508952d1618486408d2b0b0415e816f0d291bae2d4821f888218ca10dc21f058e086a26ac42309aa1baa59ec3070c692cee25e8180966f10941704b2d878e0382595c05702fd198607186608e771cec2cf4b29855a09fa0eec43903b92c6e21486ea95fb05e46984aeb8ca21b12339c43d0ce52ba617b8624824f049c1f14ae786520fda3a0c0970e811d4e0e2830704391d0604880148e7f050c0da4711847209b2387c41707291c362c584c30b9d1bce642860c82e705cc149430d861a31ec307437f86de0dfa376c70b0dad1af625a8ce88d731d443134697831a300234ac0b5042d1a3e32d873e8ce71634312466d85ce10b427d860e8cd718440fb4667828609aa330c55504d90e9e1b783a689bb015c00a44d58e9a129636384468937026c0fd416b896a05aa22ac52d0c4d0e1e074811686ef09c41b8c2cb03ed07fe21f81fe86b3141444243558b32189213dc0f7050107fe17d81dd8b1e18920eac0b70439055664c875281f303e408441278de61d62090c377084103e6341867a80f300cc26e404781e2162c14b403b82da085a015c05d0679005e015801706aa00ec22a846d18b6011c25581ff182d011e26a84a506b2126c015801708aa11b462d815500760d5459680a1008e2c6c5738ae902422e7461d83a118a206a460b8069024e0c5c330865f197a14f467f813d14da0ccc19a81dd03aa09ec13b80f90cd6192c1b88078824330ec01580170cce2df426a84a506b2126c0aa8b2d008e2c6c57583a1166e04841c383cc8ccf0d6424d802b002e11542368c5b02aa00ec1aa8b2d008e2c6c5738ae9094a31440d48c1709562d3426a86b900d11356628835908aa00ac01d84ad08f2120c5c084de894b00ac00b845508da316c02384a516350d6601d835906a9126e01d8bad18a1115601d836518cd0f4e255816687431a3c59d435997ee06bc62841558076011c1ac8b1a8077011c58d83a117ee055401d803d007e2e7460b8c5b0cce31420aac15518b600ac00b83d308d905560238b1b02aa006c5da4155808e2c6c636834b093e115432f853d19fe055419a421580ae08520aac3db07422fdc1aa849b09aa2e743868b2d002e305c5368275198e055226ac355165a03dc6288a6d0342305a24dcb2d002e015c02a8c17173a03dc53643a1808e2c6c1d08c5b007e31b459686728743005c1d080bd166d0e86636802b096e005c02c8d7f008e2c6c00e813706aa2cb461d888f037a06e434a82151a9e0a24034803b17390d5661d83a1008e2c6c01580170146305c01e8b2d06aa2fdc00e80690cc232f424d846d09aa2cdc447835318d9193623f84d08937319c62d849b0056005c0518c17008e2c6c1aa8bf7007a2cb4339836518d9135605e801689370e8459688ae8743005c015804716360d142368c5b06960e84636446d80b22f921d0c02b095a126a1aacc51002e034c13081558e222df206bcd750d39034e24b803502a902fe24b835f005d028e02b8354802f2ebc00b403988da366a00bcc5116fa319c0238b1b020e2d7c05f8c6d008e2c6c00d8039002e305c0ca84d500d2197c29e86e70252128469782090146316c01584b7173a017466540a3803600e4034865f19fe198418b8d11066a0e84051864b01a6035c06a82810d7a0f8a26ac047163600ac1a6834b18c6316c25b8697169502fe0238b1b0036005c60b8b5f007200ac25680bf17ee06345a78c5b18ce12ac2f98c3b03561a746a78069069234e463140bf987606bc245802b095a011c58d801b002e305c5af803903222d3c62d8c67095617cc37a84e50d3a0d146ba4017808e2c6c00b8c6d18a20fcc26a8b9c802f19b401584b9017e011c58d864d0cda00ac25c8017017f016c6c8828918a1005e05f866d008e2c6c5af8c3b00722e741eb87410dda005c00e870f17ed1bb60238b1b16be00e461d866d017e2e741eb8741033a01a43308cbd15fa2fdc019888f0dda2cdc0e9804716360674077800f013e0c744574afd817e011c58d8b5f007230ec3368b9d07ae1d04018870e8e8331cc23e8047163606741228b290cc232f457e813f0e812bf60238afd16352ca60238b1b00d22bf600e874196922fda05fc02b0972011c05f8b1a84cf00c424a826702a919b601584b90e82316c02f866c8e83011c58d8c670e822cac0238b1b0696127c5af803918760674034865f19fe0cd41ed8d110736318c1af8d4f0e3232bc69a4741803a)))) (q (q (ReplayFast.packedGroup 6 0x2df26f8c30508de11cc29b8dd29bdf11bc23985369b870b546c64c7d98fa167c0718dc29b7b2be41c345099b7a14226f6c12f026206da638c43118e136c66d88a00813b051404e81f89b6336c44a0475781ee1d5a6f5c4011aad363617b830e8c3b1b243a886728c2f0bcc17b89988abf10cc28885770c2d15661818d8c815b10cc30e861b0a16144405644618ab2157c2304de9896211da5ddc6391b45091e1808bba83cf091c0f3474380961d0c1e94cd999b200ea6e1c55518f133661658cd88427370c342407f842601fa645cc8b1bc11d5e17d85990eae0d52147c28f042d379e11f82d08adb15b436840f981d203e26f2c48b03f1322e345874f1915378e2aa85f89bc310b41c34c9f8d760c2a64ac6cb1b352c9e173842d0d061d1c6598c950c1d280e34286b58d6a09324facc9f049d27ce0fd81f7131b00b459345698ac626344cc45638ac6280c2c989f48ac7163c2cc89f288af15a422b85629bbf0b5c0f44d158a6634526eec0ff071d376e1758b3f0c3d3766136803104d5009601281b49baf0bac2c284310c3d141628289d29bab122c243826e88e311c423585c295fb03fc57e448d891a14626c2cd850c4d374e0998131043137461348d0702a5373e24885189b9b05c410d4d7d8c1235f26e5c0ff01f600526e4ccc31b8f016c10b4d91885e31e26a0c6071a81330e10e8217097236425f1c2eb0af62f8a2f3c42f198501fe03f85e69b8b10cc30e850b0d7909ee2c9827a86230b5c1884cfd82b233f26e1c67d021536761808d9c9a0f09a424a826c82e70c040b94b558472341a59fc26b09223592575cb5503ca2cfa0b1c491193905860b1816115d531e62008c789b83110c0914dbf8b560a5a6dacc7b0b3d10a611c84289777110c0818122961b12b46da4af9990e0c3a34bcaf917761a5c5864af995f206540cd8ba29b7b1c7c38b4259859609640fb46bd99921af41f34b03961e30140c68bc295f32be40c78b029b7706740c88c0a9b730b9c63e4b19878a168c2b7855296030f9c68b85db0c85265658c8199160126364ca858d131934a60278d289ab30b9c6ac4db7961e2de40838b929b6b12bc31b4db3895e16fa6d8c52d13cd03e617380f918f936be12b82d09b5b08e42d582949b27364c6d5c04f020936a60a783709b4f01446c84da581c609c20b9c0ff02e535761838d5c9b4716ac6644da1860a31fa6cec5b10853040c14b437d88520df43074cfb847235fc266860719f5366e179830e9ab331f42cf80e31ab1366610682b904fd085622283090429364e11d80d904d1363e16d860c9b1b16ec31b4cfb8472133417f860919f516be17485af04d1362e0a181f89abb14d42998d5c8afb15f40a5826e8def0c1c29a8219097a345a10ac6f7042a345a22ac43f08a9361e0b682949b0b343c3ad470f881e1c3a6c1c60903920b426bfc2e9029e15f41354d79898606ea6bbc4fb0aaa0dc26bac23b18fd02ee21682e71aea045a05cc0bb017135d664b859e9adf20c40ad880a8307016c0c14d6d89de07da696c2e90596095c0fa46f79a5a1bdc02b838e842b085437b805b024535ae07b810a9ad30b2c16084d69acf0b2c160826a817302e400a4553847a154a6b2c26b04da00c40a94d63847a15bc20a4d5f8b52357a6b0c57d0bed35761748c7f192208f423b4d5b85a2352c2104d598aaa09c26a9c67d0219344e2dc8d129aa305bc05d821a9a970dcc1ba81d089af324426b82d092370bd448d4d47990e0aaa6a1c1430371246e179891a9a8308f41684d3f88ce118c2e14d398b5e09c269bc2d11922072423b400f801e0412699c54d08ed34c66008cc89a5301341c74d2780a205fa691c07f03a1346e0a681f884a7094c1684d198e56159268bc445061218da68ac53508ed07f612981fc9a2716d423b4d11839213e2687c65b061d342629984f89a0f0c041684cfd8a46083a67dc4770b4a05ec14a4cf98472199a2d7c2cb03f916962d285af08ed33de116826c867f08e419f4cf5828606f2671c1c503ed0e860cb83a0990318046714bf389422fca5c0c2db17011cf60228da0850f0d1c14346b1893e1cf2269c47d09a51a962418c8089cb1224272438785be0e1a333c2e90ccd19de01e867688bb179422e41ab808606aa1dec31b0d6108de18d83bc83870c6c352412d825a08da095c12b03852e261718b8886ab0bec1aa4cc185d63302659c2e719650f4e02583d2979f064c5e7438589220e12381c0350e050cde1b483368e7300d439c4b8988562e22674c42b07aa2e22672c42b061e321c5c44cdb884e0b7c22586e516cd1986173842d0d061d1c08b86610b3d33660b68d3086ab10f41aa4cd58872112a665c435084e112a517ca2f084118962258ce10c4900ee17f803a999311141848632998315ec30c44dd8432087403d84dc86e30ba41b8826a99730ba4150814306e2199a659c42d02312f8628a861c8b43169c2d0438f86122f821c2c02d03e6055a142c385071e1082141c28505660a0a373c03d0dcd32be0278cc699470fac2e04c85896e14da269c49d0b96134a640c24b027d31ce689816698e315e430d4c6d8136145a5e5c1d304510d861b08bca98cf0d3c631c38b197d316e25b8538982f00b460b4c518bde138204fc393013d30ee2dd8298982f12440f98152980312d429c4bf7832a34ea5f9c47b032a) (q (ReplayFast.packedGroup 6 0x293c34e86f51bd1293e01e8a4e8cd31b743348e4c959b03440d58727035e009c50d818914fa00f45488adb00ea1a74527cd4f1c9628c405f8acc81a306ac39381af004e286c53e803d152206240688adb00ea1a745f78d4f03a601a400d8a4f1483098439c40d18e4e06bc56081ab14fa0624304860501a2321472c81af1566062425a8adf0dde046c52f40d194fa2a4430482cf0592181410b8a410a7e034425b8ab29caf182416782c90c0a12dc23682170a7d06ae1a28727035e009c50d8a7d1522062424b8e59197e12641bc8e571cb62acc1a48acd15820f440178c631462289456c81e3035603145204e5b8e4e06bc53e802714360624209841d1af21ce413182611cc20f6272bc727035e297c0d7802714362b341e88107149d395605f8bc503f537a608d8a409af3396425b8adb03a600f45f78a9096d318fc2fb4a5b8c0e18142de85bf07b609d452d4aa98b1a2bda52dcb691a41292e30486071bd1289600c801b144928ee2e58aa1079e2aa2393ce590e4e2a8c26d85c51559249610289248e4f009c6bc469194f229dc6338a7e85272ac456881b1896e39620d6c47b099d055e566834b1431009e0d68a3b03620a4c550802705860b343938497079e0f441368157153a0d1416782c3068e395454f84fb1cad0a4e72d81ad03461a445508419083a0ff41e783d115560b0c166826d05920a4c53a8a5b153a292c13e83df12a203a442346919cb628ec1a28419083a1a4472d8053004e0b3c20f82cd083a04bc06380c1010200541e880e09cb728ec1a28e5b1cbe39861f6802a9cbf06b45504e5d920a251411189bc9cb706c451d81ad1cba396c5584e5d87a20d1401382cf05860b3424b8327079e09b40ab809b03f613ec54e83471ca9396e1a380cd157d395e01781fa8d5b08a435686af0a7a1c5c1e984cf08fa2a0a0d8c1ad03622a8a51dc1ad03622a8c06081a3035a395c544853d14ea2f3c51d4e57835a2a2438981ad034606c40c48e57154539663048607025e125c23b4e578c12107c20c8413025e395c24b8d0b1cb1395e72b86090c0e04bc24b8477096a39665508aab079e134c5544e57953a2a9c24f84d108f629d43518e55954a0d8c54f4c738326012c6394d5d895a12e40dc4c73894231ca147c2cb051d31fe17b84251c89120e3028d5c84b70bfc12d41418046120c0a0498d84c626325dac2e918fe360c29c469b809e1afa0d5c1ab176a19c434d4e53962e315c1a48c609ca309d429e8a6c9c9f17742eb85df189d392e00c8e4a9c9b00f4725c19100d134862558d2087ab0f542274e49887212945744e019c0225b2723c09b03f134e617481431a7107f617482cb03f9111e21684471942167a722c2db1c873354720cd0f0e0d38fe2bd87589c7b0c3c706ce0d0d9d18c618386309c7733bc6c64ce199c2101a71cc50b09f1160628885810c3d38a616a830e9c3f10d42254dad853a36b21d9c0450765374e16c8e288aef0bb42bb4d09839a342222ac2fd08a91a9601186a496cf0b7c5b34169809605a226ecdd309b9116e26d845a8953012c2544da997fe06546184c0d85b2387a585c1990316303257fcaff16152e462438da88d7310e435c844a923f0bdc17a82f3123d081e1038b9117fd0b96172860c9c6f0b8c08c4e359636205a714c2e31c51387e57c8118992f0f3c1364c77992e2c6a58ac66119660b2c63b4b07897e11da20dce1f162a064c5834411883610441ec475985d6187a252c4a50eb11ae635c86fa9c6710e45744e31858a0af41354e2f880e33bc1554e2d847a1b42711c12f1c4538ae34b8253152228440ca8a7298670bdc640453198662a2202bc0570a6138a617388f29c4f001c11d80eb1ba102a61e180a880cf019c0864e17847a385a672c2e319c930ce509819d15452c465888c329c4b0b6408c4e23826607da298cb2b0a622daa710c487091609aa70fc191033a303a70ec2d905ae208212cc2e904b133a6171822719d136ee1758b4d0c3d189621c862496172ee45ff818d16152c466dd8b1103262c12588cdbb16212bfe70e8b0703162bfa70ec19703222eaa70ac12f1c29026604c80149c3708e41818292815308ec05445878b0e09aa70cc425084e108c4344e178aea1b4269bc5751ac923c61748d3690b7269c4788b8910b5385609881b486ef0ba41bb4e1385b60c3a708c2d905ae0b6c411425b9a2618da129c25b04a50cc630282390661383e16582c104e130ce5fd8b09032a307a608c425084626a2103c207040630425c8c20b18651bce16d86f296e72e44585810716e538363638406801f10d4678400b8016003a705cb89190e0c426e2c3091b892fc621885710c35280e17386830e8e32cc5f880831405382624a85889c0f0a7c0b68187007515f6150857c9b470c246d186eb020934ce69984208aef144c2bb86189b8b18146488dc49c0b11441aa4c7b98f6340a701c4431aad38064618139120137fe16d860e9a1712ec68543e18de20f826fec1c105ba193a6fdc063021907a6353864f049207a2282c9ff0a0a24025f0c2ed17c1351e6a383868d77366c35d82829bf30bb42b5861a9bef0bb41684295853e0a5235ec3090c0a324435e8ca49bd716a46f54df58b5618da35ec50d0d79280e27d81f88aa30b7c0748a03070d090e2a883c7048537ce4f986189b0b0bdc6c24b7d845e) (ReplayFast.packedGroup 6 0x9c3818a91032235e200bc345069a0fb41a78017033a06540978497017e29ca1a7c0270b921c0c1ab85cb14760d3c5638a3915a50d5e20c812f0826182420f84971a16009c3818ad514722b220d6c609083e1064209812f092e342c1e78af10b962bba00bc329004e182420f8419082604bc381849701a6396465f81d3017e342c1228499096e0de40d68017158a2b4457883cf15de150c2b2872b0a7a35541ab8a62802f396424c84cf007a32fc1bc80270e06074c38a87130e3a14f469e8329147e106409784130c12107c24b8d0b18ce005c5678d5506ae29820d6c691150213b428481ac87db0ca401380d30e42098c1e78aa087d701540138a1b01a60fac264847d098e287c2bf88c687d704bc24b80bf141e10642098609083e342c51080551436396424c802701a6091450c83cf143e172c2a185650e5a1c54267819314210e160138b208527014c5904055825e122c5254027804e01540d0812f092e2a7405fc6090c0e2c1a013c0550342009c05f8a12834b0f4464b40bf80aa069405f81a1154502fe02a8e59097a182430384971a3a00d41a5849f007e06840c48a89154e2aac51d84530e2633fc199839915422a7c05f8bc514562ebc55241af8c0e181425e85bc81a3181c30285e1035d01560138055141e1c9c53980d103121824167841f058610641648413025e125c72c829314ee342c25b8a8504320d7c53c8c670cc607ec39c826305422a0c2e58e5c86bf106409784970826182420f8d0b150a0d3453d86f506a20f445418a4709a6006c38c8d4f020e01a452b803707d50a4e0138055141e1c9c53980d1031229ec0d8c497036229e41af802f18c6289c5d78a7e83631bd4541847d069600fc35887191a9e01a400d83d1148d015602a802701a2062414987130a7a28440d88a15009601d450e83d304020e1425a8a211aaa28345e7811b14150e1630486050a7d06c60d88055004e2874013872700aa28440c48293040a0e1415087170d5e2f2c39c43eb87da0cf21c2c02700aa2864068802700aa1c9c0c48a1105261c4c29e8bcf14160e145108d55023628321c2c38504ea0a3469d8a0c870b181c3028ca31926285439b8a1c8527009c02a86030c0a0a4c2e4863d14450d3e3038603149d0a4e02a80270e4e03442508189099e11f450f86f5143106be25d83eb0b79015606882930696015429e87130e4e06241a781af0c762a5a0d7c72701a2015434e8d4f0a7a1c4c149834b069e1b6c69083db007a392c5f980d10312107c20c8413083a13ac0d785e5159e0e1451741af8b92396419480d10e4e06bc0c486050536050c28f85c108fa172c26086b1002e2f5456445e594861794358847d146a0e1457245e595860e1451644eb81a20624229434f8c0e180c1318e090dea179456b429380aa14f438980d109421c9c0c486070c0613ac1a7858f04c638242e48abf05260d3466b458f892e04bc22c847d15a50d3e1d486070c060d3c23d872104c638242e48453068a318c567434f8942181c301834f04c638242e484ce869f0d3c6338ab0869f163c1a2834f17e62ad22c7c497059e0b0c209841d005e0f640fd8a4089d7015429e87130d3a353c34c80d109421c9c0c4812f0dea00d424b8e5909d61164521835f14722f1414d82a10cb21b9c267858f1cae12d455c85cb1575163e2508129059e0b2430186050432200410284ed0f4e25244198947123a1c2c2c785570e751b9e30482cf083e1064164841315ca2ad472b8d0b04322b8c00b82050b962512275c03d08f611f43908a9715722b941a68e4b06a213ac51a445988b20d3426844598c12107c20c8413155e2b1c6858ba91591015601e80d10e4e062402a8345069a0d2c22c86f514a605240a582a1028600f451f87210dcd28fe5468bcf00ea28fa373c03d0dce0804302812f178a196403a853b1003182420f841908262bbc55b8d0b1cba172c5784659894204a4304841f0832104c5458a971526342c72b8a99152a150c2e581ad09da200432c4a5394a6290c5464a53979e01d451f8a4394721ce251fcac5155e11b451f4a39806a0b3c1618e548e4311ec23e8ae5158e319c55c46f58c0e180c13185eb1c11116654780750525015606887270312182420f86070832104c301812f092e015422c86771a162a642698a9704c638242f28a9a8cef1164545863b0cee2a5a31dc6030c0a11f469a85c90c762a6a33bc3cf151d116672c803d0e261c6467f8d4f08b22a5425b84b515162a645ec8d5514b22a3c08d8a3907361c8454680bf1451116633b8a390e32353c01e8069003202f451442619532150c54b4055807a03442508727035e062403a86f500aa098c1308aef14a611f400d807b89a211647264055807a01d45e78a43092e128469782750c12107c20c84130c0a04bc52f8af11a162adc5668e4b14660e145718bf30e2633fc69080f714c6015403d4acd8cbe353c67f87191a42114c1ed85c90b81297e01e8075179e290c72c86070c06162c6aa84c114c6016403d8a331c96353c38c84d308a62bbc2e48e0880f700f41c2807b15c633145f980d90e32294c6a78d948a3f125c304860304c6050c5728a350726147a37ac6f501a1293e1318e088deb1b9c0d5c2010c0a14ea068c727035e009c0c48a91143629f40d580d1159a396424c84b7096a2acc56f86ef14be))) (q (ReplayFast.packedGroup 6 0x6140ef8c2c80bf13bc279821c80a7118c5e4404d80a21afa01ec0770e7900d61d783ad1399009e4fe88c30996272a00dc5ad07ed005e013801b002e034c1318aa08037009c00b801b092e0fac209841d07b1006e5508017804e034c16182cd034a131c00b83571595005e01380d3006a005c16182cd003600f41b383cf07a209b4039804d00a614fc2638317139101561738c89167100f6550801b092e009c209841d19ce196200dc497004e035c0ab83eb00aa00f41a68e590932005c5598a4d095a12cc00d8a8b156e18ec53b403d80aa009c24b815707d6034c13180d70752396424c870303a6005c3048607025e00f455c8a4d08fa006c545819d00f6116453b87171a3a1abc55b8229175a041c1008a3d14ba0a24595403d825e125c05f84c300aa055c01380d306a20d7c72c84b7004e034c02a812f092e02fc261835102ae098c06b822b0752126438181d3002e00f41a780691a9e1c642c784d108a611f40d68bef152d015601380d302ae098c06b870303a6396424b8017025e285450f8055017e12dc5088a1b141e28742f2819300be2c920abca1301ae39640ab84bf1539055e06b822b004e2a9460b8a9d1cb2126400b84b7066e2a24553863b14e9035e19483a91cb2009c06984970826107406b84b302ae0db40d5853104c619620d5c027002e22ba0abc1571cb2035c3048607092e347425981b10a622a9c13083cf03550986115802715b22b6c60b8b6d146106c60ab86090c0e125c06b8d1d1cb212cc01380d304c6131c54d8ae1033a2bcc0d5c03f04562db4143847d09d5055e19483a90c12181c24b80d71a3a39642598027002e28741cc88bb139214c41b684c71445035e72c801701ae055c5488a73095a2a541cc869f0db21ba41d88a8f06f206c20abc0171cb2035c0d5822b0932009c3028157095a2b6453e8c17066e35142df4157807e396424c801702ae29f4540839906661b643748bdd06f229ec0d8c365197d055e1158e59092e009c00b86090c0e04bc0c886a315c62b6c60b84af03622bc400c84a902ae22ba0d5c2cf059228445078a1b095a08641c28a1c81af005c06b81ab1422283c50e81930d4506ae26183291cb21304115802701a6005c302803f06a206ac1308069003206c460b84c91525098632f8e51159906c651486a3146506ae115802714fe2a0460b8b6d144d035e261802701a609841a880d714e629ec0d88a7481af009c06984c306a200fc194822b002e0d3c0d580d70ced06ae00b81ab1c990d3e24b802700360cdc60b8a5107d62a920d5c65f0a7a06ac1e94337892e009c00c851f1449098672c84b5004e034c12280171422283c51081931426098c50f85430b96134c23e87488457396424b8027025e08ac19b841f069e098450a434f9422286c16782c9017e12dc5078a1d0432064c1a74261804e1c0c27d82cf058607ec00b8e5904560cdc20f8a1b08f6284424c86030c0a0ca425e8a0f04c2064c25a84d114421c4c04d8508897b0ca419b822b083e286c013870309f60b3c16181fb0752396424b80170c12181c68e84bd143a28841cc89c911760db4298898d1446287c2f885cb13d1107e013870309f60b3c16184d8866f009c38184fb059e0b0c0fd822b1cb2126400b8055095a12cc130809b066d098650a8a11143a283c2768399040a1c9434f422b84c2018c27d83a9004e1c0c0e98e5904560d34331836d083d198e25684b315a229ec547803d03222fba115c26100c613ec1d480270e06074c72c80d3092e005c09784c308f6107c1b680bf096e130c24c82cf0592180c30283510432232c46484d11176225438b852d05fa11543578a950eb608ac32d8e12883f125c00b8027083e104c20e8cbf115e0e54298898d07d6362232cc3eb07b1098601382610e0613ec16782c303f602f429f435180c60b3c1648531033a38aa18bcaf307322af2130c65906a20d9403184fb1cb212640138703002e0b3c16181fb04c2198c0ce819114fa12f4298898d062d198e01387031176026c45b83ab11850c5e5598add15b62b7c18b803f09020e64276854306661fac37642618cb20d9427d80270e060b3c16181fb06a2018c72c849901a6005c1648a8b152a2a4418b803f073213b423d828706661fac2988e2b0dae263425e82610e15196627d83a9004e1c0c20f8413197e026c1ca407b832a128403d463b840a16fa2f2c5cb144228640688a1280bf0804102805f141d16fe0c8803d16c6393229fc609059e0b2430285370a7612e410b451f87d628aa284ccff0a7a0c5c0948a6d1a42165c2cc8647119a13f445c415782ae231a275c02715ca305c51a44d9818e07ea264c6a315c5131e2f885c48517181c30284bd051616fa1f6c6030c0a18fa1f5c03117150a4e57085cb15e9055e26c8476802f0d1465f83eb02ae009c018848b02a60a4c00b8345059e0b0c1e883ed098e2ac21f5c157068a009c1f584e6898f28641a48abe87d7055c01380d30586104c166841d0afe0f642f9826c82af0fac149801714362acc1a4815706ae2b021f5c01705260fac1a28027059e0b0c3818cbf07db026c5f543eb9a1a285c1a58aae85270a4c026804f08320b240914385840a0e644984357804e28e43814293868a0e1200bc345002e0a4c1f5434f840a2252149c0270525005e00b834d80aa04bc24b80bf14fa) (q (ReplayFast.packedGroup 6 0x264c4c3843706690d1e0f182aa866b25f44258993084e0cd419eccef08950cd604183350e8e0c1c15580b71326109c5b38955067a0d1c4748b8903c6260459c899b0716375a1a3c1c505d23504145433d816e0e3c07889930c3a018c086867d0dfe0cde2258437130d0cd616c867b0d961bf4277830f133a0bd448e80b713260e3c21380f1023204342038083061b018c1d4861c859b0bdc339831509dd0b262138cd485270b6c186427d838a09f2145c1c5195609f610b8c8f0cb207d2102c2d9066e13ba0f8c6830e8e31f20f6c2f703670b540d7c42d1b7906a60f681f105a100ce01983d8834f12bc2a7847682d3186c2078633192216820b3c1e3011d04fe1768df90aee32942868476827712d46768ca481a3016419e40c98a96174c2e140c38b860cc42de40ab853a333a018c031015501d63ad865b1b35013e00b81990326299a00ec3ed003901360d388aa809706640c58a7c8093123c28c402f818e07d2011c9df127214b44fd401d803a06240118ae1155a005c5388ad709ca12cc543818b153500760118ae1155a03440258ad7155a013455e802315c200bc0d48a8709560072017c02315c22ab40268abd0092122420c8605083a329c57b802f14ca0ff41ef88c08097008c570804d157a2ab420c841d009612bc145869101862a1c14684ab07f20074272404b8092008c570804d157a2ab420c841d15ee129c02780c907ee0ff4543801d005f35cc511834906d62b2a00ec04d157a012c024802315c22ab400b8a710c0a06cc5118a9b003a0d2424483d1159600bc52a8a3703be04ec346853d02ce01d4100853b15e504ee00b8a710c0e180c352813b15ea091405f404f809e01240118ae109ce008c570804d157a2ab400b8a71059e0b0c16681b314462a6c1a4848915ae2b2c1e783d1005e2bd452a8271146e07d412581df11bd013e0118ae1009a2af4556801714e20f6c0278a8701862bdc2cc8ad714da1a6465e83cf07a22bd43528a548187181c30284af0b79013e1ed83f3035e147a024c02315c22ab4302804907b603440278a87035206bc4598aa91161013e556802315c2012406886090c0e18140278af3095a122423b80c30fc903462f98ad681870f6c30386050b7a2aa43f1404f8a46056416782c915360864492404980462b840268abd155a030c0278af30946012436e86d501922a1c02580751535032620c841d07e60ff41fc85e1051501266908335150e01241f98a64809f008c570804d157a2ab43048607095a013c3bd8676809f005c0278a708187008c570804d157a2ab400b8a71115a013e0d481b3150e288c54d8d21003a19a2011cad7009a2af400b8a7108fe2ab4303860501a2008c2f0828b150e013c51180c3068e2b2c1b180c9192609d45368699197a04fa064c01714e22a6c57681e1059e0b0c0fb8a8705922bcc10c820511a9030e55680230bc20a2c54380d1002e29c423f804d157a296c25a8af30df22a6a027caad00461784068804d157a127c1a5804f16862f4a027c01714e21b6c38c864c8047008c51180d1009a2af41a5849f002e29c4326834b002e29c401f801d1b01008e57b80d1155a0b3c164827d009e008c0d38289097a349a011c04d157a2a1c55680d11536030c027801714e211fc26183cf15ea0a4c26981690e2a036465e802314a9030e54380d1009a2af424f84c3002e29c41a38acb079e0d8c064829315da28dc06181e5148a080c356427d95ee013455e801714e20b3c161841905920b3420e8a6507fa0f7c1ad8a8705321bbc13e834715960d8c54d81f715da0784473435b955a069c0288d9681a3005c53881991535013600b8a7101a20134570818f0d390136068804d03122ab42588d490826107427283d881a32ab456b80d115c212c41ad83d109ca299452a81b3020e288a068cad701a22bdc556801714e2130c23f849d0d3e29540118cbd0e2a0f3c14984ce827f008c1e88a548047005c53880230c0e180c09f86a5048a2bd42f584928d3f0f4456b40d1955a034456b469d99622a1a348c6070c0a36ca33bc48908ed013654d8189002e29c40cb818b14460134543466385960b0413445218332077c29040998126026232fc22711e919662488bd0806b00d44e3463b875e0eac4e4461d816e033a2f4c0e3089d179632d85dd85b2366a2ecc6410da5172e2138cd50b7f33bc277458f816e0c14655453f884a0f4a298ce410895147e53283df15ed142617b8e1283ab0c140ea44ef85b23632172c42505c9134664684d10332062c60544a9859e12a2275c01703e913665d28bb303222bea268cbfb031e307a265c2f71819132605b8246898f2f0c5fa81931761130617d8c80897f09845b344bd816e330a254c01703ed04560718083022911ee17181e30231116616a8d9a88a7109c1b6441f87ce176468b43eb8bda177466443d388960ec616d8e4087330eac226438586121baa1bec70108910db622483678dca2d9a1afc0e902150d3617b834c86af15ec1a8c2eb04d90d3e11c83031b7d0d3616a861d1b190cde643811686670b6c6cd431785b23402143c3ab09a9098e150814304dd09863728406846f38ec66a422b85ee1892114c3031b5906c60cc818b181d06b62208420835731dc5c441a5846e34620abc2e70d061d1c1be8cb281af155407180ba817f17a42c4407b9666) (ReplayFast.packedGroup 6 0xb64097830f05560acc501867b01d2332c2a88109032e1df2119c68b16cd04963b8812f0f761f0c09282330dfa1c1c32d84ef0f8a12f450182ee846708cc665849d0f7108ce3d882d91b361b2c36786c704661ed421781f119961ee2119c2d9025e06ac2518782824b1eec3e18771084e0b6409287b105e608cc27241258ee21eec3e1812f18fe1f1409287b9097a332c1778a030df908ce21682d9025e0c3c05f8055181a1b2c0f18a030831047614d83f881ab328470f409f8d062d9a027c131026a0c0c14a401d884a363a008c09f0ffe00742bc8010803b0044027801d08d211d414d829f0b11007602780110aaa027c1198e11003a0a843ba880504921f3205fcdb5061d007602780110aaa027c1198e1108d204c423a812f0b1202fc17785d50bd606e403884b1097a146400e82771922047470180d50a961d8a06ac42719960352119c7db0f121da43ee82a1053e0b8c21687b30f8e0e1c074822f13e9027e0088555009e11a423a85c9013e162414d825f046509266da8d9a846708cc3b487dd0f8e12f421687d516961f82119ce11097a08cc3b1878f0b961e62119c4d31b361b2c3a382330eee0b943b742338b3e1fec2e5880682c3164c2e6409f8b9200442aa804f026204d409784b1013e1e243b487d50f3e08cc14d83010f662d9c07486850cfa1954085810f01e2018c14c870d0371027e258801108e611bc04f84bd0612111430985390c69027e0278011013e12c430180090266004c09a84d305360c0407782d10c2605843c7876f0f461eec11180e916f105862ae849f04ee112c66a84370fe1027e2e482750b0a0a92008c2bb0022027c2ae8009002604bc258878f0f761dbc07787a301d2044417a822303822d945248b7706160924682409f80220aec04f804f025e0a6c258878f0f961dbc3d1891b05ae044411181c105561b24365868302c21fec2ff80551966150427d81e50a8e2f0a0b0c60305d61b4c5a28c9080230044301816105d6324404f8b450da5058604f804f054a0aec2ae8161026204d40978301096209dc209849f0692040c12382990182162c0dc84c3099e0bd4263449f884e1d8c3b2877904460aac364875108aa1daa209c55d04ee04941a484270ee10d2670f80d484ef1bf438386830cb60c3c17a853d0f3504961808131026a040c61d40d58eda1ee43c687a10446351a008c09f009e002400980d5054a03bc1778301097a324431e8a550022104a06ac4b10576027c02781890536127c2588e11061e1b3c36380d50eee109422584370ed5035618786cf0d8e109c06a844b086e1e2a06ac30f0d9e1b1c2138c0d0d961a0c22786c901aa015422584370fdd0356042801f084e387c0888131024a04bc27d847b03b607945348ba31786150406a834904ee09e42a38b8317821d743d0874319be0fbc614434986921f222a3c131025e2e8c23a827704f22e0c5e0811b1a562bac1058bbc82c30aec04f804f0262049409a812f0f2a1d8416b84b10ff21dd43d484270222088c0e082f506161b2436586830e8e113c08c8b6701c6039c07280850f820a6c13887cd05d620142ff8b811b1e150428184ff03ca151c0b0454f884a112a15dc09f009e1e243ed8131026a04bc25887d50ed21e7c119829b06021ecc5b380e90d0a19f432a810f0216018c07881b90532130c2c585d08467109c3ed87c7054a2d2c3f084bd05d61f7411986c70a9d08ce2ff842705f2070417181110ebe04c4092812f0e9a0aec59c82350466140c27f854f0dfa1a0c08b8e3708f6007c04281e502c305845d1454f889610dc3e9409f809e0a8414f809f0f121ecc3e387d505ba08bc3b4811116ce0c4c258879f03820be415d86010bfe1f842a787dc896304c409983050961157616a82d70f05027e02782a1053e027c3c287830ec61e3c179842705bd027e04f804f0a9e0a8414f855c8b631d4421c86268abb0b5c2a58df10f761dbc3e587fd0c2e1e8c7148111045e18040e08d048a9f04c40068013025e18e46d18cc9071e177c06081b88a970b5c6f8891f061e1b2c34187bf16ce1dc229ecb670ec9027e009804f00120a84077812f05de12f431f8df1013e30fc5bc8bc30a3f092c3df45198f761dbc3fd81ed0ff9139e2f08cc889cb33c421b87b6897b18141848c90809f12f470a8ded08de11a402744d38f9e1f2c2e58766899f1e8c3d785cb0ec9131e187868f0ba112f670a8131026612f404f80c1042e086c1838dee897b37b425e85ed183912f670a813102660304613809f060a085a04fc7a50f26088c3eb404f80e2137a008c009025e00445388a9b03be078451b809f15d9012e098812f00962a44535818f14e5012e098812f009e012c53744b1816e085a0c9cbab03262f9a257c131025e131a1b4c36900e50636584818d17f512ae28a82ed1c45128e5018c94893f0bcc17a879c893b04c409a8301020616c414c44938af231e216fc2df1b7912262208dea88ff1904652433d867a0aaa20cc7950f0615743cb44138f0603a43b143f982da333a1f9c21d17a2085a1f6c2131b710dae0d18da686c70bd41118e0a86b7073471c430d85ee0bd44ce830d12390cde1118d02866b16dc2d98476861b264c425897d084e0b6418681190d061bf419b430d81060cd44c980b7071e03c434286830cfa1bf4086830d080d0d2621b844a866b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e232cc4010956380a329c2d91079122e24584de8493071412443858c720e12328c1c903f50b9630281c505c9193631b82bb0972071429c464b890613720d0c1f903f606845914647814618c2322cd2503f518ee11282aa83630a740d8463184720a62311c57b06b9187621b89ee8bc7178c2f8826c802f005c6d7461b92ba270c59b89c481730c1405c44ab864212aa309c101023603bc6928bde8c130ce400946078cc619ac13745f38286320c0fc86111acd17b60838b7a8bd70bb463845df81ba085a2eac5770261174e098863083cf1a9c16a82f50382079c6fe45a785b20b5441c413f8c7215dc09f8df9031a169c31845cd8a26143400945bd853e15ec67c451b85ea146a2dac0c305962ed22d6c5470ab9169621b89ac8b471a0c58a45a185d2030a2c4c2f705e62642230c60719a507f60fe8bb486330c642304001863200022c0c3190ca515c618c86448abb0c64362455386321b0a2a5c3190c8d151e18c86508a7b0c64325451f838e097a28dc2f3123114662948623094e0e92287ccf51a860a6c10a44e59aea13340824411863a101420840c39a82030a26cc96916ce21d2269c2390cc1133e423838712a10b8649d82e1121d07ae27d826b026e07aa258c2eb09f6184425844cb8d960cca06ec0dd0995114617b82d708aa088c22844cb80b60412261c3ab0a5a30ca25ec42d0d021d1423d8b38896309c409b8dde895f1adc35582f3044a056c6cc40598976016218cc7d90ee61fdc21383190fd9123e2dd810307f50d0e247851a80b30d0c66f8059071d12ae2d685a3002512a6071834889470234265405380a635ea24fc3030b6a18da236c3c50aa50fee68b83bf088a0e3c23683fa893b110c0778122827718ac09d449b99de0cca236c3fd07fe11b2143c437050d10a618485bb08510c6621b831888ef2c6c1118c7a87eb180c1df828519d50c6e66483ef07ea315a057c0b3015e004218cc31b0632112c23b86fb05620abc20640d5884a0354170449387ae0d7223bc31b063214c415a82b70cfd11d62f585f10c350d4614e835088e7056c141446f86e6004a234c58506b9117621582de88b71cd42b241b184723672023c10b008e17320c9c1b1032502e605c812286a308e41a8441385aa03a457c811285c7136c0a1868905c60dc40e4856f00250fe60018d4c851702dc10d400980120a2a14ac00905290af600482bc866b002419a413b801204ea09fc009027d0266004809884b7002412d4369801236ea177c0091a650a8e0048bf084bf00246e540ad801202b20c6c0091a2902e600480b88317002417741338012344a098c0090b4104be00485a481df00245af407380122d32027c0090e81012e004845a805f00243824015801215c2009c00908ed00460048014801b06a40a94009831a062c008818904be00440c48009025e013c0988697009600340c6818b002603040668301048e3244020845d08ea00bc14e80ef0a3e11ba017c18d031600440c484130c850036008818b031a062415385ef054604c4099812f009e1a5c00682e9005d00363c9800d00220624004812f0316063415385ef0262013c34b807306d2176c151847308d2074c68b83f91bae0c7428d43f98c7e062a1b4c4b107f1013e02787d6831b04c4008812f09a20624004800d06d2063223ac011026204bc5df8c03031e30da237c011026204bc5b28b6f031e2dd20c5c7d70316013e0088227009d062e008818902620024006812f03160da458140118efe00440e9804e883316a468b441385d60aa21fcc47308de14e21eac2e90661092618282ba831b04c409784d9049206321d0c14719c50e26219861e870708fc59643278bf2393c2fe4007864e0e241c183c90841000e003800302090e0621c8d84813f027c5b3434f85fe181c3028cab0c12071410b8c991a390a2e17f81c5042e05e430182ed0516379c3a0428b85da180c17f81c519a60a2a162c2d919e10a3e22085a90c720c1c31942678a2a0d7413381f88353005c0d440358c7600d2018c0170061069e162828e826b04d40d343498862124a167c29d069d092e21985808283092c0a042c7858e0b3a161c2c309510b762878d1083d30b740f4431385aa2df2177c29d19f5008601083a085c712145c84253802e094a169c2ed0d790b3e1678d68857b110466e835b06690a5622083350c6509de31c8c70835f1094464410985da145424d404f89621e4c099812f035e388c0fc868905da013c09781f90106388c3b482ed0fba32cc04d86870dc21f443ea83810fa5013e08480830ee2013c17a809b04ed013e3b8812f0f561e8c171842d19661e74345804f0e9e0b843d441af89621e4c099812f09f61f5c16982bd05e207d404181af09560a52169c4fb026604d40d782bb8c0637da0d7c2bb0ee20b4c174810905de0bd40d7880285df1dc43d587a316721d34189853c85cb0c1c16842e385b2128a15dc47308d204cc09781f518da388a09ec02117b604f214ac77104ef1fa40ccc42b1819062e09884af031630140c78c388317062c0cc8c1484bf11bc2348c50849304c409784d90316065c582423385b20f52092c2d90856045a084c1250f65013e0928771093a013c0f68b670fe6027e34186fd1995013e24e8301024a1dc409881350b5612f4027829905de03c411987070212027c3654109884e) (q (ReplayFast.packedGroup 6 0x2694045c3ab135d021e6598b390116021c27e85010b59081e0a182a11aed050640888250b7a213a023c6630aaa038c023412d8e0e196c680412b8536050c66781750d4902965c4838711b900060a08001014a04ac096892d12560bdc254412d85ea04b425489ce825b10dc0968207089a109447b845113b9081e37d87070ea2196c22a833711f104b621b82f51c32113437d86fd0e0e1d4432d84550c7638a44ee88b912c2050c501886a8257081c052c00102820f6c15880a502561564211843707321bf43a3812d106a2c6c409412d884610dc1cc86fd0e8e1a0c37d86e30ea20dbc5c4844f11b2235c3c080e5186639245a785191bfe14942a483bd0d5904ae17a8e111c7902961588423055e0df4211843707321c1c32d80a5106a142441b40a5884610dc1cc87070cb61bf43a386830df60dbc0e983db02220b642278e25070e038c0728087098617fc6ff8d8f0666103427e8545077a04ac096854109de247c4898103048e0e0c05980a4898713bc4a642af85ea130c15784a910e10abe17a8423055e113421c89ec89870bd4211843709860e64383865b0e9612a444645b785d2066a2acc8d1126606ac41642d3884610dc720839885630ac4169455385b213c67068d0089530b6c71e4449910a0d0e199884a8563108c21b83990df61b8c2ac87070cb60ac41a184478bba24721a1c835066620a2158c423086e0e64383865b05ea0c3c16d82d9110905060a0800106860ac4493882b086e109c22687070cb61a32158c2b110c621ac670845485630ac42138437089a1bec3a8845513b50dfe16b8d8c8687108c0a0800106860ac41bec82d126a10e42df844c86db006c4b2434382820004211843707321bf4341834306fa0db4419437d884610dc1cc86fd0d06130c443836d8952113a1a1c423086e0e64320834310661c1c32d84ef097e1b4c4894343884610dc261832985ea14c416c88868283050400082d392620ac617a840710de0abe38382d91a1d05060a082078002123c20388651302179438341a588620b4a0a0c423086e0e6437d86e30ab21c1c32d86fd0d0600040a081a5040e20a440982d71b35081e5c485dd119d06960a08423086e069400041c389e20d0a0d2c2f51c5e088c29882d9103d0506211843707321bec37185590e0e196c37e8683000205040d281c305b20e1c6cd890c838720a422c8826834b108c21b83990dfa1b7c0cf4141800210dc21183990e0e196c37d836f05ea38a40a0419f9bae13ec1bf414185ea0504298815d85b220ea0a0c2f501220c2430184431c5e089429882b1055e0b64206880d0772362c64184f30a26071c34f8294800300044d740a58e8e2ce427d8a03009e0ba40a686448003248c0008207134a0dbc21b8c1108860f6c22486fb0ea21b8c03283bf0802050442f8c1106de1724052414185fa14b431483a50b162b9a052c43706da044422486fd0e8e1a0c37d875108aa27142ff8db9088e2ce433f80e50a8a12040d24065886e112437d86e306de110c2d484190a460e9419483bf173900064d789a51246081c1ed806506de10dc60884490df61bf437186830e8e216c0a081111ba62e2408c811711e61e1c045808701ca17fc307867f0c1a13f428085570386154c000852b014a0e9a0a0ce3510b901961b78437040e30441ed81d306fa0e6437d86fd0e021d4434187470d42115430d885f0fbe27144e181110bfe2ce42cf8cb31b7219fc27d84fd0a02155c041808b010e03946c581c311521a4c2a98001098a01940a0815d033d0df61038c1106f902461848097012202f424e45598886156412385230cd90df621b864307e20f9c1cc82150a461bec37185b7074d081e4d28923040e0e1421189af0c9a0df44e084c112f90df621b8423048e02841d3865706f9193629689c0840f248c10384070df61d444d78455138116de66480a1071e0fbc60982031869081e4d783090846180c221843707321bf4341885919b62e244ad88ef05d6081c08185bb16aa08e431881c90c99081e211843707321bf43418b8911de336c4ad82070a46345c2db85b30b9a375a103c215086e336c4ad82eb08460e6437e8683171223bc37f867d0df61b8c1b78443074e0e940508329071e03c407e8101009e1abc6fd83bf0142081c06783f707fe0eda103c5b31a560fbc10346af81fa04040278cc907ce16dc328433785ae0cda23bc2db08ed1ab6280855c894b129422a466d81420e9a2d1cdd509c1066e3a385a2831f066c5e14185831e06122d1c66d0b451a963518538833b06740cb8bf48bdb17b45ca43a7886e0e9a0c7cb0b17fa063c61746a3839235b210fc53b1802087a34fc6150a1a04820d6c605035912162428de48d3b0b2c0708d248d2f08f42e646519af61942348c4410ab119463288538891706ec24581b4837306e46ae8cac8327064c5dc8bff031e30c2304c1431ace320a241cc35162e0644609441d83f612440fa4243883a090c16843c5878a090c6c1801287b31104286851309060cd466e4079877e190c32085851bae10c4220850d0a260f6419a807907ee11b4304468f832a1c6a339c62b0ce519a61df83f700ba355a00dc40116320efc6eb86690b9a0ce400d468d89de24b233dc2f705ea24d233bc2f305ea245a1b4c43306d119ce16e83348cd7063415e466985da15e41a48ceb06ba) (ReplayFast.packedGroup 6 0x3764097825f16d500d62118001087226dc22586fb0ea20d544be8859084610e422586fd0d062e241c38035016e256c47782e900122c9c4df40358872248c01a89ae8117371c2724071921e114c417406593f221d40d588fe806b108c1d584a4805f0f7420640218d9212f41884001804221940008305016e3704123844300ca00bc010842700e200d4147898505e60b7c4b0801b0c9900d60e182d9084e02dc12389d911ea276c03c808b1abe2c646068b81139a06340f1843719e60c7c01a41c3884e0c1405b8dc1020203f412381c5009e330c641808b92be01e416f407180ca0b640008305016e3704123802f004210e40e1864d0872109c16c85bf089a0bdc1ed87e713b223d44c083330d921b2c1028d8517021d4407284ed0a0627347198529072e16542ae83bd169d019601089a4805f00840388001004202dc1238261005e01940458242837b10dc298408b85ae0b6440c40658c06110c4288427077e10c421080650d061bf4157840680cb0e1c0de8958805f0004010826101160c1405b8dc1020203f41238443038a0bb4655804f005e085c6618c8f083a07d4032862b0972320c28683c504fd022e18280b71b82040407e82470c4201940454261800202dc12380211c322694158824383ba1b3c363844b086e27320eec079061d051e179853e805f0c1405b8dc1020203f4078824703a60714655804f042e330c0ac818919060a945988b5900ee077466485b3005e11e40a3813d179907764d58985062625820e1c4c31955022e045842710a2219c421881905ae077418a8d8c811710e422587070cb6022c5a5897709de210a045c7070cb61bf4341885b09de219a038c42710c90196655804f05da326c13e4021804201c400080b7048e0eac302842310de261c04582d905e6366c16f8ce50d96259447d815707b227aa010c0710846000405b8247004201941c281c31c22090c1798d9b0d961b3c3a386c7089a10dc47d8ce50935090e474837d086e13544cd41c3816e0e3c08080f1048e0c140e280911986085c6418159014a0c4c0e18d9b0666194a0e1c4230d9e1b1c226843712c902964c3843707321bf4341895516ce212a032c021000202dc123807100ca029416b80791c79029605b8247080e1bf438386830cb602940e185dd103d070e40a84bf077e10c446d81ad037b070c6eb40a59c22366c284406580e2000405b838f0202110c1238305038a02443a98cc3042e1bdc2998c83054a0194321862b05da07d4121827e80cb0a546248485028e03340de402180ca0084052843707321bf434183ae814b0984429406580e2108c03289ae804301c400084230042101c37e86830dbe0c6c40b88eb033e029218dc443000202dc1238605060a071404883a107b21d4c1768243042e1bdc299862b03ea09fe1b580cf07fe0eda010c0b7071e091c3218cc907ce16cc01783ef08f20c6c6308b5d008a032c06683b7166a2c5c61a83450042125c5f641a5886e10e44da407180020c1405b82471b820d9c03881a504fe01e432684cb19ca0d645c088848997207c48384cb11d109fe0008071034a0d9c18280b71b8209fc322864d8c06110c1df8401086215e42108033038638fa322c909110e06ac504427f860a02dc6e080f1048e108c21c8c33089a148c37d87070d6e196c277884b04fe056414541a5860a02dc6e0810101fa091c0d241518972370407e810102a101c604589c1000201c42118439089a130637e868311de0ebe5c4885880e30c1405b8dc1020203f412381c51956013c6618523190613041d483af019e01c44d144c1848e108c26089c086cf000405b82470c8a0d9c03c864d12123394443464d8846192c16b82368c97172c40f436780020c1405b82471b8203f40808645034b0714655804f042e330c29181590972320c0d2836702a30bb464d815086cf37040788247084630cc1b34645884625f44de8b4b1381126e58d887086fb26240d5884484ff0bdc13f82ad1b190d9e211836705e60c4c1be8975086e126c1cc4367909e262c4ab843706ce0e62314c071019d186e37e83a6898310e4260844d10820d9c4a7460d85e630321ffc431002a0ffc0198d5685ff0bfc68f45e5844e22621d1c3a31889175620e83f287430c1c2208b3d0a660a5431985b30a6a180c0e282ed07b217341d08df287b30c1c6ba8307038a0f6458f8689012e053c325426184c22e222d6cb89121115661c389568a9306ac482428790de0a1c40f454592222d9c419419b8e8e25344a5883716362cdc46c819b1225146625c81828a13212c5c488e88a0306a41354151809e17340fd81f9039234940a880128923259425f886e874f10dc1cc42e385420b8a006c49100190e66211839884cb0eac1d3401784ca005a173c6390ba9047617f811c83e30b9c0f841698c7205a205fc2d9017d0c3617a82f3122901e6179830c8003000403c80348997055c26544c38a463612158c2db05b221a203cc079139a01e4158843712522194254c2f50707109c1b6c2d90a6101e603c800105620eac437893113d60b640ab82f50e5101e603c800105620eac1b6437d90e60b7c4b3436d870a19ec211844310de24c41b182df06da23ea03cc001056201e40d2c3ab10de172c4f6407980020ac421183ab10de24c41b182f511f60b7c0d2896507fe01e2158c001055f))) (q (ReplayFast.packedGroup 6 0xccc18483e71992148c25a8207061e07142d08423086a112c37e87471bfe007434186fb0dc605040ab844f1c4a0e1c24880e506f625bc3de829507490c3e6008545123a0724170c2e916a90abe17a8e28852b155c0434269884610d41b64207884610d422582f50761057630282690612081c0e280b7071e085c02d84e502ba0a4637e830e840f277c21b83990dfa1c1c34187470cb60a544fc8423003a37fc26c8207117d09a630283090c8633242c58269038a02dc1c7821701e2016c0ac829109ca263c2d386ba84d3066c2118269086e278c49782db09e109a622686fd0e0e196c1348e1306da21e2134c74705ea146c417893d05c206d60a78a0283370eac4ef408b811600040cd8423086a13042254087865e0cb4043419b91da21540cd8b8883230eac43741418e8e1a0c161883b166e220a064c2a10c11022e1348141006a108c00080c9136e10d422586fb0dc625f407b82af061218140c881c5016e022a0c8c2e9042a06440a182a1036905a617486050c7215ec66085770a1a05a20c8c215084626dc21a844b0dfe19f41b388a5021a018c18f8b1107d630740c88c08863f018c18f8cc90bc2120a18fc0630be217bc20d8da8855f0e3c05080c5055e26bc5cb82650a46107a064c0350612181400080c9026b071405b808b071d03260008035088a0c241748423042a0d444db843508961bfc33e831f02860d9c086810b00c6038c2878b0d01921a8c039835906ed03261848445161a345c1f380c908e234fc09a827086cf03dc4be431f884610d422586ff0caa19f437d86b7054e25f407b831f1122229c17c8d6b02c209ec071855519ed0c7e086810b00c6038c18f43598d2e09c21a8c0350002190c1a7ccc907ce0ca62388c00836b364c0da431f96222c342d1430f874e277a178c6390bd50b0e4b88b67110909a601a8605028213340a082e9006a18141348b55029e0ac60e382b083a708e4181829b03a50ac611c8585045609c2134c23905d20c0c3028b55029e360c0e38239045609a414e8b010c8634c213fc7470d0635620a7c143029d08ae07680eb04be02bc1c7414f8c0a0ba45aa81c7060608e46c1814f029a04cc12f8d170c8e0e3a0e9c66700e616e40ba8cce83371a0c30d89ac82bb1a0c26c4141800226dc4ad8423086a112c37e868316ce216208ac86d070e258a023c4350a6100d608a8887022a00d4000804713f6108c21a844b0dfa1a0c08a85ac825b10d409640478846011c0a089fb086a112c37d87070d6e196c0ae819b106e213c0e28305016e0bcc07b82171b360564594419b88961bf434182e905b20464041819b06da0bc448f81c5016e375c6a085d483370b6422586fd05d214c4179891f164e26820aec435065104b6096844a8283050421a844b0dfa1a0c11582f30ab2213a0a0c58902b9011e211827f04720ac421a844b0dfa1a0c02381410c06066c6d088368337113c07181e30bb1050621184350896011c37e87470472050441b888d1b420b6c30784fb0585050621184350896011c37e868304720ba416c8119010605040cd8239129a0c7c44b414185b2108c21a844b0dfa1a0c08c8083008e08e4174819b129a050414e866083370ba40e284eb1b4105061748423086a112c37e80470e0e196c16c868302320c3c15b82f1089e039407181110dfe19543a3894d0f5a066c4a5801d0c1e280c2ab837b029a094c33f81c70772097c34e8037010e164426285d0808f112c383865b0dfe195433e823905d209d40e982f50c760d3c301836d102205041808b5502860a6c333804711150d3e17a836d0a7e223218fc29b0cc10ac611c887b056224fc6d080b7069d070e11c83010576071c1748d8303850ac62a983ab13c909fe13f8423086a112c37e868305610c6e1d2867f062b0cbc19683bb010d0ac64b9829796ce221a13fc42312d621ec1c386830dfa0e9c4f2422b88961c1c32d8e290e9620fa0aec96b05be21ea08ac15d006a045413f842319aa1c1c32d822b0b320a5c1bf842319aa1c1c32d84ef10290a5e2118cd50e0e196c37e86830456162c17b864b066e0c445c48833044e0474406427f822a00d421c800104fe0dfc47f4145853a376a08ac15d006a00040a282970562108c115859905ee1ae429181150b1e247208ac4230456166466a86fd0e0e196c341863b113a212c2ec82a10af60452158c439056209fe13f86ce8563263c2ee8874852f05140ae803508463354383865b0c060a5c2118cd50dfa1a0c2ec85bd03c617a440642978c76172c2668832852b18ec49c414582ba00d4000814505620a520a2c15d006a00040a2829484c3147c19f414584c2108c66a87070cb60bdc35c8523052e3354383865b0dfa1a0c115858d0b1608e4174863b110a281446482d902320c0414e8d7f0106360c28b8144852b0a5421186cf0d8e3352158c42319aa1c1c32d82f70d72148c158863b052d0ac62118cd50dfa1a0c11585990b1a0bdc21c83d3133e213444f82a10afe045214bc2f709de0c3c16d858f10690a5617b84ef061e0b6c43c415d806a0a540ae82f70846390a14ac2f70872108c16a853084ff1b1c1cc89de84c3108c17b8e4484870b5411381391bbe0ae412641e38af60d42093c599024d05160fd81f90596071c0a2825f052d00d601a89c0822b050c304811504dd070e14e857b1afe) (q (ReplayFast.packedGroup 6 0xa7c05b8cd901e20d7a0f5cb890d061b2c34386a90d021adc04682d70c722eec1038cc9132601e44f8858b01ee0a043848ce912da230c2bd82a103d5081e147833712810296052899305e62404672887c814b02941038a0110fa10ac2514207814a190448182f7103a10ac16f86d311c10296480887d0856081c5c480b70d0a1a0c1c7867d0d9603c41558227006a042c461896d01c60292143cda5021509a6111890084cb0b2c130c23d07e507ae11682b905d607ac30c425985ee381211fc611167d04fe31c813e846f0c0c6fa42138606333c5b585190c6d04fe183813f081e2cf4319853305cd0576586815d09c1081e4a083631371035e0a18c830c12035c33140d181a20cea0cac25913e505761768513090e187a0a0c42b0409049e15482ff054d034606881268257320c0638d42824f12dc658821a807f089464f8472806b00d41c3401d82ba074c175812b04ee050409381d30c160574122801d007e2192034c59301ee10d463a833d0d92102432e403f81ee10d466586fb0dfe1c1c35b86f10cfa195432d85dd134e164c0b08d6b07ca17441f18283021a039c01f819508fa0d2c1dd80690ace1cc43324141824e050400e897710860b6466587070cb607720e9c1271c32007470f87070cb6074c10388690bba26a2103ce1f0e0e196c00e81f7866626920e9c01d0282049c70c8e1f0e0e196c37e87470d0610d44c18977108637fc0ae814102560074000838305560c3423d813511c906d6364822f0d6e09ea0d4c4251bfd066e181863719fa0a620a0c12b003a00040cd815d10ca1814181842713a210d44d282d9067a14c417a82eb16aa08e44948da10282197c14d88b682bb00740008865084e05720cdc01d10ca3864000801d0256274470f819b13b21bf40da89a50dfa1d1c59c868319661c1c32d834711e9067e1c780cf01e237ea0cdce19000200740aec9d11c3e1bf4341815c832316ac68b8229097208e41818605176905761c3895e814b0bac2c280a48257007409589da824310e417d859902421024312415785d608e45aa829d0283375c2c284f304d606a465b412d886216146ed412b803a26942e58864824f007400089d082430d5407b8126822b0b5411b408b83960042043c29d09a500d60748212805b0ba4180829d04721c446ec826b1b0635fc00b812f04c10076043801d005a022c01a8423000221d421a844b0e0e196c40f82d71b36212c211843508961bf4383865b103e0cdc16b819110661114184860510de14c4717836f056a0adc11386c1101a0ee40b680b70516085c218853303960482043c02d003a00040438ccb0dfa1a0c211838717121b7c47d88e30756067a052c29b0e21021e47f8b890d060a42032cd070265007601680a5003a00b40458035000201942118ccb0dfa1a0c09280e51c221c1c32d8d9b17121bec3718435010e23a42d58d170a46241c3418e2517121d1c08885ff1bfe0dec47d879105861b0200ec02d003a02961438884803b022c0168001006a0194211843508961bf43418b89024a0394052801d010f1a0c5c483ab02ae23f200ec423086a112c37e86830e8e1bec371844506122e2421a8643120e1e4447d8635003a155c1b78523010e0e92052c549121500b601a80a505e200b203ec2ed025901c618485df071d00b60008035011602940388115084610d422587070cb61bf434186fb0d6e1814016807d110620cc6d084cd045a212c179827a80fb0b640928d9b01c604d4176891d0b0a08e40a78270805b108c21a844b0dfa1a0c2a2812b0862064417682e50846112c09587070cb620ec22c884b047e071418484611c520adc15a84450c0a12441b786f70cfe0ee421085cd191e07dc03e802d09b904ae383865b0dfa1a0c16c83871b3600244aa4115886a0bd41848141084610d422587070cb60bd4714812b02290506211836d032104ae211843508961c1c32d863b05ea1bec35b82ed0256220c4068e3d055a09ec096884a82570bd413441159076259416c82d280e3066c302842300e204ac08a41358612181409a412d8472360c0e9411592720454266807882570bd408ac9df10ea10dc1b6407182560bd417984070dfa1a0c08a84cf086e01c4004c0b7001104ae2d38e3c814b022c01a8605084600040ae843508961c1c32d8141014a04b4174812b038a2d5444282d91b36266a095c2e9084610d422587070cb60c2410388350c76112440785ab0256345a103c423086a112c383865b062e251a096c423086a0a5422540a5884610d422587070cb61bf43a3801d0aaa04b40e280a505d2081c5938342814b0c1c21a842308961c1c32d83330bfe1bec37180a50b56345c291830f107621bc0c88e2906de099415a867f074a02841ee832b071e085c430828908063132187c423086a112c37e87471bfe17fc34186fb0dc604440ab844f1c4a0e1c24880e506f61ef418d42c3862a0e92096c423086a112c37e8747003a1554383865b066604b41038343062e2472103c3d5053a053c6b3412d884610d422586fd05b61a0c09685448283000401a808b02ba108c21a844b0c86050418483e7199212d410381c50b420a5637e86830585081e0458643006a00040ae8423086a112c37e814119920f9c25a8683007230042e181c907aa0b0a0a0c64302ba108c21a844b0e0e196c37e86830c0a) (ReplayFast.packedGroup 6 0x26c28a80d303f1005601a82ed0012026c1ae851517c218e40fc84950212071c0e48309013a124c00a82a504be04cc0d04015806a002428a809d088a0c2408481c906ba005458681c705da026c647801b018a03341c781bb04be085200dc03500120424165835d07960c741e780db01c200ac08d8b57188e310c1d98c4a801300d417686030012006c0e281d5016e0c141248d4104fa085c6ba8097009e12e40b7805b0b9a02e40ca840f0eb1006e00486d300fa00d400480270386024431c801b024a264c08985f1025204fc5ff817f1a4e016c5b941299146202c462812b1179044e2bd85c9048a182c1ab8129045a044c09f8757117904a66118bfb08ae0e340c08b3b096605fc693805b0e56306c24c8c25183e2c245c78cff07be0d2c5e94125806a01f400480270386024431c801b01c604a431c89b918ea1b2436587510d0604941aa89f0824b220409289d6827f044c0ad8d6f124224dc095c2d904b1006e221801a825325ec424897f02822662013c009004e1b4a070c2bb01b6071c07740db81c202bc091403d812e346a013c0090b0a01f4048812b054e19042228b45006a08545fd843102ba307c01383450012375c09f823d0b9a08ec09482450c16308c06d814d03e6095c59780af16e211f400f8b5300ee010c0a28523041600f468b84bb183505161538091184221f41f480e5184a151c2a187330acd036e03e86410256085404882a717f611145a2803500120bb4301860704d6359c1b880db1a5a1854027808302ba02cc2688b531146202c44988b504120662095c03505da0024320814f0c060ac45aa407d806a00241768603028601f42bd82a104c6359c71880db028901f600486d3006a002403e82ed0c822d1410a84451bae05840f78d4102a204aa0b0cdd70b0a050c1768c83059609c407680eb015e3494694850f06c2033a0a8cb0d0b9901f6180807d0c8105163698dd70b0a17cc333804f047a01ac2e681770e7d04fe17685850a02375a048c9b9128208944614009937200d40b08091027e002430b81448123058400482a50122185c320819b006a07140ea80b7060a326c649821718aa05442b1419b92a6212422e897e81230584004809112da05841838035038a02dc1c7821701e205641894091806a07141768953109225fc215845d0566154405b8249026e01c404881f48013002401a414593a605144b641619372274c4a0896d05ea051622e887c827702640ec4035806a26e208bc32304bd044e4a1899902b62312079c0f3000616146eb824b021e345c08982a702a6117c6b3822082270bac6e285851bae092c08780b701e9043e4478e2d031903d617581ea81e71114175860316aa02960e6825a811310cc08e829b02ae04ec3ac4035814a274c4808035011221f44c98a0101e625b417585dd0d921d4436983550c8227c422183f481e7264c43e8a01045e03cc08882f70c020b5c27784130d92075c2a04089806a280417b8089014a274c2198901016e279c123887d13e20b344fe828f1186089c18886cb0d4e1acc2bc8145118610fc48082d70c1625b470080e9049a090c1288231090215843978d850e3e149428340358112080448082d7014a274c05689fd13ce00d44c982f3016e0e3c43e80f101ea25b4175817b1b8a27c42c9843b0bba1aec26386c90d961b3435b86f10d4e19f432a8dd707ca0a640b0832b08fa31ca07ac2d71b361b3433e835e81e70bcc16b830b04821b2a01ac0a513a602244f38433016e091c1c7887d13e203c407f80fb087602640f381d91bae0ed44b689cb06be0a8c01a40898112279c500894108a22402044c089132624044a081c104d20bd416b80a513a610cc301844510fa0cdc36486cb0d9a1adc35382410cfa25b41758be31bae1b4c12589fd0a160a444f885e7066a0dd4050c3fb064603ba044c901128202244f38451140102264a08269120202944e98bbb066e06fc4fe887d066e1b2c24789f10d9a195433e86c90d560444222827503820bd416b87f512da03a4089835f13ce045c0878089010a03c407a80f3045a0e3c0cd853d0b0202842c58699042208345fb85270a560c642e742a38cf2102419583e084830444120429985e609ec15c8290852b0ed431442919ad609ec071822d09610a3e05b816d0076381c14581cd09d1096e0f384330eb20da42c1853504b506fe1758603088a0cc46a58dd7037e371411c86cb0d4e0f34258424f9a9610cc1c78d23017a03142858394828b08e40a2424181d208bc08b41e985d638fc23f413b85d60c1c2c1813a83cf1114285851102ae096c664818d0c2209020f2c039093d07661ca832306ea0042089c6831c6e044c20581e682f705ec28585110cd60cd42b9846c82f710cc3ac8d0906d2160c29a82bc822f1acc341811702260934127840b03ca07640f4413b8ae604ec0c68ccf06b605ec03942078496180c2998535031a0a8c00a83c10c5e0a141c441eb84960c1c301835b043a086c165817109ae0a8c00a83c10da20e243168284827710cc09d835b026502b618386390abe07ac05682bf040e06341ad8012840f18e42b5841483d711ac29a85d282af142c2888132814b240416b887d17121a0c36580a51b36264a052c0a5120221f41bc81eb14020bdc3018301040e055c4b6420797121a0c36586850cfa33a419b88c31282)))) (q (q (ReplayFast.packedGroup 6 0x2f7c059c117071d011e015801d088a0c24302842f0166190c175816110b2014c37d86b70de2030c4be8437137a011c4db40c392f226c44d68435008d02ce22283090c0a0f9c664817f0651014e2138ccb0b4a112a015c01d088a00ac1678229053a00e411b805301f6046c0ba80990a7215fc27b827317be097a015c13f042a007405980c3054215fc1398087137e26dc21288591c3e374c37d831d022217fc21a80f100561bc44be89af11de268c17c81c1065615041f28279180d030e09f80b3136e085400e89bf084a229442c8e1f0dfa1bfc341867d1966020c18e832306421c0c0618087810e0e3a061c4450c0a046c1fc819f000e2bfa059c1450039025e0a5858680d30c241f38cc9180212d40e480c2808f0be42c980f704f60f8c11683b91ab500560a182a1008e06dc00a8be905c5014e14e85ab0425012e29689ae806311544374023801e21640078023084e270417e8128804726bc007c00f1222008c007883a8047003c16c842705ea06f44b2400f801e00c400e8023106500e60598ddc80470b6401180530072012c37e87070d06196c22780e305d60c242c28dd706ba142c0ee823906621c4413881d105360014006403980a6008c16c85c90c860f9c66484b5088a109c2178039180235ec02585c309ee13d437e83d50d0604641e48c35176e31a2029c5cb1291008e011816100a6008e06982e9012e172c4a6802300d21bf411c824701c209fc0a680ae81a7172432086d301a6172c4a68427126a008c21b80db8dfa0cf4341874701b500c600e800f1066003c0848031128a11142bf810b059e08a42d5829d046e038407f84b90426026429c827309ee054412f410b80961c1c32d84468097109c2258ccb086e24ba018c9450afe14ec0348239053a00b401880230dfa1a0c3a3844f01c6078c388826f0c7e0b044a381a909f613e419083c90e0604bc02585f6806315fc034802d053a08e4085860305d6375c12581e3025a2d54135850b02e604bc0c380310bf5042e2bf8069053a18fc19340df815203ac06f8d888213003c08481451289042603481b1128901a616c891f1c82008e21382c9089610dc49a400f801e0074089810902ba11a4175802308660c240bb8e2f05560ea4366867d00d208e4198824f1a9603c407f80fb02160264071839506461614138871105360032034c84b00d221d20aec02302c20426089810905ea221429f843510e9044e00e815d02260584011416981360ba466483e7096a1942089c0230b92190c16c842705ea044c1f8815b0a61044e01185c90c8633241f384b51b3e042601180538b92190c0c04023804617242ec402380a60bd4011853f1109014e16c842705ea172c298843713d9008e21c843710e5003e0078022808f0bac184857b0c7205a4029400f803a011c234800e81730d7404d85151b16044c2c182eb1b8a02e42228309014619cc15381091a2d044e04d82668213026c28a82eb0b5e05340848651038e12dc089400f803a011c09f8e1d032a220c17a84271cba003c4fb4195808e058622286051bae0efc142413f85d615ec31c80538c320f9c6e28052808f074c09f82e906121814023864307ce332425a81810b69011e0238161028a0644425803510e905860c8809b02c205140ca8225117e00d444e419585ea333436786c71996277c21b853e82c30a8406b4047910a051416c842705ea011c4fc413f83a6058409f418187ce1114184860502ff179c1b9821e82c3074c0b0814502ee221466686cf0d8e056c2a741778446207a0b0c14502bb12a40adc435086e277a0a8c0af17bd051e21b89e2828b181422285a90832179c18e84010cd22f946b8413f827e032409282f51c2222244108425044633c209fc0c90952049621a843713c1038607d80a881470c241238691085216ec08186310536028a064c445014318142f3837500fb0dcc19083350141008e03e8022812f10cc28a81e880fb01f404b864117c2007204bc623003901f603e888705b2109c17a890904460cdc11986cf01c61b4c363864119960d24070407d80fa207c228886e80fb0b6403e8451024901f621c82f511f6088c04b40238046221c00e802300fa0bd4064863f0a760b7409f8a070afe00b44ce803513f504fe09f8a068283071c5ef413f888615fc2008659077e0c7425585f5020232ec1fb4133815e033c6d58122825715fc1e180eb0bc63622089c49d01de0ff41e380ae81930b64213861d0a61008e03e80230192109417a812910dd03b618e8860819322240e9809b10e211543ad865b0c76203c2bf80c88047007403e812b05b20ba404d853b05ba03b41c08427004503b616c811313d2027432c80eb01da184a095c2d9022627aa043c0a9015d008e296802313d2387c09086fd010e261a089c52d070101f617a8113025601f4443412b9046209440d8425025314b435c41139c2200740898909024b0e0429688fa822701f40898a0680fb114403e89ea82270cdc36786c719960bd41118233084e038c04e80e185ea279421b8cf081b711ec0d440d391ae31fc46c40b9861205a204ec57f1b21025e21382c480fb0cdc36786c7084a335201ac435028d009e6bd84631939006e668832108dd00561f38d170bae190a004c035001214541768ceb006a002400a864117c1005601a80090a2a375c00a80350012) (q (ReplayFast.packedGroup 6 0xa2c0a981cd00a201a400b8e5300322d72006c245000a0004003829d060a02e405b831d0646002c150800d07f20134091821b018e033464c8058801b09140028001000e0a7405c831d001618fc150800d0e0601a40148016801b101c37e8683000e00042f08245000a0c1405c80b700be002c31f82a1040200343818069035e20346e98119004a008c03e8521171a2fe41ef8bd6801b09140028305000215fc14e82a11b921c0c1e88e0e8017000400382a1053a091400280b9085e0de405b857f060a0bac3698dd704ee092c28584750152176c2f7805f04ca0c8c0018e17001a004c0be800b00c2033403680c70082011402483ad032622ea024c193002d01160c28b5b18ba317c03d8b3300ee11f409e4025914223042e58808801736ac1c9800a802f0224456400b8716033a003c245000a000405c80b70afe0c141918053002e0e3c038800b004a001c1f38d63031a025c2be8695198d001e22286050afe02dc19180b9008a004409583c301d6037c1608391063a15f400380a5019d011634a8d51012e0634315856c804b09140028dc90e06359a00bc3050afe02dc1918053004a02e431f8045002e0b2c11d8067042e048c0b78417002202640404017860a15fc05b832300a602e400b80eb063a09bc13682c1042e087432480aa802f02dc00b86950091005e1828d7d04da09ac00b81cb002201ac0534053816e08e40708afd0093014c0084045808a075416582c10091011602280aa804b0c142bf80b70646180c17586d31bae09dc12580a904ca009416881cb002201ac6a8808b196902e61918064815705ac2fb40499aca01240238d60815308ec09540a79aa2022c29b40a5860a085c01d838f034632bc137408b82e2136c0dd408991360484459407d98de31641ef8b9a80e702dc182828b042e12b40e6853680d301a40ce899480d330e40c78b0e80cb02dc1828dc1020203f424e80538132014a02dc5ed1625016664e870e809338846b2404582aa05ac1b285f880530eb445d402582a608fc6b382608007022c6614001848a001405b8245000a01cc014800107b6000c1c780cb004a1704022831d003901161ed805a804b0a6c66c4003848a0014039802900020f6c01286d3009218141f38cc9026a14cc29a85c30aea00741ed85c30a9a34fc001811f060a10bc02282ef082203641c881328093007400083db048a00140148073004a170470b86d3060a019c08f80c3085e01140348c3515ae032c02483731afa108434a83c3020901260c48b5d18d6315c05384a7170e304c0b88321002500960b6803b01fe0a6c07d81cb004a0042014c245000a02dc014838f00e6332412e8245000a0f9c299800107b601c429a86051b420c1422f82170582072c024822b00c9012669f8d370b8500a61228005016e00741228005060a00a400083db019601640398049058208741a0831d00b710145cc8c5707be31aa024c0a907b60c1406180450246105c20780cb00b608e46be8049027633440bc80c700c1016e1ed82a7063a10146274029803a0164039800107b6091400283050186011403e82c1042e016c66180fb0132014c067802904bd01f6122800500020f6c0398059085e030c022830500fa08e407f80fb1afa04ec04c80ab1b9e0c74067869b04e101161da8405008901f6122800500020f6c0618305054e000c00580671c4e3744008805b043632641eb8d6480e701cc00e4071859608e40384073848a001405b8245000a190c320807d011210cc175800107b60c141c780671afa01cc3ac8511021e03d2039c5830ae601cc0c68dcc80fb091400280b7048a001432084450c860bac2e2800107b601f415380a5024d01f6320838f0c8610cc17583050b0a375c12584691bb6079c06e807c804b0524012866280fb0b2c11e818d0431019e16585de80bb0efc217807d0359000600e805900ce00041228005018602e402e80cb816e0c1402fcca90516085c64d8c99096e0b1a02ec643008a02dc053805c808b02dc1828201019603341da80d118ae01145ae8b35186a2c5c232846b00be137c634872318c9030e05b8305038a0ba42c7809b1a8209f205cc00100d102ae02f848c8003091400280b7060a00046e0810101fa026402983230939028e0e282e9178d019e00e8059048a00143218067026a277c05b838f1992337c1f385330402028c02280a796ba315c1cd8c60808b0de45ae8c57008a006606580cd166a30d458b80770032029c33a866f011e059c0ef8c691b9e2fb2051c245000a0164321806700d30c74202406799920f9c299800106420cd202cc01d00b2176202ec9ad10da172c4f2405980b20bac1228005016e0c146e2838f026a03ca00ac05d002901661228005000205ec2ec405383962f7a023c46708c6171a007c42501b6153a002c00f000a248a015c4110841009e0ba80aa800b0014007895a80472e4c61583df1881005602c81651a2d0016011800f003a00141748015004e01a42348642804f02e43218168802b001400e801510b2051402986ff0cfa0c74191808701e2229403389a2802b064410a8014800b007422283090056011c11c80a303ca038401382eb0b0a375c125833102ae142c009824f10b2345c0e884b901e2014c0028ccf0dfe0a6c33e8153050d009e01c8099085e190c1f38cc9004e300409d84f7018a) (ReplayFast.packedGroup 6 0x940f682cd085a012c02982050536040c12384c901c6030402e402f809a01440048039008a0e3c01280b7017a031401982f500aa06cc27d804b01c200bc01e806c808b014416d800901e20a341448cc900b2190c025829f007600942168de10366351c07480f90d0a0acc0cb86b48053013403385c90c860094645804b01c210b402d801707e2010466480390b161cec6278555080a015c07883ed01c60114137804902c606ac01883b50051015e0708301071e386c05b80af04e6015a02dc025059a081402980e30206091c060805a80bb01c46db403d807a021a02cc643045218fa007c00f0bf901460048066808f1b2425e82aa808b18140a78e0f05c100b62a1845b0b39009e14d823906020ba40168d831afe15bc097802711e100d603a8354803700243218cc900360a9c01a83ef189d00d61848dc1016e01c4613401b8012190c66485b307ce12d41848605006a01146e080b7017a031403f8d7b0036190c0368b9f18a62c741528255020e2dfa022c0090c8633241f78045008e08540048643199203f408d8101006a0f9c1848099096a0a5424582a51802119427b84df04a606e2023c0090c8633241f785b307ce0634023832500c9011e0048643008b01b428e8c68806b00243218cc90612110c03180c1018e01bc09180ef006a01940e5806d0a3a085c2978c52806b0c2409180f10c8633241f38215006a2f7c0e78c00806b190c036851d006a30f45b08c19040601aa01ac0351aa61b3201ac05d006a10ac0d5808d00a2183402c403580be011c01a84770089017603081f700b9001608d80b7001200141a780090c8500162e0863d000a2e82000c0011b6101c6000809080130004004406d80021412035c00111a501a600087f480cf00044ff40618002275202fc00110fd0176000897e80b300044cb4053800227c2028c0011375013600089b8809700044b6404980022402023c0011039011600088568077000446140378002279a01ac001106100ce0008940806300044e94025800221f200ec0011325006600089fc802f000450040118002272a007ce4f1bc6363a003c43d15d100162b4800180020014003800f0b96256a007c0050021001e41d8005800e10e466d8017000e0074002884b024202e443a4007802e001c007842716ce1a0c36586fd089610dc4c58459000e069200bc0170872336c00c801710b2045421288848033006400284c910e9006600e8005008a005c21c8007003202dc147873910b20b546e18d850d9e1b1c203881f101a21bc09c839d16822d442f88b46803321641a68882802f003c213800516ce1a0c37e844b0992056a007c007110d00160028019001e370c365868316ce1b243a88016801f003c4914019801e00140038837126a109c5b384371691003e0078005003200c43ad865b1b86216200cc2fd084e2d9c16f8681009616c2007c007000a003c15786cb0d060a5a008c00712e5003e4e080078002001c4b28437003225c4019801111c6003c41d4011800e00740088965086e00cc00c897105b6109401280790a61009605b8024803300cc0088007003a01144b284371076109c1c1833d00f2006405b803b02da0b04103828a8067001c4ad4011800a001e00e8035084e027c5b3868b0e9e00cc16f8d470566154409b8011167213ec0f08037000e391c02688fe806f00cc01a842705be0bd45b386830d96116404f8939091e2472008c033006a109c16f82f516ce1a0c3658459013e00740088037015a27e4264899a806f24e41c28946806700d4074809f003a00441228037015a26fc05d8555085e26dc20083bf0066122201bc035013e00740088037136d00d600e8859008e02dc003838f0092013443a8035022e212a026c05d003901260238011003a02b44424047803a004401b804910e900de22286050b5200dc20c4025804a02ca01bc5e708020dcc62d8d708023004401b8883084e027c16f804713ed004600e8011019221d40ad8cda808f123c03c4011802200dc16a801d013e012402383a9009a01e442581b503b9013605b804d071d011e024801d1c7a011c03c404d8072079c07d8028806f007401b84bf10b100de18e80368023004422080a100390046008804d10ee049466d4011802210946458b370e9a1b1c225843710dd0046029805100b2091424782a50022017c4424011802202dc1c783ef0c86313a02fc42705be336c21b867680b321e40a38cda80a30f6c028405390ba336c21b89b280a3221404f89f8809b027c44280d511050126002809f1066007442c82f51c521b3c363840710de0eb40764047816e0e3c0038116808b026c28a82ed191d010622283e7046e190a01bc9af075a268a017c42f03b100a6217813a80470a7c0114025812a0502011c3070b56361a00cc5e511c5005e018883280270e7c01740118c863322001c605060e35d417482e505d2071404d8007014607ec20e80030021002e2d5811c800f072c058837501260202001c0b504c9000600e8245000a030c00e8245000a0004001800700162c042998013064204c2009c245000a000c003800b1602385c190818c801b17c427340038002001c1508245000a0c74001807309660c842714003848a00140008007053a0c1405c80b700be0c74005863f0afe0c8c15083790402003406f85f5000605ac023803703aa))) (q (ReplayFast.packedGroup 5 0x44421680bf181a01542aa84fb090232e4024806d03b613fc18e864f006e004411a843b065615941f2872b0b36152a006c051009a000400e83330d960034000801d009a0bcc0288025017e155400785b70035003e1df84410b52122420085fb07ee0d4c5c2400d80a20134000801d0012005c31f83330d921b2c3a88747004a00dc2cf842d03fe155400c8401001d001e0258051009a000400e82f30012001c029800d002e0ccc36486cb0ea21a0c3a38025006e36e459c81ff087e115407180190c4e00cc04e85230b1e01b2006c051009a000400e82f3004a10b400682a100aa303427d80831b16006a006c051004a10b422086050002007402682f300120a9c2d4800d16020c241998055181a1b2c27d8083077e07c433483f7085e2f9419c81fd00d9001e025800900a2013416d80070c0a000400e80f707b60bcc012842d0026172432182a700aa02fc60683ed09f615540418b01088a33240718d39096a170c03683c1085e00aa009c04b00320a84001c03b0002007407b804b00a2013416d8025085a001c30282f300d20ccc02a80bf181a1b2436584810d6e1a0c6dc80e701ca004c2cb859b0aca1cac397854b0ce213fc27e808f009200c403b8003095e00ca009c04b00a20b6c000801d05e601a4141803f0502057c019822d046a36842b280490e5602142b84007800200740268035002d000600380330002012c02682f500a2002e0d98024800f00bc0038001009601340048051016e00e40148025034e03c400c81b3085a008c07c82b31a8e15440cb803a800f005c000804d007a0142000c02500a210b4088804d0bfe08e40178057003236740298001006602dc0c58049000e0bdc00b82cf0b56002c01d8037002a089c21d8c1b008e2d4c0098c24800f01340288057003208e40178d9d00a60004019818b009210b41228275004e001c31082cf0b56002c01d8015044e306c3798293184a129c240802c800f02dc11c802f1b3a014c180804d0012005c31f843d0c4e2ba42c58ccf006e32a41d18b588003013411c802f05ea009c000858b0b56001c00b4001809a0bd4100830100a210b4004802f067e333c07f800100e2060c5d386f3097215540208b68800300bc1808ccf02b20cfc07f80fb009a0bd40288009008a0124010822303821aac107852300820002022c04f01ad009e02887550ea20112000c0090c7e005c100804d006e000429d845115e6009c0244057801200bc01440458cc2008417480488073012c026802500a237840f68683002e1b2c1c782af016e00ca017c04d005e005c028803900320a7401ec04b03da009201cc02f001218fc028804d002e) (q (ReplayFast.packedGroup 2 0x400e804d05e6002c02580510012000400e804d05e60b6c003800d00a603dc00180190c8600942c98d9b189e10b405f8c0d0d761b3426383ed000a10142ad801f094219f45ac8345021a010c347400380960024028804d05b6001c00680530002007407b82f30bfe01a42e483330d921b2c01280030de2) (ReplayFast.packedGroup 0 0xa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22782 : (runProg 6 (evenMask 217) (s22782,get4 s22782 0) p22782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h44 h56 h64 h72 h76 h79 h80 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22782 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4711 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1148,Z1148⟩,⟨(R u106 Z2271 106),(R Z7572 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z244 u77 77),(R (R Z5186 u78 78) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1383 u28 28),Z6436,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2527 49),Z3451⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6805 u64 64),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,Z2751,Z3761⟩,⟨⟨Z984,(R (R Z5676 u56 56) u120 120),Z984,Z984⟩,⟨(R Z1946 u34 34),Z7307,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u106 Z2989 106),Z4313⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5099 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,Z6024,Z1200,Z1200⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7639 u28 28) u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3211⟩,⟨⟨Z300,(R Z5367 u96 96),Z300,Z300⟩,⟨Z1454,(R (R Z6508 u28 28) u44 44),Z1454,Z1454⟩,(R u49 Z2579 49),Z3512⟩,⟨⟨(R u79 Z768 79),(R (R Z5537 u96 96) u112 112),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z6946,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R Z2786 u120 120),Z3818⟩,⟨⟨Z1017,Z5707,Z1017,Z1017⟩,⟨Z1995,(R Z7397 u64 64),Z1995,Z1995⟩,Z3026,Z4398⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5127 u78 78) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),Z6148,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2420 109),(R (R Z7687 u64 64) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5407,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1486 93),Z6608,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2626,Z3591⟩,⟨⟨Z908,(R (R (R Z5577 u56 56) u112 112) u120 120),Z908,Z908⟩,⟨(R Z1815 u97 97),(R Z7084 u28 28),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2893,Z3866⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7510 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3048,Z4458⟩⟩,⟨⟨⟨Z139,(R (R (R Z5153 u56 56) u78 78) u120 120),Z139,Z139⟩,⟨Z1347,Z6276,Z1347,Z1347⟩,⟨(R u49 Z2505 49),(R (R Z7802 u44 44) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩,⟨⟨(R Z455 u77 77),(R Z5438 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1507 29),(R Z6672 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2676 u120 120),Z3675⟩,⟨⟨Z953,Z5624,Z953,Z953⟩,⟨(R u98 Z1856 98),(R Z7166 u64 64),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R Z2967 u42 42),Z3963⟩,⟨⟨Z1108,(R Z5825 u103 103),Z1108,Z1108⟩,⟨(R Z2211 u44 44),Z7543,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3088,(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5082 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1165,(R (R Z5871 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u45 Z2298 45),(R (R Z7581 u28 28) u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z264,(R Z5190 u78 78),Z264,Z264⟩,⟨Z1394,(R (R Z6452 u28 28) u88 88),Z1394,Z1394⟩,(R u113 (R u98 Z2551 98) 113),Z3456⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5505 u56 56) u120 120),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z6818 u28 28) u88 88),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R Z2757 u56 56),Z3765⟩,⟨⟨Z989,(R Z5685 u103 103),Z989,Z989⟩,⟨(R u98 Z1961 98),(R Z7313 u44 44),(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2994,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5103 u78 78),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6056 u88 88),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u45 Z2337 45),(R (R Z7653 u44 44) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3237⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R Z5372 u96 96),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z6524 u28 28),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,(R u49 Z2590 49),Z3531⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5555 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6951,Z1765,Z1765⟩,Z2804,Z3830⟩,⟨⟨Z1024,(R Z5723 u96 96),Z1024,Z1024⟩,⟨Z2030,Z7493,Z2030,Z2030⟩,Z3031,Z4410⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5133 u78 78) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,(R Z6187 u88 88),Z1316,Z1316⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7711 u28 28) u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3319⟩,⟨⟨(R u72 Z392 72),(R (R Z5413 u56 56) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1492 93),Z6624,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2644,Z3614⟩,⟨⟨Z923,(R (R Z5583 u56 56) u120 120),Z923,Z923⟩,⟨Z1825,Z7089,Z1825,Z1825⟩,(R u49 Z2907 49),Z3875⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R (R Z7515 u28 28) u44 44),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3052,(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5163 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1354,(R Z6355 u88 88),Z1354,Z1354⟩,⟨(R u113 Z2510 113),(R (R Z7826 u44 44) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨(R u12 Z471 12),(R (R Z5450 u56 56) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1531 93),Z6683,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2680 u120 120),Z3691⟩,⟨⟨Z960,(R (R Z5639 u56 56) u120 120),Z960,Z960⟩,⟨(R u98 Z1860 98),Z7206,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z2972 u42 42),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z1117,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1117,Z1117⟩,⟨Z2222,(R Z7548 u44 44),Z2222,Z2222⟩,Z3093,(R (R Z4606 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5087 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1172,(R Z5984 u88 88),Z1172,Z1172⟩,⟨(R u109 Z2315 109),(R Z7614 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3195⟩,⟨⟨(R u72 Z276 72),(R Z5329 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1406,(R Z6472 u88 88),Z1406,Z1406⟩,(R u113 Z2555 113),Z3491⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5517 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6833 u28 28),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2777,Z3774⟩,⟨⟨Z995,Z5697,Z995,Z995⟩,⟨(R u98 Z1968 98),(R (R Z7336 u44 44) u88 88),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3007,(R (R Z4353 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5110 u78 78) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1261 29),Z6080,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7667 u44 44) u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3259⟩,⟨⟨(R u72 Z329 72),Z5379,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1472 29),(R Z6576 u44 44),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2604 113),Z3560⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1787,(R (R Z6991 u28 28) u64 64),Z1787,Z1787⟩,(R Z2810 u56 56),Z3847⟩,⟨⟨Z1031,(R (R Z5729 u96 96) u103 103),Z1031,Z1031⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7500 u64 64),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3035,Z4422⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5139 u78 78) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1333 u28 28),Z6216,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7725 u28 28),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3325⟩,⟨⟨Z406,(R Z5423 u103 103),Z406,Z406⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6640 u44 44),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R Z2651 u56 56),Z3619⟩,⟨⟨Z928,Z5592,Z928,Z928⟩,⟨(R u98 Z1846 98),(R Z7094 u64 64),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u113 Z2939 113),Z3880⟩,⟨⟨Z1091,(R (R Z5803 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z7532 u44 44),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5170 u78 78) u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1358,(R Z6400 u64 64),Z1358,Z1358⟩,⟨(R u113 Z2515 113),Z7844,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩,⟨⟨Z512,(R Z5461 u96 96),Z512,Z512⟩,⟨Z1553,Z6696,Z1553,Z1553⟩,(R u113 Z2713 113),Z3716⟩,⟨⟨Z969,(R (R Z5648 u56 56) u120 120),Z969,Z969⟩,⟨(R u45 Z1886 45),(R (R Z7227 u28 28) u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u106 Z2978 106),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨Z1139,(R (R (R Z5853 u56 56) u112 112) u120 120),Z1139,Z1139⟩,⟨Z2230,Z7554,Z2230,Z2230⟩,Z3097,(R Z4646 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5093 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),(R Z6004 u44 44),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2320 109),(R Z7626 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3206⟩,⟨⟨(R u72 Z286 72),(R (R Z5348 u56 56) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1412,(R Z6488 u88 88),Z1412,Z1412⟩,Z2575,Z3500⟩,⟨⟨(R Z695 u16 16),Z5526,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2782 u120 120),Z3799⟩,⟨⟨Z1002,(R Z5701 u112 112),Z1002,Z1002⟩,⟨Z1983,(R (R Z7382 u44 44) u64 64),Z1983,Z1983⟩,Z3018,Z4366⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5121 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1281 93),(R Z6124 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2385 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3291⟩,⟨⟨(R u79 Z340 79),Z5389,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1477 29),Z6592,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2614 113),Z3574⟩,⟨⟨Z894,(R (R Z5573 u56 56) u120 120),Z894,Z894⟩,⟨Z1799,Z7039,Z1799,Z1799⟩,(R (R Z2836 u103 103) u120 120),Z3857⟩,⟨⟨(R Z1038 u88 88),(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2083,(R (R Z7505 u44 44) u88 88),Z2083,Z2083⟩,Z3043,Z4446⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5144 u56 56) u78 78) u96 96) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,(R Z6248 u88 88),Z1342,Z1342⟩,⟨(R u49 Z2494 49),(R Z7786 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3337⟩,⟨⟨(R u65 Z434 65),Z5430,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),Z6656,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2662,Z3645⟩,⟨⟨Z936,(R Z5599 u96 96),Z936,Z936⟩,⟨Z1850,(R (R Z7127 u28 28) u64 64),Z1850,Z1850⟩,Z2950,Z3885⟩,⟨⟨Z1101,(R (R Z5812 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u106 Z2185 106),(R Z7539 u44 44),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3084,(R (R (R Z4539 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨Z218,(R Z5181 u78 78),Z218,Z218⟩,⟨Z1375,Z6420,Z1375,Z1375⟩,Z2522,Z3432⟩,⟨⟨Z528,Z5480,Z528,Z528⟩,⟨(R u29 Z1564 29),(R Z6794 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2731,Z3756⟩,⟨⟨Z979,(R (R Z5655 u96 96) u103 103),Z979,Z979⟩,⟨Z1924,(R (R Z7237 u64 64) u88 88),Z1924,Z1924⟩,(R u106 Z2984 106),(R Z4186 u78 78)⟩,⟨⟨(R Z1144 u88 88),(R (R Z5858 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2237,(R Z7566 u64 64),Z2237,Z2237⟩,Z3101,(R Z4698 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4714 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,(R Z5867 u112 112),Z1154,Z1154⟩,⟨(R u106 Z2282 106),(R Z7575 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z247,(R (R (R Z5187 u56 56) u78 78) u120 120),Z247,Z247⟩,⟨(R Z1384 u28 28),Z6440,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u49 Z2531 49),Z3452⟩,⟨⟨(R u79 Z557 79),(R Z5502 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1592 93),(R Z6806 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2752,Z3762⟩,⟨⟨Z985,Z5678,Z985,Z985⟩,⟨(R u98 Z1951 98),(R Z7308 u88 88),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2990,Z4318⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5100 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1203,(R Z6028 u64 64),Z1203,Z1203⟩,⟨(R u45 Z2331 45),(R (R Z7640 u28 28) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z316,(R (R Z5368 u96 96) u112 112),Z316,Z316⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z6512 u28 28),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,(R u49 Z2587 49),Z3514⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6947 u88 88),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,Z2787,Z3823⟩,⟨⟨Z1018,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1018,Z1018⟩,⟨Z1996,(R Z7489 u88 88),Z1996,Z1996⟩,Z3028,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5129 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,Z6156,Z1304,Z1304⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7698 u28 28) u44 44),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u72 Z386 72),(R (R (R Z5408 u56 56) u112 112) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1488 93),Z6612,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2628,Z3594⟩,⟨⟨Z920,(R Z5580 u112 112),Z920,Z920⟩,⟨(R (R Z1817 u97 97) u103 103),Z7086,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2895 49),Z3868⟩,⟨⟨Z1065,(R Z5751 u96 96),Z1065,Z1065⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7511 u64 64) u88 88),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3049,Z4462⟩⟩,⟨⟨⟨Z141,(R (R Z5157 u78 78) u103 103),Z141,Z141⟩,⟨Z1348,Z6280,Z1348,Z1348⟩,⟨(R u113 Z2506 113),Z7810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨Z459,(R (R Z5439 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1508 29),Z6676,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2677 u120 120),Z3680⟩,⟨⟨Z954,(R Z5626 u103 103),Z954,Z954⟩,⟨(R u98 Z1857 98),Z7202,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2969 u42 42),(R Z4130 u78 78)⟩,⟨⟨Z1111,(R Z5826 u103 103),Z1111,Z1111⟩,⟨(R Z2212 u44 44),Z7544,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3090,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5083 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5960,Z1167,Z1167⟩,⟨(R u45 Z2300 45),(R Z7582 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3158⟩,⟨⟨Z265,(R Z5191 u78 78),Z265,Z265⟩,⟨Z1395,(R Z6460 u88 88),Z1395,Z1395⟩,(R u113 Z2552 113),Z3458⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z5506,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z6822 u44 44) u88 88),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2768,Z3767⟩,⟨⟨Z990,(R Z5686 u103 103),Z990,Z990⟩,⟨(R u98 Z1962 98),Z7314,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2999,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5106 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6060 u28 28),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u45 Z2338 45),(R (R Z7659 u64 64) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3242⟩,⟨⟨(R Z323 u8 8),(R Z5374 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1468 29),(R Z6528 u28 28),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2591 49),Z3536⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5557,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R Z6952 u44 44),Z1770,Z1770⟩,Z2806,Z3842⟩,⟨⟨Z1025,(R Z5724 u96 96),Z1025,Z1025⟩,⟨Z2032,(R Z7494 u44 44),Z2032,Z2032⟩,Z3032,Z4414⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,(R Z6192 u28 28),Z1327,Z1327⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7712 u28 28) u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3320⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5414 u56 56) u120 120),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1493 93),(R Z6628 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2648,Z3615⟩,⟨⟨Z924,Z5585,Z924,Z924⟩,⟨Z1828,Z7090,Z1828,Z1828⟩,(R u113 Z2921 113),Z3876⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5779 u56 56) u112 112) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z7516 u28 28),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z3054,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5164 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1355,(R Z6356 u88 88),Z1355,Z1355⟩,⟨(R u113 Z2511 113),(R (R Z7832 u44 44) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3366⟩,⟨⟨(R u106 Z495 106),(R (R Z5456 u96 96) u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1533 93),Z6684,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2681,Z3697⟩,⟨⟨Z962,Z5642,Z962,Z962⟩,⟨Z1861,Z7207,Z1861,Z1861⟩,Z2973,(R (R Z4158 u78 78) u103 103)⟩,⟨⟨Z1120,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1120,Z1120⟩,⟨Z2223,(R Z7550 u44 44),Z2223,Z2223⟩,Z3094,(R (R (R Z4633 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5088 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1190,(R Z5988 u28 28),Z1190,Z1190⟩,⟨(R u109 Z2316 109),(R (R Z7617 u44 44) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3197⟩,⟨⟨(R u72 Z277 72),(R Z5335 u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1407,(R Z6476 u88 88),Z1407,Z1407⟩,(R u113 (R u98 Z2556 98) 113),Z3493⟩,⟨⟨(R Z692 u16 16),Z5520,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z6838 u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2778,Z3793⟩,⟨⟨Z996,(R (R (R Z5698 u56 56) u112 112) u120 120),Z996,Z996⟩,⟨(R u98 Z1969 98),(R (R Z7342 u64 64) u88 88),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3009,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u29 Z1266 29),Z6088,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2363 109),(R (R Z7669 u44 44) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3260⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5381,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u29 Z1473 29),Z6580,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2605 113),Z3564⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,(R Z7009 u44 44),Z1788,Z1788⟩,Z2828,Z3848⟩,⟨⟨Z1035,(R (R Z5730 u96 96) u103 103),Z1035,Z1035⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z7501 u28 28) u88 88),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,Z3037,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5140 u78 78) u96 96) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,Z6220,Z1335,Z1335⟩,⟨(R u49 Z2490 49),(R (R Z7726 u28 28) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩,⟨⟨(R u1 Z408 1),(R Z5426 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R Z6644 u44 44),Z1500,Z1500⟩,Z2652,Z3620⟩,⟨⟨Z932,(R Z5593 u112 112),Z932,Z932⟩,⟨(R u98 Z1847 98),(R (R Z7107 u28 28) u88 88),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2942,Z3881⟩,⟨⟨Z1095,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1095,Z1095⟩,⟨(R u106 Z2178 106),Z7533,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3079,(R (R Z4522 u96 96) u103 103)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5171 u78 78) u103 103),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1359,(R Z6404 u88 88),Z1359,Z1359⟩,⟨(R u113 Z2517 113),Z7846,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3382⟩,⟨⟨(R u12 Z516 12),(R Z5462 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1554 29),(R Z6700 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2714 113),Z3722⟩,⟨⟨Z970,(R (R Z5649 u56 56) u120 120),Z970,Z970⟩,⟨(R u109 Z1905 109),(R (R Z7231 u44 44) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2979,(R (R (R Z4175 u56 56) u78 78) u120 120)⟩,⟨⟨Z1140,(R Z5854 u112 112),Z1140,Z1140⟩,⟨Z2233,Z7555,Z2233,Z2233⟩,Z3098,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5094 u78 78) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1197 u88 88),Z6008,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2322 109),(R (R Z7634 u28 28) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3207⟩,⟨⟨(R u72 Z289 72),Z5353,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1441,(R (R Z6492 u64 64) u88 88),Z1441,Z1441⟩,(R u49 Z2576 49),Z3501⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5527 u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6876,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2783 u120 120),Z3800⟩,⟨⟨Z1005,(R (R Z5703 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1984,(R Z7387 u64 64),Z1984,Z1984⟩,Z3019,Z4370⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1286 93),(R Z6128 u28 28),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2393 45),(R Z7680 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1483 29),Z6596,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2615 113),Z3575⟩,⟨⟨Z904,Z5574,Z904,Z904⟩,⟨(R (R Z1812 u97 97) u103 103),Z7054,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R (R Z2837 u103 103) u120 120),Z3860⟩,⟨⟨(R Z1040 u88 88),(R (R Z5745 u96 96) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z2095 45),(R Z7506 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3044,(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5145 u78 78) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,(R Z6252 u28 28),Z1344,Z1344⟩,⟨(R u49 Z2497 49),Z7789,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3339⟩,⟨⟨(R u65 Z440 65),Z5431,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),Z6660,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2663,Z3649⟩,⟨⟨Z941,(R (R (R Z5604 u56 56) u96 96) u120 120),Z941,Z941⟩,⟨Z1852,(R Z7145 u44 44),Z1852,Z1852⟩,Z2957,Z3886⟩,⟨⟨Z1105,(R (R Z5813 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2189,Z7540,Z2189,Z2189⟩,Z3085,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5182 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1377,(R Z6424 u44 44),Z1377,Z1377⟩,(R u49 Z2523 49),Z3433⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1566 29),(R Z6795 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2734,Z3758⟩,⟨⟨Z980,(R (R Z5658 u96 96) u112 112),Z980,Z980⟩,⟨Z1934,(R (R Z7247 u28 28) u64 64),Z1934,Z1934⟩,Z2985,Z4274⟩,⟨⟨(R Z1145 u88 88),(R (R Z5859 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2238,(R (R Z7567 u28 28) u88 88),Z2238,Z2238⟩,Z3102,(R Z4702 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,(R (R Z5869 u56 56) u120 120),Z1155,Z1155⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7577 u64 64) u88 88),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z255,(R (R (R Z5188 u56 56) u78 78) u120 120),Z255,Z255⟩,⟨(R Z1385 u28 28),Z6444,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2549 113),Z3454⟩,⟨⟨(R Z562 u76 76),(R (R Z5503 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6807 u28 28),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,Z2754,Z3763⟩,⟨⟨Z986,Z5679,Z986,Z986⟩,⟨(R u98 Z1956 98),Z7311,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u106 Z2991 106),Z4322⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5101 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1206,Z6036,Z1206,Z1206⟩,⟨(R u45 Z2332 45),(R (R Z7641 u28 28) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z319,(R (R (R Z5369 u56 56) u96 96) u120 120),Z319,Z319⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z6516 u28 28),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,(R u49 Z2588 49),Z3524⟩,⟨⟨Z830,(R (R Z5547 u56 56) u120 120),Z830,Z830⟩,⟨(R u98 Z1757 98),(R Z6948 u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2801,Z3824⟩,⟨⟨Z1019,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1019,Z1019⟩,⟨Z1998,(R Z7490 u28 28),Z1998,Z1998⟩,Z3029,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5130 u78 78) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,(R Z6168 u64 64),Z1307,Z1307⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7704 u28 28) u64 64),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3317⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5411 u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1489 93),Z6616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2637,Z3595⟩,⟨⟨Z921,(R (R Z5581 u56 56) u120 120),Z921,Z921⟩,⟨Z1818,Z7087,Z1818,Z1818⟩,(R u49 Z2901 49),Z3873⟩,⟨⟨(R u93 Z1070 93),(R Z5752 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2121 109),(R Z7513 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3050,Z4466⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1350,(R Z6292 u64 64),Z1350,Z1350⟩,⟨(R u113 Z2507 113),(R (R Z7822 u44 44) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3355⟩,⟨⟨(R u12 Z460 12),Z5445,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1509 29),Z6680,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2678,Z3684⟩,⟨⟨Z957,(R (R (R Z5628 u56 56) u103 103) u120 120),Z957,Z957⟩,⟨(R u98 Z1858 98),(R Z7203 u88 88),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R Z2970 u42 42),(R Z4134 u78 78)⟩,⟨⟨Z1114,(R Z5827 u103 103),Z1114,Z1114⟩,⟨(R Z2214 u44 44),(R Z7545 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3091,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,Z5968,Z1169,Z1169⟩,⟨(R u45 Z2312 45),Z7606,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z267,(R Z5192 u78 78),Z267,Z267⟩,⟨Z1396,(R Z6464 u88 88),Z1396,Z1396⟩,(R u113 Z2553 113),Z3488⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z5509,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6823 u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2769,Z3771⟩,⟨⟨Z992,(R Z5693 u112 112),Z992,Z992⟩,⟨(R u98 Z1963 98),(R Z7319 u64 64),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3005,Z4346⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5107 u78 78) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z6072,Z1254,Z1254⟩,⟨(R u45 Z2339 45),(R (R Z7660 u44 44) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3243⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z5376,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u29 Z1469 29),(R (R Z6532 u28 28) u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2602 113),Z3545⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5558,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z6953,Z1782,Z1782⟩,Z2807,Z3843⟩,⟨⟨Z1029,(R (R Z5726 u96 96) u103 103),Z1029,Z1029⟩,⟨Z2035,Z7495,Z2035,Z2035⟩,Z3033,Z4417⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5136 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1328 u28 28),Z6200,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7716 u28 28) u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5417,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1495 93),(R Z6632 u44 44),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2649 u56 56),Z3616⟩,⟨⟨Z926,Z5586,Z926,Z926⟩,⟨Z1837,Z7092,Z1837,Z1837⟩,(R u113 Z2933 113),Z3878⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R Z7521 u28 28) u64 64),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64),Z4502⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5166 u78 78) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1356,Z6372,Z1356,Z1356⟩,⟨(R u113 Z2512 113),Z7835,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3372⟩,⟨⟨(R u106 Z505 106),(R Z5458 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1535 93),(R Z6688 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2682 49),Z3703⟩,⟨⟨Z967,(R (R (R Z5643 u56 56) u112 112) u120 120),Z967,Z967⟩,⟨Z1869,Z7209,Z1869,Z1869⟩,(R u106 Z2975 106),(R Z4166 u78 78)⟩,⟨⟨Z1128,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1128,Z1128⟩,⟨Z2224,(R (R Z7551 u44 44) u64 64),Z2224,Z2224⟩,Z3095,(R (R (R Z4635 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5090 u78 78),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1193,Z5996,Z1193,Z1193⟩,⟨(R u109 Z2318 109),(R Z7622 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3198⟩,⟨⟨Z283,(R (R Z5336 u56 56) u120 120),Z283,Z283⟩,⟨Z1408,(R Z6480 u88 88),Z1408,Z1408⟩,(R u113 Z2557 113),Z3495⟩,⟨⟨(R Z693 u16 16),Z5523,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6863 u44 44),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2780,Z3794⟩,⟨⟨Z999,(R Z5699 u112 112),Z999,Z999⟩,⟨Z1974,(R (R Z7352 u28 28) u64 64),Z1974,Z1974⟩,Z3012,Z4358⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5113 u78 78),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u29 Z1267 29),Z6092,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3261⟩,⟨⟨(R u72 Z332 72),(R Z5385 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1475 29),Z6584,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2612 113),Z3566⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5565 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,(R (R Z7021 u44 44) u64 64),Z1789,Z1789⟩,Z2831,Z3850⟩,⟨⟨(R Z1036 u88 88),(R (R Z5731 u96 96) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u72 Z2069 72),(R Z7503 u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3038,Z4434⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5142 u78 78) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,(R Z6232 u64 64),Z1336,Z1336⟩,⟨(R u49 Z2491 49),(R (R Z7732 u28 28) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3333⟩,⟨⟨(R u1 Z414 1),(R (R Z5427 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1501 29),(R Z6648 u44 44),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2653 u56 56),Z3642⟩,⟨⟨Z933,(R (R Z5594 u56 56) u120 120),Z933,Z933⟩,⟨(R u98 Z1848 98),(R Z7113 u88 88),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2946,Z3882⟩,⟨⟨Z1096,(R Z5809 u112 112),Z1096,Z1096⟩,⟨(R u106 (R u98 Z2180 98) 106),Z7536,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,Z3082,(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5179 u56 56) u78 78) u120 120),Z194,Z194⟩,⟨Z1360,(R Z6408 u28 28),Z1360,Z1360⟩,(R u113 Z2519 113),Z3384⟩,⟨⟨(R u12 Z521 12),(R (R Z5477 u56 56) u120 120),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1555 29),(R Z6708 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2719 113),Z3733⟩,⟨⟨Z971,Z5652,Z971,Z971⟩,⟨(R u109 Z1906 109),(R Z7232 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u106 Z2982 106),(R Z4178 u78 78)⟩,⟨⟨(R Z1142 u88 88),(R Z5856 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2235,(R Z7556 u64 64),Z2235,Z2235⟩,Z3099,(R (R (R Z4693 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5097 u78 78) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),Z6016,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2323 109),(R (R (R Z7636 u28 28) u44 44) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3208⟩,⟨⟨Z292,(R (R Z5359 u56 56) u120 120),Z292,Z292⟩,⟨Z1443,(R Z6500 u28 28),Z1443,Z1443⟩,(R u49 Z2577 49),Z3505⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5528 u56 56) u120 120),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z6877 u64 64),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R Z2784 u120 120),Z3811⟩,⟨⟨Z1008,(R (R Z5704 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1987,Z7390,Z1987,Z1987⟩,Z3021,Z4374⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5125 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),Z6136,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2394 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5403 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1484 93),(R Z6600 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2616 113),Z3578⟩,⟨⟨Z906,Z5575,Z906,Z906⟩,⟨(R (R Z1813 u97 97) u103 103),Z7082,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R (R Z2838 u103 103) u120 120),Z3861⟩,⟨⟨(R Z1041 u88 88),(R (R (R Z5747 u56 56) u96 96) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2107 u42 42),(R Z7508 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3046,(R (R Z4453 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5146 u78 78) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,Z6260,Z1345,Z1345⟩,⟨(R u49 Z2498 49),(R Z7797 u44 44),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3341⟩,⟨⟨(R u65 Z446 65),(R Z5432 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z6664,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2669,Z3651⟩,⟨⟨Z943,(R Z5607 u96 96),Z943,Z943⟩,⟨Z1853,(R (R Z7157 u44 44) u64 64),Z1853,Z1853⟩,Z2959,Z3919⟩,⟨⟨Z1106,Z5816,Z1106,Z1106⟩,⟨Z2203,Z7541,Z2203,Z2203⟩,Z3086,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z6428,Z1380,Z1380⟩,(R u49 Z2524 49),Z3434⟩,⟨⟨(R u79 Z551 79),(R Z5486 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1568 29),Z6798,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2742,Z3759⟩,⟨⟨Z981,(R (R (R Z5659 u56 56) u96 96) u120 120),Z981,Z981⟩,⟨Z1940,Z7285,Z1940,Z1940⟩,Z2987,Z4290⟩,⟨⟨Z1146,(R (R (R Z5863 u56 56) u112 112) u120 120),Z1146,Z1146⟩,⟨Z2241,(R Z7570 u88 88),Z2241,Z2241⟩,Z3104,(R Z4706 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4730,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R (R Z5870 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u45 Z2297 45),(R Z7579 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z256,(R (R (R Z5189 u56 56) u78 78) u120 120),Z256,Z256⟩,⟨Z1391,(R Z6448 u64 64),Z1391,Z1391⟩,(R u113 Z2550 113),Z3455⟩,⟨⟨(R u12 Z567 12),(R (R Z5504 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1594 93),(R Z6811 u44 44),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2755 u56 56),Z3764⟩,⟨⟨Z988,(R (R (R Z5683 u56 56) u103 103) u120 120),Z988,Z988⟩,⟨(R u98 Z1957 98),Z7312,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u106 Z2992 106),(R Z4325 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5102 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,Z6052,Z1212,Z1212⟩,⟨(R u45 Z2333 45),(R (R (R Z7642 u28 28) u64 64) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z5370 u96 96),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z6520 u28 28),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,(R u49 Z2589 49),Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6950,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2803,Z3825⟩,⟨⟨Z1023,(R Z5722 u96 96),Z1023,Z1023⟩,⟨Z2001,Z7492,Z2001,Z2001⟩,Z3030,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5132 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,Z6184,Z1315,Z1315⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7705 u28 28) u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3318⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5412 u56 56) u120 120),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1490 93),Z6620,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2642,Z3613⟩,⟨⟨Z922,(R (R Z5582 u56 56) u120 120),Z922,Z922⟩,⟨Z1824,(R Z7088 u44 44),Z1824,Z1824⟩,(R u49 Z2902 49),Z3874⟩,⟨⟨(R u93 Z1076 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2122 109),(R Z7514 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3051,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5162 u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1353,Z6352,Z1353,Z1353⟩,⟨(R u113 Z2508 113),(R Z7825 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨(R u12 Z470 12),Z5448,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1510 29),Z6681,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R Z2679 u120 120),Z3689⟩,⟨⟨Z959,(R Z5631 u103 103),Z959,Z959⟩,⟨(R u98 Z1859 98),(R Z7204 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2971 u42 42),(R Z4142 u78 78)⟩,⟨⟨Z1116,(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),Z1116,Z1116⟩,⟨Z2219,(R Z7546 u44 44),Z2219,Z2219⟩,Z3092,(R (R Z4605 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5086 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1170,Z5980,Z1170,Z1170⟩,⟨(R u109 Z2313 109),(R Z7612 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z270 u8 8),Z5317,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1400,(R (R Z6468 u44 44) u88 88),Z1400,Z1400⟩,(R u113 (R u98 Z2554 98) 113),Z3489⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5515,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z6828 u64 64) u88 88),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2770,Z3773⟩,⟨⟨Z993,(R (R Z5694 u56 56) u120 120),Z993,Z993⟩,⟨(R u98 Z1967 98),(R (R Z7332 u28 28) u88 88),(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z3006,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5109 u78 78),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u29 Z1255 29),(R Z6076 u44 44),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7661 u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3245⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z5378 u56 56) u120 120),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u29 Z1471 29),Z6572,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2603 113),Z3547⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1783,(R (R Z6971 u28 28) u88 88),Z1783,Z1783⟩,(R Z2809 u56 56),Z3845⟩,⟨⟨Z1030,(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),Z1030,Z1030⟩,⟨Z2041,Z7499,Z2041,Z2041⟩,Z3034,Z4418⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5137 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1330 u28 28),Z6212,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z7717 u28 28) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3323⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5419,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1497 93),(R Z6636 u44 44),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2650 u56 56),Z3618⟩,⟨⟨Z927,(R Z5587 u96 96),Z927,Z927⟩,⟨(R u98 Z1845 98),Z7093,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u113 Z2934 113),Z3879⟩,⟨⟨(R u93 Z1088 93),(R Z5794 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z7531,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,(R (R Z3076 u28 28) u44 44),Z4510⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1357,Z6380,Z1357,Z1357⟩,⟨(R u113 Z2514 113),(R Z7842 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3373⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z5460 u56 56) u96 96) u120 120),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6692,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u113 Z2708 113),Z3704⟩,⟨⟨Z968,(R (R Z5647 u56 56) u120 120),Z968,Z968⟩,⟨(R u45 Z1873 45),(R Z7215 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2976,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1131,(R Z5837 u103 103),Z1131,Z1131⟩,⟨Z2225,Z7553,Z2225,Z2225⟩,Z3096,(R Z4642 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5091 u78 78) u96 96),Z35,Z35⟩,⟨(R Z1195 u88 88),Z6000,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2319 109),Z7625,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3205⟩,⟨⟨(R u72 Z285 72),Z5339,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1409,(R Z6484 u88 88),Z1409,Z1409⟩,(R u113 (R u98 Z2558 98) 113),Z3498⟩,⟨⟨(R Z694 u16 16),(R Z5524 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6868 u44 44) u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2781 u120 120),Z3795⟩,⟨⟨Z1001,(R Z5700 u112 112),Z1001,Z1001⟩,⟨Z1980,(R Z7370 u44 44),Z1980,Z1980⟩,Z3015,Z4362⟩⟩,⟨⟨⟨Z88,(R Z5114 u78 78),Z88,Z88⟩,⟨Z1278,(R Z6100 u64 64),Z1278,Z1278⟩,⟨(R u45 Z2384 45),(R Z7675 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3263⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z5386 u56 56) u120 120),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u29 Z1476 29),Z6588,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2613 113),Z3572⟩,⟨⟨Z883,(R Z5572 u112 112),Z883,Z883⟩,⟨Z1791,Z7029,Z1791,Z1791⟩,(R (R Z2834 u103 103) u120 120),Z3854⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z5739 u56 56) u96 96) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z7504 u88 88),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3042,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,Z6244,Z1341,Z1341⟩,⟨(R u49 Z2492 49),(R (R Z7781 u44 44) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3335⟩,⟨⟨(R u1 Z415 1),Z5429,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1502 29),(R (R Z6652 u44 44) u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2654 u56 56),Z3644⟩,⟨⟨Z934,Z5597,Z934,Z934⟩,⟨Z1849,(R (R Z7121 u28 28) u44 44),Z1849,Z1849⟩,Z2947,Z3883⟩,⟨⟨Z1098,(R Z5810 u112 112),Z1098,Z1098⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z7538 u64 64),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3083,(R (R (R Z4538 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5180 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1374,Z6416,Z1374,Z1374⟩,(R u113 (R Z2521 u97 97) 113),Z3385⟩,⟨⟨(R u12 Z522 12),Z5479,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1557 29),(R Z6712 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2720 113),Z3735⟩,⟨⟨Z972,(R Z5654 u96 96),Z972,Z972⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7235 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2983,(R Z4182 u78 78)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5857 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2236,Z7559,Z2236,Z2236⟩,Z3100,(R (R (R Z4695 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),Z6020,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2325 109),(R (R Z7637 u28 28) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3209⟩,⟨⟨(R Z298 u78 78),Z5361,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1448,(R Z6504 u28 28),Z1448,Z1448⟩,(R u49 Z2578 49),Z3506⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z5531,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6887,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,Z2785,Z3813⟩,⟨⟨(R Z1013 u28 28),Z5705,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1990,(R Z7391 u64 64),Z1990,Z1990⟩,Z3023,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5126 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),Z6140,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2396 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u72 Z383 72),(R (R Z5404 u56 56) u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1485 93),(R Z6604 u44 44),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2617 113),Z3589⟩,⟨⟨Z907,Z5576,Z907,Z907⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7083 u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2839 u103 103),Z3864⟩,⟨⟨Z1042,(R (R (R Z5748 u56 56) u96 96) u120 120),Z1042,Z1042⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7509 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3047,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5147 u78 78) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1346,Z6272,Z1346,Z1346⟩,⟨(R u49 Z2502 49),(R Z7800 u44 44),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3351⟩,⟨⟨(R u65 Z447 65),Z5437,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1506 29),Z6668,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2675 u120 120),Z3672⟩,⟨⟨Z944,(R (R Z5621 u56 56) u120 120),Z944,Z944⟩,⟨(R u98 Z1855 98),Z7165,(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z2961,(R Z3931 u96 96)⟩,⟨⟨Z1107,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1107,Z1107⟩,⟨Z2209,Z7542,Z2209,Z2209⟩,Z3087,(R Z4549 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5185 u78 78) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1381 u28 28),Z6432,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2526 49),Z3437⟩,⟨⟨(R u79 Z555 79),(R (R Z5495 u56 56) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1590 93),(R Z6799 u44 44),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2743,Z3760⟩,⟨⟨Z983,(R Z5675 u112 112),Z983,Z983⟩,⟨(R Z1945 u34 34),(R Z7286 u64 64),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u106 Z2988 106),(R (R Z4298 u56 56) u120 120)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z5864 u56 56) u112 112) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2270 106),(R (R Z7571 u44 44) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4710 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22782 ok22782)
