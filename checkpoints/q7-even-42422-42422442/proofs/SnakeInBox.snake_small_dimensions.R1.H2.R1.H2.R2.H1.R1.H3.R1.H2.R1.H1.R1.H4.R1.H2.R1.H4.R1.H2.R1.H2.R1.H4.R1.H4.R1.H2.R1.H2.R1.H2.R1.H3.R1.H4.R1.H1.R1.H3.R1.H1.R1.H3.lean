import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s28022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 999903581552459918) (lf 864777994974527518) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 16846258284) (lf 12953575607) (lf 12953575607)) (lf 7315742763)) (node (node (lf 13356032135) (lf 810743601377476654) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 963869282075738164) (lf 11611234443) (lf 11611234443)) (node (lf 12175328511995280900106) (lf 891813891691561016) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 17249001689)) (node (node (lf 1543675923) (lf 85766739034128) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1130511267736879112) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7305658325498614562824) (lf 119311441748167) (lf 119311441748167)) (lf 3359007)) (node (node (lf 118209782210711) (lf 810731500642664472) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 1062934733740933134) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818520) (lf 134151425392676) (lf 193520556818520) (lf 193520556818520)) (lf 3457353))) (node (node (node (lf 1335435) (lf 548880) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 7084360466799689891884) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595545776) (lf 828752501791981604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1958123)) (node (node (lf 2885804043) (lf 864790088998453300) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 100062001201206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1826959) (lf 1071964473856475204) (lf 1826959) (lf 1826959)) (lf 1711438234930479164)) (node (node (lf 46732801187861) (lf 864785690750451728) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 698140415009931276) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 129751768203276) (lf 53332287348821) (lf 53332287348821)) (lf 3326247)) (node (node (lf 48929945329673) (lf 6346391615862070296604) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 1130512368053829652) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 134152230699056) (lf 1892547) (lf 1892547)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 11543314476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 1130500274633703462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852679219)) (node (node (lf 95118293049483) (lf 12886237248) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 963875879816708160) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610181) (lf 1130533263338471512) (lf 64327403610181) (lf 64327403610181)) (lf 3449251)) (node (node (lf 117108525670533) (lf 954863182198259728) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 1130522263121756172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778323) (lf 82473304375316) (lf 778323) (lf 778323)) (lf 3424565)) (node (node (lf 828746454143238280) (lf 810733701276532764) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 1130511268676403222) (lf 2056383) (lf 2056383)) (node (lf 16443613413) (lf 135253084520516) (lf 16443613413) (lf 16443613413)) (lf 3178857))) (node (node (node (lf 1543626759) (lf 783720896249823267) (lf 1543626759) (lf 1543626759)) (node (lf 12416508041) (lf 105564793733166) (lf 12416508041) (lf 12416508041)) (node (lf 14430036103) (lf 1153059504457252902) (lf 14430036103) (lf 14430036103)) (lf 16443547861)) (node (node (lf 10671480971) (lf 1597536) (lf 10671480971) (lf 10671480971)) (node (lf 35737416622125) (lf 698134917183275016) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206549) (lf 1130538762775740532) (lf 134705007206549) (lf 134705007206549)) (lf 3490065)) (node (node (lf 84022336846697872777953286) (lf 6443073552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 16845488142) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 101165136543766) (lf 1728715) (lf 1728715)) (lf 3440961)) (node (node (lf 1279055281468424204) (lf 6420241643651337650206) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499757) (lf 11812429872) (lf 499757) (lf 499757)) (node (lf 6912794663) (lf 16375513192) (lf 6912794663) (lf 6912794663)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 94568939094032) (lf 548883) (lf 548883)) (node (lf 319523) (lf 954849988058906654) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 16375832692) (lf 12819292319) (lf 12819292319)) (lf 1941613)) (node (node (lf 40133852274697) (lf 95668450951214) (lf 40133852274697) (lf 40133852274697)) (node (lf 15771984011) (lf 12080218164) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 1130533261190987832) (lf 59928551661581) (lf 59928551661581)) (lf 17248985273)) (node (node (lf 12013723795) (lf 10469212176) (lf 12013723795) (lf 12013723795)) (node (lf 16308936883) (lf 137997836943368) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 972852293282758664) (lf 135804250415303) (lf 135804250415303)) (lf 3522847)) (node (node (lf 7896026205551489900690) (lf 100065759117336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515703) (lf 698140415546802196) (lf 1515703) (lf 1515703)) (node (lf 843877) (lf 107763280150566) (lf 843877) (lf 843877)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 10201096216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 7084369473998944649260) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620096901296) (lf 1130512369127571492) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1958063)) (node (node (lf 13624254603) (lf 12080930868) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 117659958689846) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966907023) (lf 1130522267014070342) (lf 14966907023) (lf 14966907023)) (lf 2105473)) (node (node (lf 99516071190675) (lf 11543085072) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 1130493675819008012) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 140746884644876) (lf 53332287348761) (lf 53332287348761)) (lf 3391789)) (node (node (lf 10330573011789929414664) (lf 6420241642551826022428) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516139) (lf 1130533258775068692) (lf 516139) (lf 516139)) (node (lf 8929278100447367282850) (lf 108863999754296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 783715955963707422) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 116559775957036) (lf 15503581351) (lf 15503581351)) (node (lf 116561454579844) (lf 891803996086911014) (lf 116561454579844) (lf 116561454579844)) (lf 16577880275)) (node (node (lf 94567463469188) (lf 1597512) (lf 94567463469188) (lf 94567463469188)) (node (lf 91276186993368266130636814) (lf 622664) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308436063486623812) (lf 129752774836328) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3178761)) (node (node (lf 7822122132367603810436) (lf 105557948629008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 1130533258238197772) (lf 1499191) (lf 1499191)) (node (lf 679963) (lf 101165002326036) (lf 679963) (lf 679963)) (lf 3408183)) (node (node (lf 972878684850667656) (lf 7822284264148849655836) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 85222218334230) (lf 1400987) (lf 1400987)) (node (lf 16443547813) (lf 129755660517446) (lf 16443547813) (lf 16443547813)) (lf 3309929))) (node (node (node (lf 4764917767) (lf 810742501865848876) (lf 4764917767) (lf 4764917767)) (node (lf 12416589961) (lf 95663954690094) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 891809493645049904) (lf 40136939708425) (lf 40136939708425)) (lf 2023543)) (node (node (lf 11745222791) (lf 810731499300257808) (lf 11745222791) (lf 11745222791)) (node (lf 1369121227842879504) (lf 1130484879457419272) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406036) (lf 82472499068936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277079)) (node (node (lf 118207768879251) (lf 786448) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 1130494775464869902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 10067181590) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 774706002426953758) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 16845832248) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 135255768875116) (lf 16577781959) (lf 16577781959)) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 10939334672) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 117658348077086) (lf 1368227) (lf 1368227)) (node (lf 70922862534705) (lf 16846340214) (lf 70922862534705) (lf 70922862534705)) (lf 13429720636300764741676)) (node (node (lf 9740205143287027277830) (lf 107214061273134) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926403964965) (lf 12080382004) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124496039062568972) (lf 891820488761327684) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 140753999134904)) (node (node (lf 29138736029715) (lf 819741997224149008) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 1130534357481406472) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 90169349013516) (lf 135804116066455) (lf 135804116066455)) (lf 3260709)) (node (node (lf 1253401) (lf 864774697781821464) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1130493676355878932) (lf 12953526453) (lf 12953526453)) (node (lf 942147) (lf 140748629475366) (lf 942147) (lf 942147)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 774708756574732316) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 864785691287486508) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 1062939682415673380) (lf 680003) (lf 680003)) (lf 2105583)) (node (node (lf 15944059559947) (lf 12214362166) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488486564) (lf 105559559307328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7718232147) (lf 1130533262130511942) (lf 7718232147) (lf 7718232147)) (lf 3187075)) (node (node (lf 117110136283283) (lf 11677319184) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 1130500272888872972) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972287513) (lf 91268994875406) (lf 48933972287513) (lf 48933972287513)) (lf 3178801)) (node (node (lf 84122774184073) (lf 7822194192156302082076) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 1130538756333289492) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 130854232637496) (lf 7047258181) (lf 7047258181)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 864777994370547742) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 810743596881182766) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 137999850209318) (lf 1630279) (lf 1630279)) (lf 7852679253)) (node (node (lf 1171471) (lf 622659) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 786504) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307530437) (lf 134150821412968) (lf 119311307530437) (lf 119311307530437)) (lf 3326217)) (node (node (lf 7822230220957885309060) (lf 105559559241744) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 1130537656284774412) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 9932963860) (lf 1810643) (lf 1810643)) (lf 3277113)) (node (node (lf 221195) (lf 954848888547246108) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 1130534358420930582) (lf 4362575925) (lf 4362575925)) (node (lf 7449944167) (lf 14496366680) (lf 7449944167) (lf 7449944167)) (lf 3195245))) (node (node (node (lf 10134560903) (lf 878307491996762156) (lf 10134560903) (lf 10134560903)) (node (lf 101166211170440) (lf 117659421818926) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745221) (lf 138000521297968) (lf 57730333745221) (lf 57730333745221)) (lf 16577880247)) (node (node (lf 26939175854093) (lf 954846689523597328) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460911) (lf 738675560167014408) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 96766150443016) (lf 1761367) (lf 1761367)) (lf 3490073)) (node (node (lf 100615582834823) (lf 7084261376612771282968) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 882790748645785614) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 7969786155846221561878) (lf 1826911) (lf 1826911)) (lf 3293509)) (node (node (lf 1302559) (lf 7895990176750040891422) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 13288824902) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1621353597059760200) (lf 135256305746036) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 117660831105040) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 783720898263105580) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705601584) (lf 747687708499165220) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 201218077835366)) (node (node (lf 83572078723204) (lf 11677491246) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926403915789) (lf 864791190456238134) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663119) (lf 107762542248004) (lf 1663119) (lf 1663119)) (lf 2056435)) (node (node (lf 29139004497941) (lf 10603446288) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 1130538755527983112) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 107761535320076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559)) (node (node (lf 31337759301641) (lf 10201169944) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 828747553519894548) (lf 12953526425) (lf 12953526425)) (node (lf 1876163) (lf 118759067680816) (lf 1876163) (lf 1876163)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 819740898585133084) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 864785692898099244) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 1130537657895387172) (lf 1728707) (lf 1728707)) (lf 1941681)) (node (node (lf 42334217707533) (lf 954868679756505152) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 12885524544) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309215443) (lf 1130538759688732742) (lf 16309215443) (lf 16309215443)) (lf 3260675)) (node (node (lf 99516071190661) (lf 98962489376784) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 1130511268005314572) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441764505) (lf 118756785979406) (lf 119311441764505) (lf 119311441764505)) (lf 3162419)) (node (node (lf 119307280507017) (lf 7822203199355556839452) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056381) (lf 1130494776001740822) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 108864805060676) (lf 7315693605) (lf 7315693605)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 963859941058854942) (lf 1006706695) (lf 1006706695)) (node (lf 12416508069) (lf 819750796135940142) (lf 12416508069) (lf 12416508069)) (node (lf 12027736542807803314182) (lf 1130534359494672422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7852433461)) (node (node (lf 25840603750407) (lf 14362001475) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781442908838841073806) (lf 786508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704738771141) (lf 1071986464089030764) (lf 134704738771141) (lf 134704738771141)) (lf 3162383)) (node (node (lf 47832447000599) (lf 117653516124176) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 1130484879860072462) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 7969732111551181389844) (lf 1827027) (lf 1827027)) (lf 3522875)) (node (node (lf 1269899) (lf 10469605404) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 11007123492) (lf 4094074925) (lf 4094074925)) (node (lf 7449927751) (lf 135254426697816) (lf 7449927751) (lf 7449927751)) (lf 3162479))) (node (node (node (lf 11208351879) (lf 11543085091) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 7896071253637961613364) (lf 3154485291) (lf 3154485291)) (node (lf 12101460469257547055112) (lf 1130537658700693552) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1112522164304265398)) (node (node (lf 1224988445433233416) (lf 774704900767711248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1450157) (lf 1130500272620437512) (lf 1450157) (lf 1450157)) (node (lf 65426780905495) (lf 118756383326216) (lf 65426780905495) (lf 65426780905495)) (lf 3440925)) (node (node (lf 118208171532435) (lf 94568200896536) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405154423445291032) (lf 972862741193359374) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827031) (lf 107763145932836) (lf 1827031) (lf 1827031)) (lf 3227975)) (node (node (lf 10551960982613777399822) (lf 98966650126366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 16846094424) (lf 4362592287) (lf 4362592287)) (lf 197919140266056) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 864777996316704798) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 15973179502) (lf 12953575599) (lf 12953575599)) (lf 13355938164705535279146)) (node (node (lf 1122313) (lf 819750800632234030) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 98962489540660) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1130512370469748792) (lf 1925323) (lf 1925323)) (lf 17249001657)) (node (node (lf 3422740499) (lf 954848888546885648) (lf 3422740499) (lf 3422740499)) (node (lf 92487031301390908245950482) (lf 891797947497889800) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 7969786148149640167432) (lf 119311441748119) (lf 119311441748119)) (lf 3408159)) (node (node (lf 118209782145159) (lf 810731502253277208) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719513) (lf 1071941932995690510) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585337444088922200) (lf 135250937036836) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3162443))) (node (node (node (lf 1597579) (lf 1597456) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 810742496027377708) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151800) (lf 1130504672546062372) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943791)) (node (node (lf 80396297311661228071944203) (lf 98966985867316) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90673421238059478307602444) (lf 12214435894) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1958031) (lf 1130534361507938372) (lf 1958031) (lf 1958031)) (lf 208915800162364)) (node (node (lf 83417800140907063963435012) (lf 94562832187408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93089501971846011145191444) (lf 10403020812) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106603593) (lf 130851279847436) (lf 48934106603593) (lf 48934106603593)) (lf 3162411)) (node (node (lf 48932092846101) (lf 7084261378811794538524) (lf 48932092846101) (lf 48932092846101)) (node (lf 499763) (lf 972862741596012564) (lf 499763) (lf 499763)) (node (lf 1892515) (lf 135251742343216) (lf 1892515) (lf 1892515)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 94564443062316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 1130504672680280102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577896691)) (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060967) (lf 117660629778496) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972254741) (lf 1130534362850115672) (lf 48933972254741) (lf 48933972254741)) (lf 3514795)) (node (node (lf 117110136348821) (lf 963870381587218448) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 85221547245580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 6493929535256949604372) (lf 778315) (lf 778315)) (lf 3506485)) (node (node (lf 972861642219094152) (lf 98966515908636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 891797948437413910) (lf 1466539) (lf 1466539)) (node (lf 15906676933) (lf 140750642741316) (lf 15906676933) (lf 15906676933)) (lf 3211625))) (node (node (node (lf 2617368583) (lf 783720904101576748) (lf 2617368583) (lf 2617368583)) (node (lf 12416589989) (lf 95663954657326) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575395639430) (lf 1130504673351368752) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443547829)) (node (node (lf 11745222795) (lf 702645106632753168) (lf 11745222795) (lf 11745222795)) (node (lf 26941189365777) (lf 698136016694919176) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470204565) (lf 76974940848136) (lf 134704470204565) (lf 134704470204565)) (lf 3277077)) (node (node (lf 84023517546404981246148614) (lf 622608) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 738675560569667598) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 107762206408726) (lf 2056403) (lf 2056403)) (lf 3473729)) (node (node (lf 103914386137229) (lf 6641602572536254922782) (lf 103914386137229) (lf 103914386137229)) (node (lf 499741) (lf 16845766704) (lf 499741) (lf 499741)) (node (lf 16577847527) (lf 16509747304) (lf 16577847527) (lf 16577847527)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213926793232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 86867861667870) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 16846323828) (lf 12819226783) (lf 12819226783)) (lf 7315742797)) (node (node (lf 9739988966106397196292) (lf 107214061240366) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 954862083492184116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495254455082893380) (lf 1130534360702631992) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 16443449529)) (node (node (lf 7748434236364146507923) (lf 774706000279355408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1062934733338279944) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 78074720927756) (lf 119311441649815) (lf 119311441649815)) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 864774696171208728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9932333076) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 108862791794726) (lf 942181) (lf 942181)) (lf 3457357))) (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 7822239236948668891180) (lf 15369281669) (lf 15369281669)) (node (lf 565315) (lf 972867689868099620) (lf 565315) (lf 565315)) (lf 16040943791)) (node (node (lf 11476787339) (lf 12080144436) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 12214599734) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040648847) (lf 108862053875782) (lf 16040648847) (lf 16040648847)) (lf 8657838145)) (node (node (lf 117108257235091) (lf 95662343831568) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 747682759690207244) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106505241) (lf 7231916387398939181068) (lf 48934106505241) (lf 48934106505241)) (lf 3457325)) (node (node (lf 10330573028832560988180) (lf 7084324429206577840156) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516123) (lf 1071941933398343700) (lf 516123) (lf 516123)) (node (lf 1876069) (lf 118759604551736) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 810737553727979550) (lf 11074117765) (lf 11074117765)) (node (lf 12282290311) (lf 117659287601196) (lf 12282290311) (lf 12282290311)) (node (lf 125357547602052) (lf 1130512369261789222) (lf 125357547602052) (lf 125357547602052)) (lf 16577880243)) (node (node (lf 94568470126730) (lf 116559171977292) (lf 94568470126730) (lf 94568470126730)) (node (lf 97318524477583) (lf 116554675683400) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544182333624451366932) (lf 138004547862632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211529)) (node (node (lf 7822230220957885309074) (lf 105558217064464) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 1071941932861472780) (lf 31339772796967) (lf 31339772796967)) (node (lf 614427) (lf 107762072190996) (lf 614427) (lf 614427)) (lf 3424567)) (node (node (lf 972878684850651272) (lf 7896071240443822080028) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056363) (lf 137998776467478) (lf 2056363) (lf 2056363)) (node (lf 15369543845) (lf 134153707094086) (lf 15369543845) (lf 15369543845)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 878300894926897196) (lf 4765048839) (lf 4765048839)) (node (lf 828759099600830600) (lf 11677564974) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745223) (lf 1130512369932877872) (lf 57730333745223) (lf 57730333745223)) (lf 1684411689229664310)) (node (node (lf 11745353871) (lf 819738698689216528) (lf 11745353871) (lf 11745353871)) (node (lf 11879702701) (lf 1130485978969063432) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 6124994647185017716744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293463)) (node (node (lf 87421443301511) (lf 702645109585575960) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 792718756098211854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 135249997512726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195205)) (node (node (lf 990895282651873428) (lf 774706003769131038) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 13153894427) (lf 12685058221) (lf 12685058221)) (node (lf 16577781927) (lf 140753327095916) (lf 16577781927) (lf 16577781927)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 13086851088) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 10603986974) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 17180917787) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906726061)) (node (node (lf 9740205143287027277828) (lf 963865988708352046) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941055082509) (lf 864791188845625398) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495254455082844172) (lf 1130512371275055172) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 135256306548920)) (node (node (lf 29139004465171) (lf 864777994168942608) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579237) (lf 1098963530357309448) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 91268860657676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861)) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 747682760227078164) (lf 12416622745) (lf 12416622745)) (node (lf 106994141370981130044981282) (lf 101166881374256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 878296495806578716) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 864785691555921964) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 1130533259848810532) (lf 1614019) (lf 1614019)) (lf 1958065)) (node (node (lf 42333143932939) (lf 13087719478) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 12885491776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 1071965573368102982) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 86321931657349) (lf 864790088797028368) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025317) (lf 828747552983023628) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287234073) (lf 96766553096206) (lf 53332287234073) (lf 53332287234073)) (lf 3211569)) (node (node (lf 101715094462613) (lf 94568469331996) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 16845553686) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 134152767569976) (lf 7047258149) (lf 7047258149)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 89620801454110) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883271) (lf 1062940781927301158) (lf 56630687883271) (lf 56630687883271)) (lf 7852679221)) (node (node (lf 17043571204107) (lf 116561319559252) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384938639) (lf 116554675683404) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 138005084799080) (lf 134704470319301) (lf 134704470319301)) (lf 3522827)) (node (node (lf 1237015) (lf 12885426192) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 1107970729880502284) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 134150351650836) (lf 1810635) (lf 1810635)) (lf 3359035)) (node (node (lf 1286299) (lf 85768350007324) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 1098963531296833558) (lf 4362575917) (lf 4362575917)) (node (lf 7986815079) (lf 129756868477016) (lf 7986815079) (lf 7986815079)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 107213927022636) (lf 11208302727) (lf 11208302727)) (node (lf 101166882275464) (lf 11677728814) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933166948361) (lf 1062946279485440048) (lf 48933166948361) (lf 48933166948361)) (lf 16577781975)) (node (node (lf 26939175854089) (lf 963853888912556048) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450159) (lf 1130493675550572552) (lf 1450159) (lf 1450159)) (node (lf 65426915254343) (lf 101164197019656) (lf 65426915254343) (lf 65426915254343)) (lf 3522841)) (node (node (lf 118207768879239) (lf 86871619387416) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 1130511268139532302) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 9445561710542689075222) (lf 6510338135) (lf 6510338135)) (lf 3342661)) (node (node (lf 10551816850382935736334) (lf 783713203023888414) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 16845946950) (lf 1564735) (lf 1564735)) (node (lf 197919140266084) (lf 7969885260326791331908) (lf 197919140266084) (lf 197919140266084)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 13087014928) (lf 1335431) (lf 1335431)) (node (lf 10773348927599370608674) (lf 7822203208151649861676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806492703664705568816) (lf 1130494776941264932) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1648378493627318318)) (node (node (lf 1138699) (lf 13087653934) (lf 1138699) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 105565330604086) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1827015) (lf 138001863475268) (lf 1827015) (lf 1827015)) (lf 2056427)) (node (node (lf 46731190542357) (lf 783720896249823248) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 698136016963354636) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 108861046964236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227943)) (node (node (lf 48929945346057) (lf 116558433779736) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581241) (lf 1130504671472320532) (lf 1581241) (lf 1581241)) (node (lf 1876131) (lf 11812012080) (lf 1876131) (lf 1876131)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 107212853280796) (lf 2483200005) (lf 2483200005)) (node (lf 56628003266567) (lf 105564659515436) (lf 56628003266567) (lf 56628003266567)) (node (lf 1613893) (lf 1130538757407031332) (lf 1613893) (lf 1613893)) (lf 2105521)) (node (node (lf 42334217805837) (lf 105564055797824) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 7896161332227578953792) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1153059506604736582) (lf 14430134419) (lf 14430134419)) (lf 3293443)) (node (node (lf 117108257235077) (lf 12080021520) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 891797947766325260) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 9530310670) (lf 14564384921) (lf 14564384921)) (lf 3195187)) (node (node (lf 119307280490633) (lf 783712103512260636) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564851) (lf 1130500273559961622) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 118760409858116) (lf 7852564549) (lf 7852564549)) (lf 3162467))) (node (node (node (lf 1543577607) (lf 89620801650718) (lf 1543577607) (lf 1543577607)) (node (lf 11208532105) (lf 100067235512366) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 1098969578946330662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13724904574675183108148)) (node (node (lf 81604190059559036492267526) (lf 14362894422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 117661971955796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307415701) (lf 1130537662727225452) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 30238650327059) (lf 6443040784) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 698140415144149006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 738671709728833556) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 16845668388) (lf 4094074909) (lf 4094074909)) (node (lf 7449927719) (lf 140751984918616) (lf 7449927719) (lf 7449927719)) (lf 3211631))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 13355835527) (lf 13355835527)) (node (lf 3154468875) (lf 864790090944610356) (lf 3154468875) (lf 3154468875)) (node (lf 12101532535098123517960) (lf 1130538758212337712) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 17249001717)) (node (node (lf 1225005488064806924) (lf 783712100156669968) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12953460909) (lf 828747552714588168) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 9127657480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473693)) (node (node (lf 118209782145171) (lf 783709904489005080) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 1130522263255973902) (lf 12416639157) (lf 12416639157)) (node (lf 14967038111) (lf 108862657576996) (lf 14967038111) (lf 14967038111)) (lf 3260743)) (node (node (lf 855771350710796430) (lf 819742000042917918) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 1269864) (lf 4228309039) (lf 4228309039)) (lf 197919140249672) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 105563719991326) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 16846274670) (lf 12953575583) (lf 12953575583)) (lf 16040960235)) (node (node (lf 40133315338247) (lf 864786796906020910) (lf 40133315338247) (lf 40133315338247)) (node (lf 11745452171) (lf 12080185396) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 1130522266074546232) (lf 1663115) (lf 1663115)) (lf 16577667257)) (node (node (lf 10134659219) (lf 963856087935844368) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 1130512367248523272) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 7969876220142187741192) (lf 122610110881991) (lf 122610110881991)) (lf 3440927)) (node (node (lf 6715326495144419672198) (lf 98966247473176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 1130534357884059662) (lf 12953526455) (lf 12953526455)) (node (lf 193522637217886) (lf 140748495257636) (lf 193522637217886) (lf 193522637217886)) (lf 3375437))) (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 810742497369554988) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151792) (lf 882795697320525860) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1958119)) (node (node (lf 9597722763) (lf 107214464090164) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 954863183003811894) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040681671) (lf 1130537660042870852) (lf 16040681671) (lf 16040681671)) (lf 208915800096828)) (node (node (lf 83418980840614172431630340) (lf 94563100622864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 16845471756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 134149814779916) (lf 48934106603545) (lf 48934106603545)) (lf 3326251)) (node (node (lf 48932092846089) (lf 711654508132024348) (lf 48932092846089) (lf 48932092846089)) (node (lf 499755) (lf 1130522263658627092) (lf 499755) (lf 499755)) (node (lf 1925283) (lf 140749300564016) (lf 1925283) (lf 1925283)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 774708756708950046) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 11543347244) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 882796796832153638) (lf 125908377182341) (lf 125908377182341)) (lf 16443662547)) (node (node (lf 774704907278172292) (lf 13087801408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060943) (lf 12885688384) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610133) (lf 1130537661385048152) (lf 64327403610133) (lf 64327403610133)) (lf 3547567)) (node (node (lf 117110136283269) (lf 100062001020944) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 137998105378828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 91269397528596) (lf 778267) (lf 778267)) (lf 3522869)) (node (node (lf 972878684850667668) (lf 819740900531290140) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 1130512368188047382) (lf 1466523) (lf 1466523)) (node (lf 15906676901) (lf 118760544075846) (lf 15906676901) (lf 15906676901)) (lf 3228009))) (node (node (node (lf 4764852231) (lf 783720897659125804) (lf 4764852231) (lf 4764852231)) (node (lf 11879620745) (lf 11677532206) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964805) (lf 882802294390292528) (lf 48933166964805) (lf 48933166964805)) (lf 16443416757)) (node (node (lf 96217938911367) (lf 711652306021711888) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622097) (lf 1130481580922486792) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834406084) (lf 78074452492296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162391)) (node (node (lf 87421443301523) (lf 14227767312) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 1130493675953225742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 108861718052886) (lf 1728667) (lf 1728667)) (lf 3506497)) (node (node (lf 121506572181645) (lf 7084324430306089467934) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 12348489755) (lf 12953559221) (lf 12953559221)) (node (lf 16040911047) (lf 17180917864) (lf 16040911047) (lf 16040911047)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 95668450738192) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 10603823134) (lf 417827) (lf 417827)) (node (lf 864796144030826654) (lf 16509747227) (lf 864796144030826654) (lf 864796144030826654)) (lf 7315693645)) (node (node (lf 9740205138888510980100) (lf 95662612267043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 1130537659237564472) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17248755897)) (node (node (lf 1220629) (lf 783713199668314128) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 1130533257969762312) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 81373255860236) (lf 135804250415255) (lf 135804250415255)) (lf 3195173)) (node (node (lf 7896026205551489900678) (lf 7822284261949826400280) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526453) (lf 16845537300) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 134151559610406) (lf 876647) (lf 876647)) (lf 3490125))) (node (node (node (lf 872488965) (lf 711654507528044572) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 819749696624312364) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 1130522264732368932) (lf 581699) (lf 581699)) (lf 16040911023)) (node (node (lf 7453250302387237781643) (lf 13087703092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 954868679756546112) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 138001997692998) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2105537)) (node (node (lf 99516339626131) (lf 95662612267024) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573477) (lf 1130494775330652172) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332425) (lf 82472901722126) (lf 53332287332425) (lf 53332287332425)) (lf 3506477)) (node (node (lf 10330573028832560988168) (lf 774704902646890524) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417835) (lf 1130534358286712852) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 12348883000) (lf 7315726437) (lf 7315726437)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 810734798842003486) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 11543511084) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276495052932) (lf 1130522264866586662) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9224480056519836713138)) (node (node (lf 774704907278172292) (lf 116553870311491) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403519221927) (lf 14227767368) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308436063486623764) (lf 130852286480488) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227913)) (node (node (lf 7822230218758660702340) (lf 954868679756480528) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772796951) (lf 1130534357749841932) (lf 31339772796951) (lf 31339772796951)) (node (lf 1558297153620230170) (lf 108861583835156) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3178809)) (node (node (lf 237595) (lf 864776896805077020) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 1130533258909286422) (lf 2056347) (lf 2056347)) (node (lf 1099008066820014244) (lf 135253218738246) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506539))) (node (node (node (lf 79187223900077411688054791) (lf 819749701120606252) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 101166882275492) (lf 954858784957300782) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166964745) (lf 1130522265537675312) (lf 48933166964745) (lf 48933166964745)) (lf 13798700558169410289718)) (node (node (lf 783713206178758790) (lf 864774695634010128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 10402988040) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 6493929528659879837704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408153)) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 1130500273023090702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 140747555733526) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 990895282651873420) (lf 94568603549726) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 13154607172) (lf 12685058205) (lf 12685058205)) (node (lf 15503777959) (lf 135255903092846) (lf 15503777959) (lf 15503777959)) (lf 3277175)))) (node (node (node (node (lf 1597573) (lf 116559171977232) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 6641611587432091074604) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268288241712) (lf 17181139072) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15906676909)) (node (node (lf 10268778631) (lf 95668451147822) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 864791189114060854) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663175) (lf 972885282054144068) (lf 1663175) (lf 1663175)) (lf 140753998905528)) (node (node (lf 46731190509587) (lf 86866519113744) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864371) (lf 1130537656016338952) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 96766418878476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326245)) (node (node (lf 31337759301653) (lf 954846689523990552) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515701) (lf 1130494775867523092) (lf 1515701) (lf 1515701)) (node (lf 1892581) (lf 107763951239216) (lf 1892581) (lf 1892581)) (lf 3473749))) (node (node (node (lf 1409392645) (lf 878297595318222876) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 7822284272944942678060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1071946881670430756) (lf 1630403) (lf 1630403)) (lf 2105581)) (node (node (lf 24740957921293) (lf 107215269199936) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 963875879145537600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309199059) (lf 1130534361642156102) (lf 16309199059) (lf 16309199059)) (lf 3219847)) (node (node (lf 99516339658901) (lf 98961147199504) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 1130504670935449612) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 101164599672846) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244337)) (node (node (lf 119307280507029) (lf 6715398554930970476572) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548459) (lf 738675561106538518) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 135252279214136) (lf 7852630117) (lf 7852630117)) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 107212987531294) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 819750794525327406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 1130533259983028262) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7852564565)) (node (node (lf 25839664226315) (lf 14227767363) (lf 25839664226315) (lf 25839664226315)) (node (lf 7010555477762724118670) (lf 14227767372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 117112149942421) (lf 135250333057128) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 30238650343447) (lf 5100863504) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 1130538755796418572) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 135249863294996) (lf 2056413) (lf 2056413)) (lf 3391803)) (node (node (lf 1302683) (lf 10469572636) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 1130537656955863062) (lf 4362575901) (lf 4362575901)) (node (lf 7047274567) (lf 130856380121176) (lf 7047274567) (lf 7047274567)) (lf 3309933))) (node (node (node (lf 13355786375) (lf 94568939356204) (lf 13355786375) (lf 13355786375)) (node (lf 101166882259080) (lf 819754094670823476) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259970569) (lf 1130533260654116912) (lf 57729259970569) (lf 57729259970569)) (lf 16577781943)) (node (node (lf 26939175837705) (lf 10200743952) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460911) (lf 747682759421771784) (lf 12953460911) (lf 12953460911)) (node (lf 48934106488855) (lf 107761266884616) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 118209782161559) (lf 6420241640352802766872) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 891797947900542990) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 91270471270436) (lf 6510338079) (lf 6510338079)) (lf 3162439)) (node (node (lf 10551960965571011592206) (lf 95668115193886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 14496235547) (lf 4362592311) (lf 4362592311)) (node (lf 1621353597059760200) (lf 972885278631592004) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 286736) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 783720899605282860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806492703664571351088) (lf 792723704772952100) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 201218077835310)) (node (node (lf 1006739467) (lf 819754099167117364) (lf 1006739467) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 100062001168438) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1958087) (lf 1062957274601717828) (lf 1958087) (lf 1958087)) (lf 8658002029)) (node (node (lf 46732801155093) (lf 810742494416699408) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 698139315498287116) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 118756651761676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711)) (node (node (lf 48932092846103) (lf 117657945423896) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526425) (lf 882790749048438804) (lf 12953526425) (lf 12953526425)) (node (lf 1925351) (lf 129754184122416) (lf 1925351) (lf 1925351)) (lf 3408215))) (node (node (node (lf 4630683653) (lf 107212853313564) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 94563100852268) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 1153011674963247140) (lf 46734412161093) (lf 46734412161093)) (lf 140753462198448)) (node (node (lf 80999653353768227677749252) (lf 107215269396544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 954868680561950784) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 118757658525784) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 117110136316053) (lf 864791188308672528) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 1130512367516958732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368537) (lf 134149948997646) (lf 14564368537) (lf 14564368537)) (lf 3375413)) (node (node (lf 119309428007061) (lf 95667980976156) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564843) (lf 1130504671606538262) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 13154189380) (lf 7852564517) (lf 7852564517)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (node (lf 12416589991) (lf 7896071250339426730030) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504384708614) (lf 1130537658029604902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16443662549)) (node (node (lf 9961448974183116652550) (lf 1335392) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 14227865684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 1130537662861443182) (lf 134705007206597) (lf 134705007206597)) (lf 3408145)) (node (node (lf 47830836371475) (lf 589840) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107859607) (lf 1130485979371716622) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 7969786154746709934100) (lf 2056415) (lf 2056415)) (lf 3375425)) (node (node (lf 1279038238836817932) (lf 117658213859356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 499765) (lf 11141341222) (lf 499765) (lf 499765)) (node (lf 7986798663) (lf 15838576744) (lf 7986798663) (lf 7986798663)) (lf 3244399))) (node (node (node (lf 11208417415) (lf 11543273516) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 105565196386356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181279307) (lf 882806692436803640) (lf 7181279307) (lf 7181279307)) (lf 16577896665)) (node (node (lf 1225005488064806920) (lf 810733698323546128) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1581233) (lf 1130504670667014152) (lf 1581233) (lf 1581233)) (node (lf 103366625961301253300994070) (lf 135249057988616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3490077)) (node (node (lf 100615985488007) (lf 95667712540696) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 85221681463310) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826975) (lf 118758262374436) (lf 1826975) (lf 1826975)) (lf 3293511)) (node (node (lf 999886538786652302) (lf 100066161770526) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 2056296) (lf 4228309023) (lf 4228309023)) (lf 7449976939) (lf 3441021))))) (node (node (node (node (node (lf 548871) (lf 107212852920336) (lf 548871) (lf 548871)) (node (lf 303139) (lf 10603790366) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 16375513115) (lf 12819292335) (lf 12819292335)) (lf 9224444023324234301610)) (node (node (lf 13745036271621) (lf 878307492130979886) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772016811) (lf 98962489573428) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710733) (lf 138001058168888) (lf 59928551710733) (lf 59928551710733)) (lf 17248985305)) (node (node (lf 12013707411) (lf 85768349646864) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1130522262853320712) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 7969885227341442498568) (lf 122610110881943) (lf 122610110881943)) (lf 3473695)) (node (node (lf 7895918115861830975622) (lf 7084369463003828371480) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 1130538755930636302) (lf 12416639129) (lf 12416639129)) (node (lf 193522637217880) (lf 101166210285606) (lf 193522637217880) (lf 193522637217880)) (lf 3391821))) (node (node (node (lf 1597587) (lf 107212585041944) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 98967589650476) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231119024) (lf 891802896575283236) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040911023)) (node (node (lf 11476770955) (lf 12080021539) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 116560447045686) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624729743) (lf 1130538759554515012) (lf 13624729743) (lf 13624729743)) (lf 208914994790460)) (node (node (lf 86321931657363) (lf 954857684640038928) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 738675560435449868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348809) (lf 135249326424076) (lf 53332287348809) (lf 53332287348809)) (lf 3375405)) (node (node (lf 10330428896601853558792) (lf 86871887822876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516147) (lf 85222084116500) (lf 516147) (lf 516147)) (node (lf 1990819) (lf 107764488110136) (lf 1990819) (lf 1990819)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 878296495940796446) (lf 13221568645) (lf 13221568645)) (node (lf 11745419399) (lf 954857685445673004) (lf 11745419399) (lf 11745419399)) (node (lf 125358554259650) (lf 1130511269750145062) (lf 125358554259650) (lf 125358554259650)) (lf 16443662515)) (node (node (lf 85771370446980) (lf 589891) (lf 85771370446980) (lf 85771370446980)) (node (lf 61026049777679) (lf 116553870311496) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 1130538760896692312) (lf 64327135043605) (lf 64327135043605)) (lf 3358983)) (node (node (lf 6641530511650192507012) (lf 12214255632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 1062934733606715404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 96766955749396) (lf 680011) (lf 680011)) (lf 3359031)) (node (node (lf 7969822186296669536392) (lf 100066027552796) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056371) (lf 1130522263792844822) (lf 2056371) (lf 2056371)) (node (lf 16443547845) (lf 13288407110) (lf 16443547845) (lf 16443547845)) (lf 3260777))) (node (node (node (lf 2617434119) (lf 878297596391964716) (lf 2617434119) (lf 2617434119)) (node (lf 12416491657) (lf 954858784151928878) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 1130511270421233712) (lf 57729259987013) (lf 57729259987013)) (lf 1103514964915290292)) (node (node (lf 10671480967) (lf 774702701744422928) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605713) (lf 698139315229851656) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117540287063797563540) (lf 6493920521460625080328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3211543)) (node (node (lf 100615582834835) (lf 14362001424) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 747682759824424974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 118757322850326) (lf 2056395) (lf 2056395)) (lf 3522881)) (node (node (lf 846763051944411276) (lf 774706002158518302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 12349300792) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 134156257230956) (lf 16040911015) (lf 16040911015)) (lf 3178869)))) (node (node (node (node (lf 1138821) (lf 107215269134352) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 116558836432926) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 16510050422) (lf 1581121) (lf 1581121)) (lf 7315497005)) (node (node (lf 9740205143286557491204) (lf 95662612439086) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416811) (lf 117659824472116) (lf 59926672416811) (lf 59926672416811)) (node (lf 1495254455082893324) (lf 1130538758749208632) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 140753999134936)) (node (node (lf 15944596496403) (lf 810734797835190288) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 1071941932593037320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 82472767504396) (lf 118211661586583) (lf 118211661586583)) (lf 3227941)) (node (node (lf 7896026205551422750854) (lf 7896071238244798824472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 738675560972320788) (lf 106115288703129) (lf 106115288703129)) (node (lf 843843) (lf 135251071254566) (lf 843843) (lf 843843)) (lf 3375445))) (node (node (node (lf 1409359877) (lf 878288799225069596) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 90170356203556) (lf 614467) (lf 614467)) (lf 1958125)) (node (node (lf 1155085) (lf 864791188510081078) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 963875879145504832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1062958374113345606) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 117108525670547) (lf 954858784151683088) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 792718755963994124) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332377) (lf 90169483231246) (lf 53332287332377) (lf 53332287332377)) (lf 3359023)) (node (node (lf 10330573028832560971784) (lf 774704902915325980) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11584834534455200006170) (lf 1130537656821645332) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7852597349) (lf 129754720993336) (lf 7852597349) (lf 7852597349)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 864780749256523806) (lf 11074183301) (lf 11074183301)) (node (lf 15503515783) (lf 810743595539005486) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276495052932) (lf 91269867831334) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007157)) (node (node (lf 94568470126724) (lf 1335372) (lf 94568470126724) (lf 94568470126724)) (node (lf 96218744414351) (lf 14362001480) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308436063486509076) (lf 138004682096744) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3293449)) (node (node (lf 7822230220957683957892) (lf 963875879145439248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 1098963530625744908) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 118757188632596) (lf 1827037) (lf 1827037)) (lf 3211577)) (node (node (lf 253979) (lf 105563585773596) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 1071941933532561430) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892455) (lf 140750776959046) (lf 1892455) (lf 1892455)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 864785697394393132) (lf 9597689991) (lf 9597689991)) (node (lf 96768164659336) (lf 116559910174766) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259986953) (lf 96767425970224) (lf 57729259986953) (lf 57729259986953)) (lf 16577880279)) (node (node (lf 9346855575561) (lf 83567715745808) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702701) (lf 16845438984) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 7305586267904576503816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424537)) (node (node (lf 118208171548823) (lf 6346391613663047041048) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 1130504671069667342) (lf 1515577) (lf 1515577)) (node (lf 14832795804) (lf 7305658333195195957270) (lf 14832795804) (lf 14832795804)) (lf 3260741)) (node (node (lf 8117414155484147122316) (lf 7084333437505344225310) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 16845930564) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720617126) (lf 140753461313646) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309943)))) (node (node (node (node (lf 1138823) (lf 116561319460880) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 783720897994670124) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601592) (lf 17181925504) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 130307833233580)) (node (node (lf 10268778629) (lf 11678277678) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416781) (lf 7822284278442500816950) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958091) (lf 1130522266879852612) (lf 1958091) (lf 1958091)) (lf 140753864687800)) (node (node (lf 15944596496389) (lf 954849988058529808) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412517) (lf 1107970729612066824) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 101164465455116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 48929945346069) (lf 10201137176) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 1130500273425743892) (lf 12416622745) (lf 12416622745)) (node (lf 1925349) (lf 108863462883376) (lf 1925349) (lf 1925349)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 819744752848519196) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 7896071249239915102252) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1130534359360454692) (lf 1663171) (lf 1663171)) (lf 17248919729)) (node (node (lf 42333143965709) (lf 107215269232704) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 105559559340096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1130537660177088582) (lf 14295916691) (lf 14295916691)) (lf 3227907)) (node (node (lf 117108525703317) (lf 954862082686615568) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996881045) (lf 882790748511567884) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384981) (lf 108861181181966) (lf 14564384981) (lf 14564384981)) (lf 3309873)) (node (node (lf 101715094462601) (lf 7084333436405832597532) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548443) (lf 1130493676490096662) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 140749837434936) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 1105927) (lf 954849988058832926) (lf 1105927) (lf 1105927)) (node (lf 11879637157) (lf 7896026214343152943150) (lf 11879637157) (lf 11879637157)) (node (lf 12027664485213765386246) (lf 1071947981182058534) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7852564533)) (node (node (lf 25840603766799) (lf 14228676692) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 14362001484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237829) (lf 138005219033192) (lf 121510599237829) (lf 121510599237829)) (lf 3244301)) (node (node (lf 47830836387863) (lf 116553870278672) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 698139315632504846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 140747421515796) (lf 1810587) (lf 1810587)) (lf 3506491)) (node (node (lf 1269907) (lf 85768350040092) (lf 1269907) (lf 1269907)) (node (lf 532541) (lf 1130538756467507222) (lf 532541) (lf 532541)) (node (lf 7047274535) (lf 134154915053656) (lf 7047274535) (lf 7047274535)) (lf 3342701))) (node (node (node (lf 10134610055) (lf 107213927055404) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1071953478740197424) (lf 57730333745161) (lf 57730333745161)) (lf 16577650871)) (node (node (lf 10035244958226898321416) (lf 711654505045000208) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953460909) (lf 1130494775062216712) (lf 12953460909) (lf 12953460909)) (node (lf 65426915254295) (lf 108860778528776) (lf 65426915254295) (lf 65426915254295)) (lf 3391773)) (node (node (lf 100615985488019) (lf 774702703892070424) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 1130512367651176462) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054815) (lf 101166076067876) (lf 6376054815) (lf 6376054815)) (lf 3211591)) (node (node (lf 10551960982613777399830) (lf 810734800788160542) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 14496784472) (lf 4362592303) (lf 4362592303)) (node (lf 1621353597059760200) (lf 972886378143219782) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 1335312) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 95669054717996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305118384) (lf 1130500274499485732) (lf 869299194305118384) (lf 869299194305118384)) (lf 201218077802542)) (node (node (lf 2885787659) (lf 864790095440904244) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307651596) (lf 954863182198439990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630351) (lf 1130533261996294212) (lf 1630351) (lf 1630351)) (lf 208915800162412)) (node (node (lf 29139004465157) (lf 819749693805658128) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325524299813) (lf 1130484879725854732) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777753) (lf 9396092940) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 31337759285257) (lf 10201333784) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515673) (lf 891797948303196180) (lf 1515673) (lf 1515673)) (node (lf 1990887) (lf 130853695766576) (lf 1990887) (lf 1990887)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 10940022812) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 94564443029548) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 792724804284579878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986913395)) (node (node (lf 81000834017446539126980612) (lf 12885426211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 116561118134336) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135158293) (lf 138003205652568) (lf 64327135158293) (lf 64327135158293)) (lf 3350935)) (node (node (lf 99516339626117) (lf 100060658843664) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 972862741059141644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374647448) (lf 135249460641806) (lf 119311374647448) (lf 119311374647448)) (lf 3391797)) (node (node (lf 119309428007049) (lf 810733699665920028) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564827) (lf 882790749182656534) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 130855037943876) (lf 6778560549) (lf 6778560549)) (lf 3342691))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (node (lf 11879637129) (lf 864786792409727022) (lf 11879637129) (lf 11879637129)) (node (lf 15503909063) (lf 1130538757541249062) (lf 15503909063) (lf 15503909063)) (lf 16443662517)) (node (node (lf 96217938911371) (lf 786499) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 14362083414) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1130538762373087342) (lf 121510330671253) (lf 121510330671253)) (lf 3457297)) (node (node (lf 47832447049751) (lf 116553870311440) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 10403037198) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 96767089967126) (lf 1826971) (lf 1826971)) (lf 3408193)) (node (node (lf 1279055281468424212) (lf 10469769244) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094009373) (lf 16845684774) (lf 4094009373) (lf 4094009373)) (node (lf 7986798631) (lf 15972810856) (lf 7986798631) (lf 7986798631)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 13087637548) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 954862082686779444) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 1130511270958104632) (lf 5167996939) (lf 5167996939)) (lf 16577896633)) (node (node (lf 1225005488064790536) (lf 864776894657298448) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1466419) (lf 882790748243132424) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 140746616209416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522845)) (node (node (lf 118208171532423) (lf 7084360455804573614104) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 137998239596558) (lf 12416639157) (lf 12416639157)) (node (lf 1585337444088922200) (lf 11006705700) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3342663)) (node (node (lf 999903581552459926) (lf 864777994706092062) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 15838961772) (lf 4228243487) (lf 4228243487)) (lf 7315742795) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p28022 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cee3be8f3304813ce63688f378eb61dfc7664f35885a1774279845a8f971f2c3904f0f869e0c743a68f0e9e671eac38f4f318b5a17da283c5070a0615aa797c5f71e5b3aa43e04f2b8586090228dc42b0b76130422045198a32156428d4f298966145a793c6430b8e16a2792c4c308813c7e215806908ce13e478e8f1f02c53c8e2e384d91d65386e2198e1a8007016c0b18003011d3c861aa8f0e8f971d6c3e585f29e3f0d1c3bd4f1d8bba13e422d4f1b9e06017c78cc7c9011e1b3e3d586ce86db17a403a846286d70dac1dd836c9e2f01047744ea1840e3a82787c2091e1d3c560c5801101313c4e104835104863af42fc471b8e361b6e3f586da9e23004400681849e1f175c03382428dd308240808195069e090c0b1871d068f1f7c3744145844e05141a1c34707660d0a786c16f0af6145a0c6c1370ada13a20c4c18d00320622785c3f90aea38ea6a0cd411a9e36ac0ca8d669a833c2c6a4819d1a813c2e0d181971ac13c2608281469e0f02e474c860f053e3c163ff872b8fca1caa781c5d50bed3c062e5823489ab13542b54eff814a031277ec0e100510956204840b04a9113e21985cb046a050c2274efb880e0d9277cc105030d3bde3ad87ca9deb175c779c06b1de317dc358c6b10f810876103803705320872777c10502993bb605280ec9dd715e42b54ee9814a032276fc12f1dbd3b9e1088ee58bd60952771c39b084d07fe2be81fe9dc30bdc2124759875e1da43ac474b8fe21d2a76fc56d08393b7615882b90502031a100c40b040107b60e981ec9db70e6c20f4ed9814a031a76bc1d903a6031a25ac4b50c993b56109828100513aee02f8eba9da70d441214ed18806107a767c6c90d631ac43ba84589d9b178422cc42d08b13b2e216806b08b51fa63ef87e89d9308442f385a89d8f090c762ce190d913b0e046870d8e1a1fd43654ec18f8a1cd63f587349d7f17d41208ebd9c321f02398c7f30e613aee2168459011a3ae63ba87f30d913ade6468319175d3ad626487fd0f271fc43c94eb38866011c22646498b521a64324856a9d630ebc3ae88050ea510561fb84149d5f0f5420b443f885610fa756c42d08a93aae3858ea98fe61dd2753c20704393a9603880989d4709b413a82470131191634c86450ad53a8618c85b30076087a74fc5b108e217da3a6c3790e2e1fcc3a640ab84fe02ac0764e9d820a0522067c16f0af6080a065c0cb001e033a70ec4091c3938ee71d85829d37073c1fe815503ed3a361fb8e8c9d330f8430786a49d0f0f5c742c5731d07161471dc41908531ed43db876483bf07540ff4151839a160c26281de8297052c0088150884f10a41d884269b93014422446b58976127c28a46b380161ad435946ef8152032226ec2ed1c7502163f886ee800b016c02e805f00b2021407a84dd1a6e35946cb8d8b059637242e780049d0316cc10e40059b8e001400082571d0d372602b8dc704220014000825504ae0d8c6bd8dcd0b66174c6e444dd80b6016426e849f1a5939b621a8e6c89bb3a0402e80591d063a1421a80570bda39541ae836308c6142c31d869489a7134c26e856a9d2f17442fc42cf81560b3c0764e6b800e00047354e95861a0f3a749c6650d253a4618283669d1f01440a64e8d87ae1062745ce6f0e9d3a263f987c08f3f074c3cf47518fbe1d42743cd7b0b6637262fb87c30d6a1c3410e82990c723722742c49f1a613a0e07a805f00b20bcc72b4e8181ea017c02c8e569cff10cc1078053005139f62e184469cf739cc2fb4e798f821f663f987d89cef125424d850f0ad539d65c28b830ad539ce73787c29ce3172c029844a8ee31eac3b84e6f8fea1c32736c50b08c51c5626189948d7f1afc38a40ad83b202b2735c5b10bee391c22047a18fbe1e823cfc56b077207ba380c79f0e0139a624f849d05b51b1638485850d8a1ee272dce5b0e01399e10882549ccb04240c24e63820a0612730c27f05d60b6a72fc0eb05b539761f781ea9cb720143d64e59828204bc014413b825604ec01441eb8ada07aa72bcd33093e365a100c57d03aa03ac1004e55842217b412a476d8eda1b5e3f586d68edf04943b786e38fbe1b8a3e9c7eb0fa51d1636287449ca71fd43b54e518f5a1e6e402879a9c9f1b843d747298ff61ca23cfc8050fed1b06360879e9c9b1dc43d587129c971d043f886f89c9317dc723c76b0fea1f0a722c2f11c71390e3a087f10ff9390613f82d69c7f380c4004e3d815e182471a4e3b87ce107a71cc399083d38261c78e089c6f084c10a83ce9c6b09fc15a4e2187ea3882719ce27082d1bde3af86e18ff61bda361c6c30dc11c8e358872304f938c611083eb055d1cfe192875f0ff61cfa717c437087215aa27fc4af09fd38b61828e2b84fe0fac1e74e29839a077a713c7f90ebd38961f681350839388e1fb83f514a93886180835a9c3f04f40e54e1d83aa05b40ff4e1b8b8e113270cc7f30e2d1d9e36287668f771ac43dd85928e5f20143974e17820a00a270ac1d50401384e25984e88ff31fec3fc4e118eba383e40287009c1b02bc15a4e0b871a38261f2841e9c0f0fac1584e0587ee0f540e682e1083202d43b281e11c071b0c37e4e0181f637fe37b87fb0db907ae0e9813703d510760e981ea883710741d0841a9bfb07341ea81de9bf7073c2ba83f903ed37e61ba83f50835) (q (ReplayFast.packedGroup 6 0x130c22045f988d617e27f7ce7b0f193fb62eb8feb9d4216cc73d4fe98b663f9e7508fe59cde1f0c2f94fe39cde087a7f0c57d03bd3f7e1a78fae9fbb00fc2d985f50f8639bc7538fdb851a3c5a7ecc5b30bed3f5e2eb8f248eeb00fc220821f097a1dd23a4c6c70e920d6a7eac05d1efd3f4e1698fd18bce399a7e7c40906d11dee3bd8eac89bf01a426f43838706107a7e6c5830da61eba36dc0651e9a0b1436d4fcb860a0cf27e4c2870b513f1e2e882b89f8306ec7e04fc5858a186a3b6c405084902fe2db809d00720a5c05f876d087d3f0e272814c9f8312f40a4477b8f421dea7dfc6e11bf93d760338f5c9f7b1f047ddcea91d993ee67968f308bf33b3475485f89f6f394c7dac7c30b113ece30287a69f631f242c44faf8b62090a7d6c13102153eae2d785f69f5316ec2204fa78f8238647c34fa589b611327d1c5b10fd51c6e160871a9f431f2c1204f9f87d210727bcc40903f517ee183810a8bf31f042c4c5fb0b1217e27b9c4e31c353dae6138c290ad53d962be81fc8d771aec38f4f519e4a16c401e87c31ca6110279dc0631ef13c9e2eb82409e4b16c42fa4f1d8bca118a78dc7c10be53c5634b86430d293c4e03287209e0f170c225477f890a00a238dc0dd0e360902390cecd0bc20b043bf872104813afe35684269d0316b42f9400b8dc6002a710c187031610242be8e14900b17f47b347fb8bda118a3fac0771e291fce2eb8f128fe311bc78d444f841e113a3f6c6ab1d0d1fae2eb8ebe8fcb175c2fc47df8bb23cea3e6c05d0fd51de603587788f7f0f8478347b788d63dca3dac0591ef11eae02e8f6a8f53017479e47a788663c9a3d2c06b1ea11e8e2168f1c8f2f01ac7b2478d840e3a020f9c1cf03e507e60e781f88437081c10d421f840e087a0f0c1cd03c107760e681dc888710ac221478b86e238820fbc1cf03ed07d60e781f4847b082411e445b885a116a120c209048108fe104823e88bb10b422e476988e23c92051c76901451c263b487088dff1da437f46f38ed21bca3c3c7b70f691e0e3db87968eb71edc3c646f18f6e1bc213ec75b04f91af63ad86bc8da31d6c36846bb8f561aea3bec7ab0ef91bae3d586ea8f031f943c547578fca1e0236fc7e50dbd1d063f887408da71fec36946c78ff61b1a3aac7fb0f0d1c96402872480db20140364747900a1d1a39dc7df0fd90c0e3fa83028dab1fd436a44818fe6120235cc7f30d711abe3f986ae8c071f3430145938f7e164a2a6c7a90a991ce63d3854c8e4b1e8c2a646d38f4a1532240c78309010ebe3ab83ae8d8f1d541d743038e760c0a35cc739060509f6392827c81471b4c051406d8d8e01b2005c6b900151ade35b800a8d5f1abc00546bb8d76002a35ec6bd00153d860e98f609e9b01947a64f3f80d63cfa1b6c43506d93d262368f4884ab084412a4f01841e3c0225ac699096908762dc821c9d9b01ac76640cf83aa033a6e4c4331b91137620184dc9cfb10cc73e4e6d80fe39b2167c079059d042e0eb810a8c9b1a64326428b84260a2a0f3c1d303cd07a60e981e883df074c0f74235841e08d2224c4330891181e34d860688c710d4231430f842a0c3a0fec1d503f9080e0ea820283f707540fd4f9d87c61a8a225c4330895111e21984469edb17a47b64e5581023952738c4331ce13cbe1e183bd06cd11562ea842d1e5e11527c8c16500510ae62388f908487175c1048f8f04850ace15983b505713e6e02384350b8e112a7ccc10d03893e5e33b85169e4b00f47924e89886a14241b647178baa1c5c7448f029f2b170c7ad4e2d880e38b237ec6fd075e1edc3ab477586220532390c75b0e411c5e104842d0e2e1dd4121845b069213c40c54ebf84120b0c75f4f938baa1ac27c8c03d1d3e391c7924f8f9d7a17da78fc3531e3d3e362d885d51de13e2e2b0851c8f231fec3c84f25885616c47924f89842209c27bdc05d0bee3dc47bf44df885a3dea26ac4df09a9110621584409f0f08241214f5d8412175c7ae4f3b84123d341638f3a9f0b17547674f8381de0232772c07d04220d8c7724f818baa11627bfc02f0342023a7bec0e300513dee27a845a9e5708247954f798bae3cf2054c0a90ad53dde2d885d10be93dd607a808c9ee716bc7814ef78da23bdc2fa4f719dee1b427b7cec5011512a6254856a9edb10d403f851108c51ba603386e89ed7067c18e87ea8fa31fd43e84f698b76131c32d47eb86a21d3404946d98fe61b623eec7eb0fb93d5e14b85b709123d5a7b3c61b0fc71c843ad87e28ea720143a983ae9e7b082479e477989ea1de222bc42d08ad1de621685e10ef23d961a78f3e9ec706ec7acc043013113be33b836a89d713ac2a884ee9e6f01ac7ac4f3380d6024c79b8720889b10cc22647799e66116a36dc0dd0db61de27b0c56d03d13d7e2b0855b0a251cc639887168dcb1fcc3724f5d869e090a7adc433009a112a7accf351e66024a79cc05f1e72023a049c20901253d5e2fe86109eab0cd40a541ff83fe3bb27a9c10102c53d4621683551e3a3cfc799cf330ef93d3e2ec861a9e9b176422c476b8fea1dac28d4f4b80be11627a4c05f1e691ef63fa87bd0b253b4e104805d0127177c7694091812200040494f47885600cc2204f458dc21c0a7a1c287079d3d06019851a9e7f08242f082429d8f08240cc834f1d8e024279ec2c10481) (ReplayFast.packedGroup 6 0x1c861db83c9056a075c1df81d921ee2e0425182d51062083c73f8029086a44045958b1b166e2cec031872108ce2d0a880c2972206219a418c3bf076e0f2415a90f709460b545c081d703b2440414b883110ce00a4219910390ea122462282c116e144065958b1b164e0b0414a886690630edc1e482b51702074c14b883110ea02dc40450fb87f2105a43ac1d703b221d443b802897030edc1e482b521ee075c0ec90fb00522e0464e90ff8b36112a5c0cc53041e30c45a3903d0e1638645c0849d195d2e062f0806b170143ee1db83c9056a43dc87d4b819e7a128c5c050fb9992314c21a8caf00d617842198c9d08ce43ec3be8458a1f701ac2f081d903aa1c7c79d824117020aec07650f783ae07641088029086610d487d8b47193a32bc01c90f71862096c5858cc901ea11d487ec5d51d7543de0e9829321ed43ee219843502920a542dc887721f62cdc59d803f168617542338feea1f710cc01b848919320a5421a8433192216e42ea90f99fca1e320a4c4350866074c0a4829721ef21dc419880b816e202a0a4c1d703a62cdc59d8b270b6e096412d8b3315c22d0c019847500be17542fa87c30f92394c3678441011e12f40c8819f02922c72439c3b707920ad45a38b2f169621cc87acb4b168e16b41db83c9056a2cbc0eb83bf03b22cac16b82c310ce0a54593820f1cfe00a459b8435167601ac23387ea90cf075c0ec886710c600a2439c5d10b5a075c0ec8211005210cc21a8b371676119c2fa87c11d523d2c43990f3852a2c9a7a5c1d903ae39fc59b85d1042243c401484351676119c12d8f4b15c143c60ec81d71cfe2cdc0158045009e2b8458e84750bea1f2436790ef033e096459950ef811e40e402f8b1b21db127c59d4873886a2cec233887283eb055c0fa50eb81760782874c245070e09ca873c92f0a5a24aa872c6ab1c661a92871c57b0cee060428b50e187ea0d5c20b90df8e961d8286ec17902fe00a286dc33b2171436614282daa1af10242bd818103bd43562b98ac2a1a710240b681faa1a315ec0b781fca19f15ec0b781dea19b43147278582a1974314864ce4f0b09431e2b0855b0a2d0e960fc82a39cb6160a14ec2a3074a0a72860c2f3218142be29c90ae9f1715e47c584aca18b0f7c05a81e0a18715d450250c1848a0b6285fc4af0a4a133285ec135068542ee1e982e1216542e62e4823485bb15e423084ac85b30b741de82d8a16f15e40b4853b0a2d3d8609b8f60a13f0fb484f50b5a0aa3a62859c279053d42c6122836aa15f04dc27350ad84f20b8c3df50ab8cb20c92854c3992149429e25d810aa14b0bf475f4e4588063912849c40321490e761ce9092a14b0bc420f50a387ca0e3c211508ba1161ff2850c4850159427e09a81e6a0c70434831509d8802107a84dc35d00fa398a083c64b020d426620190978722108a84ac6ad20a1424e1f48422a1230bf4213473d88060bd42124549864a1cf43a187530f061524266508f8c1e1a9a846c3a70649422e3c984cca113094477d50878c2a184c2d4438388020e0a842c6ad20a5420e1ee86590d4542061c0841ea0ff0884183833c9f33054c7cc507d84420cf283dc305068141e671386a2a0ef092c1b250759c4e1a92721c3dd1c861a8a839c74b0e0941c62e3844aa0df12dc085506d8dfe1e62835c3e30c121a92834c1350681419e110833ea08f0f9c1769046a0cb12cc28a50638c9e0d02830c2fb20bf1ab41ce8426a0bb04f41a0505b821a0d0282cc0790051415e04a8274a0ab20043c3857ea0a70e44213505188020e14211504f823238a2721ce43064941361e182b0a097050c20e50498f261322823c40308490a4614886c6a08b0c043a95043862e0a8281fd0430919069e81f81a6a0871e0437d50418ffe1e04247503f8dc21bb26b7c0511e0d340612282d499df02e406b82e30e0f07e407d86df0e0d33ae6b78cef00d601a46754cef9ade34040338cee9adf016c02e805f1add3ae602e846d0bc2023c75c845aa07b16fc802503b8c3a0c6c745503980b203cc0454e4d807e1874726851a9c2f01dc70b50378bc20902761d00501ea3b0a083c107061d3f4e03c8fd2a06b00c407a8ec320450016047800501213f662eb8fd89f53131c7d4503380661fc2818c5cb1eb540be2eb85f6a05b1d4c393829ea05716f4190808b0e1a087a3bac5bf0ee9191e323830ea0531d441bc5027809a1122812c02f033e1fc2811c5b3200940562e59014a043175423780310b66403a80fc02d1d754076019808e9f631b3c7d8501b8b66174473d9004a0333bdc7c1c02d00b23e0a80bc50b0ff54056029844ca01f3bdc04645058a0a14042b54f73858e3c9a227c44f01893cae0c9808e895301447b944a7894e12a23d4c5db1e55187e2ed87a88c3b0c6c807458d8c3a163430f50138b7e10fa804c5db005a03bc804501190061a9a807c5bd043d403618283689d173a2c1bc500b8bb60902804c2c7011a3b14120500783723a92802c03705263a9a801c067069e3e1a800c09d01e21c6a778c06b0bae16c42338ef09fff1e4c39c4ffd843e3fee73985889fe700fc2338ff3043d3f8e7f187c29ff30c1420383689d830ba476085889fef153c28b4ff582d2042a705c4031c153af679e8ebd1d3d3fce73787c31e053bae2598eea8d7f00fc2df8ff106321dcc35f821e9fe3))) (q (q (ReplayFast.packedGroup 6 0x23461281a500ba31f412c8c4486bf2f840eb81d303b239fc1af8b270b6600c42c487c30f9239bc367821f21de0c440c8819b03422c8458e80511e110d7e19a80f503b2075c73f8fb1005a075c0ea8005011a06440d2819b00ba30845da881318310cd67fd902280ab01545f0414f80be116a02acfb1029e26bc7db80330b6210ec3b484410a3612f45f3833501ea0014046819100aa01740e98c5b1eaa2e4a02ac33501ea023402f8005033606440eb81d9042209641af8b9f00aa288a1afc1d303aa0d7a19ac1d3163a2d3c19a814b032206cc047805b16410d7e84d814b066a2f4a0a7c9af15c22bec0a785cf0ba2174c2eb8b0f162e2bd41af8e671fa6096415d8ae315e203c41498ec0829f00e42d881d703a617dc15c87c315ce394c73784410a3640f425e8b1315e20cd4027814e935f16c40eb81d3147a17dc15c87c30f92394c73786cf135e2b845738039207a110428d8af1097a2c4c027833b029d28f67da85d70baa075c0ec8e531cde1da42c487c90d9e26bc5708b0315ea2b9c81e821115e2013c511c435005126be01981a5000a43ba302c6051d9121de107821104d9061e0eb81d50a16061a3f0c5d30bed1f5602f8721834a023a36bc59d0c2d05265f0814917fd186e02d8193011505261db83c9056a052430d86d715da1c840238bed052e122424e8a3d0fa32fc42338bfa8e4300ac5708047008a2cdc43b8b27168616dc3c68e6f0f86127459d84671e051b5e591861b029200ac1db83c9056a03d439086d70ee2128c5be477180be16b423785d5201d1b5e02f842d01ea0a5c015809d0ee21f4464c805300a230bc5d38207043a1c2c38787130d5e1b5c36780bd021e022a3e8c0f508d202fa3b8c5ad08de175480c47218056127407a829719561c8436587190e660ba415d877100a22e7c2518b751e7640e46248193033e179c7338bc306ba32023b8c7d119211c862d6856903ae157c2ab856503b2394c737821d1ed639fc64886cd891211d421f40bf891202fa30dc721029200ac36687710fc20a542dc8ea70e161f6430d8b0f008e328230dc2bb07920efc2fe861b0bb21f540238e6919211f561e483bf1cd22c0a3b8c3b707920ad415d83bf05b61dc43ea85fd135e2b847ab87cf1cd21f647a78b02935f01145ec47d5961e011461a47718b6e00ac0e982951d4e1c2c38787130fb21f4c3b88a2316962c3c2448043135e1f542214a238bfa186c7ab85d921d925de73787328fc31f84029804715e11f8657f804518491f4624489248d9b0f241df872105ae0b6c15d814900561b3443b89770b723a9c385870f0fb21cd417483c9077e0aec07a8b4b1cd217f430d85d916751b361e483bf0e420b5c16d82bb0292075c0ec8e7f0d9a03d45a58b471cd217f459d85d900be186c22c87378efa1f82366c04f03b2075c73f82bb005607545118b0b0d9a2d1c14b82e90e661cdc3e886cf1eae022c5ce81910326067c5df8c7d18a70d747884b47966e11a487646cd83b2075c73f808d0d921b34754873505d20a5c59b85b71e962d0a585c2bb1696328414b8ccd08ea3b02511c1d903ae39fc02f90ed1446127c6594a23852e0ba439987d11eae127c6484977805615a42af85570aca21dc5938c3501ea0ba439987370fa21b3c7ab8c2500a22e3c43a808b00be127c7b5487583ae07540c8819f032630845da881386ba0612390c72110262f62439c575074920ce7b8808c9027204c3908c0310ee08743878735106207640ea80ed16bd204e40981490e42300c43b802b164e2b842dc8ea70e1638644198b2b00ba1ea2419cb270b7200ac7538e6f0f861c2c3728b430ba217d423a846f08ee2cdc59d8b3f00a2405c3fd8e55163a2c84278834900b6064c7a948139646052402383b707920ad43908c0310ee07640ea8813043a1c3c3e987351eae20c40768b7090630b1407882e89027011c0ec81d5184a122450c82c501da2d8a3eac0971756046c4bb4721980605241db83c9056a013c02281d903ae39fc01582270e420a5c3ea8aff173a03d44098c450586176c02e82e90e620902409c1d903ae39fc12c8c7d1932067c2e8880b1e623dc4002480b877e0f1423784771922325472a87fb0bda39b428483688fab0a5c0e984890b6e3d5c4d78a230faa1dc421f844302422b9c23a8ba68e4317f402281d903ae39fc59b8ae10b6e1c845958b430ba243c2390c2c30bb601747b3824082930edc1e482b503ae0764390880b041e085c73f8813005220c44198297029243d45a14833886a0f240e983bf168e336464e8caf10660b5c62982c3112202ec41a48338bb200e412d8b0b199203d4234805f011a3dc4792483197fe0edc1e482b503b2075c405820f0052204c10b8721077e052416b8c7290171c841db83c9056a075c1df81d9106221dc43a90f305ae0844014880b106621cc5a14833886612245f6480b90ee074c419880b168d43ce43b8c7390ce2e042b481d70abe076441e8211005230c621a84ac970307640ea80ec90ef21dc8798b4690ef0a4c14b8c30907b20f416282c118ad20f62b4855f0aae15945b382c31ce920c61db83c9056a31cc4188b2e8e430edc1e482b50e4231cc59788131063307414c81d703b221d42448c65086643fc0144813965e31cc1db83c9056a075c0e981d9041e39fc0148c65091221dc41e80b51025) (ReplayFast.packedGroup 6 0x1b643178b2b005a023436787c91e0e06f2317c05501ba01e419a8bff01b61b6436d807700ae05242eb8733005a2cbc59d8b210c5e2d2c1af8ec70b5e2ccc33f8b4e8e67175c02a8057029202343648e191e4e1ccc1618ebb18d11cce2eb81491d7632ca36dc05500ae05246378b43189e333401688188db3015400687b50db21ccc65546d988de1e8a317cb4316422cac5a9846f0f490cd63178bfe81bb036c02a805702922ffc36d8335195631a45ba8b3b013a1e8c7c186c90db20374162862f19651e8e23a8e7119210cd602a805702920cd423785d5203e17542378b1b1d9e2c5a21fc5b1087d0cd65ff8c6f16fa2d0c02a800d0e660cd43178ccc8db7036c02a805702922ffc36d87b5011a1b2c73787a3195631a4570878d184d1e8e0a486db17fe036c3da90fd00aa020c137824f00fa052402b86db17fe036c3da808d0d923aa43658e6f003631bc6178b4316fa2f2481e8ec3066a1e8c64c85bd199a33547d98cd08f6b015400688b50e6632ac59d862f10151cce23784691e0e326206dc0550106020406d826e8c3f31bc23a8c6481b7015403d808100fe015c0a4808304e6127473880db18ee319461f8b6b18de2cbc23a900881b7036c30f8b8316fa2d9c7d18b708c3f2c5c36486cf1c321f240de87b50c3e33320decc4f18ae3ddc62240db9ce21ccc58e80db08ea22446228bbf037a1ed45ce871f0d9e186a06dcb1d0e662d0c5e48c4f149e326404e847301b52c765be847516e1036e06d8cbd0d9206f430d8ba6962f3e0c591477382ea0712165c2cb09591b463b986d101212c4e3868ea0961f013476b4b0b87920edc0e981d9018e032c57fc04b05612b8e2348458935f075c0ec8211010200a20adc1990121036e10486d91c32090411e80db0b1e056c357497787c61a9248dce11082d22d6637846f18d1224623a84771929222e395876290cf1aac60a42e9a04625dc17441258b5e3bca005c00b02491cc60cd84f51d71052602a8be1164603c407a8b5f00de2bb202ac14900aa1cc40228be10c5e219c5fd8b2317b2406c6014867829218bc1db80550e6201141e482af16062f841df87d1093e39a45918bd918062d7c14980f1058a246a398cb2303b2075c5858029086a052402a8b0317c20edc1df87310c5e18d4433826104b6108444589af15c20a4c6178c21187a119c20888b491172b8c43848678792074c1df82d7170220f441a886701762242398cb2303b2075c5858029086a052402a8b0317c215a41e483b70abe0efc14682af04b6222c3988c91188a17540358aff16063114251900116e1222e21a8c4f19561784035888b094640045be488b886a15a41e4855f077e2bfa398c43507920efc31782d7170220f4445846718922dd46598f3b0e6220c2585c14917c20f241df82110c5e0b5c5c0883d112d2c0e2e1804708951f463e88bec95ff0b5c5c084ac95f7119c2ea8f24935f26bc59b4af1871622360ba888c95c730542088be695c315a42af85570aca2cec1498f6a949f2df41608c4e9203255448080bb124528567de8fd8935f0a4c612488f87920efc0ec81d501da12ac16b488d8cee0da2430cba3034a2e6240cc08d1d8a1ea240bc05d1ede1ea2409c49f16f906f60eb81d3009e0cc40de814680ab01545fd4733805a00cc59b471b86fe0d0236dc031005a2c9a359c4690d651b5602790da8d67127465543c59032148440b4055829218bc02a40bd893a02f423a846f135d02f6581846715fd015602a8be102920f241db871b055e2b8423b847508de02f459f8b27166e2cec01885c31ade111c24f8b1d09b21b6c58d8b4f00b240ac0c88193102502f64058c03093e0f1405e8c2b0d662de21e2cc250d662dc205ec49f076e0f142e18f0700a2111c26c8345017a2e3c5ab86b38526408c4bb8830817b0f241df849f05b603d401681d3017a0a4c5b1809d00b20b1447d80bb149e1acc08c8afa8d6702ec089888d111e1aca05ec0f5005a1ccc36a8e6f20462d8c04e8059058a02f44308865142a044c359473381ea00b436587330c3620c41748b5b202e20f2405c5690abe155c2b28f6b101632ca570c71b17c22b845878af1101717442d98fe520451c6e02a8be10792075c1df81d91cfe1c6c5708b0f15fe119c581849f15c60b6c07882c503b2075c10784350052074c47d892d044602ec48d471b83b2075c73f8be107920efc23a846f166e328464880f50ba2127c16d8b71013a016438d8c4504b2202a57dc6cb01152bd65c18bab179e1ed4080819318ae058c1a48e6695cf016402d8b791cda2d6a51ec4d9088d288e0c38bbe9027061c590405595da2f8402a881301ea2c8a409c1490c5e2f842b4855f0aae15944098a23147a3dac80d8cb2947b00b487e4a23964e2cec419c05f2041204e0a4862f03ae076473f8813166e2d2c59d80331eee017c419481383b2075c73f8a23194232cc2ea8812944700b40ec81d71cfe17444098ebb1921204e0168f250f921b3c046805f17e10156576805517ee0524317849f17c20f241db83bf078a0b6c36d892b107a17b473387fb1cda14241b4825907020abc4a482e112451b6e07980f516350d7e03587ea866b027407886da80ab2f840eb81d900aa0d7c5708aff1cfe0cd4578435f97c20d7c59b88130b1126be24e8c90902703d401687c30f9239bc3679023000a)) (q (ReplayFast.packedGroup 6 0x54c0fd432986520f3a60cc14303dd30561728e8c944715b45114b938c1e2e4a601c3f51c652ffe3b3841697f715dc0fc4bf187f207e25f6c6e10e650ea61eb8e990f7e200c1d4876708312f9e20483ce97c30be411087d106792f761fb83f514e638b45554b1787da2c5a5ecc15f0aee07da5e9c13d09d52f3e30488e111ba0b7c17282e7017a29cc52686130c2a2e625e4c27914e52f0e1148274977f0be43d14bb585e62dd431e4bab85be0b941738a73149a088413f8e06974f16a45ce825306cd2e8e1e182b6973f19443de4b9d8ce219d42d44b9985de2d1c1dd888e972702e414f4b8f85fe0cfa5c4c6210c4a16a25c1c3051f9d2e0632786a696fb088413a4b7987d60bbc117827f05612dd631186270b512dc61ff8cee96d7175c75e444f80a6113a38ac4670e291b6623b86d881bb11cc06e4b6787ae4392390c05d0e411f5623687d48b7f16fc7f94b6388e23eba5adc4671f191c6e332871a90eb0bbc43a44ff8ae613fa30fc5af0fc116f62de861e95c7017c5714b57897642da5a9c4b3215d07d62bb81f48c3700bc30d40bf81e202fa5a7c3ed20d12d2e1ed904e800b00b40024b4787d6419a5a1c4771fa92cfe02e8f72967700f47f846b980c63cf20e8c20d0d71028e0e880a286070834181427d841609f2391c20b0e4512062178480966f06547874b3387be43aa597c03f20252cae0359036964f11cc7a04b21807a3ea258ec1b321352c6e1f0908e962f15b48254b0f80a23e9257ac07f202d2bb61f481ea840715f410147fb81021fea573c0531e012b8620290ce949f105c37b90ea947b39c47ca82ae944710740f680a51cb126be0a081ee8e370c140a1871a92570f8c37087f91c52418c7ce48fd823623ee1f18e28916b091477d489187a60b9c2094203881603ac101488f90ea16a434c83091c551e9618387a490eb09243138e4090c305546fd483d8ae6160a40ccb41167e15aa04ec1811ef100d61f681ea8017027401a800a902f15dc0ab81f6902714a42c344ff8a4213fa405c4071a011f7e0b6840906c91f461e183b30f6b088415847a585ae0b6c05290588eef0fac3bb47a387d60e541108777a09a419a3bac3e303c11da61f18733816e078238ac0330b621fc42ea85b11e0600cc3e187c11ca63aa42208525029d095612a81de8dcb00c42d987f08db7017479346d98b6239247a046b39ca639bc3ba462f807e16fc22042ad80e204140d8818a83b3075c0ec82ac8c3f0c8410f45f58b8628f22b4c5b31e0515967f2821e8abf098c1a045579f1e090219ac34f048506f603b818e817b06f405e8075066a3b5c02a43bf813206fc136414986d2395205ec0bd15da0cd45ff83c9077e2c0c76b814900aa01cc03782d50abe155c5f0455f80de2d7a2abc0730fa22f74160892a866b0034020805485a701ac3ef41bd817a2bb20c3c03f0b7e3a9a0a4ced7029103760d0871481b7036c474811b11f9036e090811d11c5033638586e502c502f60418bff0792074c1df80db01ba3e5430f80cd08de11d44488c911dae00340158049009602f45ce8c251942127c16d85b316e2016407982c511f6061c04588170d961b246228e6f0dca17b43fd8e55043e39b427883490226058c5df41878322064c51140cd81ba036c5ff8f950c3e020c0e981d9193211a46558435030e26bc066418788e632f42348cab00660f241df800d009206f43598ba7199a127c5be82db00b2061c04588170d92313c37285ed0ff6395473684f106923d4c5e441878322064c0c38bc8855b083c0258028837b03cc40940dd97f6036c0418bff01ba10d40de802b006600c401789af1f2a0b4a0dec0dd093a036c06e82ad086a06f44d7804d0092012c632833501e6127c5b841bd81b60374156855717fe3e54622888f00ba31945b880f3011a319441e81bc8aaf003476b42ad855a036c0418ed7009609ba22cc0f3011906f636486cf1c321f2479381bc855b037421a80db135e012422c8be101e60ab424f8b56855b127421a89af009617b404085b101e6155c2af85d10f861f247a88e6f0d9e130c156808f093e2b9a22cc0db01ba10d44d7804b009216c422c85651eee12745d5456581ba10d44d780db0092012c2d884590aca1b2c3648e531cde386437284410ed212740408435135e012c2d882ad0092020c1e481d3077e15a416d8e5504ea0e1c1ae85f5183a087c090896a8beb17b457380811eee2bd427887fa8ad303442af4565886a26bc024804b0b6211642f6808d012201640d08ae70956157e7bb85578ad2157c2ab8565093e39d222cc00d03aa1f0c3e48e531cde1b3c220808d0122016c0c882ad1712314c0c38860855b0ab443a433583aa30945ce85b3194217442fa87c30f9239bc3678ea10122186c63e819118a62efa156c11d043d033606682ad04dd0b4e6128b9d0b8a0ab411a833104e5037606d80dd05a600ac76b42d39dae0cd4025800d051a0b4c737878d17b10b4e16987771f022fc2169c1d903aa017c02e805918922dd416980ec866b074c06540dd81b6074c06e805f0baa0cd476b80cb0056012c1468c350f1a3aac22c43358baa074c19a8ed7019600ac026804b051a30942d98fee866b175402f86b11eed03760e98cb31dae2c3c065802b009632441468c271eee39cc3c640db97fe01540a4800d00ae036c06e8079066a) (ReplayFast.packedGroup 6 0x3c7e29d85189d9f0e4426e8991872a264269bc1df00ee3852696c3eb027e030c0f34c359c5607ea617c54f0aa612b23bfc77f09592d7e0558eed056926463da82f907d6264466c824b083e297c45d88bd185e280c61a80d716be3c7a617c3eb0f6a107c45d88bd03aa3c7a4c8c22104ea0fac20f8a990442336452f88bb117a01cc69b8991185e280c61a80d702aa34b47678184985f3f8479e822107d63b3c7aa857b185e385279ec22118330fac0218041183130be86e8ed5185d34de66c80731e7a39541f5841f1532297c04b8ab11ede280c61a80d71a6e34fc69d8d3506a611ac69681b91a713dce02080989edf22ec45e8c9081ef1dd46ff80f6834f0f8c0d38e289ecf0cac1e742c987c6182435382c9156d32462be81df192238527abc3eb045a04fc19e4f5580e2062a7a9c041055d1bb63c886ec9ea300440c54f4f84a60b5a7a5c0c100513c7e1828b4707d632ac32f8f1e911f2de4309888e9e8309d41368f3d80e63b9a793c0731fa13c7e68085a9173a09341b34f0f82fa41da77ec531035d3b5e177827f1cbd2de630a8b789cbf102c72f4ebd81860aba0c0c67703020da2751c15506b533be0a981de8f6b0be411087b507d6027c1ca8cef04ea01cc04c80c30086306671883c306792eae2b68c188f6b3b5c16f87b519322eaa716c305195638b434c8ebc993308841bd824504d92eae18282e507d626ec110837b07ae0cfc19e864f021a38a437f88030d4e18245d547b5813e3b5c16f8efd133e09fc3da8c9908223b1c1ca82211c6233cc0208ea28f6b09fc16f87b499330f5c30486a51002200c701876719323c061fa8375082d3bf676b82e514e53bce1ca8db69daf0e541f5809f133e3b1c11082f91b2633c4677837500e62aac04c830500860cf2767c307020a0cf2763c99f01122b42762c3d70d45397e3148e5e9d870eec1838ec19c56385275ec3051c5a101c34d8ba69d7714ec0b781c49d73101c16d4eb38af21fea6afc609176934ae332813d068532460b28e2a97bb198c1148342979f0a1c6324b9999221cca5c0c22706851e961ea8732813f0e5c04f472f80de01dc0e1429d812e089c13a41158cbe2d3a04fc115013e1cbc09a83ed07ae2e64354862911ba238452682e705e618f43048ad901722f3c5ee86dd01fe020c13a8217044e0a743d2872b169e1ffc5c04bdd8e521fe414e8b81042e42f25e7cad103de15b473e8add087a34aa5ccc09f0753293417383a88f4b0eec1e187a48e5f027c08a872f05ce2932397c2f313be293405a80cb1a291c9e37082e70ebe1062350c21518b5027e08a82ef013e09fc1f58727082208841588a3d179e2b4456c86a11b4d1c9e08a82ef04fe0fac11082b10c12184c30a8a3d017a365446e88e115a22b645cc86a1887a199456e427d82de080a04fc11507d60bbc04f81d3026a2374470827d1756184c30a8221111e0eec19e427d826a074c1eb827d08322f8c5ee409f822a0f5c4ef809f175618243528ad9059320047018732813f0aec04f83f907ea284c6408aaa813f0f5c04f8418822b0f5c08a83050d4231246af86a914e629341fb827905921c9c5c98ad8859329cc707872f1d66284c20487df02da08dc16480d103f5357e6248a4d07530ea456c46a1822a0c141f586a118af04d483e46a194e60fac08a830507ae315c35488dd11c2277c6558d5f14263acc38186e10ff238a408686a09d672fec56f8e7f8cee14ec34a4d5f83aa10240b68369173a340634d8283079d32ae1f5822f0cc60cfa62bc3f705ca0f5c20c875f0ff20c1436186a2822b0f5c08a8c4914e62b4452682790b6a2b6458b860f01722e4c56e87d18e5a10f43ad84928b6b29344ef8cab0c1e2b6208ac5b514e60b9408a89df026a392456c8ad11cba2b74223843d05f2365208aca7305ca1aa40c882f9044233bc68082751caa1a5462b81bb0a7a3acc0dc8add1b2a364c6a38da31b36365c6af81151e3d1a861f582f904420d0c19e8b810c121f422daca7307ae0b94746875f0ff216d409a86a08b6b0b94746875f0dc20f5c2da8e7e99ab05ac7c845b5821a38a44ef427d8ebe1fe4350409f87d60a343af8cd50dc21fe43ba87331f3a1a9404f85b504f93aae3048bbe9cff0b94746875f0ff20f5c350c3eb05f208843504e75992238a2724c22f0cc60d0a361c64f168d03ee07d86c30e5938ce0b2906e9c57039c77e4d6f8442182432787768d430cf41a187d10c9e18243504d0185f2088467790571dcd33be17c8cd9844209b23ebc5390966063213ec60104fa1f5c3084cd58ebe1d740e6892b05fe1d4a668c3ff03f133360748f7c9993075c1838e2a997b0f8c6578e2898df03946374cb3842e0cf25fdc0d707fe2fea657ce3f1f3932ae05a90c5194342ec64ec72b0df532664e2873315413256096813f0051324637b8418990305b41014c7d9c22106263bc2210685313e1e183b50792313a639c3c3076a0cfa637c0df005130c621b8c3098d30c2432646f18de21d92632c4830c0d1ed61f587b498b70c1c0144c578cc61a42629c24701ca0b62622c41d188a07b2627ce371f920f3a4fdc3f907ea27ea624c2e505ce2872622c049019130fe0f6841d00923ba261ec2e7075130d60558eed1c6130be0528e3098570c241e74ba397460d12613c91b1d35309670884129843007c0c54c1d81a2)))) (q (q (q (ReplayFast.packedGroup 6 0x437c1ac508186e2309282cc22504d941161cf82729b270f6c82c90668c87008400d80ec8647182415941f387f641120d3c3db02320c8c5a540f781ee364c84089df0402284c562809f15220f6c8398aab06e20c047258add034e267c0f990e920c507ce1cf88dd11c21aa432180b715b1069e1b883f907b604640aa8b4b034e1bd43708e0f0ebe07cc0798412a0e718a48754e4b87b6419c7259072a1ef1aa482350f5861a0d9a879c6290c7943ae1758245080e3902870c30121c11b662e886d8a1c30dc487050e58cb2047472150819b2603dc20183e705d63b6a76cc4012101364e6c980f721ca29cc17282f914e6284c06b8d3313be2b6405b8ed91a29439607b8ac51eab0e6c7aa509d87120f9c17b909c97330f545cc5089894618f26c9ca731b264224872809f13be2aac5488ac507aa0dc4172841321d31d7c370873315b142ae8338e3f2105364e1c490e501ee027c87489df14e62a4456282e51b2642ac3548c150ebe1b843b48ad8a15705b446e88e1013e0e2420490ea9b2742ac6c946f786ee1bdc5a550f18446025c13a50eda0ee2ffa875d0ed21d618f2877c2250ccd43b63098615173a1a4434a83690a7a0c3433350eb894607ea874c2f901ed41660909058a1cb436c07b4e39880a38e286dc2f7080a0f9c76d46bb885a1aea860c3f515550eb613683ad04e542f629e81c4a1133e9453946bb80d61aec59540f781ee277a6afc2fd18931aa47714bc9a17a202a07bca4d1892357c1f190c50dc21d7c17386fb0e5602d404f8a9114260fe4448836f06e20c4c555908901ee2f226afd08f1589190e29e86950d2e193c32186611abe3e4285ec3c3116942ee31490c0a16f0bf413b509385fa0e061c08ebe9fe73fcc37c4c49a11e277c04f8a911892424c56290af86e22aaa849cc49149a4314370875f158a424c555507787c641da84dc30b116931261c4909b215e05b446e88e11892293486286fb0e5602d41f180f7062629cc562827907ee4222857d09b2157267c1bb8ac4a1370e24204909b02da293446e88e12156312616f8c4921d222d404b83c3061631bc40550aba18a1b843af80f714e62b141fb889081ef0bcc07b509b813e29344cf80b50232345c6a480491dfe3c240fd509387ea224213bc381084d03de12290c50df61cac05a83e104da09cc10b8083053603dc13b80d110150eb602290b886270eb4189829aa11f1ab41cd9090a1130f8437ec1cd0dfa431283cc119034d41de37087f91c520c747ce5073824242aa834c6610d2d419e1ed81211c51418e1fa84169c7b0f8c37087f91c792f661fe8bd89c7b1dd471e86a486471be43a0832286b7057c2bb835b20e607da82dc2f50806108282cce4b0649413e33085a89f230f8c7c88774a09b008400980c69f9310e421984e48abf012c024833c868b157c1a24f519d4a3d4406442c985e6102c72f82c90492313a7b7c341009e0cfa752c017001a0322704cee903961a1c80c424b8cca416a04fc24b06fe3824125809f048a0bcc18288b504da09cc1138ea484970e541258e091f92027c1798aab149a267c56282e71edd3f2604f83e5212538267e4904d013e0bc4704504d813e100c7e4504b88761242164c0eb059105f60be9088846704fc1198342a07b0a1485050398426084416b501f999a407a81bc4831dd540ae12482d8a0430c14331865f174d3d0e34d8f4282ef05f40bb8028a03f0b6486c8251005130ae34c8c2aa03301240258342a02f154c2428c44813f0e5404f5013897615aa760c57d1c5e3b02808c3d30831403e3828ff3810a06aa7dec20f042a0cfa3dfc64f021a42fa04fca73013e1aa47de82e304f21efc56c4181881206027eac09904e13b1e332856d1fa92e3e19e85c9068116d624284ac813f092c8488c490b6a0fb45398ff3158a29341eb809f07ee09e4763900f0826364c5f28cf30eba09945c78752a01f267c1f6837515561c6c34886970cee14fa761c57d1d8540261f6813f0686012c0f3500180fe062a7fdc3d720f23a32787c4091e1d2f9e1828be69f93027c5624c4998923f2452f4ff3849642443278a731f923fc652682791e0a2b627ecce0f03e93f560a18e129fa72d3c1dd90a29fa309b413a80731ccd0a7e14f902d0e5a152c7e7c75b091d3f2617282e31471327664e829e970304e45c04fbd849629327d9c2790535384e29b8e129f5f389c20c45b5a14a092c53985b515893ea655b8f0587c22c6c7828b929f4b0fec5554fa38afa3872657ccaf21893e4637f901081ef02d407b4f8d8396070429d818e9edf0dd46c946f78dee105a7a9c27f05d60ac26ffcdff01fd3b66776800d1db105ae0b58f649e9712ec28e48bd823638a2447c3eb045a3af23dac3eb045a3d4a125c88f0496100c3da8ac48ab7156c45dc0c101590b2631482d884970e5417c824b07d6223c1dd8221067a0ef4718804905622d1c3278cd90f6a3dbc45d88bd0592273409680c1005201e47c6424b87d6223c1dd8221067a0ef4718804905622d1c3278cd90f6a3dbc45d88bd081a092c16489cd025a3d2a7c6c07d1ec93df67158f6499b30be466c4f798c9e0cfa66cc39519b13dbe1c88f5585ee3afa634c4b90cde197c6344ecfa10e31942d449918d52109a447c9911eaa1ed476788bb117a223a7aac2eb1321223e13f83eb04420ac430480bd111d) (ReplayFast.packedGroup 6 0x1e41f6828b0d0e18c46188975102a405c256428b8c620e5413a8bc30afa01e46188df30cbe0cec1458e5f07960b22145c3ed04ea089c139857d051610248974df38afa30c413a822704e61a4c4ba8d9f9dca07f2683c2e31475314e89e89a385ca0b9c50f497598a6102c86c9138922f2acc2968abe91e73854472c3bb07620cfa145c1fb00fa15f461881d5102a12b42b38483090a0a2c50b48159caa02743fd40bf9b76347469c8dd11b3233e46e98475017d203600f80110191176633284ec8657083c47240798c6201e212ac4f308a901e612a839500f218dc5be407980f219945df8254859f14cc479425584aa0e5403c80d10d5218ec31a849f0d5a19944b78bab101a205407480e300aa09cc13a82cf05a239c472b832b0a3e245c2c387af0dc23f6486189a2865717642758d9f06560cdc1e7481581a225d413a8e711cad1e8e1f28ed084ab01e433282550c7618d43d1425580f21ab458b80e701d615f41ca80d10d5218ec13982751ce20954749851f1cae161c3d786e1227a26a41f1881497570fb45d54be7811206b2527c1d517cd28661ef8a4e80f301e417c8a18910f221c4774a19a28601e24d5cc95083924b61ea81e0894312846fa84691bed239610982b08bb31dc42ec804d018d211e2338d06894311bc23a8df280f318ec03c83970d5a034435484a10c6a127c6a388e5108e032c2b7880d1cae44c41358275125a147c29d89170b0e1ebc3708fd921aa268e4f290cd134524b6074805503961dc4496833b1b3e38ba472c39701d603840738e1d04d609cc13a82271cce23942d08a1891cb09ac1398cd50b42399a423c397026a382484f481593521ccc86289aa902320442968814901f14cc29688f080f31ab406886a9072a351c7c4863b0c6a127c1398275044e08a47748079059e395c632880d12ea092440788e512e214cc4ff480f8b0e1dc43d7853f0ff231a442385a8901b15d46ae85850f5e1fe451d8e99157101e603c849f0942351c35480eb01c23d2c07080eb093e12840688e570bb2203c894880d11ce14cc491480f901e263c01490dd0d693d2e29f868121ae399c2d0802921ba3d2a563c52f158d395e6788d951b36395c8a3c05f16b525be80c8ee891cb35744b788e491e7149c4794d9f980a2ff45778bef0db2302a50cd137038126de25d8d9e935728cc1728a18935326dc4d582e5135126de17382e3136d451659986ff10063a626a3ce71088e37242e38342924b24944a540dd9a8e33c406e8d94827f04fc224514384420e5413a5141939e2ae405b8952a27f276c297896c931f263c4c685291575263e2978521131d44f6494893105c2254a5d1c053174544ee1ff8a5a922f24641d2895291cb23942978916827f0fb409f804d03cd44e61f686a106820cfc1078c94a2670f5c87d4ff587e6054c1514f89841e3e224f7c9ef12153f6617389e90ed2268212ac5eb1dca0952135c20f04d53ee6738834293df23dc599891493c302dc4d0497593c227ba4b7cd5d05ce25bc29989e6901b0b9c1728974866309bc198827290133ee440682e110113ee617382e510c53eb67ec87ac9dbb0c1c7d64d9f860e3fd236bc5950dad157e15982b11dba0f0c2af4d9d9ce23672198c33122653676273833b09c9365e0b481c484d708441354d338dc22cca585c0f301e2338a39bc4950a0a118458580548c3336746cd8d331b3e365c2e885fd00ca11ac30c87371f0117666e28cf91ba637546e88dbb0bb211bc7dc8ae2934b396c0fb42a38aea0a8c0fb432f817202d44d24329865e0ca289bc139025238aa5d1c3eb009a01445d1513193c244c2496c12902723332492c92d05c2249252ec2e314b944d62598eeb092a1452899ce71066613aa62dc3ed03a6285e71b8c5b079d27be4f28a1713dd44c64f289ef05c6244a897c3ed04ea09cc1138e55095a154c37781eea25b0f5c20b512b8c9e3ebe1eb8faf1d8944a617082e721cd35c63fc8e9893c335c44f082e5121535c617082e7121935762ba83f91a07161472d81f88ee3371467c8d991a3a374c6e8802d01ea1dc250bc913215a28024baca170a6625d242ac3ff10e5211e42a8e99108d308685689e4874b15d41fc83a492af158425648b79ae2340c0c98d5c910f14bc4ab44798a66022423c44fb8ae613ea438c0171841203e4438871116e42b44075127a0ce3d145ec504f8cba413a892c3f91425448e1ff8816a24314f409d81ca86470f8c37087f90eea1a940578322a23f05c4128836aa23b04dc0f74ea387fa3a8a5a9c56d16a51c36047870d1d4d43e62b681ec837b192c0de4ebd8b6643e25eec39517b9088e1118ebc86c3030c09981e682130d84084511b9a2a33c40778d32a23306dc0ef464b803e0064076410982120c3e325830ea22f0c041adc3fd06b5445607482d8a2271704333509b82ce426a888c3d706e2420c20ace27082933be2be8ceea0bb199482e510f82e601bc0e449af8ada0fbc06189aea21b1d74808510b861622d2884c3d70d49441e33784b90a2544163378673210d440e7528f7282d738ac0b58028a20312ec08583c70ad519262f48648a17f047485f4ea38e0a1d2c75150ff84f20f64363476d87d21db2751c30106e63a8a87ec3dd0d4d22d61c488b4a1d3003c00f814ca1bf030c0f7429f86020a7a322c6450ccd0d6618083f520c6)) (q (ReplayFast.packedGroup 6 0x1fd479d82c3093a2e123facb69058a127462c41bd84b633c470c81bd047e2f7a0dec25b04ce0aec1e383c106ce34ac21a80450d361a6410786930b9216a421a845f0fea32440de4b6d9c320f041e38c4118c6175c7ae8bbb0b121f0c7298d0506ce31ec1a880931e7e018c6358b6d1a1234ae28581b90fe934260228c6d1a12319c685c5cb089534260008045057239ac28d8b97097a31e419d81b11ddd341670c8c631eba2eec7548ecd1eda31aa678c7c10b122ff2672c69b0d32083c21985cb0b51334616084ab16fd32562ea85d71895314e5818cb098632c0c6604bf797be2f8c79d8b60979f31346368f3b16f52f0e6568c9b08d22c225d1c5b10b5e32925c0c2951d4d2c2e3569098955b0fa40f345578bae155a520c3e71dc126de1fc85751d051f8e3af87650dc21fe43c3815182a23e72091c1551d360dcc807403d832a040401e81228e1b0a54386474d8e9a3cfa2edc2c50bb609043f18fc4931f00b47ba498d8bc23b2a4c5c295043525d6290883c92b3380c6fe495787d243e24aace4f0b01253e0aa83fd0545250e5a58f45102d2416214858691ef420c32c908a91e70e3c7e948e385de32623eac0310fa9221e1c3909a90ab0e4c5c04847825638ca38dc3ed0e3516f601d85bc8c57038c81e43c98c562f3a1dbc3c9017a18241db82b48e2f01ac38b4815902a2ab4297898a902b14cc296898c8eef19dc28945b587ee0fd452d455f89520cf2276c3e10d450cae1ef81e0860f17a433c42c9872e34aa094c129136d0a262ba8573142108be31d80798c6201e20c7c60f12c5037626c8340817f035c42a40a78aea246203cc0bf0d0e1a3406e83ed1f7a402458b818f00f214fc2bc8c691862029c0f68553185e0b7422f913921420a2416440a780f2063c05f80dd162e14fc63486350d0e1a341f68fbd20121a04053853f0af230c463483ed1f7a1ddc060822f102a44e41418f8b00fa17ba053c57918620fb480b80c9095a029c22f8c6505932f0c2d4422d99e211d46ca40dd81ba1ab40c780bf0d021a34343851f00f21aa431a85870f5a1ebc70786e10abe0c1418384ed07d60cac164822d068216d42bc853718623a7440a8f8a8b6b04341f585b5056a02bc0ee88e3120a23fc47b881187f2205a2dac3bd1e5e403403e8ef889db161c3dc87670f5e1fe437087ad1c1e23d448489ef09da44cc6fd81951bf90c1e05f868d00f20c1a2afc0bf0a3e0374356818f0d52161c3d68e0f0f5e18d4340868d0d0e01e440885790a6e30c42da8619108e0fac19582c9045e0ad4116855f07863e2c74e8340908f161c3d787f90dc21eb470788f5121227bc27683d710c222f44a045b58af230c482680cb2032031c164822f0abe16d2408c7f90dc20c1c484881111ea27bc276886107f2205c4a148118dc21dd405783eb056a0f0c495418f817e14ec34686870d5a147c06e80790d52063c1828b4f0b0e1eb43d78e0f0dc21fe44238b7d1021211e1828b4f060f18645be80ca831f211c7128135169e30bc0e0830700fe063a423c5870f5e1fe437087ad1c1e2df40658619102327bc48484ed1bf637f40a9810d03811dfe4958775078638323b8c3f91d5d13b64a58e9912410f1606b8cd086631da44d940bf817e0be41ca8b7d017d05162bc8514817f1ab40a28395039604d40658e1f1a8e18d4318863b025204e40e480790d52186405f88110ade1dc4198857902e630c43bf4331839604d40658619039213b470f83c51022072c09a8129027204340148331019640f487383f718a625d23b8c43500fe221c014805521420f2c73b45598ab2255a24dc9a50b0912562f685a886632534290894e859f15d4864428b8f5e16120a2c631072a01e41458665162e3a4c31d86350196126c30c82cf096619dc0a28c2f1b3a09d20a2c619059e12cc21a84951eda0b7476e8f8906623b9c81e81450051126e58b80cb17f22fdc42387711ce2126c24a84d506850a2e356839500f218ec31a8d47108e203c14580cb0c33446c5858ce501ea342a145cd47108e203c1f69017051612b42bc898f0c320b9c477c9790c0f14cc520428b87da405c21a888718d20b7422f828b1f1209d45e182270b52181c064428b910e117c21a83ed03ce3e245e1828b1929221e3fd8272908f33e469c8dd11b32374c6dd80f308ea25543078922859f0b3c477852912b1203e40788868c0f0a243034815894214fc196855e8cbf39e42f940dd81ba0be41ca8b7d01b9157e634845f05050cb6331832c89432e8c224432d845e1732141c5a905063b3a164c3eb0abd04c62508130849f0f5474141319a0a211c68440dd8c62093c06e857d00f2199429b868d065a12b4164863b02623d94276c07d04e50cb6127868d01ba14dc3fd863b04e50b262b085531f7213b2127c63101ba19942be8079072a3a4c12784ad0ac2154c6ce88f2851716a414490a084d715842a984e8826304f40988e211ec9037631a863b01b9093e7b681fc81bb0e542be807904ea089c14580dd0d0e38547b283bb07620d040da8e9c81bb0a2c1ca8275044e2f0c139826b0d5a15f403c90150c62032c6188201102a12b42b08483090a0b2432f867b06760cb42d48513049e00a408581650ee20374629898e859315f4164497587ae1064741875f0ae61b846fe89dc8593367c349428b872a09d411382730afa) (ReplayFast.packedGroup 6 0x6641bc82ad06222b9c623402b80d62c2457b8aeb1e4238643e0871d0e760d442eb806b0be6162c2d885af0cda2c0458a84f7202a136458340038cea0f1c1e0836500d61a64001802b16122bdc5758b190bae3d742f48e1919ca19e43e08b010a123a7c583402b886a1a6c2b38699079a15742aa820f005631445dc8c5f00b606642f4864919ca19e42e48c470a1231741568c4d037a1b2a015c05d0056173c2f48cd717ae3d740cc871f1c321b3c3e082ad194e25fc23b9015198e136c26c8bf6855b11d480e402b80ba10d434d8699041e33942d485ab0b9200ac15683350cf214241a34335866a2f5a1a3c5d700ba0cd42fb8bc117aa2f1c0de87c2855b00ac34c8bcb19ae326c66981990cf200cc04785090d9632fc0dece53164d00ae34c802b19ae326c33c84730a1232fa015c69908ee11d46538c970a1219e2001c3c707820d9403586990056339400185db055a2f0c0de8679192a13c41a3846f08ea324a1a3c06b0dd22c12001cceb068e000c5848af71fbe2c02001c34700061b221a3c69917962f5c5e28bc1192a19e4278845b1e5a2bea001c34f0332000c3cb8f5d1959000e34c871d0e3e0d1c3678003011e13c40198679194d1b266288bb91896311c0cc85b1206500ae0358ceb0b9e00ac6288af71772312c62f846f14ae1b243678ea90f92137c7d58c4d0cfa317252bc19908de00140478b2d006640c4623402b8b9e01ac67586750056178c66b8b1917ae32e42378f5d03321c7c70c86cf0f8225fe002808f1f562d540178ce105521b545d8402b80d633ac33a85ef00560d3c5758bcb178a11bc7c9897e8dd301ac5848aeb08ce1ba45808b0f15d100ae2e78f871c321f04015806b195a32d474b8b0508ea11dc6498ca900a63c1c340867d1962295665d869d196d00ae2e78f871c321f0438f86cf0e3a1d442ca806b12fe0be40158a5516122bec2f98b010b5a014c7838b0c94ab01ac0cc846f06f22f0c1888ae6805701ac2c48b0903320de40478311005608d24bfcaeb17962f442378e96900b32fc2378b068ceb01ac13945db963232e42348ca6855b2bdc6258469188d06f60de8b07195211a464b41bd837a2c042368c92837b11942398b0480d71a6c2b383cd0aba1554107825b04ca099c0de8bfd055a19d4035897f086a17a43248ce50b8a127424f85db16de318c6218c8518fe018c5b545db8bb631346368bc7198633042eb8f5d058620122edc4711782311c6338c9f1946019c2fe849f0bb62dca4bfc06b008a342c27447f5990a11ac641406b9d12295c67290151e46136c0358c8318962e145e2406b9d12295c26d8f2314aa0ee41e383410bc632541e086810a7a10842f987c11c3201ac6318c4319161fd43d4406b80d631045dc8b9518ba31840ca831d082225fa035c06b0f2e2eec3d48bd094af325452b84671782311c63f8f5d1c321f0433e8b5d974617ca52bcc9516b919d61568bfd037a099c12d8a57192a19d46688b5d9906312c5e28c9316ba3d72668c46717dd2fde5d88b3719c12e1665b8b371741295e12d8267055a09942ae856300ea2e1428b8f1d07960f0416b855d0ac6145c1e3836517f22f8c5f48c1117662f7c602835109ee0b0c52b4b0f8b962c3a5c2c075086a0ab45fe826504b601141e58567078e158c1078f63021600a424f80ad206230445fb8bef0ba62d7670c85b11e350ab602290070cea06f41568f6d086a2ff4133826504b61a6c34c820f0d2617242d485cf0bca2d742388bee96bb31346368c85198e330c64b8351058616c43e5823e8ceb011468542ad84ca096c13381bd17fa0ab433a8ce50aba158c5ae8b6d8ce6144a33acbef08ce2fca156c045055a401c64a84e917e611ac6268c85198e30c403580930b5a1f2a156cb5d09d20ab467244e989d2119c2358c9689d332a42388c92855b01141e583b90aaa158c2ca8b6d195211c433a8c93055a40545818f5b09d20ad4332823496db11ac5fc4b5d808a401a52ac5ad0b5e2e8c11ecb0319b506f60de8a55047a32b252ac1bd19e2096c7dd8c50847b06f46788e1904ce321c12d8c5104ca31c452a8bcb0d32127c5bf82c100c61ae411e80930b9e0d246ce8cd694ab019c3cb834f0f5232b411e8cd1199d06f66788ea91c32099c132825b07820f1c5b681bd06ca2e142eb8f3b14aa2d7403390030f522dbc6458c8509be12ac6414b5d8d3215742b18bbd16ba34145eb849f178a145403586790f52178c5e84d05978e0d4479b8d0894ab3cec2eb8a55177a2d746828bd706a23cfc684c23f178a0b0c2558bd09a0b3a247668bc494ab175c8018f21191e3a247668c82837b096c2c487c31ca606f42e785d714aa32520dec25b04ca099c6788b6d1c321a640de8b851e763e1c1a48d051a12367e2f48d9d8a2219e2684cea91c321ea47c383490d32342433c85e31d9a32d2684c4f108b62fca682ccf11c321ea41338d0516de322c2558fbb190534166788e190f523aa40498b8719be12ac63dcecd19712e1612d8bde94ab0f1c1e0825b04ce3db41b38435008a1a6c34c85550ac6083c67285a9188e17241148c5d16422e5415681b1020a142c7e141bd837a3db412d8a54837b096c0de8a5597e601ac5ef47f5990601ac62141bd84b6099c0de8bdf17d20d4460841bd878e0f0412d826706ce09946788b6d1c320f2c0de82d514aa))) (q (q (ReplayFast.packedGroup 6 0xc34580051c321f045fe802b8bae2d72002c05d17fa000c131802b08ea11bc1ca808b000a319a045c7a9000a324c029c49d19450016573805307960ee4002402b97fa000c045802b01de1f92015c0330055022e5fe8e71011603bc0498c0a81df0174001826317fa39c45f187c10f523cec6518b7309563eec649409397fa39c404587c31ca62e8c2eb820908563d1c5cf800304c62ff47388be301161f2436780330f86394c02e843f131e1b6c15e87a90c1611f47e7860281172e8c817402b8b621a6419985c90cce12f42208e47205d00168188f070569000e5fe8be9000601ac002802b15ee2c047788b050116018c24f8ae4811701ac7788b050bae1a6404587c11c32024c7c38b190692367a045c5b10bae17ca015c02b005b11bc2c4846f00be3e4a015c00500d609cc5f480030056311c2eb802d1da638643e08e810c72327a016cc931eda329a015c4751f6e000c5f4802b01de11d42d8802d0d9e1f248178124805b000c5f4802b01de11d4045802d036a31745908b94836b11d42d8869900ba090c1568349033e0d145d0850d060d022e2d8803308ea3d1c25e800317d200ac077820f009e0414092805d0116090c1568349032205341148bf30d36159c1e6855d0aaa10d480086490a16331a092cc4b1eda317a077c4750b620f041e386690ba60d9c2fb87c30f82394c70c8ed31896317403f8b27164231345ca850b020a06d40c5402b88ea16c4019869b0d32172407785d30bee1f0c3e087c91ca638643678f471da612f4333822704420cec30b8b9518aa067c015808f165a01647748b6881df172423a85b10d36159c34c83cd0aba155410780ef086a16a432485cf0bee1f0c3e48e530d9e3d1c01684bd0676199a077c4750b6200cc6258cb9205e1f24367808b0cfa32a2016cc5f176201740cf82ac800b2fa40358273000a06f4077833500060b4c082846f024a0aac01683470b5e33147d88720868f00b4237902f0fe21f240c881a50d9e1c5c7c1807716f50cd616984e320290aae0358273055633942d685af16a2336c15486d685572fa40358273000a06f407782d3024a11bc77a412588de33946268125005a2cb41548ae70daa31743db87c11d523d2462f85e318b23d344b78b68824b31340d281250fe20aac2d786d518b90b4e237805f05a631345ca8fb11efd0b4e1a2846f19ca014c1a3802f066a2e941548f371dd22ec45ac85e305a62eb21a2c1a5033e2e92092cc4d18aa06942d687f081df00140de846f00be172c5f4869901de049462e84d90cce0cec1a28b94824b33942e786b11f5503be0358273024a19f4077434788de3ce219ac02d005e2c7a092c005037a11bc02f8ce50b9e2fa419a8347024a33821a3c5cb0d321364333833b17620d16017819f1e32162219ac46f1e6506f6002806b04e62bdc19a81bc81df0ee41e3901509b603ba0dec06b0bf22c1a002c5cb086601ac1398be90d36159c1e6855d0aaa083c0028af7160a192458c8351037a0cd4583869319ca173c03582f90c6e2b9c36a8b0d06222ba474081a320521f1a19ac3b9078e0cd20dec55d0b96083c21985550d36159c1e686490d221a5406ec4d920290016672806b04e6001406e8cb105561b5a06ec00517d201ac13985cb08661a6c2b383cd0aba1554107864901ba06f431b8694837b31546f48cc100ba11dc3f940dd8aba172c10784330aaa1a6c2b383cd0c920ee41e38b0f202a13641a28ae70556315406e8de8800b2fa4035827307720f1c0de8005066b2c3c80a84d901df0d1417c8ae6800b33942f2855d0b96083c21985550d36159c1e686490b5a173c00280ef17bd00162d68ce50b9e317c66f8cc700ba11dc0d28f310aae1f2416386cf170e2d0c0028bb1068e2d520dec5ad17d201ac1398ce50b9e312c0778cb90bc632d40de87c10f9238643678b3f16ee0cd46548477034a2d0c0028ba1167a0d1e15480a5089d0cd633e868114a906f667285cf1d0103be3e58ed281bb2ea43d58cda811711dc390400380d61a641e083c706ca19d40018afd1886321c5de805d0bae022c64780dd01de31fc79287c9037a1b3c64182ad0bd2066c33c8509190906f62eb805d0f821f2470c8ea90d9e3cfc22d8159055903be0358afd190e037402e869b0ace0f342ae8555041e10cc2e5864919063e4c0358afd190e03742eb81bd191a03bc1558f31191106f62eb8faa81df157410784330aaa1a6c2b383cd0b96192464186d5173600bc398867d1909037623a846f18fe320c2f48ce4811701ac0018afd188601745de8c8707720f1c790871f1c321b3c3e0808b01de11dc23a8c8518fe2c3c57380dd202903be30f8c8d0daa2e6c0178f2a811719d40018c8718862ef47908e190f82175c1558e81191100ae01685ad0d99000e33a806b0d361a6410780030cd200ac0de8c511796017476981990e321c7c3678347193610ac019808f01162f0c21a87cd062203bc1a78225066a16a21a7c5df041242e411a8cd30b56171431f8ccb0f7a17f424e8cce81df012c5a280ef093e2dfa1a3cc511da61c7c36781990cd2339419a8ae706221f3219acc5100ba0aa45a2802d011603bc5bf849f094617ba0dec6750006174c01582f9037a16242f984750b160cd41a88ed30e3a1cec33543359ce2311a0dec7c10f8e1f2470c87510d9e3b4c5dc805b06a6) (ReplayFast.packedGroup 6 0x200440187870ece18dc2c28571066a03dc4594143803a231400e882310561c841eb858b1e16217c2c387ad0f721e6c3b3844f0c6e106c20c889b11660dbc1bb83f3115a050c182824511ae22d40c08e9102a6236c33484fe8b171e5c17282e7113621fc87588b3086f241431b4435905614bc46b43999f7e1eba178c3d106ee105a163c01d118903b61f382f71c71009e6c78ded058e34fa011c3e71c8900767aa8d5f0e420bc41cc86ad002a008c064802707d21e5c21a801d086e232424d853f0af212b439e80ec804f0fa401380150c06053455643998ada0fa40118c4485e3162c17885a10b32005401180c9213e08d41cc82fd07063f4239dc3990d5242422c5c2fd05e20e64470881b07e610144c8873b0eee162c01c849b106a147c06b887290370e6476d89910b16126c17883990b3200541d983e5046a109c2d0868104ea3f440dc836885e30e641788ebe87070fa41c1475187961d423cbc79711c1201e257811d11ed1fce35682bc8fe31ab452047e987d21f9620287cd85fa3b6a3dbcc2510211e5e3188797086623223d5c8ad2106235a3d1c5e316951e5e3b786330c623b8a3bbc039100d1dbe35588c48ed70fdc20c475180060ac239dc039105d1cc61ef829703c11c8601c88428e3f0fa4722471d8ada3f2238cc8111c2243ea38bc38921611c361ea89b68bf30f5c4db4433886617e46e146ff807220d2374c7810f651b6e29486cb10211b5e3558ec4871b10a420b414382860e32368ce0f17b1048e08e81228d9b16047278b4a8d97396c2c046c987fe250a28dc6650a7a2f4a21cc435087214ec2bd851a8d63419c266d06d099917667218803074e2ffa210c53d0b710e3621984390ada176207ac38d08420eec07a46759b7233d42378dbc8cdb11a467d46499c4e420a31bc3d71e01180e20290968bf310d46e784671bc917a61ca8c768bc7393c2c345df9bae36ac18d8d7c8bb71ebc2ddc7f9210516e624d88c88b1700e441d455790be035c44d451b82de1452260c38f0f45126e260851b086a126c2388dc68a3710cc232846b1b7913de2ea85f289c7153c20e44c19ba210cc26084671b75130e2e88e80898310d46e2449b886a10cc6dc444388da110a24ac46519e9110e2398db8867714ec78643338aea0ff424d40f7886a10e43bb4039886600e421a8db9119236f423583330b0e1ebc37088fb08de33d46dd80f70ff225dc7ce864f067606fc6d381b91ac62cdc6c4831d021a097c12d8d9506460d0c14b886a8677007400a809886670cec01c8433086a36e44648dbd08d636ec2378cf503b60c4485588d308860ccc6a54443804e00540dd81468667046429e882681ef00e421984351b7223246de846b1b7611bc67a801d002a1dd437086ff0f5e200c7b180990b0e3e746a581bf06760c746d340399192007424a846908ca119c6e88cfb098236b401c80af0eea3d8c37086ff1aa21ebc40185871f3a0c7419d40399192125423384651ba211a467d84c11b5a379400e80151a3e00e42618f63200e02646a88d690322040419987af0b0e03dc40d4333866641dc3b787f906663e742dd84428987122431a8ddc8983007400a81bf0131125646484351b8e373c23a8cf708e2371421a86810d1a1a1c6e68da91b9618fc2d881db086a12546bd825b1b1610d400e80151ec6401c6a68b371ac9125621a8027002a00fc18d861d0e221fa47b4865b1f82353207bc1db01ed0d461a8876888fb0f94585444f90463054462444181a207d2212c5430b090d4605b903e869f1e04246434787ca10921a2c3350b050cee40d809f11490cd62b988da86671b843fc88fb098e3e72183c4c1098632f2169c5b90e190af61f4873c8557366467c80f31a7108ae1f48a22837b06f46b284f71b9906f627a84f31ad506d62dc8b80833314f42754149807e1102092c4df177903d633283408123017c7c0408d8f823aa42ea8ae2805f017c017819f011d022e5f9846f15dd01ae2ae8567095900163e58f3a80070f2c1e083c700d6000c12b8259000a06d42f687fb19ca02340488b0908e6022c65f40918ff617b41e583c1078e11d4238808b160d02363fd85ed07960f041e38b01193611dc64b808b9cd239b42848148800b06d409280050006096412b820f0bda03bc2e48225045602340488bfd01ea022c2c487c90d9e2ecc0adc05b03320ab207acc631776016c0cc85891ee20ab2048cbfd0066024407a80f31cda302c2c487c31ca62c9c5a08ee916f5024663c8e6d0b1231b43b587c2811b083c00180ef045208ac2e485ed024a0234002825904ae15542b181bd18e2318c0ad8e6d09ca02420dec20f000603bc114822b044a17242f68125011a001412c81bd17fa056c045cbbd00b6022c7bb849d1915089e24e8cdc82b716243e486cf02b62eca0dec5550ac639b427280910066321c6698cbf037a1b4428d4091806602446468c851f6e146a048c1bd1f6202420dec1911dde0d12092cbef011b0234001820f024906d60468bf2824b172c5f980ef8d361a6421a8494811b01ac0468aee81271434015408d805a2ff2045c0330f921b3c04680f501e62cd47748b6e80571a642f583630cf1000e5ef8003000b01ac5774003800a38643e087191ca62ff4001808b1ce200ac34c83330b92199c25e80930b6211d47a34093992e11dc3f2408b9ce2)) (q (ReplayFast.packedGroup 6 0x49211ec5b31c9a08f42748715196e10d401f85b30d32394c7378149165e061c10f84bd0622199c2e0860f196113a62d98699160a2c542df8f0306221f0c7298e6f02922cbc0c384bd0cce17043078b0c847b08f45f944358f861f8433d8cb8847b1afc72685b30d3217542df8f0306221f0c3e08e531d52052426f84bd086a2ebc33d866704be170411e44359766089e08281b100861aca040c4ff182e18ec0298bfd0002305c0408c6318fe18c464585d10c6a10d464440818002000c13a8bfd068a084407785ab00a62fbc01f8ffd17fa014c1a2821101de02045f787fb0bda305c1888c0b0d7e170400a869b0aba158c33d904f0a2e089c11e80431ddd08f65d48b971762174c21a42278ac6157428b81b1171902067268bee80a70d141088bfd0002305c00180530c9e020427480ef0c6a1732040cc1700022ff41a2823d00a6193c00183c707720cfc2d78211010230b424d822701de170c660855704be31b42b28295144d155e0018c2d160e12740188cc30c3a10ce2e88e731d01089e65485d51fca32a44028003185a086c38e86888103014c32780030b5e11dc23580811852155c5828b03196218c465a85d11d021f0c737821b052a097c635408188ee10cc04087fb0bda000c1e383cb078212741138b108867084407785c301021fec2f6847700060f1c1e583c108662c34113c04704be39a411344338ba211dc2fe8719093e2b9474087c10fb23f1431d8af8847b000c1e583c1078e32143fa85a108e201d42f687fb04be31fc7348047044f1bfc7e840538422014c64287f5191a11c407785c718fd014e21985f7042218fc235847100a61c84113823d01de314c274423d8b8e170464f4227847a3292029c47108d608443bb80ef00a6171c1134777802a1a6c34c84e9196e32d42e38ec88e4318fc23580030ba21c842748cb7185212a45d08e810edf39cc7504721886617dc38cc25f0bfa174424f8e810f821f645f18fc516c11bfe44680988c7f10cc2fb8211000630b466285b30c7e13a464b80ef093a00fc24f85c119862dec66085d10bfa1bfc3ed8e6f17021a2237fcfc50d13097c636463f802a000c61685b304221a6c34c85c7095216a45d285cf1fcd10ce108847708de11d46628ca90866325a2fbc211160e2c542358471160a10cc58045a1990a11dc57e4345982e18ec00083448b170dc48314557893611ac227449b990a0c6c662443988722fa2227ccb70636320a21cc31b18150b5e00182d7184630e418e8b9085af3adc18d832117350a5e0018297183e2cc414c8c748413275454290ab159906de0018c3b06322ec2000cbfd093617dc16f80030002020c1374001893617dc60b8439089e00042d0849d0ae1000600186890d061a342db844f0b4200045aa8c5f0b1630ea000c49d0b6e0b7c1e583c105ae000c2e985f30f8600047378719183500062e983cb05be0ee400182af00ea16dc24e87c30f8239bc70c8f3b1e42155c14b81b70412408c7538b4d00021ea2104c209000630dc61c82c30bfa18fc43287bc8aaf000c5818557200a127c5b245a180ea0e7c7b945578ace15742aa8563103211c459c41b780062f3461981b720463dcc5a444398bee126c16f8c170b421bfc344868d0b6e155c2748c950006011c21c8c29189617cc3e187c11cde38648118f3b167a3ba45bb443989d2011c64a82df0006159c2ae85550ac611ac6168c4d0be61f0c3e08e6f1c32408c5958bcf10320aec03784388e3b000c61682950e391bfe2b286fe8e3b30c427445a18bee126c60b86890d061a342db85a10f823aa438e8c7b18bd1c7622780030b421f0c3e08e6f1c321c746148c4b20463cec7908b3d16ee2f14020806f036e026238ecea90e3a3eec626471d800613cc79a898d00ae0e7c60d8f730e33408c596449b8bee0b7c60b80030d06098424d871915e62c6458285b30ba6155c3468f03160e1f042798ea91d591c6660b85f705be126c38c871c89370f2c1e08e6909351c7660b86830d1a000c5ed8c1117e62fe42d98f491e5a1f822abc55716091c6623b846f0d1a32a22abc46b0aad1bfe34684e88bef2f8c31d8c168b730c5c87f875e8b6f000c2d985af1871168681785f70ba6317a2cccd710ebd162e81185d71fc915c60018bdb180a2ff480d8b24887315741e08438852f000c2b88297186515c614a82931691126e04085ed0935159600183cb07720abc7ca87508aaf1a3458344ff80062f6a24dc3891ccd113e16f800304dd10e604c91191dd910d62db803f052a3fba14bc297165110ce2e380ee884303c407b43c38b6615921a2c00304d901c60218071066b06c404c42e987621072163c3d5059e0782127c3770e31077608d81dc83b3117c7c5414387860ed419e40f785260ba202ac01503b2015201cc37d1ff100761739010802b238400e876f0072005442f88c9093614ec46d851f11c20b1c1fc82a302be22cc1c583a501a2054c41185570bf20b7c5e44015802a108401c407986061d4a00ac8e10afa00e470e82010872005419a82c70b6a00743b787770dfe210c172824e802b16e428f803911c210e400e876f068a1ebc3fc88c908661a3434387ab0c76238401c80151c4a2d3c2a783bb03be401c03c4039803a00e43b788e08073238401c88430286147c07b871d086a050a07bc64f10560b1c0a1851f0dae) (ReplayFast.packedGroup 6 0xcd22d2c0210aaa0ee462242c1871200dc00982130036085410780211a4a30246d98c0b1b0203142d2845b0c2e368416083cf03c6354c18c886905ce227a160c2111b1a10242038643058234f230bc0130712006c108821506920bcc35887df0c2d1ac61088d8d041e36043218d3d00c637842d985d71f4e17ca344c84b01ae2202160c809058222122d2c1d30d1100de01b80b9119d00de1c485a50d42218c01b8409108a190c06b8d34806f08442d28d87041e35dc10a834906ce0d9401b870b1c323cfc7b68da8806f00dc3c68dac8d430bcc43b45a58b4a21ea30bc0991f1116962d2836f0422004c00d820f1fa916962d280b5107d16962d280af1ec2427c05c88a30cb2232a2d2c0af213e166c2d38f610cce16941078d810532185c6f3468988020fa471b463f86e2445a30fc0b9016e26ca0a7c2db029e0b5230ec09f12b51816001869b0d3209b443b824900ad17f616d903903fd17de00b800d018d174e7f988fa8a8f246c0fb451b8a3639c4164437d860a0df41a041dd8236077421e86fb0df21e043c9848d0a8e132a2e0c3f905ca31f41e245b78a4e161a2d5c1570a520a8a2d4c3f90b431aac2cfc60f09fd16766b887ae8ae315f42b2ce151a6e061a2afc4bb02f2145a2aec01f0032116a2abc0b5193a431227fc3d720ea1062195c3d5016a1c9c19544f584fe030407190a089e70e5c0e244e9821a1b8447d41af835e1bc420b44cd9c1e37ea22cc11b09990d3609086b0809302940248014860738541d881ec827716741bf83050b3e165409d416380b21162081c103069a0c0c3738162801723ec005877489bf12bc2b984fc893715d44d28580802b005470b422b802a08aa24ac0151355116e00a9138850700541414455802a1a82227c015226d110e00a91208873005450b4435802a316a1e6c015209d05de00a817682d700540b543c7802a33521b4c01522090d8e00a8f7c868b005480f42d7802a4082165c01517110a5e00a8c34852b00546484255802a3b0a11ec0151999086e00a8e2a83ff005463741c1802a313a0dbc0151c59061e00a8a22829f00543024149802a421a09dc015174d049600a8b7481df00545da4093802a2e72048c01521b9022e00a813a80d7005472c4065802a3b5202bc0150b5100a600a802880a7175c02e85b30062014c7c38057011e0dcc7f1902e80af16cc77b40538bae16cc7c7402b8886125467b4001800200ac60b80030c7609b2015c0010006015c13a805700a603bc000802b00ca0f341e08073012606e4045809103fe01aa049c07300ae014c0458f73012315c45f1408b8c62305a02bc25f0002015c0298c1717fa00ac032868705ae0244049808a8123000c1e383b9067a07045d9898115de064c5c6408b8006022c6418c29196e32e45d0876f0c3d022e2db80031e061f0c3e08e6f1d5202445798afd1d422ba202bcc17000200ac00183b9078e097c02b8687067d015e60b800117fa00ac07780570d0e01940018bf317b62fbc21c85be80af01941e083c700a2136c226859500ae3a3c00c81051cce1a041b44057800606445f98bdb0dca2bba029c00117fa00ac032805304be022a029c003000200ac60b868700a6305c5fe802b0d0e16dc34086310c6a015c2f987c31cde000c5f18bdb13163002077c001005601942b3855d01de0b3416540ef802a305c0008bfd0056091c34c869b042209242d486810c52015c1e583c105b6000c13a86870b6e0ee42aa8f6305ae107431a85f30b9a3d4c3e180471cde3bfc14b821b17b50206023844880cb0f1c3fd8509078217b473683691caa0f2c1e082f31cd1015e2e985d119bd014e21c8bda805700040408345042200ac07785c700060f1c1dc833f00a62a1410880ef0b8e10e427f402b802a04940408053068a08445fe800100061a6c2b386990aba15542b181491ed617540158187062206dc2f585a90f4e16ac16b8f0300a21f0475484df029e116c5db8af300ae01947728363020a06c45b28c6f1cc506de2b18567000615742aa8f6b0056308c34c86930b8e12a43338b91097a068c3bd8534830f0d1409281490ac6159c001855d0aaa3dac01580010102014c1dc83c7030e19a42898a810abe1a4a0c3c015068a04940a485630ace000c2ae85551ed600ac5fe805304221a6c34c8c3b0bd616a42d584548057000c27884f309ea30ec0158bb682930004040805300060ee41e3814909520cf4542801517fa16cc000834500a61a6434d8211010205242e385a9095217ac092818704aa320c18c8ba0830f06dc647414980022ff42d98345024a02040298149089e0b5c2ea8f0300a21f043e48ea90d9e137c5f4831b0faa2f5458a807d0669052600183c70772000419f8053150904960408053068a2ff400080030ace15742aa8563185a32142d9812519523c0c3e18e6f1d422e942548cc50936187410d8031006e2c1c40c825f1f2a31b414a8cc0824b000c61680010102014c1a2821107720f1c07785c7067e126c542408180a60d141088bfd0002020464b814901de3ed40018c2d007e16cc7298e6f165e061c10f8125093505260018c2d0b661a6465485bf1e060c4424d87c31ca639bc0a48b2f030e12f433381258b82183c660408180a60d145fe8001182e020427f8bef047a320c2ea85b30e2a3c0c15c8afd0f861f045cd82271d52))))) (q (q (q (ReplayFast.packedGroup 6 0x33210ec0f31b46378c21980f31b46017c6aa84211b06087414c8cfd0986013469384f71be216f438587130d9e3e0c69f8fbb0f5113de3458052898710846c18de3043a16cc6aa84c31be239ec2de44c380a6171c26c844c853303cc1348da2843b10846c180f31b4608741348cfc843b378c11b805d08de373414c804d093a349c10e870b1c32130c120421d80a635542de821d1be217d46f4429980a6303c6088f071bd213dc14682991a4e3d6c2ca90271d4a1bbc26b850508c513de6f18d55007608dc3c6870b1c32090424e84c3893e009a210c0f304c6368a029c0f31b46014c6da84c31bc603cc6d180531b6a10cc6ec842119fa11dc6aa85b309ee3dec6c744f781e6368c029825d1b6910ce2eb805f84ba363a029c05f1b9a378c6ec842119fa11dc0798da31aaa10cc6c180531fd616946c785d1069237b41668e548867378c6ec842119fa11dc0798da31aaa095c6c78fb11685017e6aa8dd9084233f46f1847700be10cc6da8f85005d10ce6f18d551bb2108467e80f31b4610cc261c2631b0510ce0d086e4884337642108d83086603cc6d18de31aaa097c1348d8f1fda36d2219c0f31b46378c6aa846b1b9a2c0c24e8de91bda09a46da84331d41108607982651b4506c624f8d3e81e703cc7388d8281e703cc69f8de31aaa00ec0d884210f8639bc811878d1a4e0a340268ee8884333f46f187a908de15a20d8cde3036239bc3e18b03084213dc6e644219bd2378c25584c28363408c3c68fdb1a4d03ce7388d83000a363c6f18d55007606c415d82c51bda10846f481b51cde1f0c3d58cfd01e6186a3d5cd550076378c1308f271b6a0d2427b8dcd0f563e6c6b58df1032a40ea27bc5b309ed1eae6da8de31aaa2bd42d28dd88c37378c7388d831aaa00ec0da87130d9e00146c781630c3620cc23b8d6b1b9a179e57a8dd8884339c46c180051b1e378c6aa803b03620b146f685e705760b7c2e18f951a4e03c481187130d9e112c00680471cce33f413a861b06ba35aa0d8c4211a4e3e540d88de91b9a06d473787c3093a130e2618dec836317542d98f951bd23f940da406f83623552002cde30bae16cc03780051a7d01be03787a9893e373235cc7eb0bc117de6938f951bd1178624e8dec80df378c50a8de30bc20b7c10b823708de119c2358cfd1b8237642fb8047077e408c037870b1a7e386435c45f79bc60b7c10b82371a4e2854237846708d633f46e08dd900820efc2fb8ea5204e15b41f784db08391e9e79d8d3e8f2f127c16c477b9aaa089c3e147798342066c6aa80491ad51dde1778e348b7316e45a5476f821a2564400475187aa38ea3a6c3d50eba1d7c70786e11bf6065c71447278ff23b121acc3d106b10d16203834485af0dfc16b44df8a42137a127c3d1049d180e1f286028e4301744c7471d8aea2dc22afc57b0abd1576008855c83830ef40e0471987721d4238ac1d51d810d661b88358868b40e41a246ff90e23d4216bc40705ad128673e84a0892b0fb424a428385960a0a1d1c3d121c10c4e1d183128def0f845c941b786fe06da09fcb17027d0ca600183288de30e5c82e43cb871639fa12ac21504a907061e581c0803b0fe400e438d871a160a373c39f03091aee03387a91bda3c846ef46b387f242045ec46a1906e02d4436468987b61cca333c3f7112d194e68e8d1908e2347a321c52105450c861f18e7506423eba2efc1190ba5164e32b86530b2516e637087af102513a61ea84191f5e193c3af84e90685169e1b885a387ae300c351459b872e1a521d3c219074e439221ac30121c904c60988876878b14bc2c1436790de20941ba886c86cb15d41e243399c9e1dd2098c2110026006c107839f066900ae0158130866b026413742c18602392a10cd0831c4e0bc2102c0891df9034e1ed86f6806f0844009801b042a083c1c482c10c9e0ce40698365006e0cd41a14037806e22a2069c0370582193c1c4820f11ca22a201bc01b0712084410a8339002602643ef82c1006e401c0ba86a1041e193c2ef864306ce034c06b885310b2149c42d40d39112224c2938894806f0e2410882150672004c00d80990fbe0b0401b85a3040a083c77d864306ce10d406b80d310c613bc23188930b360c6c10c8d871ac236a40ae86ba8b37004c10780210b3510d610783890582084410a8efb06ca10041f9803700260084422884f109210d418d859b8192344221acd7717ca16e444843679a6a0c6c697433987123e22160c3890422083c1388349006e0e2416083390762168c2cd82110026006c2d3802101321a241b381c509de12a423184350d66031409a86668d67344c68b8d1d1a36343c68f8d1908e21de21b3c013003602640c88349006e0e2419c8409080e0ec42d18215041e06c40ba833d08c60d9c3588d171a1a346c68883190e991ac6009802101910d9e3218211041e361c6ba8d3106ce3512344c211002619f4803836a886b0844009801b004202640f581b1018a343c6898d1d1a32019c5b18d1e86cf0c64344433985820e2401b82110026084c10a802106920d9c1b28435018a2c945918339079d185e1738d148673345c1078d11002619f468e8f891a3e1694686833903623c222d2c3191d42068c745443584220e2410a83650b36004c109801b0b4e00847c485a5086a199c2b68617019207a230bc0130036) (q (ReplayFast.packedGroup 6 0xc041b981a680bf251c1ba83591b4e345c6d784891269016e47688eb06b223a2017c62905e6005416c857910ee007c339866f096614dc3048149017a18d434b9069079a18140e0814f090615ac2698403095a15b42708511019635040e2802f1bde376c6f28d571f8e370a017c9970ca6017c0178dab1a72016c6cc405f9b5a34ec6cd805b882203c4476402f88ee11c46a58cf51b7e1744017401585e621dc00f86730cde12cc29b8579002a422434b90690c1205241e686650c0a127c24c80bd075a15ac83282d10ada04247a1842707e101662b6806b1c25005600f867b01d2038c17988770cee19cc33782010a6e15e431a83c9093e015c83280151e22025c221401581d2038c43b823d002a05a427580990b9609d2029c30f020e004478384ea803f0bcc10084b30a6e15e4794851308c2007c34d85970792184c24182870c1202f42b580470c6a1a52023c56d0196182405e836f072a0e7c1cd838907e23c4473283cf013208d41f9826f05a2009630c895316ce25a200fc2010af214dc79484b30a261184012845f079a007c34984b5073e0e24732402585e618a4012801310ee0d14373401f896615e429b851308be1184794815305e608041e680570d261a3c1ca839f07360e243548f111cc6061470984eb003e15b42e185cb018e0acc04c849f04de186411b8047014e16143d687af1c1e1b844f78dfb06662a6a023c951128a0e8c49c403f81ca037c0148177221500f6179803384e60114136402f857200bc12d8fe91af100be6d382b91a9100166f1802f1b8200142338dcd00be16c43e58de3005e3704002847519fa119c6e680331b0609946d1849d08e2376401e850b1ad61aec023403d9bc600bc6e0800508ce37343fd8d8f093e1e9a019c0531b6a00140178dc11bc6119c6e6805f08e2376423a8cfd0856081c01f8059037206ec6b58d5502023a8418c870b0e2238643719003007a363c0ed825f093e368c69f803300c2349c35780410136031a02cc0531b6a00140178dc11bc6119c6e6805f08ea33f403a84711bb23dcc69380331b46097c6c78f63013235540088ea10e1638648018d6b0a16127c71040339bc600bc6e0800508ce373424e8ded0b6200ca029cde3005e3704002847519fa119c6e6849d1bda01d42388dd90b6206fc1348f731b46349c1338d8300674014149870f0e6a20c40d8402789c6077a002cde30b12001467e87c11c32016c6e680590066368c029849f093a097401340338f921b3c02d8dcd005e00cc6e0405b805e37040028cfd228e378a02ccdb5005e37040028cfd1bc6016c3e087c9011a38646e686cf02b635ac24e849f1a7e01641568027034a179a019c00519fa00cc0b181b080bf378c2e885e080a7017402f40059bc6014c6e685d5000a363c0178dc104b609846c18db500c62bec7f5877a80c735ac0348de3005e2d6c6e0405380c6014c6d180051b1e1fec6f18c0f1822096c1308d831b6a01bc693807d1bda12942828fb5005e370401f8de30b62394c737862f1d42087c25e8d55062206ec0f2814a80fb378c0178dc10ba23ddc7ee87c11a7e1f64162858c80df378c80d85e080c737640178dc1000a363c12d8d8304c236d435f8d551bc6014c6d18eb30ff6018c1138fb480c700bc6e08dd904b6360c1308db51c9a37c46f1803f0b623ca428b84b900b61f0c73781b5043e37a4188911280b716246f14053832600160028d8304ca368c0298dcd00b63c4c69f405b9bc600bc6e085b1000a360c1328da300a637341af84a31bd9014e0028d8304ca368c02d80531a7d016e0178dc11bc616c403186b880a701d40028d8304ca368c0228de30bae00bc6e085b1095637b43f58f770586019c3e187c11ad6394c70c823f069234ac6ec8b3b00de0262002cde3000a1f0c02940059bc600bc6e0803f1cde1e34729843f000a183c6f44005800a18e46d14053805e3f5c6e040279b1e37b4013900a808f096c6c7402f9bc600bc023805306de00bc254869280a700bc2548df10b5e36d40298d83041e405425e84db04c6099c12c8dd91b4633f46c7847700ba40bc3f587c10f8e1f246f68e190f421b3c79d87211a7e349c25580490ef206f429a40539b6a00bc0478d8f008e098467e803104ba368c029802f181e30446ec807d1ad6016c0cd903505a617da03ec21100a2041458e81b300fa0d740c580290af6372424284d4811f36d4029802f095237c42d78c0d0bae00146d1826919fa00c402e80cd1bb240bc12187c30f821f247378e190d9e1e3410f8241011e0c5c18f83fb04f2066c3a440cd808e00ba029c02f019a363c0028da304d2014a066c02f04c2014e67e84771bb2011e26d8dc8805f03346e680471ad6037410e8db501e6368c6f18d55005e37c48128b37032633f2017c0cd1b9a08746da80531bc6355479184d919fa4054237802f1626360a023c04701bb014c6f185b30b5e360c06e8df0808f08746da8de31aaa03346e68053204a33f40239006819b033410e8db500a603cc6d18de31aaa303c60882991b06095c80a8d8f09b2135c2688df10b5e2cdc6b58e6d0bca129c0138d3f00c63e8214cc0cd043a36d46f18fe91aa9064e12f8d8e819b08746da805301e6368c6f18d550baa175c2e88dcd1b1e37b412b8af50ff6097c1668d831ad613c467e8e551d42016c0c981010692) (ReplayFast.packedGroup 6 0x10c4304860f10fa0fbc08d87770ada226446a84cb0f1e1e64707876706ca217411388c30d563052113c6ad05f61db2109c60f10f908460b7853b026a13ca0b5ce9905c210520b0c3e915da20a40b0885d0af605da0b0c8df086210bc0e785750a9a3f3438486a906ca3a6c44c88b1070a416a004c4bb02f204b42fd4007908205ac10988df0322230c2b985910012001c218858f085a08f4355823f04221eb43cd84fb09fa0d4c0b086eb0fde19aa10dc42b085e086c884421391be084c5568aed044e23442b98aad015e10ac218842d085e12343c287890eaa1e6c39287930f5e137c0e784c90afe054c32786590d5208a4479884c844f15cc057842b086210b421788cd091a1e143cd872509fa073c0a98242842704340998137026a090446a88df0ae6103c11381cf0425090646f8137026604342158431085e15cc12088b90d563f342248bea848315cc215843109961e443d78240847b1aac11e42138856098c109865917d6386c60342639142213412ec40501b9096620580bd03f5016e173805a842710ac218842f0cb2084a113c42b086210bc113416b82d620a211ec431085e073c7e641a787d242520b5c1a702ae05ac416815910721024677421187ae09620b5c4f111be15cc0d3821102ae05640b5825d085610c421786ab07ae3f3412c823d17d62fd40ca84db171509760a98851115e10247f04259886210bc1c683ab1f99090e114885682d7054c0ab842b085a217420281fb03be153c7cf88d502d601ec6dc84db1b89069e46f82431082069c3f4885c84af0fa43e6424391be10b4218857309fa1b043d88241918608fe3558582834f15cc0e781a682ef0fa42028176847b14fc5fa422d8d5a180a114c40500c63e7a108c2111082237c42e82290d561fa4461422991be15cc218842d045208b441e88ab0cd21eb43cd84fd02a60564458840906fe4032116c431085a13ec728883c845710ac2178350834f10c421681a6835f02240d7405980b22f9a114c42b0862420c32c8eb4810336ec0408cf8844f3ffc265421f824e042210ec3050301069e0d3879d09f9086e3ff8781092108462bb81cf086210bc29286d30f3a084210ac2e51731084e8248738842310c4216815709f9083e2bd9064840f0be40ffc22504e907b6182837f171e022c80641e584fe0ecc18582b10eee012e0258028837b2b744ef90ab152106de7278688836b0be41108f40836331a43328091177d004e00f85790ada074c29b84b30a2611840008eeb0906121400941a7885e10c436941a58a5e420c47b88010a821e1c1e241a185d6202a0cbc575141d00c6355803083270b9474140fb817209e417180fb0ded061e30e8a82828f00a40a3814d018243e208dc3ef03d900be017811b12d604844ca411b823204744e8402f937e260408d8a7e8027004c017403f802600fa0c2c0130ae1012600980488277004c09d4177802615920b5c0130455058e009849482b7004c141414f8026113a0a4c013088504c600983cc824b004c0bb4109802605aa083c013078d0416009836881ef004c1b140f380260b5a077c013059503a6009829681bb004c14a40cd80261c52063c01304790316009821a817b004c0ff409b802606da049c013030d02460098148811f004c092408d802603ba045c013012501f6009809080df004c04540578026015a014c013005101ae0f381e90762018e2a781de80bf065c0d08cec8027004c098405b87a21aca029c0bb19422cca023c6ab0bf100de1cf8694806315d42e0401385fa004a010d0552105006e18086c68027230417c881f006e18ec10788dd0d5636141088d9105be004c010801b107e031469486a107ea0c84454803106de13a200dc2f3103e00dc31d820f11ba1aac6c282111b22305c609886707ae0b7c029804700620dbc00d8881113a0fdc13c8e8d06963ac200dc0130426006c10a820f00420fb421c833f07e644aa018cdb704d233fc6f280310bae0f0a023c869008e0d9c779405385e6207c01b863b041e23743558d850422364416f805b1b6e014c134886310da33fc6f2823900623af202dc37106363fec44140538c76083c46e86ab1b0a0bcc1eb82df08361d7c3fc86d722120c5c304866700a5016604287610835014e6098d85052237aa023c6b1213d00be1e68058803f12cc29b857908be2db200ac62905e600541cf8025003e083c0098211066900961239114803f0bcc314801f002a19fc33b8201004a016402f80e307824362012c2f30c52007c00a86830c7a19bc3398149073e0e6c10085370cee0e5433f80530c1202f41b784b30af20fc4065802f00ae070434d84831e8615ac1f980470a2a127c16c8261004900be06584b30af20aec2e185c509d6398c28a849f05b2098430c802f00b6347c68e8d1919c6349436c8d2280b7240402d8dbd1ba211cc67d405b81ee08b2017c0cb1afa35e46bf8d1108e2240200ac62905e6005416c824710ee007c33b8673040200bc1e4863d079a1aa4000805b00bf12cc29b857903a615b40c68e131cc644d202dc2f30c5200bc31e86ad0d5221dc00f867307920f343378057002a0b64123853700b6172c22282750132017c31590d901960ec47a9405f8116365c014405b846e19dc33484b30a6e13942e68c2f042e096c11482250a220724065861900b6017c49988ff127a))) (q (q (ReplayFast.packedGroup 6 0x2c5c29b811b083a27e4057810d06ee098c32784e50876058400a89f482c30f5c17283f7182a3a0c3af8543085903de29785870f5e1ee43fc8767210618dc60a89f913fa026c4fa40bd864e2814004c0f7091a435c0bc80091a5a2a344c28a770a5e10da004c0bd00122a345298985182a14bc0b04179891a435c1f7822904fe02f406181e7009e05e2114c5b504520bc43b28787043208fc2998acc845325f44cd898905ca44420bcc2eb055d03de24690d713262afc54d843502fe29f2004c57b001208a407b848b077a34dc03240bd8af6102c70a81df02f202f2193c3ef03d6124424184a304fe14ec1b08a05141e27e41eb90830cb20bbc3fe85a70e8227f433b84070716447c57883270ee512a62ed8584894727e450289f5141e0fdc17286591f5d12762308518864f0bfc193416982d200a2193c3ef021a049c1938029042e0304157449582d2049c0e244919a5a1242249c065079d124609a8129213e030401481730a7613ca246c3ef0ada14dc08d8049083910d61b9843482ff002469680f7018a05fc03e806506cd122e1b3807c8453002411444898d56254a052c53b06c243440b78f1f0abe3c3403d85510052029408d448386c2078e0b7839f03c63aea23bc3ef18ad113e86783bb02de211c07b42f78aea1b141b2401985ee414a006c019001a0532222c245070e43d2221c4cf0dda081221fc52d087a16043748492858f02dc1634429818600a20bec28502fa116a1b1c37f1ff104b61bd8221060a293c0a18f0f1eae0a04096802886a30e7c78a869706a21a521a2c5eb0cf1091e123809520890c7e1cf90f085a30e7c34a82d10d2e3c548778f40820f06841a2810704b30b7c82f416587ae41dc87d4107868a041c0b2896715862b7c50886ab059e3574078877513b905961a2896702ca0c7c561416595be0d145618165020e068416f84f50c520a2435583ef073e009487590f10052049c83f8585083e1aac1eb87b90ece105c5478371155105961a2816512cd041e1a28967020e059476b8259063f0b9c5254259958228dc4e58319228a2ad20b2c3631585041e100831e804f102c13f83ef06c2009c12c80bd020e156c70a402782ca049c013431f868a259c1b18967068a0c7c0d08ac1146e397455d90d50632018c53c80210a5a2aba1cec4050d5a0e721e2c3db03c10e8e1cf8daa868b2b7c1a283d70d560e8c144841f1d050e8e1008adf068a0f5c0d086ab07460f141448e828747259c1d186ab08510e8e35583a30ebe1b8421f89dd0f4a2b5a21fc6ab07461d7c3fc86d71cba2b6c0318659151d0d861f7836088731a1c0e5410b818215440848107021510ce17684c0886316742c2442f8dc21dfa0f6c2f920b105b61f581d5060a05b420490d31a02053c0f642a79e8a4312152c2a5054e0f3a216c755091910ae05b836888532b5c61e8a4a884b0fd455444238d323a52210c2250b99107e1fc8a10800f001c2c9400b800e002a20ac0070d6d0fc600386bc879b001c35743c9800e1eea092c28102490f1e3278eaa878b0fe41fb89f08787196487e43ad85c609e437b41dd816e14c40ee43ab811203fa1b4ce010ee906860d08ade830b0fbc0c241a1933a058e0d0836902c50e8e60a8a7086d3259c1b486ab187a2b5a1b4c3691dae292a1b4c6ab12ce29c460a87650f0e161c2998ace86bf183c05c87ff10021e043c38425091d058e1af8ac281bf0bbc13f83ef081607545bc8c2b111e023c16d85fd01ca037c0b18cc886cf121445d41638aaa058a1b1c2e514e10d7e1af820103410d7e0d090db080a095c4b38a7113ba292c17183e304f2155c3078ad686971ab41a5435d87ca1f321a9c6ad0ed90d461d685eb048a19e21a5c2fb068d06860d08ade86430dd461341a1933a259c847832114220c641a28289069609fc2c28d5d0f5a034470781a110c22aa21a5ca4b05ce011a1a2d08f15850c864b3828906320c84508434187ae00c2190cac307ae0c8219ac2c70e1a0c8e0788d5c864329c42e08ac2863f0b9c52e43198d562b0a18bce3d0f5d0b5e182892a85a702440f240639a5a389484f81350aa2030408380630776042c08442d1836a1a52029c60f00a50b367518e9a85970e5c72442c584420c8a15cc08f05b50ab61708e8c85530dbc6b742998dea1fdc3988976852f0bb4705422b8f5a1612003c8d1104208ac00342958a7a0e5c3328696852719cc337805685230a1409242878c9e0df2141c3d502be15dc2a3421587ee08520f1c12701ed001e00388de8153025c4438093812a00a2024c1e3028202a4024809300f6083a134c6290689001e0038840842711840a24007800e084c4148533118d098e35583d70bb21b5a10dc5750d561612109c26311a2235472e8aed1ec202bc46186ab0426086a131c0070a5a231a121c0a503861cbc0208028815315ec259856d03a607f470a830300fa0f040544241849a015a114cd2d01890586214823e800f001c42088d911a2237c410842b086210bc11480af091a1e243aa87810f261ebc3ff823f11860fa40b088d509961324086864f0cb222ac1c8834306820eec211841f0d520aa474c887c847f1aac2c342299042237c114810d03ce2ab41f788c310fa1aac61e422991be20842158431085e08a424587890f021e4c3ff84cb11aa0584461823d8d564422114c8df0856) (ReplayFast.packedGroup 6 0x1c6017807104bf31a429b853b04520c9c2e786250ce6117c2f7825f1b8637946e785b108ce17c4796845684bf1a1c346822f04b6097c0398c730f6a0262126c1b518d2098c34a41b58cc61a5a038c071005e06d412642638ce6056a126c39718d2146c6a3859b0ce60c9a0dac02f00e20e5c28d8d47036331a41f58579064e10dc312845f16da05bc0b985590c6a18ec5af4071805e01c412682630ce606c2038c0710d0619dc0da802e80e300bc1268c690af208bc1048f2900e22f72126c02f18d2052c4078249872a33641248d47049a0c9a131c6650d1d09261888395044233646a38d7d1caa37446dd85bf1b8908c630483eb17c108a622385c7094101fe259851300fe3ca2104c01f02b5052e0a5802f034b007c0d8414b841206940a5802f07d60bbc18b833507aa283439980b70b0a161c37d8a0f0a860c1c1a7421987ea27f2104c1a502960cd41ea820901ce27d2104c14b034a1d943c3875f0dc21e9419a82091411069676b802f043a16d4017814b00120f540d283d5098208243af841905ca161c2968a6484131b843fc8dfd0b0e131436b41a58f5e1ee43b3841905be0b120a5c009029600bc63481a516f218a40ad867308be09242f741a58f721d9c60a89bc829700244ea832d13b5039e172876a81b712cc29b90e281032ae453e8689139d00be040801f002a14dc259802f0012098c06d8f0d0cde056c1cf906881030024025800901e20024073802f029608c415d862905de37bc6d2858d0fba1f14040853b1bb614b474b8de48103052c040857507f20c8c11482cf125a08644e140e78012069407380f0834b002402540e79dae00240d284c10b761ebc1968208805f002401780e704c700541318953140a0bdc530426384c6029c48c8909127616140b2c7af0f721d9c0b24263802a08c61188335141a08544fa4231937a0d044d341a5834a270a073c02f096614dc871801f002a15e400480db02de3c3483286830cde395407341a59512085452940db896614dc87180db046224cc4a488ed034a23fa118c5b511ea2424069893a81b712cc29b90e301b6088e559899314fa273c0d2c5330f45036e2da84d508f244b43af87650dc21e1c2c3853313322614344896c805f002406d802f0096069486185850f5e1b8455c8769139d069629d814b041214b431d86350c6236646e98dd11baa0b942d6858d0ba2197a0a5cad5141e0b1c4ed40f1957e29f485589ce81cf07b40ad40db805e14ec0b78001001215bc31d86350c62136c21b81d50af2441c28c814502b619ec2ac843b04620acc81385cc809713844b2402f809600bc00086810a3e00242b7863b0c6a18c42c387ad0f5e383c3708737034a036c7c580d1010215d41d2822914fa1e8c4e740818102283a06dc1530a06135c040857504c608a447e89ce810327e42148972809700bc3408009000215e42b780810c7618d406d81df03fa14741d883bd01ce038425d82b500960ac206dc1d50af2141c242849900fa38541d883bd15fe0ad2040c1d50af2142c280822303f900be00480db09c6052c6a7802f0c7636646e880811b8a118424f8d39055603c47b98d1c8103119c237808089c70024104852d0a66266a270c909215624ea26fc67509be119c33644df9b8e11d467b44db893e434226cc1d72025135e5078dfb157d0b061b882c089ab2acc5328ac9042a2752260cad513b62afc10a8a6e88af13c475684570bba01a426040db8296203c6a780db120623c408c893688bb11743be87c90be5134e1f78029006204cc0f744d18186079a265c3ef0839130e2ba8d02898300142868d6c896b088417c8e068013002425a895312ba24ec1eb84c1096626bc29b849111ea14cc1bb85870f721d9c87d90631232438c4a344c1927625940d2852d0906029c01044b580123b1c4a9896512ba0f5c29685870f5e1fe435283c71d8908761bf821c89530dc44a0449189222d4a251c5511fed124683887d6834b23d44b2893b023a23d44b281a51275083e29b820e8917000c7b340c38182030a23cc42d13120dc44c24451982a294a21dc0c50976129c0a2443788be19cc28c442d86ea0ddc53b4429823a0692196c52d0b0d0ade00182b68187030c03e42eb8aa602b211fc27f05d6086a111c4a70a39086e1f78222832715640a2403982ea00e20bcc8010f0e086a0b4c67702ea1c5a0b0c3d1032504fe1e8858a812705cc0b44031818210a2004c009012605e409f8b17006214dc25985750af208fc2c2403187ae00c400a897c827f0024049817902c20fe42ba85850f5a383c6fd81f902a6034409f81d998d20c9c339862503b10c9e048832d02b505860b0826387f215d411485790b0a1eb43d987b91c1e1d5c3b38dfb1d360bc40a98a77151a2a24542867701ee114428e423f87f215d43d687b91c1e1d9c6fd8e9b05e2054c7cb8a7684532614254899a82f315d40e989930b0a1eb43d78e0f0ff20d9474d8a61153619dc04d801314fa420c55f416187de154425d811b083a030c0a640f7887a11e2049c00901ee124429d83d700620d841f781eb0aea16143d687af0f72383c3fc87671bf644cc0a9836f092a07240b08a5309ea024a0b0d08306e229bc55384f5015103de24883ef03d600242ba8a7d09522afa05ec4611e3d002605e832700120fbc0e98973141a03dc50784b30ada)) (q (ReplayFast.packedGroup 6 0x8243d787f90dc2109c0178c3d0661082623e8209085d11ee3d784778ff20e9a237c00300a9117600a8abe88b71aac50241a38f5e1b841a7419d87aa068c3a690fb0dea067426641a39bfa0f543a681a321f508263d78d330411115e3d687af1c1e1b8474d8364888f2d2c5998a26888b1eb43d78e0f0dc23a6c21dcb4b14ed10be2ba842f0b06005489f442f8f5e1fe41afce99136508263d786e11696289a0bbc0af041100060008d5f02ed03d65a588fd11f62a2456a810d01e909361f0860f166602ec37a86fb1f221d4c3959042849723f447d824b141d05de1268a6b049a26642bc824d000210bc4b1835f017e28340bb822d030510be126806912c629144ec835f0bc643121afc53315910936034824d12620e641af8a1e849b01a4217824d215a23ba217c00100d2161c3d786e1087610142178257215a0cc221dc5870f5e1fe4034842f05ee0e9a217c0690b0e10a63d787f9084f3a6449443b7817227821d3ce9913d90e6674c8a1e86cf0d9c4b94393938e253c4b64367934e1e8c4fc4365938e2ccc517434f93da2ccc4d3433b8c3e242405d8928866f296c4a789f4865b14cc563407f832a0e62032c06500fd04b61f7812c83af075c880428387fa0a0a10fc133043d0ca61bb83a6864f0cdc2454323880e111218fc39308ed091e1798246861b0be418f43078a4a201a10cc3f904310bae03481068277101c09d420989ba09fc20182ed076e0f9c10442d387f2151a167c3e30fc508a61ef8556844715dc36d41d987ee0fe44fa41b187a60e320c7c3f71261011e1fb8a6a80270f541c6400180021aac53080010d5600040c78993140a06c407b84888003063c000801312fa27d41fc85750b0a1ee43b382f10f5a383c74d87af0ff229ac52d8a53060a10c47629133143e193c1b78b4680272984000c013031e011c2ba82f70b0a1ee43b382ad000224a206cc9b3138e270c7628221072a0c141f58f78808f2834163800113d9004e0c790c30b0a1ebc3fc87ad1c1e011c5028ab907fe130c74d81f701a22a6c0a98677086228ec06c8a7d0446420c0098abe81b319dc1bf81d907d60c1449582290026273a023c18f132613c44b983f90aea16143d68e0f03ee1ee43b387af0ff2357406c81cf008e0f5c3519133057e1d64320831502050b1e1fb82c684bf3a64514418f831e1aac530818f1572122412f809d01a201a407d8a3a831f0b3c034818f056724c45358c3d143d063e86b8069059e097c159875f0ff244240c7892885670ab415942d188623a64307854320810b3e03482ca859b28ec4e7914515710b2e1368952858f0b842d042c586de0aee16f8122856b01f40ef416b87ae05aa140c65906e60c0408e854884bf097c03482af04be0a045308ab9132602e415a86dd0e520eb215ac3ab15650a060348a3a84bf1aac03489a304be30f4034828112f21d943c386070b0d097e2da806904be16d45228aa3133229ac1eb863704f23a0c3ae87650a8a1d4c3c383010b0e2a242978ec715a90ace4738637123d0abe6838a60850325e46fc8a2e84df38541de82eb060509b65308263947642b455c425f948a27644b1832b157109461eb838c808b09b413980450131015613f8054849b23d4299895c82471fe412640a7814e203c47a891912ca24ec0918946828f08845be8c1904da01cc22d80c1028d0936835842e845f0c3c24942258d3640da107ce71147a0ac202ac251041e01541e7420f861a094c169420986520aba0d2c999141a253c551418395aa2a24214899882ff089413740ad8d2a02b434b41518e06383c37087f90f5a05420a3c22118e638c2034c0010d5a0bec034842681ef15d43658364815b172414940779dda01dc24e408184a2060c277407f805200c4056407185020d9a034c39b000301a4244800080d301c407b800115721aa4034820f00fe00bc50282090dea2afc707801506ca298203fc1d31d8e430c5028993157e14bc2c087ad1c1e0d9474d8a6101362a6a034c07101ee01a48618081140a1bd43708e0f0f5e0d942c08a61002a245a034c06900fe26bc248407f800201a407b86a900fe0bbc314853b073e18f4082869480ff01c450290c314c20d9470787ad122e1602034c07101ee28141f78a7d0af2430c4c980691dbe14dc2b689af083a051c03f86690cee0b3454d40f781ee05fc00086a9041e01c455c8209034a2afa107c3970a760932104c9cf13260774559417f800201c407b817f0a6e12cc8718a7d1dae2ae40409141139e2a6c37d86f90dc21e043a087af045e264c0b7833b041e19bc72a820904930e7c0f6422f86020f7408c8373064a1a7424785430b0206c62998ab282ff3b5c35480690a760f2c35482f905a103de038817f091a120c034c4f1157e2ae453e8993156614bc08e8659087a01a4267860d0f261ff487e40698a5e047421e8089099e1e543cc87570de603dc23d81a90baa01a422e414b8a66126a038c6ab000100be4e791410ee90006017825f000200bc1ca824c80132afc4e788fd132500060008009005e01c409e82cb18d20822038c02f001214ec0d883971a8d002601781a5001200bc40a8c6904be0922004c00900e2052c017801504be376c1268397101d00260388001805e00245bc8c69011e0bbc13f8579002a08bc0ad856f0f6a097c339845f00023d7c25684d9018d) (ReplayFast.packedGroup 6 0x1ebc3fc8223014600fc1d340a380da001c0008055020e204c3dc87670f5e1fe460a839880db001c02a8001020e204c3dc8767044601b405180a701b2037c05940d990261ee43b382231dae086417889f8814f041c40987b90ece029c1ba8c1514b5029e2da80a6814741cc03683ef000e0154000810710261ee43b387af0f22036458b8c15014629ba06cc0070002015408388130f721d9c06c837708a10366003800100aa041c11188130f721d9c06c806d08360b945298329030a29ba06cc9f903b20bc202ac0070002015406c410f8a520e32072c3d307a2289a06cc1a9020e251c2b9852906ea0942059c63713f9029e2b9852904a101560368007000208cc1f789670ae614a42c187af0f22015458b896501470c141bd8221067a1efc5a3405592ce15cc29485830f5a383c40887af0ff2028c48c893b07a2015435240a392ce15cc29485830f721d9c49d818f05e101b6003800100da041c40987af0f721b843b387a5014e028c31b89c6814f0cec06589b305ce0ab468a82f31379028e1a4810710261ebc37087a50446269c2948573040226f406c811080db001c00080a300da029c4ee89c7136615cc294837507ea06c2053c3d5014e204c3d787b90dc21d9c7808364814f10945548131149501b600080070146029c2b985290b061ebc3fc835f000e000405180a7000e0f542b985290b061ebc37081e1016637f408b810f166621e445e8b4b039a1eb47078811069e1fe41a486a50c1618342438fcd096201b401f8a1e80db15cc29485830f5e1fe436b87b90ece1e1c3d683f71d1a105c0cf819500d9029e05389dc8147049407281770ae614a448483d5014606a61fa89468147160c3d78e3b05be028a0bbc0e513ba2aa41ba83d520c61d7c3fc85a3078e1a92072c42d01ca15cc29485830f5e1b840bb83f50876271a0bbc5830f721d9c178838d02770f544e140e5884a0392092c12512ce24242b985290b0606743d740d9860a0d242c183f70f5e1fe4188828d01b2160c3d786e107d60f546fe838d021a0dbc83e41258692044409285730a52160c3d786e10275051e4d38b4b13f104ee49d8b4b121104b65298b4b137904960728a711dae107a088c3f701ca15cc29485830f5a1ebc3dc87870dc21fe43b382f11386229c0e683d51bfa078445e84170832043c08b819f032a02cc36b86a50c1618342438fcd096201b632d87e7079207441e683af08a608ec15f806c81cb2a3c06989dc81ab04945c140a38ff20f5c36b86a505520e3204dc7f90d861b5a043c64f0dad015630480e4800f00040bb81070a5243544a985810f6202143d787f90dc200bc85a81d31476001c0438a9b0136015409d408782b20e5417c8b7d028e020c32781a90d3e0434118405587de074c182837f08123404655812d19b21a641204007a1aa14a485a8a3b0b021ec404287af0ff21eb47078a7d07ba1a94304800700aa017654d815906e62f9c559405587de1ddc06082ef0e3209fc158840701ca0154502844105a9001e29490d50b021ebc3fc83dd0d4a182c1838abf0ada1a8c85a8a3b07de1ec404287ad0e8e1ee445f8a610276061454d815906e60c041fd8357035a06ac11c805d010e0434088800703de0fc4057847f04f60354051403f87120bcc122803d007e202c1488bc883cb039421186150122023c7a740e585de09fc20483ef03a61ddc1588719018201541e782d501ca07920c2c409030906761f5817b86fe0b5a0bbc17707d21f940008177020e14a42b985810f5e1fe40ce83e90a5215cc1d3817b129e0bd476c8208850b05640ab89fc8467041c29485730852160a0cec00102ee041c84e86ad044e062400c86ad213a1fc41cd83f30b5627e44fe815906e635ca0bbc00102ee0cec0ce89dd136615cc218419d820e0ce4409417787ce1f9417d82eb0a5215cc84e908502ee0d9a0c1c2f5070105ee0bd83a682ef14a42c187af0dc216ac040839308ae11141d0833702ee07820bdc081073104ee5028a6101022b0a053d145149502061ff85aa8003029c000899880b31d7414c901080030d4c0538069033a0204000813b02f6080c0a9832d15460dd402c413b814e06741eb8081027505ee00a8000827704ec5068aa30aea0c82040c001014e100c0408015030504ee1fc8a0c810319dc20381d307da0dfc09d830518d20d8c0408f4300ae05ec0798b8f046600a419f8285064d01664b18a4515920b9c02c4403814e27640ce86ab014e0674000807f040228321a9c6ab033b0d4c0538ab880ff0f542ba83f9033a160c1c6807f05450d4e356840283470bcc31e419785ea0d4a053c0010402029a098c3751431029e0cb80a712e5007e00f8130832f029c0cb842f0346065a201c403000110be355899284ef0b9c1e989b6832f029c0348575086225e2053c0a7032e09dc22d440385ea3b8a053c277014e065c00084030d5602e42ba845d0c1e10fc55944278d56273a201c069068f1aac51d433185e6189c8154277832e068e00082f51891029e0cb84890002100c0cb86a905ea0d1c13b8001002a029a0cbc001032e068c034847a834715d42c28575034601a400087ad0f5e1ee470787f90ece3a6c3f982090cee3a6451d91331bf60dbc0a990b0841310c451741a38002068c0cbc5870b0a14bc00a81968347082403481a2841315d42c2800100d2)))) (q (q (q (ReplayFast.packedGroup 6 0x69c4e7839700c6122455c834704f20b8c782864f02f9069e4e7806304c6254a0d2c25f15290686004822d033f001c4c9419d8c1212d20cdc3d305c23eca0cbc007133106563a88e3b07a623e20becb4f201209520b6c2790451039e32785e8801300240be8a530d56039c0b6806302470bac2da83eb072e26f474382df02461ebc2db8a6481cf1aac159400980120bac0ca80e7127506560ca817d00120e5c03183eb05d615cc1fb840f09120f5c484819712ca25d429087af057638ea0cbc2210591065600482eb01cf0b941fb87ec8013002449482c712c5002607386ab1512002451340e782fa1aac1eb82e507ee039c1088e85020d039e17283f707ae039c3af86e10e5206544d98b991489065686283ad13b105f60be800712fa23d41fb82e5130a08743f681a0831f268c71d417d82fa001c4c4410f8ae60fd41eb86ab06ea043a0bec17d0317001c4be417d87ea001c47a82e502fa25e43f682ea82fb23d435590ad133105de00081a082c7001c4c2414b87f21eda0a3c1cb0daa1a5a098c5390ee5017e45b805f1a86066c673412d864a10f429887430f06133a095c30102210496185812b20dd022e045805682230ddc39f805c82031d6c82540f58402284a06fd0af152103663808bd881ab082c1068752816715ec15a40a384f20932045c407048a0e2404590f4813319641a640818c12068a039c371050501b631685ed0f2d011e4bc914512d9006e1ee801a80170404005400985c20fdc2cf4007800e011c3558ab900022b5c29486a9001201b4113822d034e065c5228a891546028c53583e104f20fec1408ad480db0fa42948a0d02ae01b48288aa2808f00240e98007000201cc56b881307ae1eb43d787b91c1e1fe43b388110dae3c04506864f1546102402383ed06fe0c1406a907b1ede0cfc5228327055a05f45354047800e0f5c7808aa300122a241bb82f10836011c4b180df05ce2912039c00715720204544822d00e50206000800715ae0c1c56a8009000201cc11381a7014501ce356800907d200040038ad70a5228340d28081070a416c535400980121aac0048007000227641eb807f15ae204c3d787b90dc21d9c5a58f01141a2a24551819d148a0ab401f8a6a80130264039800700122ae435486028013002400389d90a5215cc3668a88813301cc0038099045a2ae204cc00910261ebc370800713b22d2c5444073800e283404c800900e61aa40008289000e2ae41f2847d025a02cc38186e113b203d417d8a45218a258a04cc007141a00240398007157227640ab86a90a522a245a581190d92044437a85d314d62a8c707836f05ea07d482d80d1076a202a039c009000e204c4ec87af0dc22d2c5448a0d01022ae423e8a6a801300040b14007800e1aac004405d86ee0f4420940198d520af2004c0070002002403980990fd2435402e8347063214a424480b90b021ebc39487f9072a03641f0860f0d4e006432782030c520bcc2ae80250315036624483470a5216043d78729007e0eb4530405d800201cc04c87e921aa001c06c81070a5229f424485810f62021402e40d98002001c004807301321fa418c852921aa0d1c53e83d9091202e42c087af0e5200fc307801881470fa4202856d12ae30fc37f81fa81330024039809900020a240038107091214a41a3845b02ae1c742c0849b0f5a0ff47078a61153607d406890ba81330004003810707d20a2406c80a30a521aa42c087ad0f5e383c394839b20b602cc04c83ad13e9028e29489ed014628ba06cc3e90d52414204cc919224624c2039c009000e000403980d921aa026206cc405000e000408385730a5204941ae85290ae6036448489c7138616040ac83730f6202145f389d4824b1aa4092812d87ca4142092c125121226cc2c087af0dc21ca401f83ad025904964aa844680e70024003800100e60a2404cc347139e0c64599852912a901ce00386a900020cec08380cb00e60f948288189050a343a039c1070a520a2435480731a1e055c4d386cd13f101ce85b81888033298415790b28013006400380011abe435418c8009024a29f417c839519b22df40398f3d0131049629484890b021ebc3d88791010a045c55f818500b9045e32c90be81bf0bbc06f40098002001c6af831921aa273c08b8a7d001214a44e785810f5e1b8447d810d0bd100264e785290c9e199455f8009095e116208bc5290d99037e20483ef03aa09fc0f240d587d60754204837f060a41ec7b7833f1a0232ac193808b01a9036629485730b021b343d783e317da24ea051c15700db0ff424d40198002001c14480a3034214a400c845b01b20fcc1ff8a6104fe0bbc314806d05b503660ab8529093500661f780070d521cf400380010512427429486a90b021eb43d88e0f010a02cc4fe891902b200644fc837317ce281a051c2890d52028c29480d905de411c4e7845b02ae037a06cc0a30a52036422d8a6102ae0ffc24d40d98a520a2406c858082230dcc2ef40df89361b341fe8a7d19322a6a06cd09d07ce1eb43d78e0f0dc202cc4d3814706960e441dd824a81673a6c89d881681472b0c508909d15520ff40aa814b159d01b60688fad0b0101564818b33124d001e000800700aa041c40985730f721d9c03680a301660dd410440b388360b9c31b8a2e814f0b9c51740a380da001c00081071026) (ReplayFast.packedGroup 6 0x40e1f28311002605742b980bf0b061ebc0bd8908819f01e4188806102ba004c02381030a42033c4ed81a581b22592081c31100c2004c1ff815d017e0a8c0af894680f30c44030801302ba15cc0d2852700f20f5c2e0892280f30c44030815d034a149c03c81031461069603c81030622018400980bf02fa28ea081c3050622011c030815d09e20f943788103034a20f2081c3e50f5e05ec4d94079862201840ae85730026011c0e08a3b07ae17040e8853d00f2149c4914079862201840ae857309e2160c081807883a30ffc27881f483830c44030801307fe05742788047019e06c40f280bf123d06c627881a483370bdc493414f855a222c0cd40d9854e2fea030c0470a36011c100806101b203cc0e081d1123206c43af87f9029d074610080d913d9070610080d9008e42a450240d980c2011c85480f301b2041c0e88201025207042ba81db0a4210c454f41db87a63c2c173894683830fe45ec815f1c1e0a8c3ae852103622592094ca9b07fa057c3218abe81b3018406c80470a7631a42ba86c5008e0e5c1fc8575026a0fb46fd81db03f1036602380612152036402380f302522a4c2968a968253011c1cb82f3053a04a40638c69008e04d429d839707da06ac0f081c6831710c455c40d98aea160c3d787f9008e14ec63490a901e60e5c09a83ed17ba062c0688331035607040e38ff501b107860a9833283a3018402381e1020e03cc0e883f903eb28bc0f2c15f034a0a8a0f0cc69008e14ec8548a3b03c203446ae41e1808e018409a8bdd072e0fb419881ab0382071c06c8153077637ec5a787030c9e1c9a0edc0d102a6071c0d5c2f317ba0cc40e0808f01b20b641dd825b067903ce09a83ed03a60c1420380f306f9069652485211495040e1fc8047072e15d43d687af1c1e1b840fb8f991bf901e62ba85830f5a277436889c680c3069449481db035615d42c187af0ff2069403c83e10d4a13b43d68e0f039e0c440238191120611f4328806111fd01e60d583df0aea160c3d786e10ff21a943988f0b034a11f44a9406187f23c2c1d282511bf601e41478061020506ae0d581db834a080448c41ab8356069448441ab834a259428f85210aea0b3c0a8914508fa0c44023839707be073c0c8894b07f201646fd9011082e07e40a9806103561dbc0e241ab87be3e744bb8651051e040a0d2c1a503b606ac23e89b30aea160c3d787f90dc21eb40e7833507c61dd451a87331c521a8c35280b10caa12fc39285ff0c2212043e741db834a06ac0ed89b10a5a26b20edc33503a311f451d41ab835606942ba81b5886227620d5c1a50aea432a0d2c1a508fa06ac10089a7008e431450786e10a4214b43af8107007227fc0d8c2e70432404201cc677007106ae10089a7008e069405a90cd0ae6041c29d80cb1a39069610089ec833f0edc19789e8832f057c169418b90e60e941fe81a481b30bcc15c405580aa257a023c0d9008e0c440ca88e3033e0c440ca8047052e0bac003827f032e2c5c4cd89750f5a1ebc70787f9031606748844197800e011c1888195033e0a5c4b988f512da0cd44c94047808e03660038311032a11f421740478356001c06c871b008e266206cc007033e06c44b9819712f2262406c8e98836300044ce41ab800e00040cf8311032a11f44b9899b1326267403c897883531aac55f41a78d562aca017c02f0b0106860038979000e10c44cc40f39e8603ca0cfc3110402065684780e7000e067c0ca834111e90656003800912e5062e4b88bd9130d05b674c83e10c1e05b20aed08f02ba041a0b6c7f70ffe1d4c39582ff19660a820aec0e700120574355815d02da062c03482f7125244f42d4418b80d244c474684770ebd05760b6815d08b601a4244871d068d05760b6815d05ee254a0b6cab90d562ae4506857507ae05b20bec3ff0aea44f40ca416d8b82258a005c3e30aea21cc15185831c9e002a0aec0691842244a0a8c3e302a1040e0818752829f0e9c506412382be126a073ca530027062c8548012819f0f9406786f0813714b42c040138316018c0b68a61029e004c1f5809b02460c1437889b9066a24ba04dc3eb026a026c1be864f02f21b5a04dc2eb00ae296a009c39705d6004c4ba830501361eba009c2eb07f214844ba801305461ebc0af87f9136a1b5c09a80e680f30fe41eb8575039e14844ba8f0b04a20a8c3d687af02be05743fc83790dae44243a78651051e01e20b6c2b314c1053e00489f4828738942aa813503a60e3c1f28401060a0e0c1528fca80270fac1eb83f90aea160c7858013058a1eba005c061001638a209cc2e71e15033e1dd87cc80c71aac530405782be0cca017ce4f218900260178009045a294a004c02f00122982019c2730066401a017c009005e29f41cd8009005e429453e402f834205f400481a100c6076c02b806905d6435406786a9052a2afc2908955005d033e17581db0a362afc4ba87af0dc200ba02bc06312a628ec15783df04f2431405a86fb0dc21cac3d7829b042e0b2455f80cf00ae041c86a85210b01033e1648abf12a6431437087af072e25d40838caf0c9e0d0c472814f019d015e3548397025205bc634853b086e0f8c1a381b500ae09e486280b505c603bc37d816d0e56182414d8c65042e0ef40a1813901d1018e031817d880a428c1c7825d0272215404b843880c7)) (q (ReplayFast.packedGroup 6 0x6a424480630d52069c31482010346116c0c586090aea10fc04d80b90f5a0d1c70782eb21d601ae5ec80fa80330064035813081f71aac54d406b81f615b4031817d07de05ac060806b096e091c269417d81f6018c18886a902fa063c0838b530fae2b9c2e3865d011e0e7c13a8b030345063e0be853d00c60c4435484f106a105f617980628033018c00c80fb8d5603ec0be90f700c503ee031818f1abe109c244834701f643120c7c015020d018e0318d5f0261018e355818f1abe018c1758573157239740d486590a4212bc2c087af0f22132421e81a6831f357c031817d85d605b42138ab90d1203ee37087af02fa069a031cd5f00c6357c1a38d5f01f604c6003842e81f71aac07d4011a1a2078c0b7801081f709e40b682e307b2357c55c80b90e3a03ec3078a0501a2434c098829f1535062e3558ab882fb15cc293858082e309e40f9416d82da001c47a416d8e7612220b5c56d223905a613c86fc82cf0bbc720412387fa048a0aec6ab14f902662578098829f01ac7b0400b87f2149c2db816500150526073813da15629ba098ca6107f62a6a092c3db0f5e43b43dc410387f215d40e783d11aba26dc2c282bf0f5e1ee436387f90ece3b1418a90fa819f268c157400380060a9202ac3f900a903360738a5081430c440ca407986220572003c191000d01668648768803b42a400e8a3b003a008402c843105a215d405c891280b300740108a010aea062a00ec0790aea161402c807907ae0334050810702060fe42ba801d0f5a1ebc3dc8e0f0ff21d9c6fd81f921f610640a980d106de0b7c06780870fad033e2ba81252106066c5e480ce824b420c51541038aea04fc3b287870b09028603c85750b0a004c1eb80790aea016452280cd00820fe40e7801d0f5a1ebc3dc8e0f0ff21d9c6fd81f921f610640a980d106de0b7c08181370a7a1b5c884864f062a0c7418d860b09d61d6457380a1057e1c8c6ac8d5b0f82149c2c441038206420c0cd8bc91435040e06c8a2a819b004c5134079819a016603c82770aea016203cc125020600840988599055a04fc09e81750cee01e461e890c827b30f448841318042004c0984125803a040c09e87d70c9e004c0108a0d07f22a247d785a705ce04940b4893e827b2b540098a89004228340bc9082826330f4487412585ce2492081c103004209dc61e8a0c8207008414480598862258a00ec01d059901561ff8a60803b016400e81250aea015406883f903f2383c3ae877106de1c0c3708dfd021a1eb419a8013123a419c09f8927123e04c4081892280b3049400e857500aa03441fc81f91c1e0162092c021003a01540688013019604944f489e3121602dc34486fb0dc2127c36f87af1a3603e42c3846d13cd0496010801d01960524370875f027a44c40924149a18a27ba09ec2f3029202d430b412583b24042081c5b7020d033601089ec817f059c092401d80aa0344066857507f207e4707875d1366007448440558042004c02a8103017e27944908a33144215d409440bf8042015408180bf0aea432c8a2894a8207273c02ac10300aa0cd401089ed0656076485d821880ab24a409e85750206004c0a780550b09053e8a289348293451448a413d80422462081c0211212032c08182771365040e4d0819f05ce34a431d8d14819b00844d34055866a1eb43d787b91c1e1b843b38dfb1bfa419c3b88153021a01541b790bc817f4514500406f871605c40e3404186e2065a010c0210082041c29c84b302de084c86880e100de070c04b844e80d714f409b856d031a139c3308f5a808302fc010800f9ec23a940f583b3108e0ee41d8856d019a003c020806a817f040c05f8573002624a45228a27025306dc2c24103936602fe2b980bf219616143d786e11666258a05fc573036901ae1cf8148804301ac0108201017d033e50d843114cd02fe5248ad5215a29ba035c2010012008405f892712be24bc1ce894d02d63e8c2544011802204cc121806a8043033c0108ae104fa0b2a010c1070ae6148410080210011033e00980e50206041c867827d21ae0fcc00481291346033a094c40f0251040e10085210ae6103c0048fa30b6a040c094c931227a44444a34103802603940c740bf817e040c0a78ae1040204a409e8abe829f040c05f812915b629242b990ca827b29247028a6e825302fc4b2410393b602fe05f82012156002205fc0bf02062b844e74103840200244ee80d98bb625d205fc201001202fc1e8840f121226a4067c649083102fe1fb89bc80f30e1c8584061a1ae041a01ac2010011004e1888061001200d4067807902ba15cc00985850f721d9c1568a0480f300d41888061001227b201ac035019e0c440238079026a0fb4030815d002602fc06c8279026a0fb41ff81cf072e0b245d58217015e053c0b68ab881b31484023896517f61c0c70787f90eba0ab4094828709d902fe01a80cf06220184009815d0ae602fc2c187b90ece0ab44a9403580f20c44030815d008e036401a81b081b30c440308013017e24a2067d0a9008d01e606780790622018400983ff008e0e5c0ae85730206147c29380d9027a07140a981f71c1e2acc02c89d481b314841ff896517f603641718e0f221a2722081c0bf02fa254a067c0790622011c030815d00260f9406783050de2040c29089db07ca011c18286f10349) (ReplayFast.packedGroup 6 0x254400b8a3905c609e40078abd0cb23ea2011cfa30011008600b8008803309e430780b91e0a0eb4816864f0e5a152c0808198801300045098001001229ca005c63f0cd200da004c021003200041ee8311003a00245fd87030e52037c0058022804300045398001003200741fc8577039e0b945fd87030ff22b7425786d30786035c0104023949a0eb456c402180022b642438706803b00044b44019a11e004e0008ac480170fbc0b5853d026e02fc037803080130b941fb8c2517f5001e1cb8221063e0be482b84548003002410080070032000400980470012002c2b983eb05de38f414540078002011c00c8009002609fc2198021134e273c0bc802e8003001c0008162800f002400c801d0046001c0048019003a000449d8a7d066a3b5c4fc40078042270c000c0070002002c2b98019003a008400480350096008c03c404b801615cc00c8059003a002419a8ed7141900d60058001003200740048023003215cc1158e0f004201e400482ef0ae609fc00c8ed70c5224640398bf1128e034475c40018002002c293802113a9001e010800700c50006000803500c2012c034805500ae05da034c0610042022a025c001006a01840258177003216e441e898900d2264a025c02107ba25b44e389cf021e0bac025406180c20064005883d0f5e41dc29e83a280c3002c2b98019003a008400489c70b061ee43b3813f0046273a02ac009003201541754035806a060c00440358032021c050806100fe0bac083803521ae0cd4035407f801200642dc883d1326059401f897280c3006447a895300fe16e403040a18002021c00c800b107a1ebc1c5853d003241dc6d540878042021c045c00712d9021e00484070032007412290eb10ea0924311808a80ff006447a807f1231015e00c85730b7223d4866897880ab0bb41f383171079012e01080090402006448489b30272269a01ac0210032273c4a98a3b219a002410090c2800300040838021003203640254021800e008401a89730402002201ac5750042002400c8001020e16143d68e0f17b2262402a81a0805f067411e4021806a002c2b9800900320074013827f07de16143d787b90ff21d9c0108a05047a3b14304864f0eee0bbc06082b1005e12d44fc402f8012006400e802707de002c0e9813f01b227f4507802f026e172c0cc40358012006400e827f001600d402a808700ae006453b83d702f2067435240878012006400e803500aa002c2b983d1008205e406c8ec5154e193c6ae8137135e14f40c6826b01a212dc123806480ab0fbc0e98054805f09fc2038423011e00ba01ac019003a0fbc0e98009006a015627a8629005d00d60058019003a0024011801900ae2a6a017c2ef04fe101c211816704a611bc04882b080430064011801c801700640174009800e002c2b98021006a002400c808680430024498400b8012002c00c82eb004225f201ac007001600d4004897c8073434c05f830d01890026003800b001200e40008063020e15cc050807900aa002c004803900320004083857300c6028403c83f7121204942c240a180160064076801c8097006400081070ae62b54025805913b5018e00c800112da266447a8063025101e600c89cf228243241e24039801601e401c80090032000447a806300aa0684113899280f3002c00480190002041c2b980d91336259402a839d157d015600c83f702c1002e00589f5211e01e40058055014200644b989f9140a0764069405580aa002c4d3407980320074175857300aa002c48c89a700b2283202ac00b00aa01ae003897280ab01540058019003a0bac0358a0f15da28140ec82e50fd901ae00c801d05d6015400589750f721d9c60a90611409015600589188073006401c400b80d601540058079003215d4043c9bd00b229aa03cc0f70017015403c84bd0322006400e82eb121220742ba822b1c1e2f644a3909d12a6002c4ae405580f203ec02a808701ce00644be852902ae093c1518a6107e6095a02ac019003a0bac29e8aed00aa006400e89af026e039c2ba8a6102f20f7436b80410986193c52d80d104d602fc037806481f703ec03c8aed00d503ee03c806b01ee03ea037c09500dd03ee4a980fb0a3624ea07dc0190205021e000810680f3021c03c8019029226f203cc0f7010e15d400c804b12ca242400983eb00f205444ba8bd90f5e05ec4a34087810e0004083801901ee039c06c8a6e81ef006417b40878002041c00c806b12ca24c400e80d912ea14841ff83ef12761ebc15181350ff2057c4a3814306fa021c4a9406b8032001c4be82f711e901a61fa81248073397400e40358032005c00e400180320004034801c805f0bac00e4019805e357c00c803508b500be6af801902ba011c28d81a9005e14b40d3402f9abe00640ae80f702da011c0358107007203ec1fe82eb068e14ec63483970aea00bc2c0849b084e1eb40a983ed026a383c0e381f901a206aa035c0f71abe00640ae85750246042c2c083470f5a0bbc7078c9900d503de6af801902ba05b40738079024603da085c10b0247357c29381a6821705b46af801902ba011c2ba802f084e03cc09180fa81bb0ddc3b38745211a017200bc0dd024e087c0988017006103761b080dd07760fbc0f3810b083904c62be8133024e087c062826e813703bc31e40638ae6267200cc0191abe))) (q (q (ReplayFast.packedGroup 6 0x7542bd856b090a00ac02680e1220600f400482e91c2a129c26f80548057002401e80c900fa07bc1d983b1214e03a2013c009099600f2007c009007a158425d800f07de00340f780c505ba00c2007c01d01c2021c09f803d0fd212cc02a8089002e009c07e80d10ab21404287800e804f1b743fc8027006d003e0708087003a00f43f4813f00aa005c044800908c2127c04e81fb076207bc0578f7301fe017c36f876300ed00361f790de8013003c1b7802b0812102c1f980e1027e0124086803d0fd200740438009001a005c023400d8056102401e813f01c2003c20580431caa117c024800d1eb20ef41dd82f90272086c25c866f029a024c2af404780b60394209875f0ec21ca40428205008b033c07383ad00e9003e015840b0812010c72a80e1027e01240068f5904e2011402782f9046a165c007863b0159003e015840b0812010c72a80e1003a04fc024800d1eb209c4022803d05f21b541f9810d0fd2147c28486910d52043c043826d001203940d78375001d010e070813f009200ac204840b007a1fa40068f59021a021c6e4804680570154037806900a2010c015857b093e3852037c57b00de385203bc2f905e6016c072810880b7016c06c80ab026a01da037c06900a2010c024810d007a1fa409f80e10af603ac04390d703be142c023c4df0013011c05280ed001203dc71183d10cb204aa034c0e1027e012487480b2809300f429b857b028204bc062856d00920c0a01ed0d700e2016403480e1010e01fc00e8b4b0dea07341b9806f07ba052420280a301da00543f8803c814702dc5a586fb0dbe022407c8c1d20f101fe08181cd00de037c07d80690292101400a81050246028c3f8807e80df0384043801d00de040c07d81dd01ed01be0708069010e196418083731b2601ac096806e821f043c09980ce81271a2c3264069827e053c04f813f00d2007407080930292101409481dd011e005406682e30fe202820a7c13f00d20074070809307c6027c39980b70df61b7c1d581288293007409f80e10402435c0a4806901260334080808b00820f8c1fb837508261d7c37087a5013d0526070808700e200741ee90d7040204fc5a586e10ebe004c084814385ca015a020c0cd05ca022a01ec041007a05c407b413f8042007209cc15b05f205fa09bc137020504262da8023082503861cf853b02de15ec86881c9038a038402186b5021104de3d280fa825b0f7432c811d025904d605c860f0fa20eb2099c105086a0332098d09d002500be01786710645000600081bc825300040c3412780024492092c0012181048e0008fa48237000450e4115800227ca087c00112f5042e0008960820b000452c410380022712080c00114e903ee0008aa081ef000454e40f580022a62079c001155503b60008aca81cf000456940df80022a9206cc0011579033e0008a6c818f000456e40c18002282a05fc00113ed02f60008a028157000455b40a580022ac2050c0011449027e0008a86812700044c1408f80022a2a045c00114f5021e000899e80ff0004516407b800227aa03cc001148501de0008a3880eb0004523407380022732038c00113bd01be00089d280d700044eb406980022702032c001120d018e0008a6880c300044dd405b8002297a02cc00115b1015e0008a7280ab0004568404780022a0a020c00114c500f60008a3e803f007c70940298002277c5558a9105822b72008c00112d2000e0098007020e14ec0088007020e000c259814e8007000c00381070052000401b82e7224a0394019802308261d7c3fc802680671aa41e54029800600f200fc225003d009e0008a9115b22b7432c8b1a8047000406f4017819e44f2004c0011562256c1728a62800741840018007020e0024177810506c214ec27a80170d0643ca00bc007020e024c24a81c9018e00a403a862903250026003810700060d8427a8b57012602f40144003802e001c08380090cee1034082866f0ce60d841f781eb0a76074c0ad80230c960c3c013910f0892000a013c64b01560102011c39f06c2001c08380710126002433b853b038a072404a80228013001c083853b07de074c05280090c9601dc013811b03ce02ac2aa84a302ea06cc20680328013001c08383610a760fbc03880931e3e431c251841d08c20022020ceed056e08ba001c6830cfe422400185cc80670f3c3238692804f05cc03d8f1e80470fbc0e98133024e00242b3822e801304cc0938064800f002410080070046427c4068ea5004e0e5c00480f3026a0fb47c68f170355009e1cb83090229001e011909f1a5a0304003402380022a44004871f000200240098023003a009c07a80011556016c52640278002010435480130046002401382ef13f6284c55580df02be0c041ad8bd90cd21c143a5839f06ae1a5411b80331ac1010601180130012007402380410402012e0008a12808300041ee857700822a8461e8a2c808f00040138a13000215dc1ee8041155500f600083a8806f00045264035873e1a5a011c023001100be87582450492023a011c38b05e6221c122803d04d10086000809e801300040048019013e007200cc001152100260008a73001200740118021005e0b941fb800107ba2aac56c8add149a0c0409b8018805f0084004801d0cb20b940008ff0801f000455090ad145900260008009073a) (ReplayFast.packedGroup 6 0xe001800b000e021c01080150026080400381250012041c0068761010a011c00380f2801b050c01d400b8006021c00b804a8007000429e80350cca000c038804d001614f41cf869520d2182401a864f0d4e200470188fb021a072c0e280971eda112c034400b873e000429e86951e2a41a40468019006a1994001800b000e3d0417c8071000a00241a2827101060034007400b811a01c404d82f90016030405e807b00a6045200cc0010a7a0e7c78a809b073e0be4018400f9bfe1dd2005c0190016003c82f400b801e007400c800b027e000c017807100020164215801f016e008c06886fb0c5209fc73086df076203fc10780831b2a015429e82aa801f003c177801d05fa0064005813f000601c402c8023803a00ac215400f803a0bf400c802305e6003a00cd08f003a021c00bc0250025003e00b801d00e20034065802f06d218e406b8d210236183c0314007a126001c0098201001e00dc1708056801f007401080190026003c0438201004e001c02e875f0e5200dc02b83ad00b1001e00e8131000e036c083800f010e001c204857d030a01c4021805103be23ec1bb81530df2021401e400f801e00e4003400f9902001c09f80db005a0134038801d001e02d401b400f80161dd4370875f0df61cac01380190026015c01b8413062605a2003d093000304fc00c8013018e001c0008087023a1964014801d007e0e240138143001e019417f87990302045c08340298002001c009820101e6049400e8301001f050c06380870cb2047402f4007827e000400e800300e2006400380d9009e0122003c007027e010400e4007827e031c00c8007004e04fc00e800300e2013400590670dc21d7c00780290831003e09f801d000601c400780298d520f2c0278106800f3204000c13f003a001c083805b0096004c0128001005200cc043405b802600740018060800f016c003801300c3012c00e8025010d016e00c8071018e013e03b80988087010c038404782b200f2022c04520e6015a022c071003a085402c40438232014201ec07d00b606b201dc3d7082500be01e801c80470084001401588f203d41b9808a80170964002c0050286004a002c00500260b9c0178036800b004c00a810700ea04fc00180050016008c038804b050603ca005c6a90096006400580f2802b00ec00a813f0083000c014403b827e000c00a80d9011601cc31480f1009e1aa4040400584b20012016c007020d001601d800505be0e7c822853b0a7a07fc18687fb089a00b467a8cfb00d633da01dc075027e000c00282df002e01141cf90450a7614f43fd8245020e00b4021803b19e5001629d8075020e001c002853d027e06fc0dc851f008201b40548046808304fc020806100e6026406c406185ca104409e806080db01d40838007027e0b7c0718bc9008f01b4014804680db03d4081841100dd00ee1b88046800b025c0df853d000a0db46d48dad00d611246d34005820e06e40df8d61012a0b7c00284f900761fec2318f1d06d6361c6d88355058601b4082403b827e000c0df81b9037601d40c88d4d1aca36a429d853d020e00ec6dc807f1b9e104403980d90242022a01dcf23202a372c6bd831d007602fc0af903a80ff04fc0df81bb0a7a1a1c6a68da91b960c74263808e80eb0b7c82f807505ca004a03ac20100ad01be08090ab01bd00b60418275202a00b46de806f1b8d00b601680891b7101a603a8dc71ba201a46de4075812201d403f8db8812337140358dba80ab11cc02a408988ea015203fc47100a901f6295805480ef148c02a407588d60152037c46900a901ae233805480d3119402a406587a2037200fc7a5003d0046207801080bf0f44088405b81120152018c265028d0096010801900b60f441bb80250296041c00a803100a9009617382df06ee016c31481f1032200dc875802501e6055402a80310112005483c8107031201c42958d6119d208fc6b3826704c20efa02dc14300a2015c1fc805d0ec61b7c06b8055011203f2028c0210031013e8338e3f07850136026813b011501361e883db00e501260708106808f02f40458073224e0362022c08b05ce0282021c0a701e900f60658d15001b187c00680788057007406b8056803f0084344808a801f0084078400d801a042c05d8064801b02e405a806a80130804070803d0fd2007409f857b010e003c006856d00aa00ac00f84ab03fa0384006813f003a00f43f480870ada015401583ef00121342018c0c70086016200fc03d07de1544004857b09a218840a2851d0d0a19dc14981ed1e4e081a006c00f0c4a03840438009007a1fa400e813f0af6075400f8055005600342248031008a125c2b584b901de02442104045807a00241f781ef018615ec0228561094a051433e851c808b00f400483ef03de075400f813f0af6011432283bd0c2a172431982b0806300f400483ef03de0f042b38044801f03840438009007a1fa400e813f0af60754018800f0ac60f042b380550f3e011400f802a808b002401e857b001a030c0eb80e8806304fc00c805901c2021c01e856d003a01540188377018e010e08e843d0a6219642214031807a1fa40094027804e004a015c05b0062009e1fb8056801f002401e800f004e00ac0f4403180620334047809f026a0282018c05b002e01741bb875f008e1ca408e80448057)) (q (ReplayFast.packedGroup 2 0x2e647d784ff0eba1d7c32786570e8e0354370869311f61dd403c8669023e02c4022800b026d002600980210022021c0128009000e012a004c0130042004404380250096004c00186a900a20084008808705e21d8404283770012041c02380f280171b8447d81cd0226006c1ac878b0c02019c30887d30829) (ReplayFast.packedGroup 1 0x7484780130002049c0038124800301441ee801300061aa4000800900e20734069832b010e001429e839f0832))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28022 : (runProg 6 (evenMask 217) (s28022,get4 s28022 0) p28022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h63 h80 h84 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),(R Z5259 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z130 65),Z4370,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z5611 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1894 u39 39),Z6498,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4758 u72 72) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z5992,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,Z6809,Z2217,Z2217⟩,Z3460⟩,⟨⟨Z557,(R Z4981 u100 100),Z557,Z557⟩,⟨(R u84 Z1444 84),Z6150,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R Z7408 u16 16) u80 80),(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z920 84),Z5432,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1654,Z6358,Z1654,Z1654⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨(R u1 Z206 1),Z4427,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1120,(R (R Z5675 u102 102) u112 112),Z1120,Z1120⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6554,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z478,(R Z4802 u72 72),Z478,Z478⟩,⟨Z1327,Z6038,Z1327,Z1327⟩,⟨Z2243,(R (R Z6941 u16 16) u80 80),Z2243,Z2243⟩,Z3506⟩,⟨⟨Z580,Z5058,Z580,Z580⟩,⟨(R u29 Z1468 29),Z6200,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2513 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4187 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),(R (R (R Z5472 u63 63) u100 100) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,Z6404,Z1736,Z1736⟩,(R u49 Z2902 49)⟩,⟨⟨Z281,(R (R Z4550 u63 63) u127 127),Z281,Z281⟩,⟨Z1154,(R Z5738 u112 112),Z1154,Z1154⟩,⟨Z2150,Z6636,Z2150,Z2150⟩,Z3333⟩,⟨⟨Z503,(R Z4842 u72 72),Z503,Z503⟩,⟨Z1356,Z6076,Z1356,Z1356⟩,⟨(R u45 Z2302 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3566⟩,⟨⟨(R Z612 u80 80),(R Z5122 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),Z6256,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2553 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4313,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1023 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1809 103),Z6448,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4708 u63 63) u112 112) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1203,Z5954,Z1203,Z1203⟩,⟨Z2181,Z6704,Z2181,Z2181⟩,Z3397⟩,⟨⟨Z533,(R (R (R Z4871 u72 72) u102 102) u112 112),Z533,Z533⟩,⟨Z1402,(R (R Z6112 u16 16) u80 80),Z1402,Z1402⟩,⟨(R u109 Z2322 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3616⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5208,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6302 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2591 49),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3990 u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5278 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2734⟩,⟨⟨Z159,(R Z4382 u100 100),Z159,Z159⟩,⟨(R u93 Z1088 93),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,Z6516,Z1943,Z1943⟩,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),(R Z6008 u116 116),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R Z6863 u116 116),Z2223,Z2223⟩,Z3467⟩,⟨⟨Z561,(R (R Z5001 u63 63) u127 127),Z561,Z561⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6170,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u49 Z2490 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4119 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z924 84),Z5443,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1658 u80 80),Z6368,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4466 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R (R Z5697 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u103 Z2021 103),Z6576,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3264⟩,⟨⟨Z488,(R (R (R Z4812 u63 63) u72 72) u127 127),Z488,Z488⟩,⟨Z1335,Z6048,Z1335,Z1335⟩,⟨Z2249,(R (R Z6945 u16 16) u80 80),Z2249,Z2249⟩,Z3528⟩,⟨⟨(R Z587 u16 16),Z5088,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1474 29),Z6216,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2521 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z969 84),(R (R Z5493 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6414,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z4588 u63 63) u100 100) u127 127),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1169,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1169,Z1169⟩,⟨(R Z2157 u46 46),(R Z6654 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3351⟩,⟨⟨Z507,(R (R Z4849 u72 72) u100 100),Z507,Z507⟩,⟨Z1360,Z6084,Z1360,Z1360⟩,⟨(R u45 Z2308 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3574⟩,⟨⟨(R Z616 u80 80),Z5141,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),(R Z6270 u116 116),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2557 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4318,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1032 84),(R (R Z5554 u102 102) u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1822,Z6458,Z1822,Z1822⟩,Z2999⟩,⟨⟨(R u103 Z345 103),(R Z4738 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5964,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2185,(R (R Z6764 u16 16) u80 80),Z2185,Z2185⟩,Z3427⟩,⟨⟨Z542,(R (R (R (R Z4897 u63 63) u72 72) u112 112) u127 127),Z542,Z542⟩,⟨Z1409,Z6120,Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩,⟨⟨(R Z719 u80 80),(R Z5213 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2615 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4010 u72 72) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5302 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1624,(R (R Z6344 u16 16) u80 80),Z1624,Z1624⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z166 u20 20),(R Z4388 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1102,(R (R (R Z5646 u63 63) u112 112) u127 127),Z1102,Z1102⟩,⟨(R Z1949 u46 46),Z6534,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨Z462,(R Z4772 u72 72),Z462,Z462⟩,⟨Z1307,Z6016,Z1307,Z1307⟩,⟨Z2235,(R (R Z6932 u16 16) u80 80),Z2235,Z2235⟩,Z3493⟩,⟨⟨Z565,(R Z5007 u112 112),Z565,Z565⟩,⟨(R u124 Z1452 124),Z6180,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2502 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,(R Z5454 u100 100),Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6382,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 (R u104 Z2874 104) 120)⟩,⟨⟨Z249,(R (R Z4511 u63 63) u127 127),Z249,Z249⟩,⟨Z1143,(R (R Z5712 u100 100) u112 112),Z1143,Z1143⟩,⟨(R u45 Z2095 45),Z6584,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3318⟩,⟨⟨Z495,(R (R (R Z4825 u63 63) u72 72) u127 127),Z495,Z495⟩,⟨Z1347,Z6056,Z1347,Z1347⟩,⟨Z2257,(R (R Z7069 u16 16) u80 80),Z2257,Z2257⟩,Z3545⟩,⟨⟨Z593,Z5095,Z593,Z593⟩,⟨(R u93 Z1484 93),Z6228,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R Z5516 u112 112),Z979,Z979⟩,⟨Z1765,(R Z6428 u116 116),Z1765,Z1765⟩,(R u62 Z2952 62)⟩,⟨⟨Z300,(R (R (R Z4619 u63 63) u102 102) u127 127),Z300,Z300⟩,⟨Z1191,(R (R (R (R Z5782 u63 63) u100 100) u112 112) u127 127),Z1191,Z1191⟩,⟨Z2164,(R Z6662 u116 116),Z2164,Z2164⟩,Z3359⟩,⟨⟨Z511,(R (R Z4854 u72 72) u112 112),Z511,Z511⟩,⟨Z1369,Z6092,Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3585⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5150 u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),Z6280,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2576 49),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4328,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R Z5576 u63 63) u127 127),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1832,(R Z6472 u116 116),Z1832,Z1832⟩,(R u124 Z3029 124)⟩,⟨⟨Z356,(R Z4744 u72 72),Z356,Z356⟩,⟨(R u84 Z1232 84),Z5974,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2189,(R (R Z6781 u16 16) u80 80),Z2189,Z2189⟩,Z3437⟩,⟨⟨Z546,Z4926,Z546,Z546⟩,⟨Z1414,Z6130,Z1414,Z1414⟩,⟨Z2382,Z7336,Z2382,Z2382⟩,Z3639⟩,⟨⟨Z724,Z5229,Z724,Z724⟩,⟨(R Z1552 u126 126),(R (R Z6314 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7486 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,(R Z5422 u102 102),Z900,Z900⟩,⟨(R Z1630 u16 16),Z6350,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4419 u63 63) u127 127),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1114,(R Z5658 u112 112),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6546 u116 116),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z471,(R (R (R Z4783 u63 63) u72 72) u127 127),Z471,Z471⟩,⟨Z1321,Z6024,Z1321,Z1321⟩,⟨Z2239,(R (R Z6936 u16 16) u80 80),Z2239,Z2239⟩,Z3500⟩,⟨⟨Z573,(R (R (R Z5028 u63 63) u102 102) u127 127),Z573,Z573⟩,⟨(R u84 Z1456 84),Z6190,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2509 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4143,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,(R Z5459 u112 112),Z954,Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6392,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 (R u104 Z2882 104) 120)⟩,⟨⟨Z263,Z4527,Z263,Z263⟩,⟨Z1147,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1147,Z1147⟩,⟨(R u109 Z2121 109),Z6596,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3323⟩,⟨⟨Z499,(R (R Z4833 u72 72) u112 112),Z499,Z499⟩,⟨Z1352,Z6064,Z1352,Z1352⟩,⟨Z2272,(R (R Z7075 u16 16) u80 80),Z2272,Z2272⟩,Z3553⟩,⟨⟨Z600,Z5108,Z600,Z600⟩,⟨(R u93 Z1488 93),Z6244,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4230,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1017 84),(R Z5527 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1788 u39 39),Z6436,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u62 Z2965 62)⟩,⟨⟨Z317,(R (R Z4691 u63 63) u127 127),Z317,Z317⟩,⟨Z1197,(R (R (R (R Z5810 u63 63) u102 102) u112 112) u127 127),Z1197,Z1197⟩,⟨Z2176,Z6674,Z2176,Z2176⟩,Z3382⟩,⟨⟨Z522,(R (R Z4862 u72 72) u100 100),Z522,Z522⟩,⟨Z1382,Z6104,Z1382,Z1382⟩,⟨(R u109 Z2318 109),Z7208,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3596⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2587 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4365 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z5602,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1840 u40 40),Z6484,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4753 u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5984,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2209,(R (R Z6786 u16 16) u80 80),Z2209,Z2209⟩,Z3454⟩,⟨⟨Z551,(R (R Z4965 u63 63) u127 127),Z551,Z551⟩,⟨(R (R Z1437 u20 20) u60 60),Z6142,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7401 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3645⟩,⟨⟨(R Z748 u16 16),(R (R Z5246 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,(R Z5263 u112 112),Z776,Z776⟩,⟨(R u93 Z1581 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2705 u61 61)⟩,⟨⟨Z141,Z4374,Z141,Z141⟩,⟨(R u93 Z1077 93),(R (R Z5612 u100 100) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6500,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u1 Z420 1),(R Z4761 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1278,Z5994,Z1278,Z1278⟩,⟨Z2219,Z6822,Z2219,Z2219⟩,Z3462⟩,⟨⟨Z558,(R Z4986 u112 112),Z558,Z558⟩,⟨Z1445,Z6154,Z1445,Z1445⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R Z7409 u16 16) u80 80),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z921 84),(R Z5434 u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1655 u80 80),Z6360,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u120 Z2817 120)⟩,⟨⟨Z218,(R Z4434 u102 102),Z218,Z218⟩,⟨Z1121,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1121,Z1121⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6556,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩,⟨⟨Z480,(R (R Z4803 u72 72) u100 100),Z480,Z480⟩,⟨Z1328,(R (R Z6042 u16 16) u80 80),Z1328,Z1328⟩,⟨Z2244,(R (R Z6942 u16 16) u80 80),Z2244,Z2244⟩,Z3517⟩,⟨⟨Z581,Z5062,Z581,Z581⟩,⟨(R u29 Z1469 29),Z6206,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2514 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4188 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),(R (R Z5476 u102 102) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,Z6408,Z1737,Z1737⟩,(R u113 Z2921 113)⟩,⟨⟨Z290,(R (R Z4551 u63 63) u127 127),Z290,Z290⟩,⟨Z1155,(R (R Z5742 u63 63) u127 127),Z1155,Z1155⟩,⟨Z2151,Z6640,Z2151,Z2151⟩,Z3337⟩,⟨⟨Z504,(R Z4843 u72 72),Z504,Z504⟩,⟨Z1357,(R Z6078 u116 116),Z1357,Z1357⟩,⟨(R u45 Z2303 45),Z7176,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3569⟩,⟨⟨(R Z613 u80 80),(R (R Z5126 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z6258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2554 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4314,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1026 84),(R (R Z5546 u100 100) u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1815 u100 100),Z6452,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u103 Z342 103),(R Z4733 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1204,Z5958,Z1204,Z1204⟩,⟨Z2182,(R (R Z6716 u16 16) u80 80),Z2182,Z2182⟩,Z3417⟩,⟨⟨Z536,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),Z536,Z536⟩,⟨Z1406,Z6114,Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3617⟩,⟨⟨Z714,Z5209,Z714,Z714⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6304 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2612 113),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3992 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5280 u102 102) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u62 Z2742 62)⟩,⟨⟨(R Z162 u20 20),(R Z4384 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1091,(R Z5633 u112 112),Z1091,Z1091⟩,⟨(R (R Z1945 u40 40) u46 46),Z6520,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u124 Z3094 124)⟩,⟨⟨Z455,(R Z4769 u72 72),Z455,Z455⟩,⟨(R u93 Z1292 93),Z6010,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,(R (R Z6886 u16 16) u80 80),Z2224,Z2224⟩,Z3488⟩,⟨⟨Z562,(R Z5002 u100 100),Z562,Z562⟩,⟨(R u124 Z1449 124),(R (R Z6173 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2492 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R (R Z4120 u63 63) u127 127),Z35,Z35⟩,⟨(R u84 Z925 84),Z5447,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6374,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z232 65),(R (R Z4467 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,(R (R (R Z5701 u63 63) u112 112) u127 127),Z1134,Z1134⟩,⟨(R u103 Z2022 103),(R Z6578 u116 116),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u62 Z3280 62)⟩,⟨⟨Z489,(R (R Z4816 u72 72) u100 100),Z489,Z489⟩,⟨Z1341,Z6050,Z1341,Z1341⟩,⟨Z2251,Z6972,Z2251,Z2251⟩,Z3531⟩,⟨⟨(R Z588 u16 16),Z5091,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1475 29),Z6218,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2522,(R (R Z7437 u16 16) u80 80),Z2522,Z2522⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4202,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z970 84),(R (R Z5498 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6416,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4594 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1180,(R (R Z5769 u100 100) u112 112),Z1180,Z1180⟩,⟨(R Z2158 u46 46),(R Z6656 u116 116),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3352⟩,⟨⟨Z508,(R (R Z4850 u72 72) u102 102),Z508,Z508⟩,⟨Z1362,Z6086,Z1362,Z1362⟩,⟨(R u45 Z2310 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3575⟩,⟨⟨(R Z617 u80 80),Z5142,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1497 93),(R Z6272 u116 116),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2558 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4320,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1036 84),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1826,Z6460,Z1826,Z1826⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u103 Z346 103),(R Z4739 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1228 84),Z5968,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2186,Z6766,Z2186,Z2186⟩,Z3428⟩,⟨⟨Z543,(R Z4911 u100 100),Z543,Z543⟩,⟨Z1410,Z6122,Z1410,Z1410⟩,⟨(R u109 Z2328 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3633⟩,⟨⟨(R Z720 u80 80),(R Z5217 u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2616 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u72 72) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5306 u63 63) u112 112) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z6345 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z167 u20 20),Z4398,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1107,(R Z5653 u100 100),Z1107,Z1107⟩,⟨(R (R Z1950 u40 40) u46 46),Z6536,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z465,(R Z4773 u72 72),Z465,Z465⟩,⟨Z1309,Z6018,Z1309,Z1309⟩,⟨Z2236,(R (R Z6933 u16 16) u80 80),Z2236,Z2236⟩,Z3495⟩,⟨⟨Z567,(R (R Z5011 u63 63) u127 127),Z567,Z567⟩,⟨(R u84 Z1453 84),Z6182,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u49 Z2505 49),(R (R Z7423 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,(R Z5455 u102 102),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6384,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 (R u104 Z2876 104) 120)⟩,⟨⟨Z256,(R (R Z4512 u63 63) u127 127),Z256,Z256⟩,⟨Z1144,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1144,Z1144⟩,⟨(R u109 Z2110 109),Z6586,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3319⟩,⟨⟨Z496,(R Z4827 u72 72),Z496,Z496⟩,⟨Z1348,Z6058,Z1348,Z1348⟩,⟨Z2260,(R (R Z7070 u16 16) u80 80),Z2260,Z2260⟩,Z3546⟩,⟨⟨Z594,(R (R Z5101 u63 63) u127 127),Z594,Z594⟩,⟨(R u93 Z1485 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4214 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R (R Z5520 u63 63) u127 127),Z980,Z980⟩,⟨Z1785,Z6430,Z1785,Z1785⟩,(R u62 Z2953 62)⟩,⟨⟨Z302,(R Z4656 u112 112),Z302,Z302⟩,⟨Z1193,(R (R Z5797 u102 102) u112 112),Z1193,Z1193⟩,⟨Z2170,(R Z6664 u116 116),Z2170,Z2170⟩,Z3370⟩,⟨⟨Z512,(R (R (R Z4858 u63 63) u72 72) u127 127),Z512,Z512⟩,⟨Z1370,Z6094,Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5152 u100 100) u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z6282,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2577 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4332 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R (R Z5580 u63 63) u112 112) u127 127),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1833,Z6474,Z1833,Z1833⟩,(R u124 Z3033 124)⟩,⟨⟨Z359,(R Z4745 u72 72),Z359,Z359⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5976,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2197,(R (R Z6782 u16 16) u80 80),Z2197,Z2197⟩,Z3439⟩,⟨⟨Z547,(R (R Z4936 u63 63) u127 127),Z547,Z547⟩,⟨Z1416,Z6132,Z1416,Z1416⟩,⟨(R u45 Z2383 45),Z7352,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3641⟩,⟨⟨(R Z745 u16 16),(R Z5230 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,(R (R Z6316 u16 16) u80 80),Z1553,Z1553⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7734,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4032 u72 72) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z905 u20 20),Z5424,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1631 u16 16),Z6352,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z194,(R (R Z4420 u63 63) u127 127),Z194,Z194⟩,⟨Z1116,(R (R Z5662 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z6548 u116 116),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z472,(R Z4799 u72 72),Z472,Z472⟩,⟨Z1322,Z6030,Z1322,Z1322⟩,⟨Z2240,(R (R Z6937 u16 16) u80 80),Z2240,Z2240⟩,Z3501⟩,⟨⟨Z574,(R (R Z5041 u63 63) u127 127),Z574,Z574⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6192,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u113 Z2510 113),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4152 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z955,(R (R Z5463 u63 63) u127 127),Z955,Z955⟩,⟨Z1712,Z6396,Z1712,Z1712⟩,(R u120 (R u104 Z2886 104) 120)⟩,⟨⟨Z267,(R Z4534 u112 112),Z267,Z267⟩,⟨Z1148,Z5732,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z6600,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3325⟩,⟨⟨Z500,(R (R (R Z4837 u63 63) u72 72) u127 127),Z500,Z500⟩,⟨Z1353,Z6066,Z1353,Z1353⟩,⟨(R u124 Z2278 124),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3555⟩,⟨⟨Z606,(R Z5110 u112 112),Z606,Z606⟩,⟨(R u93 Z1489 93),Z6248,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4234 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1018 84),(R (R Z5531 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,Z6438,Z1789,Z1789⟩,(R Z2970 u60 60)⟩,⟨⟨Z321,(R (R Z4692 u63 63) u127 127),Z321,Z321⟩,⟨Z1198,(R (R Z5842 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2177,Z6680,Z2177,Z2177⟩,Z3385⟩,⟨⟨Z524,(R (R (R Z4863 u72 72) u100 100) u112 112),Z524,Z524⟩,⟨Z1383,Z6106,Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z7209 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3613⟩,⟨⟨Z671,(R (R Z5177 u63 63) u127 127),Z671,Z671⟩,⟨(R u29 Z1506 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2588 49),(R (R Z7473 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4366 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),(R Z5603 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1844 u40 40),Z6488,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4754 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u120 Z1242 120),Z5986,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2210,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2210,Z2210⟩,Z3455⟩,⟨⟨Z554,(R Z4974 u112 112),Z554,Z554⟩,⟨(R u84 Z1441 84),Z6144,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2421 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3647⟩,⟨⟨(R Z771 u80 80),(R Z5253 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,(R (R Z5267 u63 63) u127 127),Z830,Z830⟩,⟨(R u93 Z1582 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2708 113)⟩,⟨⟨Z148,Z4378,Z148,Z148⟩,⟨(R u93 Z1082 93),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6508,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z434 65),(R Z4762 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z5996,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,Z6841,Z2220,Z2220⟩,Z3463⟩,⟨⟨Z559,(R (R Z4990 u63 63) u127 127),Z559,Z559⟩,⟨(R u124 Z1446 124),Z6156,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u46 46),(R (R Z7410 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u46 46),(R (R (R Z2459 u16 16) u40 40) u46 46)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z922 84),(R Z5438 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1656 u80 80),Z6362,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨(R u65 Z221 65),(R Z4452 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R Z5688 u112 112),Z1122,Z1122⟩,⟨(R u103 Z2015 103),Z6560,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩,⟨⟨Z483,(R (R Z4804 u72 72) u102 102),Z483,Z483⟩,⟨Z1330,(R (R Z6044 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2246,(R (R Z6943 u16 16) u80 80),Z2246,Z2246⟩,Z3525⟩,⟨⟨Z585,(R Z5064 u102 102),Z585,Z585⟩,⟨(R u29 Z1470 29),Z6208,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2517 113),(R (R Z7433 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4194,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z967 84),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1758,Z6410,Z1758,Z1758⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z294 u72 72),(R (R Z4552 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1158,(R (R (R Z5746 u63 63) u112 112) u127 127),Z1158,Z1158⟩,⟨Z2152,Z6644,Z2152,Z2152⟩,Z3339⟩,⟨⟨Z505,(R (R Z4844 u72 72) u112 112),Z505,Z505⟩,⟨Z1358,(R Z6080 u116 116),Z1358,Z1358⟩,⟨(R u45 Z2305 45),(R (R Z7189 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3570⟩,⟨⟨(R Z614 u80 80),(R Z5133 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),Z6260,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2555 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4315,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1820,Z6454,Z1820,Z1820⟩,(R u124 Z2988 124)⟩,⟨⟨Z343,(R Z4734 u72 72),Z343,Z343⟩,⟨Z1209,Z5960,Z1209,Z1209⟩,⟨Z2183,(R (R Z6733 u16 16) u80 80),Z2183,Z2183⟩,Z3422⟩,⟨⟨Z539,(R (R (R Z4888 u63 63) u72 72) u127 127),Z539,Z539⟩,⟨Z1407,Z6116,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3618⟩,⟨⟨Z715,Z5211,Z715,Z715⟩,⟨(R u93 Z1527 93),(R (R Z6305 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2613 113),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u127 127),(R (R Z6341 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u62 Z2751 62)⟩,⟨⟨(R Z164 u20 20),(R Z4385 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1095,(R (R Z5637 u63 63) u127 127),Z1095,Z1095⟩,⟨(R (R Z1946 u40 40) u46 46),Z6524,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R u124 Z3097 124)⟩,⟨⟨Z459,(R Z4770 u72 72),Z459,Z459⟩,⟨(R u93 Z1293 93),Z6012,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,(R (R Z6902 u16 16) u80 80),Z2225,Z2225⟩,Z3489⟩,⟨⟨Z563,Z5005,Z563,Z563⟩,⟨(R u84 Z1450 84),(R (R Z6176 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2495 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4123,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z5449 u112 112),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6376,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u103 Z2832 103)⟩,⟨⟨Z244,(R (R Z4468 u63 63) u127 127),Z244,Z244⟩,⟨Z1140,(R Z5710 u100 100),Z1140,Z1140⟩,⟨(R u103 Z2029 103),(R Z6580 u116 116),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z491,(R (R Z4817 u72 72) u102 102),Z491,Z491⟩,⟨Z1342,Z6052,Z1342,Z1342⟩,⟨Z2253,(R (R Z7053 u16 16) u80 80),Z2253,Z2253⟩,Z3533⟩,⟨⟨(R Z590 u16 16),(R Z5092 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),Z6220,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z971 84),(R (R (R Z5502 u63 63) u112 112) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1762 u100 100),Z6424,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2942⟩,⟨⟨(R Z298 u102 102),(R Z4595 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1181,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1181,Z1181⟩,⟨(R Z2159 u46 46),(R Z6658 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3353⟩,⟨⟨Z509,(R Z4852 u72 72),Z509,Z509⟩,⟨Z1363,Z6088,Z1363,Z1363⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7193 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3581⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5143 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z6276,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2574 u116 116),(R (R Z7459 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3808⟩⟩,⟨⟨⟨Z113,Z4322,Z113,Z113⟩,⟨(R (R u84 Z1037 84) u116 116),(R Z5567 u112 112),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1827,Z6468,Z1827,Z1827⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z347 u72 72),(R Z4740 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,(R (R Z5970 u16 16) u80 80),Z1229,Z1229⟩,⟨Z2187,Z6767,Z2187,Z2187⟩,Z3433⟩,⟨⟨Z544,(R (R Z4920 u63 63) u127 127),Z544,Z544⟩,⟨Z1411,Z6124,Z1411,Z1411⟩,⟨(R u109 Z2362 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3635⟩,⟨⟨(R Z721 u80 80),(R (R Z5221 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2617 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4022 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1628,(R (R Z6346 u16 16) u80 80),Z1628,Z1628⟩,(R u120 Z2773 120)⟩,⟨⟨(R u84 Z175 84),(R Z4402 u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1108,(R Z5654 u102 102),Z1108,Z1108⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6542,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨Z466,(R (R Z4775 u72 72) u102 102),Z466,Z466⟩,⟨Z1311,Z6020,Z1311,Z1311⟩,⟨Z2237,(R (R Z6934 u16 16) u80 80),Z2237,Z2237⟩,Z3496⟩,⟨⟨Z568,(R Z5014 u100 100),Z568,Z568⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6184,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u113 Z2506 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,Z5457,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6386,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 (R u104 Z2880 104) 120)⟩,⟨⟨Z261,(R Z4516 u100 100),Z261,Z261⟩,⟨Z1145,(R Z5719 u102 102),Z1145,Z1145⟩,⟨(R u109 Z2115 109),Z6588,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3320⟩,⟨⟨Z497,(R (R Z4829 u72 72) u102 102),Z497,Z497⟩,⟨Z1349,Z6060,Z1349,Z1349⟩,⟨(R Z2266 u60 60),(R (R Z7071 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3547⟩,⟨⟨Z595,Z5103,Z595,Z595⟩,⟨(R u93 Z1486 93),Z6238,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3762⟩⟩,⟨⟨⟨Z87,(R Z4220 u102 102),Z87,Z87⟩,⟨Z988,(R Z5522 u100 100),Z988,Z988⟩,⟨(R Z1786 u39 39),Z6432,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u62 Z2963 62)⟩,⟨⟨Z303,(R (R Z4671 u63 63) u127 127),Z303,Z303⟩,⟨Z1195,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1195,Z1195⟩,⟨Z2171,(R Z6666 u116 116),Z2171,Z2171⟩,Z3373⟩,⟨⟨Z518,(R (R (R Z4859 u72 72) u100 100) u102 102),Z518,Z518⟩,⟨Z1380,Z6096,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z6284,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2578 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4334 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z5593 u112 112),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1834,Z6476,Z1834,Z1834⟩,(R u124 Z3034 124)⟩,⟨⟨Z365,(R (R (R Z4750 u63 63) u72 72) u127 127),Z365,Z365⟩,⟨(R u120 Z1236 120),Z5978,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2198,(R (R Z6783 u16 16) u80 80),Z2198,Z2198⟩,Z3451⟩,⟨⟨Z548,Z4952,Z548,Z548⟩,⟨Z1419,Z6134,Z1419,Z1419⟩,⟨(R u45 Z2386 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3642⟩,⟨⟨(R Z746 u16 16),(R (R Z5234 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7748 u116 116),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4045 u63 63) u72 72) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z906 u20 20),(R Z5426 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1632 u16 16),Z6354,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,⟨⟨(R u1 Z195 1),Z4422,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1118,(R (R Z5667 u100 100) u112 112),Z1118,Z1118⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6550,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u62 Z3169 62)⟩,⟨⟨Z475,(R Z4800 u72 72),Z475,Z475⟩,⟨Z1323,Z6034,Z1323,Z1323⟩,⟨Z2241,(R (R Z6939 u16 16) u80 80),Z2241,Z2241⟩,Z3503⟩,⟨⟨Z575,(R (R Z5046 u63 63) u127 127),Z575,Z575⟩,⟨(R u124 Z1458 124),Z6194,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2511 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4156 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R (R Z5464 u100 100) u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,Z6398,Z1723,Z1723⟩,(R u120 (R Z2888 u116 116) 120)⟩,⟨⟨Z268,(R Z4536 u112 112),Z268,Z268⟩,⟨Z1149,(R Z5733 u112 112),Z1149,Z1149⟩,⟨Z2136,(R Z6630 u116 116),Z2136,Z2136⟩,Z3327⟩,⟨⟨Z501,(R Z4838 u72 72),Z501,Z501⟩,⟨Z1354,Z6068,Z1354,Z1354⟩,⟨(R u124 Z2284 124),(R (R Z7079 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3563⟩,⟨⟨Z607,(R (R Z5114 u63 63) u127 127),Z607,Z607⟩,⟨(R u93 Z1490 93),Z6252,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4251 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1020 84),Z5536,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1791 u39 39),Z6440,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4706 u63 63) u112 112) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1199,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1199,Z1199⟩,⟨Z2179,Z6692,Z2179,Z2179⟩,Z3393⟩,⟨⟨Z525,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z525,Z525⟩,⟨Z1394,Z6108,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z7231,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3614⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5182 u63 63) u127 127),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6298 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2589 49),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4367 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R (R Z5607 u63 63) u127 127),Z1065,Z1065⟩,⟨(R u45 Z1879 45),Z6494,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u124 Z3081 124)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4755 u72 72),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5988,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2211,(R (R Z6791 u16 16) u80 80),Z2211,Z2211⟩,Z3456⟩,⟨⟨Z555,(R (R Z4978 u63 63) u127 127),Z555,Z555⟩,⟨Z1442,(R Z6146 u116 116),Z1442,Z1442⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7404 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3649⟩,⟨⟨(R Z772 u80 80),(R (R Z5257 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2682 49),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3980 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z6337 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2731⟩,⟨⟨Z152,Z4380,Z152,Z152⟩,⟨(R u93 Z1083 93),(R (R Z5620 u102 102) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1934,(R Z6512 u116 116),Z1934,Z1934⟩,(R u124 Z3090 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4763 u72 72) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z6004,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,Z6849,Z2222,Z2222⟩,Z3464⟩,⟨⟨Z560,Z4991,Z560,Z560⟩,⟨(R u84 Z1447 84),Z6164,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u46 46),(R (R Z7412 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u46 46),(R (R (R Z2461 u16 16) u40 40) u46 46)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4104 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z923 84),(R (R Z5442 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1657 u80 80),Z6366,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4465 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1132,(R (R Z5692 u63 63) u127 127),Z1132,Z1132⟩,⟨(R u103 Z2016 103),Z6564,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z486,(R Z4806 u72 72),Z486,Z486⟩,⟨Z1332,Z6046,Z1332,Z1332⟩,⟨Z2247,(R (R Z6944 u16 16) u80 80),Z2247,Z2247⟩,Z3527⟩,⟨⟨(R Z586 u16 16),(R (R Z5072 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1473 29),(R Z6210 u116 116),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2519 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z968 84),(R Z5489 u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6412,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4587 u63 63) u100 100) u127 127),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1167,(R (R Z5754 u100 100) u102 102),Z1167,Z1167⟩,⟨Z2156,Z6648,Z2156,Z2156⟩,Z3340⟩,⟨⟨Z506,(R (R (R Z4848 u63 63) u72 72) u127 127),Z506,Z506⟩,⟨Z1359,Z6082,Z1359,Z1359⟩,⟨(R u45 Z2306 45),(R (R Z7190 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3572⟩,⟨⟨Z615,(R (R Z5137 u63 63) u127 127),Z615,Z615⟩,⟨(R u93 Z1495 93),Z6268,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4316,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1029 84),(R Z5552 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1821,Z6456,Z1821,Z1821⟩,(R Z2997 u126 126)⟩,⟨⟨(R u103 Z344 103),(R Z4736 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1215,Z5962,Z1215,Z1215⟩,⟨Z2184,Z6752,Z2184,Z2184⟩,Z3424⟩,⟨⟨Z541,(R (R (R Z4893 u63 63) u72 72) u127 127),Z541,Z541⟩,⟨Z1408,Z6118,Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3619⟩,⟨⟨(R Z718 u80 80),(R Z5212 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2614 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5297 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z6342 u16 16) u80 80),Z1606,Z1606⟩,(R u62 Z2754 62)⟩,⟨⟨(R Z165 u20 20),(R Z4387 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1099,(R (R Z5642 u63 63) u127 127),Z1099,Z1099⟩,⟨(R (R Z1948 u40 40) u46 46),Z6528,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨Z460,(R Z4771 u72 72),Z460,Z460⟩,⟨Z1304,Z6014,Z1304,Z1304⟩,⟨Z2230,(R (R Z6917 u16 16) u80 80),Z2230,Z2230⟩,Z3491⟩,⟨⟨Z564,Z5006,Z564,Z564⟩,⟨Z1451,Z6178,Z1451,Z1451⟩,⟨(R u49 Z2497 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R (R Z5453 u63 63) u127 127),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6378 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨Z247,Z4471,Z247,Z247⟩,⟨Z1142,(R Z5711 u100 100),Z1142,Z1142⟩,⟨(R u45 Z2084 45),Z6582,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3317⟩,⟨⟨Z492,(R Z4819 u72 72),Z492,Z492⟩,⟨Z1344,Z6054,Z1344,Z1344⟩,⟨Z2255,(R (R Z7068 u16 16) u80 80),Z2255,Z2255⟩,Z3536⟩,⟨⟨(R Z591 u16 16),(R Z5093 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6224,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2524 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4210,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z972 84),(R Z5512 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1763 u102 102),(R Z6426 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2946⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R (R Z4618 u63 63) u102 102) u127 127),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1186,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1186,Z1186⟩,⟨(R Z2162 u46 46),(R Z6660 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3357⟩,⟨⟨Z510,(R Z4853 u72 72),Z510,Z510⟩,⟨Z1368,Z6090,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3582⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5147 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z6278,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2575,(R (R Z7460 u16 16) u80 80),Z2575,Z2575⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4326,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z5571 u63 63) u127 127),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1828,(R Z6470 u116 116),Z1828,Z1828⟩,(R u124 Z3028 124)⟩,⟨⟨Z354,(R (R Z4741 u72 72) u100 100),Z354,Z354⟩,⟨(R u120 Z1231 120),(R (R Z5972 u16 16) u80 80),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2188,Z6770,Z2188,Z2188⟩,Z3434⟩,⟨⟨Z545,Z4922,Z545,Z545⟩,⟨Z1413,Z6128,Z1413,Z1413⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),Z7323,(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,Z3637⟩,⟨⟨Z722,Z5224,Z722,Z722⟩,⟨(R u93 Z1534 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2626 u116 116),(R (R Z7485 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R Z5421 u100 100),Z883,Z883⟩,⟨(R Z1629 u16 16),(R (R Z6348 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨(R u84 Z181 84),(R (R Z4418 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1111,Z5656,Z1111,Z1111⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6544,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨Z470,(R Z4777 u72 72),Z470,Z470⟩,⟨Z1316,Z6022,Z1316,Z1316⟩,⟨Z2238,(R (R Z6935 u16 16) u80 80),Z2238,Z2238⟩,Z3498⟩,⟨⟨Z569,(R (R (R Z5020 u63 63) u100 100) u127 127),Z569,Z569⟩,⟨(R u124 Z1455 124),Z6188,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2507 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z5458,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6388,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2881 120)⟩,⟨⟨Z262,(R Z4520 u102 102),Z262,Z262⟩,⟨Z1146,(R (R Z5720 u102 102) u112 112),Z1146,Z1146⟩,⟨(R u109 Z2116 109),Z6592,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3321⟩,⟨⟨Z498,(R Z4831 u72 72),Z498,Z498⟩,⟨Z1350,Z6062,Z1350,Z1350⟩,⟨(R u124 Z2271 124),(R (R Z7073 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3550⟩,⟨⟨Z599,Z5104,Z599,Z599⟩,⟨(R u93 Z1487 93),Z6240,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),(R (R Z7443 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4227,Z88,Z88⟩,⟨(R u84 Z1016 84),Z5526,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1787 u39 39),Z6434,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u62 Z2964 62)⟩,⟨⟨Z308,(R (R Z4672 u63 63) u127 127),Z308,Z308⟩,⟨Z1196,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1196,Z1196⟩,⟨Z2173,(R Z6668 u116 116),Z2173,Z2173⟩,Z3375⟩,⟨⟨Z519,(R (R Z4861 u72 72) u100 100),Z519,Z519⟩,⟨Z1381,Z6102,Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3595⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5160 u102 102) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6288,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2579 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4336 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R (R Z5597 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1838,Z6478,Z1838,Z1838⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z374 u16 16),(R Z4751 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1238 84),Z5980,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2199,(R (R Z6784 u16 16) u80 80),Z2199,Z2199⟩,Z3452⟩,⟨⟨Z550,(R Z4957 u102 102),Z550,Z550⟩,⟨Z1425,Z6136,Z1425,Z1425⟩,⟨(R u45 Z2395 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3644⟩,⟨⟨(R Z747 u16 16),(R Z5242 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7776 u116 116),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z907 u20 20),(R (R Z5430 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1653 u80 80),Z6356,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨(R u1 Z200 1),Z4426,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1119,(R Z5673 u102 102),Z1119,Z1119⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6552,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩,⟨⟨Z476,(R Z4801 u72 72),Z476,Z476⟩,⟨Z1325,Z6036,Z1325,Z1325⟩,⟨Z2242,(R (R (R Z6940 u16 16) u80 80) u116 116),Z2242,Z2242⟩,Z3505⟩,⟨⟨Z579,(R (R (R Z5050 u63 63) u112 112) u127 127),Z579,Z579⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6198,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u113 Z2512 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4186 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z958 u20 20),(R (R Z5468 u100 100) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1735,Z6402,Z1735,Z1735⟩,(R u49 Z2895 49)⟩,⟨⟨Z270,(R (R Z4549 u63 63) u127 127),Z270,Z270⟩,⟨Z1151,(R (R Z5737 u63 63) u127 127),Z1151,Z1151⟩,⟨Z2146,(R Z6632 u116 116),Z2146,Z2146⟩,Z3328⟩,⟨⟨Z502,(R (R Z4840 u72 72) u102 102),Z502,Z502⟩,⟨Z1355,Z6074,Z1355,Z1355⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R Z7080 u16 16) u80 80),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3564⟩,⟨⟨Z611,(R Z5117 u100 100),Z611,Z611⟩,⟨(R u93 Z1491 93),Z6254,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4252 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1021 84),(R Z5537 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z1808 103),Z6444,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z340,(R (R (R Z4707 u63 63) u112 112) u127 127),Z340,Z340⟩,⟨Z1201,(R (R (R Z5856 u63 63) u112 112) u127 127),Z1201,Z1201⟩,⟨Z2180,Z6696,Z2180,Z2180⟩,Z3395⟩,⟨⟨Z531,(R (R Z4869 u72 72) u102 102),Z531,Z531⟩,⟨Z1395,(R (R Z6110 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3615⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z5186 u63 63) u112 112) u127 127),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1508 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2590 49),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4368 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R Z5610 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),Z6496,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4757 u72 72),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1254,Z5990,Z1254,Z1254⟩,⟨Z2212,(R (R Z6792 u16 16) u80 80),Z2212,Z2212⟩,Z3458⟩,⟨⟨Z556,Z4980,Z556,Z556⟩,⟨(R u124 Z1443 124),(R Z6148 u116 116),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2456 u40 40) u46 46),(R (R (R Z7405 u16 16) u80 80) u116 116),(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,Z3651⟩,⟨⟨(R Z773 u80 80),(R Z5258 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2687 49),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28022 ok28022)
