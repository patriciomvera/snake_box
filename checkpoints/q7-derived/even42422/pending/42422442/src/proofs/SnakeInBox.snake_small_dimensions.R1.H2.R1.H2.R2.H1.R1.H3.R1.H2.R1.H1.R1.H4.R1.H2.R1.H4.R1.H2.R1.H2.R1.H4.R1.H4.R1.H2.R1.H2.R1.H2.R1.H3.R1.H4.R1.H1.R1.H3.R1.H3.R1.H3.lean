import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s31554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 972861642219094152) (lf 900814494077878316) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57730333745223) (lf 16846028880) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 12348883000) (lf 1990885) (lf 1990885))) (node (node (lf 13356032135) (lf 900814488306475052) (lf 13356032135) (lf 13356032135)) (node (lf 12416589989) (lf 963886880167477332) (lf 12416589989) (lf 12416589989)) (node (lf 8707854109071898083468) (lf 1130517867491098672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13429720636300764741676)) (node (node (lf 7527046286980976582788) (lf 864785696119160848) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308936883) (lf 1062934733338279944) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530437) (lf 118757658525784) (lf 119311307530437) (lf 119311307530437)) (lf 17248985273)) (node (node (lf 99516071190675) (lf 7896017195049270280216) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056363) (lf 1130534357884059662) (lf 2056363) (lf 2056363)) (node (lf 14564270233) (lf 1153051256375050252) (lf 14564270233) (lf 14564270233)) (lf 3211569))) (node (node (node (lf 1204363) (lf 774698305241579536) (lf 1204363) (lf 1204363)) (node (lf 846763051944411276) (lf 123157517418592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 110514274869385) (lf 792723704772952100) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 118761215164496) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 109964250497096) (lf 13490004101) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 109964049170504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978771065159878) (lf 1130522266074546232) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16040960209)) (node (node (lf 11745353871) (lf 900825488254631952) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025301) (lf 747682759690207244) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1130537662727225452) (lf 1761367) (lf 1761367)) (lf 2105537)) (node (node (lf 7822122132367603810436) (lf 774706007795662876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 565315) (lf 1130512368053829652) (lf 565315) (lf 565315)) (node (lf 2056403) (lf 114359142055956) (lf 2056403) (lf 2056403)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 900827138058944536) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 7379508371979579588652) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15772262603) (lf 1098968479434702884) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 135255768875116) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 5756068777307456864272) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488437388) (lf 1008922877649223764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712329) (lf 1130533261996294212) (lf 1712329) (lf 1712329)) (lf 16577896691)) (node (node (lf 97316511015053) (lf 7526974227183351070744) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107986675685277862) (lf 1062934733606715404) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804116164759) (lf 108860778528776) (lf 135804116164759) (lf 135804116164759)) (lf 3293449)) (node (node (lf 118208171532435) (lf 810743600907714588) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377215173) (lf 747682760361295894) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321431) (lf 7305658333195195957270) (lf 15101321431) (lf 15101321431)) (lf 3277145))) (node (node (node (lf 4764803079) (lf 13087719582) (lf 4764803079) (lf 4764803079)) (node (lf 1324114368157466630) (lf 918833291707646004) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871749) (lf 137999850209318) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621353597059760200) (lf 1153040265822011472) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835723) (lf 864776900026007568) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953460911) (lf 747682759421771784) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1071965573368102982) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 10134659219) (lf 7379472332187444281368) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 1130494775464869902) (lf 12953526453) (lf 12953526453)) (node (lf 12691760790363645214744) (lf 1153035862943596552) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3440925)) (node (node (lf 48929945346057) (lf 918839887569453084) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217821732469624815622) (lf 1098963531296833558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474257) (lf 108862791794726) (lf 141302345474257) (lf 141302345474257)) (lf 3309929)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 972878684850651272) (lf 109962841014344) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729796874309) (lf 2056296) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 118760409858116) (lf 1990887) (lf 1990887))) (node (node (lf 9739988966106397196292) (lf 13087719598) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 918834391621926964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040730823) (lf 1062946279485440048) (lf 16040730823) (lf 16040730823)) (lf 15906676909)) (node (node (lf 9731956875) (lf 810743600102408208) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 1098963530357309448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 1130534362850115672) (lf 134704738771141) (lf 134704738771141)) (lf 140753999134904)) (node (node (lf 117110136283283) (lf 954863186761908248) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 10403086356) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 96766553096206) (lf 680011) (lf 680011)) (lf 3211577))) (node (node (node (lf 1597587) (lf 107215269789712) (lf 1597587) (lf 1597587)) (node (lf 8117414155484147122316) (lf 117660630368342) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119311039013061) (lf 882795697320525860) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 134154378182736) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490135177) (lf 123158390112352) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416781) (lf 918844287360794696) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978771065127054) (lf 1130534360702631992) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16040730801)) (node (node (lf 26939175854093) (lf 1008911879311720464) (lf 26939175854093) (lf 26939175854093)) (node (lf 6936804533563976614036) (lf 828747552983023628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 76974940848136) (lf 65426780905495) (lf 65426780905495)) (lf 3187075)) (node (node (lf 7822230220957885309060) (lf 105563720744988) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1630403) (lf 1130522263658627092) (lf 1630403) (lf 1630403)) (node (lf 9224371956932425629850) (lf 17181081620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 774708756574732316) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 105565331488812) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 792724804284579878) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 17181868148) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 6641512492847125954576) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 7896161336625625464904) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712273) (lf 1130537660042870852) (lf 1712273) (lf 1712273)) (lf 16577880243)) (node (node (lf 97316510998665) (lf 774706007527227416) (lf 97316510998665) (lf 97316510998665)) (node (lf 171527639564312) (lf 1098963530625744908) (lf 171527639564312) (lf 171527639564312)) (node (lf 9076798002144061571222) (lf 135249057988616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 118209782210711) (lf 963865988238589980) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747289221) (lf 882790749182656534) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 891795196571336726) (lf 14967038111) (lf 14967038111)) (lf 3375457))) (node (node (node (lf 2617434119) (lf 109964250300488) (lf 2617434119) (lf 2617434119)) (node (lf 15503581351) (lf 109963378016328) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 1130534359494672422) (lf 114912724033677) (lf 114912724033677)) (lf 197919140266056)) (node (node (lf 95118293082253) (lf 7895909104260166680592) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 828747552714588168) (lf 11879702673) (lf 11879702673)) (node (lf 16309215443) (lf 1130538759688732742) (lf 16309215443) (lf 16309215443)) (lf 16577880247)) (node (node (lf 14161207443) (lf 810743600639279128) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 1130511268139532302) (lf 12953526425) (lf 12953526425)) (node (lf 15101272279) (lf 96766418878476) (lf 15101272279) (lf 15101272279)) (lf 3195173)) (node (node (lf 48932092846101) (lf 7527172387765978988572) (lf 48932092846101) (lf 48932092846101)) (node (lf 127008023060679) (lf 16845668388) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564942040) (lf 135251071254566) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 1269899) (lf 100067639017524) (lf 1269899) (lf 1269899)) (node (lf 57729259970569) (lf 16846274670) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 17181474884) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143287027277828) (lf 109964250431560) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101166882275464) (lf 963875885453852724) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040730767) (lf 1130537658700693552) (lf 16040730767) (lf 16040730767)) (lf 201218077835366)) (node (node (lf 10671497359) (lf 954858788178526224) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864341) (lf 698136016963354636) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 138004547862632) (lf 134705007206549) (lf 134705007206549)) (lf 140753864687800)) (node (node (lf 99516071190661) (lf 954868684320047128) (lf 99516071190661) (lf 99516071190661)) (node (lf 12684992669) (lf 747682760227078164) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 118756785979406) (lf 1810635) (lf 1810635)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 954852740864573456) (lf 1409359877) (lf 1409359877)) (node (lf 999886538786652302) (lf 963880282023968840) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 972891882211819716) (lf 972867689868099620) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16443613413) (lf 129756868477016) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 963880284506996808) (lf 5033287691) (lf 5033287691)) (node (lf 130304007577765) (lf 918844288031883336) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388905489) (lf 1130512371275055172) (lf 44535388905489) (lf 44535388905489)) (lf 17248690353)) (node (node (lf 44533509398543) (lf 7896125277042280857616) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 891797947766325260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 6124994647185017716744) (lf 119311441748167) (lf 119311441748167)) (lf 3293443)) (node (node (lf 100615582834835) (lf 963857192145567772) (lf 100615582834835) (lf 100615582834835)) (node (lf 46734412161093) (lf 1071941933398343700) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 1153055654958497812) (lf 14832804045) (lf 14832804045)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 878300893853155356) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 918839888643194924) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 1130511269750145062) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 936849884542795832) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 7526956208386795044880) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953480082833550) (lf 1130481580922486792) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101206733) (lf 936857584546742342) (lf 15101206733) (lf 15101206733)) (lf 7852433461)) (node (node (lf 792713258540826760) (lf 900806797093830680) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416639157) (lf 140747891376140) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 828737105206640648) (lf 1777753) (lf 1777753)) (lf 3522833)) (node (node (lf 7896026205551489900690) (lf 7896017197248293535772) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7822338331541218279556) (lf 936833944711200790) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556818520) (lf 107763145932836) (lf 193520556818520) (lf 193520556818520)) (lf 3490145))) (node (node (node (lf 10134560903) (lf 95669055676460) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 112163072360524) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 1130538757541249062) (lf 121509793800333) (lf 121509793800333)) (lf 7315742795)) (node (node (lf 112710479093893) (lf 105563720646672) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 891797947497889800) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 114359612014672) (lf 1744981) (lf 1744981)) (lf 1112522164304265398)) (node (node (lf 29139004465171) (lf 954858788715397144) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548467) (lf 1130517865209397262) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 118756651761676) (lf 123709622493385) (lf 123709622493385)) (lf 3326245)) (node (node (lf 101715094462613) (lf 7822338307344378200092) (lf 101715094462613) (lf 101715094462613)) (node (lf 1646665) (lf 16845766704) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 118759067680816) (lf 843877) (lf 843877)) (lf 3244399)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 19059154964) (lf 954862087652933684) (lf 19059154964) (lf 19059154964)) (node (lf 57730333745161) (lf 2097307) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 129755660517446) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004103) (lf 107215270084660) (lf 13490004103) (lf 13490004103)) (node (lf 15772000427) (lf 7822338320538517733428) (lf 15772000427) (lf 15772000427)) (node (lf 16040845511) (lf 891813891691561016) (lf 16040845511) (lf 16040845511)) (lf 16040911023)) (node (node (lf 11745222795) (lf 7527082309176361648144) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 10403020812) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 138005084799080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3113068)) (node (node (lf 117108525670533) (lf 7822320290746845429784) (lf 117108525670533) (lf 117108525670533)) (node (lf 140750441906360) (lf 1130504671472320532) (lf 140750441906360) (lf 140750441906360)) (node (lf 1827019) (lf 82473304375316) (lf 1827019) (lf 1827019)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 878296495538143256) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 918829993038544940) (lf 1368227) (lf 1368227)) (node (lf 972891882211803272) (lf 1062939682415673380) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16443547813) (lf 15838576744) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 1008918479804039244) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 954875284074168396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432137) (lf 1130522266879852612) (lf 14027432137) (lf 14027432137)) (lf 1153052362329948336)) (node (node (lf 44533509398537) (lf 6641530511643681980440) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 972862741059141644) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 675614717875765256) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 118208171548823) (lf 864785696924467228) (lf 118208171548823) (lf 118208171548823)) (node (lf 97926681115943859833552900) (lf 10403102742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826911) (lf 114359276273686) (lf 1826911) (lf 1826911)) (lf 3391829))) (node (node (node (lf 1105927) (lf 918841536836894748) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 7822338316140471222316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12248998395249496195084) (lf 1130517866820010022) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781959) (lf 1153035866970128452) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743115) (lf 6346382602065745772560) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 10402988040) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 108862053875782) (lf 123709085524113) (lf 123709085524113)) (lf 16443547861)) (node (node (lf 936845489248256136) (lf 783720903363362840) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1515703) (lf 16845488142) (lf 1515703) (lf 1515703)) (node (lf 53332287348761) (lf 1153029265873731592) (lf 53332287348761) (lf 53332287348761)) (lf 3326231)) (node (node (lf 1253401) (lf 918834390011314204) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 137998776467478) (lf 1630279) (lf 1630279)) (node (lf 141302345490649) (lf 11006705700) (lf 141302345490649) (lf 141302345490649)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 878300894926897196) (lf 11208351879) (lf 11208351879)) (node (lf 11208532105) (lf 954873083842953288) (lf 11208532105) (lf 11208532105)) (node (lf 8117504253868195217548) (lf 1130511270421233712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224444023324234301610)) (node (node (lf 7526974222789667537028) (lf 963857191340261392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450129) (lf 972862740790706184) (lf 1450129) (lf 1450129)) (node (lf 64327403610133) (lf 1071971070926241872) (lf 64327403610133) (lf 64327403610133)) (lf 17249001689)) (node (node (lf 46732801187861) (lf 864790094702608408) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 137998239596558) (lf 1466539) (lf 1466539)) (node (lf 119311307448473) (lf 17181016076) (lf 119311307448473) (lf 119311307448473)) (lf 3260711)) (node (node (lf 119307280490633) (lf 95669055635500) (lf 119307280490633) (lf 119307280490633)) (node (lf 40136939708425) (lf 16845930564) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 107764488110136) (lf 942183) (lf 942183)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3277175) (lf 90117) (lf 90117)) (node (lf 972878684850667668) (lf 98967724736564) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 48933166964745) (lf 14496784472) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 135252279214136) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 900827139401121836) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 1008923975952891990) (lf 11879620745) (lf 11879620745)) (node (lf 14027415751) (lf 1130522265537675312) (lf 14027415751) (lf 14027415751)) (lf 15906726093)) (node (node (lf 1171471) (lf 7379472327789397770256) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 1130533257969762312) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 138003205652568) (lf 134704470319301) (lf 134704470319301)) (lf 16443449529)) (node (node (lf 117108257235091) (lf 8264952076524132401176) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056347) (lf 1107970730014720014) (lf 2056347) (lf 2056347)) (node (lf 8265118743802991411352) (lf 82472901722126) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3244337))) (node (node (node (lf 1335435) (lf 878296495001272336) (lf 1335435) (lf 1335435)) (node (lf 990878240020267148) (lf 109964048973896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119311039013063) (lf 1130500274499485732) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 13959495760) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268844169) (lf 109964250579016) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 112163072426060) (lf 1417261) (lf 1417261)) (node (lf 999913480043151502) (lf 138001058168888) (lf 999913480043151502) (lf 999913480043151502)) (lf 16040960177)) (node (node (lf 6420178585566483398790) (lf 918839886764146704) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 1130494775330652172) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1130537662861443182) (lf 65426915254343) (lf 65426915254343)) (lf 17248821441)) (node (node (lf 7822230220957885309074) (lf 95668116095004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 581699) (lf 936833944576983060) (lf 581699) (lf 581699)) (node (lf 1728667) (lf 118757188632596) (lf 1728667) (lf 1728667)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 918841536568459288) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 7527082324569524437036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980235) (lf 1130537657895387172) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 135255903092846) (lf 7986815079) (lf 7986815079))) (node (node (lf 42332338626571) (lf 711652313672122384) (lf 42332338626571) (lf 42332338626571)) (node (lf 97318524477583) (lf 1008923977160851542) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 1071964473856475204) (lf 14027399313) (lf 14027399313)) (lf 16443662547)) (node (node (lf 114908697059469) (lf 7822122132363240767512) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986675685277846) (lf 1130533258238197772) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135804116066455) (lf 114358336749576) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 118209782145171) (lf 105564794486812) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111478853765) (lf 1130494776001740822) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 7674728322658879438870) (lf 1843423) (lf 1843423)) (lf 3359067))) (node (node (node (lf 1543626759) (lf 12886237342) (lf 1543626759) (lf 1543626759)) (node (lf 1324114368157466630) (lf 954862088726675508) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 112713566560397) (lf 1062940781927301158) (lf 112713566560397) (lf 112713566560397)) (node (lf 197919140266084) (lf 140751447851088) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 86321394720901) (lf 7379400270195359711248) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450159) (lf 1130494775062216712) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 1130534361642156102) (lf 14430150867) (lf 14430150867)) (lf 7986896983)) (node (node (lf 12013707411) (lf 7527046284777389129752) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 792718756098211854) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764553) (lf 78074720927756) (lf 119311441764553) (lf 119311441764553)) (lf 3490077)) (node (node (lf 48932092846103) (lf 954868684588482588) (lf 48932092846103) (lf 48932092846103)) (node (lf 14430052551) (lf 1130537656955863062) (lf 14430052551) (lf 14430052551)) (node (lf 141302345441489) (lf 114360350015526) (lf 141302345441489) (lf 141302345441489)) (lf 3342697)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 1286299) (lf 112161864269900) (lf 1286299) (lf 1286299)) (node (lf 44535120437257) (lf 15838961772) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 13154189380) (lf 1892547) (lf 1892547))) (node (node (lf 9740205138888510980100) (lf 12886327459) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 963870387895713844) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027382927) (lf 1130533260654116912) (lf 14027382927) (lf 14027382927)) (lf 15906480301)) (node (node (lf 87420906365063) (lf 105564794388496) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 1130537656016338952) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1130537661385048152) (lf 119311307415701) (lf 119311307415701)) (lf 1153056760913395896)) (node (node (lf 86321931657349) (lf 963870386016665624) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559197) (lf 16845537300) (lf 12953559197) (lf 12953559197)) (node (lf 190221820510282) (lf 107761669537806) (lf 190221820510282) (lf 190221820510282)) (lf 3277113))) (node (node (node (lf 7158066364012550996100) (lf 900809545336029200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87421510402190) (lf 123158188507232) (lf 87421510402190) (lf 87421510402190)) (node (lf 114912455598217) (lf 1130511269615927332) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 135253889826896) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 918844286085726280) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 954873084379824200) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 1130537659237564472) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17248919761)) (node (node (lf 44531361898509) (lf 7527172381168909221904) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 1130504670935449612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 78074452492296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 1237015) (lf 900806797362266140) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 85222084116500) (lf 1663171) (lf 1663171)) (node (lf 15101305045) (lf 7674674278363839266836) (lf 15101305045) (lf 15101305045)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 878296495806578716) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 900819992575541292) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 1130500274633703462) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927719) (lf 1153018272636338212) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 819738704729014288) (lf 42333143965709) (lf 42333143965709)) (node (lf 792729753094504590) (lf 698134917183275016) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085556937) (lf 1107993270875504708) (lf 123709085556937) (lf 123709085556937)) (lf 9224480056519836713138)) (node (node (lf 114908697043081) (lf 95668116062232) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115288719541) (lf 1130537656284774412) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 7305658325498614562824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 118209782145159) (lf 819754098697338908) (lf 118209782145159) (lf 118209782145159)) (node (lf 125907840311429) (lf 1130511268676403222) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826975) (lf 936831192845123606) (lf 1826975) (lf 1826975)) (lf 3408225))) (node (node (node (lf 4764917767) (lf 112163273556044) (lf 4764917767) (lf 4764917767)) (node (lf 15503646887) (lf 117659959410774) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301325) (lf 1098969578946330662) (lf 121510062301325) (lf 121510062301325)) (lf 197919140249672)) (node (node (lf 112710479126669) (lf 774706006990356496) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460909) (lf 1130504670667014152) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 140754334302278) (lf 14430134419) (lf 14430134419)) (lf 16577781975)) (node (node (lf 7748434236364146507923) (lf 105564794454040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 891797947900542990) (lf 1581241) (lf 1581241)) (node (lf 123709622509721) (lf 107761535320076) (lf 123709622509721) (lf 123709622509721)) (lf 3227941)) (node (node (lf 48932092846089) (lf 7822320292945868685340) (lf 48932092846089) (lf 48932092846089)) (node (lf 15503909063) (lf 11141341222) (lf 15503909063) (lf 15503909063)) (node (lf 1153045214564942032) (lf 107763951239216) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 105565197156404) (lf 1286173) (lf 1286173)) (node (lf 57730333810761) (lf 16846323828) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925283) (lf 114362497499206) (lf 1925283) (lf 1925283))) (node (node (lf 9731907719) (lf 112161863598115) (lf 9731907719) (lf 9731907719)) (node (lf 101166882259080) (lf 7527172400960118521908) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040681671) (lf 1130538758212337712) (lf 16040681671) (lf 16040681671)) (lf 1958123)) (node (node (lf 11745239183) (lf 963865987433283600) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 698139315498287116) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 130852286480488) (lf 134704470204565) (lf 134704470204565)) (lf 2056435)) (node (node (lf 117108257235077) (lf 963875883574804504) (lf 117108257235077) (lf 117108257235077)) (node (lf 864795044384964764) (lf 1130494775867523092) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056413) (lf 9530310670) (lf 2056413) (lf 2056413)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 954870333050617872) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 963882481047224396) (lf 303139) (lf 303139)) (node (lf 936859236700815496) (lf 1130522264732368932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676933) (lf 130856380121176) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 1008916280780783688) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 954873085050912840) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 936856485035114564) (lf 53331750395921) (lf 53331750395921)) (lf 140753462198480)) (node (node (lf 26939175837705) (lf 711654513232281624) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424645268) (lf 1130512367516958732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 7231799291609604079624) (lf 119311441748119) (lf 119311441748119)) (lf 3318163)) (node (node (lf 118207768879251) (lf 783720903631798300) (lf 118207768879251) (lf 118207768879251)) (node (lf 97926681115943860034904130) (lf 1130534358286712852) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832803997) (lf 101165136543766) (lf 14832803997) (lf 14832803997)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 107214598799388) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 963875884916981804) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 891803996086911014) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 7674737355146901635140) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 7822104113566684741648) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 698139315229851656) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1130517868967493702) (lf 123709085556881) (lf 123709085556881)) (lf 13724904574675183108148)) (node (node (lf 936828446616682632) (lf 918821195603345432) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526455) (lf 698139315632504846) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 7305793433487435923464) (lf 53332287348821) (lf 53332287348821)) (lf 3277077)) (node (node (lf 7896026202252887867526) (lf 8264952078723155656732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8412634141899923931268) (lf 1130517865746268182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556818512) (lf 108862657576996) (lf 193520556818512) (lf 193520556818512)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 95669054890028) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 116561118871636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 140754334040102) (lf 130305886822541) (lf 130305886822541)) (lf 16040960235)) (node (node (lf 112711552835717) (lf 900806796556959760) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 1130512367248523272) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 138002668781648) (lf 64327135158293) (lf 64327135158293)) (lf 17249001717)) (node (node (lf 29139004497941) (lf 963865987970154520) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548459) (lf 972862741193359374) (lf 1548459) (lf 1548459)) (node (lf 15101272277) (lf 9396092940) (lf 15101272277) (lf 15101272277)) (lf 3162407)) (node (node (lf 119307280507029) (lf 7896125283639350624284) (lf 119307280507029) (lf 119307280507029)) (node (lf 44535120453701) (lf 12349300792) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 11812012080) (lf 876645) (lf 876645)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 19059154956) (lf 12886392990) (lf 19059154956) (lf 19059154956)) (node (lf 99135164195684672269221896) (lf 2097403) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 134153707094086) (lf 1876069) (lf 1876069))) (node (node (lf 9731907717) (lf 900827139937992756) (lf 9731907717) (lf 9731907717)) (node (lf 11745452171) (lf 7896125296833490157620) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 1130512370469748792) (lf 14966907023) (lf 14966907023)) (lf 1958063)) (node (node (lf 96217938911367) (lf 7822230214356251344912) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 16845471756) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 135250333057128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 25502318700)) (node (node (lf 117110136348821) (lf 7896125281440327368728) (lf 117110136348821) (lf 117110136348821)) (node (lf 140750441906352) (lf 882790749048438804) (lf 140750441906352) (lf 140750441906352)) (node (lf 2056415) (lf 101165002326036) (lf 2056415) (lf 2056415)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 878300893584719896) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 954858790057574444) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1130533259848810532) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 15972810856) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 963886881576763476) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 963882483328925772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206733) (lf 107762542248004) (lf 15101206733) (lf 15101206733)) (lf 140753461969072)) (node (node (lf 10035244958226898321416) (lf 819740904289173528) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135801968418967) (lf 1130522263121756172) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 96766150443016) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 118207768879239) (lf 7379472334386467536924) (lf 118207768879239) (lf 118207768879239)) (node (lf 117111747322053) (lf 16845553686) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338135) (lf 10067181590) (lf 6510338135) (lf 6510338135)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 954870333855924252) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 7896125292435443646508) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 972868789379727398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577781927) (lf 1153051260133146692) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787531) (lf 783712106733338640) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751783085) (lf 16845438984) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027399313) (lf 138001997692998) (lf 14027399313) (lf 14027399313)) (lf 16443547829)) (node (node (lf 936845489248239752) (lf 6641602569237720039448) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12416639129) (lf 738675560569667598) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 7674737322161552801800) (lf 53332287332425) (lf 53332287332425)) (lf 3424537)) (node (node (lf 13745439023113) (lf 954863187030343708) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504451858498) (lf 1130533258909286422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 141302345490641) (lf 135250937036836) (lf 141302345490641) (lf 141302345490641)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 107215270019116) (lf 13355835527) (lf 13355835527)) (node (lf 12416589991) (lf 963880283097710664) (lf 12416589991) (lf 12416589991)) (node (lf 8707800064226900869260) (lf 891809493645049904) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941613)) (node (node (lf 7527046280383705464964) (lf 783720902826491920) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 1130522262853320712) (lf 12953460881) (lf 12953460881)) (node (lf 64327135043605) (lf 1130534362313244752) (lf 64327135043605) (lf 64327135043605)) (lf 17249001657)) (node (node (lf 83417800140907063963435012) (lf 7379508360984463310872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466523) (lf 1062934733740933134) (lf 1466523) (lf 1466523)) (node (lf 14564368537) (lf 1153029266142167052) (lf 14564368537) (lf 14564368537)) (lf 3309863)) (node (node (lf 119309428007061) (lf 810742501530304556) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933703852103) (lf 13288824902) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 108863999754296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277173))))) (node (node (node (node (node (lf 155653) (lf 3342711) (lf 155653) (lf 155653)) (node (lf 7969822186296669536392) (lf 12215238814) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729259986953) (lf 16846094424) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 108864805060676) (lf 1876131) (lf 1876131))) (node (node (lf 40133315338247) (lf 918828892922937388) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416491657) (lf 105565331554356) (lf 12416491657) (lf 12416491657)) (node (lf 14027415695) (lf 96767425970224) (lf 14027415695) (lf 14027415695)) (lf 15906726061)) (node (node (lf 1215980696489771014) (lf 7527046280379342618640) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16308953267) (lf 1071941932593037320) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 1130533263338471512) (lf 117112149942421) (lf 117112149942421)) (lf 17248755897)) (node (node (lf 99516339626131) (lf 105565331324952) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126003272882405530) (lf 698140415546802196) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 778323) (lf 90169483231246) (lf 778323) (lf 778323)) (lf 3309873))) (node (node (node (lf 1597579) (lf 95668451541008) (lf 1597579) (lf 1597579)) (node (lf 990895282651873428) (lf 112163072229452) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 114912455614601) (lf 828752501791981604) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 129756331606096) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187435657) (lf 112163273834572) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 116561118937172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074081079438) (lf 1130533261190987832) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17248936145)) (node (node (lf 1187857) (lf 954868683783176208) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 792718755963994124) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 1130538762373087342) (lf 48934106488855) (lf 48934106488855)) (lf 17248821441)) (node (node (lf 7822230218758660702340) (lf 810734804814692380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 614467) (lf 1130517865612050452) (lf 614467) (lf 614467)) (node (lf 2056395) (lf 9932963860) (lf 2056395) (lf 2056395)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 1008913529116033048) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 7822230229749414133804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1925323) (lf 1107975678689460260) (lf 1925323) (lf 1925323)) (node (lf 7047274567) (lf 17181818990) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 6346364587667236257808) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403519221927) (lf 7822338331533634011208) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843409) (lf 1130534361507938372) (lf 1843409) (lf 1843409)) (lf 16443662515)) (node (node (lf 97316511015049) (lf 7895909108658213191704) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107986675685179542) (lf 1071941932861472780) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061571270) (lf 118756383326216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 100615985488007) (lf 918829991964803100) (lf 100615985488007) (lf 100615985488007)) (node (lf 125907571875973) (lf 1130500273559961622) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321375) (lf 882787997316579350) (lf 15101321375) (lf 15101321375)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 13087801502) (lf 2617368583) (lf 2617368583)) (node (lf 12282355879) (lf 963869287981432884) (lf 12282355879) (lf 12282355879)) (node (lf 121510062301381) (lf 1130533259983028262) (lf 121510062301381) (lf 121510062301381)) (lf 1621353597059760200)) (node (node (lf 95117487743109) (lf 7526974222785304559632) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783057) (lf 792718755695558664) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 1098987171132375110) (lf 16309199059) (lf 16309199059)) (lf 1684411689229664342)) (node (node (lf 14161191059) (lf 7822194189957278826520) (lf 14161191059) (lf 14161191059)) (node (lf 1515701) (lf 1130504671069667342) (lf 1515701) (lf 1515701)) (node (lf 14564384981) (lf 81373255860236) (lf 14564384981) (lf 14564384981)) (lf 3522845)) (node (node (lf 31337759285257) (lf 963875883843239964) (lf 31337759285257) (lf 31337759285257)) (node (lf 15503794375) (lf 1130538756467507222) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005191888) (lf 118758396592166) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 116559910781012) (lf 1302683) (lf 1302683)) (node (lf 57730333745221) (lf 16846258284) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 129755526299716) (lf 1892515) (lf 1892515))) (node (node (lf 9740205143286557491204) (lf 13087801518) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768164659336) (lf 900825490670551092) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845521) (lf 1071953478740197424) (lf 16040845521) (lf 16040845521)) (lf 1067481769849749676)) (node (node (lf 9731956871) (lf 900815592649981968) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 1107970729612066824) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 1130538760896692312) (lf 134705007206597) (lf 134705007206597)) (lf 135256306548920)) (node (node (lf 99516339658901) (lf 900825488791502872) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058221) (lf 738675560972320788) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 108861181181966) (lf 1827037) (lf 1827037)) (lf 3350935))) (node (node (node (lf 1089541) (lf 900827137522073616) (lf 1089541) (lf 1089541)) (node (lf 122056462254230) (lf 918844285750181960) (lf 122056462254230) (lf 122056462254230)) (node (lf 119310502109321) (lf 891802896575283236) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 17181573200) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 918844288233209928) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 1008916279908368456) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1130538758749208632) (lf 1712209) (lf 1712209)) (lf 17248919729)) (node (node (lf 26939175854089) (lf 7822320286348798918672) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 882790748511567884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 81372987424776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3219847)) (node (node (lf 10256777027746147745798) (lf 918821195871780892) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1728707) (lf 137998642249748) (lf 1728707) (lf 1728707)) (node (lf 15101305037) (lf 1153029266679037972) (lf 15101305037) (lf 15101305037)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 95668451639324) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 954863188104085548) (lf 12148056197) (lf 12148056197)) (node (lf 59928551710733) (lf 1130504672680280102) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798663) (lf 7674728341350577111096) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217707533) (lf 864774701002719248) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071953480082866342) (lf 1130480481410842632) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14027432137) (lf 1130538759554515012) (lf 14027432137) (lf 14027432137)) (lf 2007157)) (node (node (lf 114910844559501) (lf 100066162573336) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639157) (lf 1107970729880502284) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 7231952413996934955016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293455)) (node (node (lf 6715326495144419672198) (lf 7379508363183486566428) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377182341) (lf 891797948437413910) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 1153035863883120662) (lf 1843297) (lf 1843297)) (lf 3440993))) (node (node (node (lf 4765048839) (lf 123158389833824) (lf 4765048839) (lf 4765048839)) (node (lf 15503515783) (lf 123157517549664) (lf 15503515783) (lf 15503515783)) (node (lf 130306155323533) (lf 1130537658029604902) (lf 130306155323533) (lf 130306155323533)) (lf 1925227)) (node (node (lf 112711552868493) (lf 95668115996688) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 882790748243132424) (lf 11879686289) (lf 11879686289)) (node (lf 16309182611) (lf 972891879123910736) (lf 16309182611) (lf 16309182611)) (lf 16577781943)) (node (node (lf 1220629) (lf 900815593186852888) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 1130512367651176462) (lf 12953526425) (lf 12953526425)) (node (lf 14564384969) (lf 108861046964236) (lf 14564384969) (lf 14564384969)) (lf 3260709)) (node (node (lf 10330573011789929414664) (lf 7896107269240841109532) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14430036103) (lf 16845684774) (lf 14430036103) (lf 14430036103)) (node (lf 1153045214564909264) (lf 108863462883376) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 156132597465100) (lf 900818892124389428) (lf 156132597465100) (lf 156132597465100)) (node (lf 48933703852041) (lf 16510050422) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990851) (lf 118760544075846) (lf 1990851) (lf 1990851))) (node (node (lf 10268778631) (lf 112161863598147) (lf 10268778631) (lf 10268778631)) (node (lf 11745468587) (lf 7822320306140008218676) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 882806692436803640) (lf 13624729743) (lf 13624729743)) (lf 16040943791)) (node (node (lf 96217938911371) (lf 864790094165737488) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 1130484879725854732) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 138004682096744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056427)) (node (node (lf 117110136316053) (lf 1008911879848591384) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115490054320) (lf 1130500273425743892) (lf 106115490054320) (lf 106115490054320)) (node (lf 1810587) (lf 130851414065166) (lf 1810587) (lf 1810587)) (lf 3260741))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 810743601981456428) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 90170356203556) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676901) (lf 135254426697816) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 954875284275494988) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 963880284305670216) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 1130517868833275972) (lf 53331750363153) (lf 53331750363153)) (lf 140753462198448)) (node (node (lf 44531361882121) (lf 6346382606463792283672) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 936833944040112140) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 7305586267904576503816) (lf 122610110881991) (lf 122610110881991)) (lf 3350935)) (node (node (lf 87421443301511) (lf 6641602571436743295004) (lf 87421443301511) (lf 87421443301511)) (node (lf 97926681079912863791333380) (lf 1130537656821645332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 107762206408726) (lf 14832738461) (lf 14832738461)) (lf 3293521))) (node (node (node (lf 13221798021) (lf 107215269888028) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 1008911881190768684) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 1130512369261789222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 891820485338775620) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 7895891089861657165840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 167129056116752) (lf 1130484879457419272) (lf 167129056116752) (lf 167129056116752)) (node (lf 14027432081) (lf 972886381565771846) (lf 14027432081) (lf 14027432081)) (lf 16443662549)) (node (node (lf 7674638247921714299016) (lf 954849992622374936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106115288719513) (lf 698140415144149006) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106603545) (lf 7674728314962298044424) (lf 48934106603545) (lf 48934106603545)) (lf 3162391)) (node (node (lf 7896026205551489900678) (lf 105565331357724) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8412670170696942895236) (lf 1130522263792844822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 193520556769360) (lf 114360215797796) (lf 193520556769360) (lf 193520556769360)) (lf 3539297))) (node (node (node (lf 13355786375) (lf 107214062059564) (lf 13355786375) (lf 13355786375)) (node (lf 11879637157) (lf 117660630499414) (lf 11879637157) (lf 11879637157)) (node (lf 130306960629901) (lf 1130504673351368752) (lf 130306960629901) (lf 130306960629901)) (lf 15906726091)) (node (node (lf 112711552966797) (lf 918821195066474512) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460881) (lf 936833943771676680) (lf 12953460881) (lf 12953460881)) (node (lf 64327403610181) (lf 1062963871671484496) (lf 64327403610181) (lf 64327403610181)) (lf 16577896665)) (node (node (lf 46731190542357) (lf 1008901984243941400) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548443) (lf 1130522263255973902) (lf 1548443) (lf 1548443)) (node (lf 123709622493337) (lf 129751768203276) (lf 123709622493337) (lf 123709622493337)) (lf 3211559)) (node (node (lf 101715094462601) (lf 7896161312436369653788) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933166964805) (lf 16845832248) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 135251742343216) (lf 942181) (lf 942181)) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 107212988088336) (lf 1335431) (lf 1335431)) (node (lf 103914386137229) (lf 109963377885256) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455614661) (lf 747687708499165220) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 135253218738246) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778629) (lf 1008913530995081268) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 7896161325630509187124) (lf 15772016811) (lf 15772016811)) (node (lf 16040648847) (lf 936849887965347896) (lf 16040648847) (lf 16040648847)) (lf 16040943791)) (node (node (lf 10671480967) (lf 105565331259408) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 738675560435449868) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 138005219033192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 210014640652382)) (node (node (lf 117110136283269) (lf 7896161310237346398232) (lf 117110136283269) (lf 117110136283269)) (node (lf 140750441873584) (lf 1130511268542185492) (lf 140750441873584) (lf 140750441873584)) (node (lf 1826971) (lf 107762072190996) (lf 1826971) (lf 1826971)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 107214598766616) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 963865989312331820) (lf 1466531) (lf 1466531)) (node (lf 12175328511995280900106) (lf 1071946881670430756) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1099008066820014244) (lf 16509747304) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7453250302387237781643) (lf 1008922877850550356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1008918479602712652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712333) (lf 138001863475268) (lf 1712333) (lf 1712333)) (lf 140753327751344)) (node (node (lf 10035389090457605750796) (lf 864776900562878488) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135801968320663) (lf 85221547245580) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 101164197019656) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 118209782161559) (lf 7527046286976412385308) (lf 118209782161559) (lf 118209782161559)) (node (lf 125907840344261) (lf 738675561106538518) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 135249997512726) (lf 794719) (lf 794719)) (lf 3539285))) (node (node (node (lf 1543577607) (lf 107213927727148) (lf 1543577607) (lf 1543577607)) (node (lf 161630826807302) (lf 100067639148596) (lf 161630826807302) (lf 161630826807302)) (node (lf 114912724082885) (lf 1130522264866586662) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 936857581124190278) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 6641530507245635469328) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524526737) (lf 738675560167014408) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206673) (lf 1062958374113345606) (lf 15101206673) (lf 15101206673)) (lf 16443416757)) (node (node (lf 1204243) (lf 819749700382326808) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 1130493675953225742) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332377) (lf 891787499989942280) (lf 53332287332377) (lf 53332287332377)) (lf 3375389)) (node (node (lf 31337759301653) (lf 963870386285101084) (lf 31337759301653) (lf 31337759301653)) (node (lf 12027664485213765386246) (lf 1071941933532561430) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709890961617) (lf 17181212708) (lf 123709890961617) (lf 123709890961617)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 900814488306286627) (lf 11208417415) (lf 11208417415)) (node (lf 11879637129) (lf 954875282866208844) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898132620) (lf 1130512369932877872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315742797)) (node (node (lf 7527046286980976582794) (lf 6641602564839673528336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 85221278810120) (lf 12282405043) (lf 12282405043)) (node (lf 12544182333624451366932) (lf 1130537660848177232) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16577667257)) (node (node (lf 83418980840614172431630340) (lf 7527082313574408159256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056371) (lf 1130533258372415502) (lf 2056371) (lf 2056371)) (node (lf 15101272265) (lf 1153035863212032012) (lf 15101272265) (lf 15101272265)) (lf 3326247)) (node (node (lf 119309428007049) (lf 100067102146604) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729796874311) (lf 16845946950) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 114361557975096) (lf 1892581) (lf 1892581)) (lf 3309941))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 972878684850667656) (lf 12886327454) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933703852101) (lf 1269864) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 114362363281476) (lf 1925351) (lf 1925351))) (node (node (lf 40133852274697) (lf 918841537910636588) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416589961) (lf 900819993112412212) (lf 12416589961) (lf 12416589961)) (node (lf 14966988999) (lf 138000521297968) (lf 14966988999) (lf 14966988999)) (lf 15906676941)) (node (node (lf 96216999387275) (lf 7895981161854204739600) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308920467) (lf 1130534357481406472) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237829) (lf 1071975468972752984) (lf 121510599237829) (lf 121510599237829)) (lf 140753999134936)) (node (node (lf 117108525670547) (lf 918834389742878744) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 1130485979774369812) (lf 12953559221) (lf 12953559221)) (node (lf 778315) (lf 91268994875406) (lf 778315) (lf 778315)) (lf 3178809))) (node (node (node (lf 1335443) (lf 107214061830160) (lf 1335443) (lf 1335443)) (node (lf 990895282651873420) (lf 116561118740564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 119310502125705) (lf 1130504672546062372) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 130855843250256) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490069641) (lf 116561320345684) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416805) (lf 123158188703840) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978771065159822) (lf 1071957876786708536) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 17248936113)) (node (node (lf 9346855575561) (lf 963875883037933584) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 1130500272888872972) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 1130538762775740532) (lf 65426915254295) (lf 65426915254295)) (lf 3162371)) (node (node (lf 7822230220957683957892) (lf 100066162606108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1614019) (lf 972862741596012564) (lf 1614019) (lf 1614019)) (node (lf 1663131) (lf 135249863294996) (lf 1663131) (lf 1663131)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 107212988186652) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 7896017206044386557996) (lf 12148121765) (lf 12148121765)) (node (lf 1663115) (lf 1130538757407031332) (lf 1663115) (lf 1663115)) (node (lf 7047274535) (lf 135256305746036) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 783709907710050320) (lf 42333143932939) (lf 42333143932939)) (node (lf 96218744414351) (lf 7896125307828606435400) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206673) (lf 1098986071620747332) (lf 15101206673) (lf 15101206673)) (lf 16577880275)) (node (node (lf 114908697059465) (lf 8264843990133075312664) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 1130534357749841932) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 9127657480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 118208171532423) (lf 954858788983832604) (lf 118208171532423) (lf 118208171532423)) (node (lf 125908377247941) (lf 1130504671606538262) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827031) (lf 7674737329858134196246) (lf 1827031) (lf 1827031)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 109962102816840) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 12886393006) (lf 11745419399) (lf 11745419399)) (node (lf 130306155323589) (lf 1071947981182058534) (lf 130306155323589) (lf 130306155323589)) (lf 1621353597059760200)) (node (node (lf 112709673787525) (lf 7822122127965194256400) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460911) (lf 1130500272620437512) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 1130537660177088582) (lf 14295916691) (lf 14295916691)) (lf 16577880279)) (node (node (lf 12013723795) (lf 7895981166252251250712) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 882790748645785614) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 7674512144379207122956) (lf 119311441764505) (lf 119311441764505)) (lf 3178789)) (node (node (lf 48929945329673) (lf 1008911880117026844) (lf 48929945329673) (lf 48929945329673)) (node (lf 13490512007) (lf 11007123492) (lf 13490512007) (lf 13490512007)) (node (lf 1013431976714764496) (lf 11140923430) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1269907) (lf 117659422408790) (lf 1269907) (lf 1269907)) (node (lf 48933166948361) (lf 15973179502) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990891) (lf 135253084520516) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143287027277830) (lf 109962841055304) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166211170440) (lf 918839889180065844) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966988943) (lf 1130534360165761072) (lf 14966988943) (lf 14966988943)) (lf 1957999)) (node (node (lf 96217938927759) (lf 918829991159496720) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 1130538755527983112) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 129752774836328) (lf 121510330671253) (lf 121510330671253)) (lf 140753998905528)) (node (node (lf 117108525703317) (lf 918839887301017624) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058205) (lf 1130493676355878932) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 114358739402766) (lf 1810643) (lf 1810643)) (lf 3547567))) (node (node (node (lf 872488965) (lf 918841536031588368) (lf 872488965) (lf 872488965)) (node (lf 122056462254222) (lf 954873082769211464) (lf 122056462254222) (lf 122056462254222)) (node (lf 119311039013001) (lf 1130512369127571492) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 14496366680) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 954873085252239432) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 954875283403079756) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 891820488761327684) (lf 53331750395977) (lf 53331750395977)) (lf 15906513073)) (node (node (lf 44531361898505) (lf 7896107262643771342864) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 1130511268005314572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 82472499068936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3285391)) (node (node (lf 87421443301523) (lf 954849992890810396) (lf 87421443301523) (lf 87421443301523)) (node (lf 1613893) (lf 1130533258775068692) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 1153035863748902932) (lf 15101304989) (lf 15101304989)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 107214061928476) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 900825490133680172) (lf 15369412773) (lf 15369412773)) (node (lf 59928820162629) (lf 882796796832153638) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 882806689014251576) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932933) (lf 7379382255796850196496) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071953480082866318) (lf 698136016694919176) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 114912724066449) (lf 140754334285892) (lf 114912724066449) (lf 114912724066449)) (lf 7852679221)) (node (node (lf 114910844559497) (lf 105563720712216) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107974297) (lf 1130538755796418572) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 7674674271766769500168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408145)) (node (node (lf 7895918115861830975622) (lf 7527082315773431414812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412670172896167502018) (lf 1130512368188047382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457315920) (lf 140747555536918) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473761))) (node (node (node (lf 9597689991) (lf 95669054701603) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 109964049104968) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306960629957) (lf 1107976778201088038) (lf 130306960629957) (lf 130306960629957)) (lf 7449976939)) (node (node (lf 95118293049477) (lf 810734804009386000) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450157) (lf 1130511267736879112) (lf 1450157) (lf 1450157)) (node (lf 8929188018558074372242) (lf 1130522267685158992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577650871)) (node (node (lf 15944596496403) (lf 918829991696367640) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515673) (lf 936833944174329870) (lf 1515673) (lf 1515673)) (node (lf 14564384921) (lf 114358605185036) (lf 14564384921) (lf 14564384921)) (lf 3309861)) (node (node (lf 84122774184073) (lf 8265042150715703230492) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486466154191170060422) (lf 11812429872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214430691536) (lf 114361021104176) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 156132597465100) (lf 918833290633904180) (lf 156132597465100) (lf 156132597465100)) (node (lf 57729796874249) (lf 16846340214) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 13288407110) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 112163273687116) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 7896107282434980642868) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 1130511270958104632) (lf 16040681615) (lf 16040681615)) (lf 1958119)) (node (node (lf 10671480971) (lf 7379508356586416799760) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 698140415009931276) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 134150821412968) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3113076)) (node (node (lf 99516339626117) (lf 7527172385566955733016) (lf 99516339626117) (lf 99516339626117)) (node (lf 1153027620096901296) (lf 828747553519894548) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1827027) (lf 135249460641806) (lf 1827027) (lf 1827027)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 774702703288090648) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 105564794617900) (lf 1351843) (lf 1351843)) (node (lf 972891882211819656) (lf 137999715991588) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443547845) (lf 17181638744) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 1008918477656555596) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1008916280579457096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010118275088) (lf 972885282054144068) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 130857723101360)) (node (node (lf 44533509398541) (lf 783712107270209560) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107859607) (lf 1130517865075179532) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 7674521149379438624776) (lf 122610110881943) (lf 122610110881943)) (lf 3416479)) (node (node (lf 100615985504407) (lf 819749700650762268) (lf 100615985504407) (lf 100615985504407)) (node (lf 97926681115941660810297348) (lf 1130538756333289492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008927826794610844) (lf 108861718052886) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 900827138327379996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 7527172396562072010796) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249124497688531386436) (lf 936839992360697894) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911015) (lf 936856481612562500) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 711654512695410704) (lf 86321394720907) (lf 86321394720907)) (node (lf 20401496080) (lf 1130485978969063432) (lf 20401496080) (lf 20401496080)) (node (lf 15101206729) (lf 1130522267014070342) (lf 15101206729) (lf 15101206729)) (lf 16443662517)) (node (node (lf 936845489248256140) (lf 963857191877132312) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12953526455) (lf 10403037198) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 882780300735184904) (lf 53332287348809) (lf 53332287348809)) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 900819991501799452) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172895966150788) (lf 85222218334230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 118758262374436) (lf 123710025179345) (lf 123710025179345)) (lf 3195235))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 10134610055) (lf 10134610055)) (node (lf 12416508069) (lf 123158188638304) (lf 12416508069) (lf 12416508069)) (node (lf 8707854109071898132676) (lf 882802294390292528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726059)) (node (node (lf 6346382602072256233604) (lf 954849992085504016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1581233) (lf 1130517864806744072) (lf 1581233) (lf 1581233)) (node (lf 48933972254741) (lf 1130533262801600592) (lf 48933972254741) (lf 48933972254741)) (lf 16577896633)) (node (node (lf 46732801155093) (lf 819754098428903448) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056381) (lf 85221681463310) (lf 2056381) (lf 2056381)) (node (lf 14564368585) (lf 135249326424076) (lf 14564368585) (lf 14564368585)) (lf 3227943)) (node (node (lf 119307280507017) (lf 8265096193911231774748) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729259987013) (lf 13154607172) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 17181311024) (lf 876647) (lf 876647)) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 774708755769425936) (lf 1597575) (lf 1597575)) (node (lf 121506572181645) (lf 112162401140812) (lf 121506572181645) (lf 121506572181645)) (node (lf 119310502125765) (lf 1130494776941264932) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 17181491270) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 13087801526) (lf 110511187370117) (lf 110511187370117)) (node (lf 15771984011) (lf 8265096207105371308084) (lf 15771984011) (lf 15771984011)) (node (lf 16040845455) (lf 1130517868027969592) (lf 16040845455) (lf 16040845455)) (lf 17248936173)) (node (node (lf 11745222791) (lf 918834389206007824) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 1130493675819008012) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 1071986464089030764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105569)) (node (node (lf 6641530511650192507012) (lf 8265096191712208519192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1597507) (lf 891797948303196180) (lf 1597507) (lf 1597507)) (node (lf 1728715) (lf 108861583835156) (lf 1728715) (lf 1728715)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 107215269855256) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 864790096044785708) (lf 1351717) (lf 1351717)) (node (lf 1679563) (lf 1130534359360454692) (lf 1679563) (lf 1679563)) (node (lf 1892455) (lf 2097256) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 1008923977362178134) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 963886881375436884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 1062957274601717828) (lf 14027432081) (lf 14027432081)) (lf 7986913395)) (node (node (lf 79724190736521) (lf 7379400274593406222360) (lf 79724190736521) (lf 79724190736521)) (node (lf 828762948696850582) (lf 137998105378828) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 118211661586583) (lf 107761266884616) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 100615985488019) (lf 7895981168451274506268) (lf 100615985488019) (lf 100615985488019)) (node (lf 112713432342661) (lf 1130493676490096662) (lf 112713432342661) (lf 112713432342661)) (node (lf 778327) (lf 17181098006) (lf 778327) (lf 778327)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 13087654046) (lf 2617319431) (lf 2617319431)) (node (lf 161635054706722) (lf 105565197287476) (lf 161635054706722) (lf 161635054706722)) (node (lf 114912724082829) (lf 91269867831334) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108016365720617126) (lf 1153035867104346182) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479093899) (lf 819740903752302608) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 1130493675550572552) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1130533262130511942) (lf 1728595) (lf 1728595)) (lf 1103514964915290292)) (node (node (lf 1543675923) (lf 864785696656031768) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 747682759824424974) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287234073) (lf 936823496263729160) (lf 53332287234073) (lf 53332287234073)) (lf 3391773)) (node (node (lf 31337759301641) (lf 900825489059938332) (lf 31337759301641) (lf 31337759301641)) (node (lf 12027736542807803314182) (lf 1130534358420930582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345474265) (lf 107763280150566) (lf 141302345474265) (lf 141302345474265)) (lf 3260777))) (node (node (node (lf 13355901063) (lf 900814494413422636) (lf 13355901063) (lf 13355901063)) (node (lf 12416508041) (lf 963882482120966220) (lf 12416508041) (lf 12416508041)) (node (lf 8707854107422429315212) (lf 936845489918836784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315497005)) (node (node (lf 7527046286980775231620) (lf 819749699845455888) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 137997836943368) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 1130538760359821392) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17248985305)) (node (node (lf 86321931657363) (lf 7822230218754297856024) (lf 86321931657363) (lf 86321931657363)) (node (lf 1400987) (lf 1071941932995690510) (lf 1400987) (lf 1400987)) (node (lf 15101272217) (lf 1153040261258608652) (lf 15101272217) (lf 15101272217)) (lf 3178801)) (node (node (lf 828746454143238280) (lf 105564660285484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535120453641) (lf 13959913552) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 118759604551736) (lf 1925349) (lf 1925349)) (lf 3342709))))))
set_option maxRecDepth 524288 in
private def p31554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d063e387409f37196403a83ee9f33010c09f8f569dbb08cc76e4f8b846a3e2a7cbc1d303a2004c08880aa9f2b08d41318f210cd13e4e3bb874b90021d2a7c8c6150c1214ec1f74f8f8026003c0e64f8d801e073a7c5c64700d2098a7c4c23502be077413181ad0ef21d5e3f98756866709340ce832f86660dc41974f878b8e0f8c2a24f85831e16cc28c4f83898a3e062e185ea83ab07546cd81e71bfd07560f281eb1b4507460ea801b03a13dfe21f84a29efb05840cf4f7b89ae15f438f85ec9ef3008406f8e829eef12a425080bb02453dd632286669ee718ec12c45058a0a16a27b8c0b301ed3dbe08b802a9edb0e9c31d8259030a066c01580df07ad3dae0b081ce9ed31e343f14f678c8e3d960368f638cce3d8639487d8848708cc01c82ab048508b6106835d045a3d7e0b081a48ee319143338233055600e43b84f5d8e421af27adc0b302453d662e385a89eaf02cc07d4e8f841a3a3c2d44f4d830e3d327aac23904e7196c1394f538b1a16442504f5186d60e727a7c5cb045917be175839a8bdb17bc2c685ec9e9b16cc7344f4b85720b0414b80f8844f082c1134f4986d60e522f3c5c50bcd3d1e05980f89e8b084410580f89e8713943654f4184760a5c0154f1d80c23c723cdc73b0e531ca43cd83de9e7f007430c4f3d8ca20f7e1d183de9e7716742514f39874601b41f047fb8fe61fea79bc2fd07093cd611c86570c313cce1318f319cf21cea797c1690a6613ba796c5011e253cae04587698ed23ca6405873c9e4f1f743c1c8010f053c963328f2384c23c8673c87d88f6b1f1c3da4f1f90121dfa78ec3a307be022c78dc79b10121cea78cc41707fa2bca78bc29505953c56655830d1769201e03784a28f77201c3dd4f13874e10b4788c04907a9203630c87130d8e16a239bc80d0e6e1f2c2e843b587420ed2787c3a307b53c363b38f0b90121e6a784c5950b4e11e2783c23304853c1603880aa8d871c4c3614f038742188420483b49e031d1c3b54ef3887e11e2778c5c30bcd1b0e36185a89dbb0c34311803d04893b16310840d0ccd1e1e1a4877310121e1a761c2950172048a080c161034103f607e801102013ab62d883bb08f13a7e26686bc9c5319fc38c4e19841a08b26dcc55b0b9d06a617386b48347068c00981a89b0b014c1e84d8389d6122c2a3472d8e7a1cae006872d0e55117e05b845f01f51d6e16d8e9e810b201c3ad400980ba017c030805b010a04d40998d831c2636346db8ded1bc20b0c6c2863f0011365631182428013385c004800104ea3bca6c2c0591c2e08e4004800104e609d419e8dd31c3a188c3218e189b0704d402e805b1b0a36e42458d829b0f0ea476e4d85826a018402d8d851b0e363c7628e269b0f361402d848b091236526c2c133026a021402f805b00b200240008d851bde363c6f182c31d82388c19b833d04ea19046fe8dd50c463ab43338e070fb61cb43b4824504860c2c186830f055636847148e2502c2014c28981a50d5a07cc3874d8580b636142458d929b0b3bc4042805f00b63b0c6c383a900b219747608337067a122c6c283ef0a761ac43874d85883a362c75682751b093bfe281850d0b513bf63208668858f02e416381229df70c141c24ef98dba1c3277bc2fd06811f0602981a48f133b7c3c4472f8e5e1f042b04ef582c2074a3c5c7f30f153bce6e986231c33199c3ed872d0ed2090c15586af1c31361e2458d869d8704cc09a806100b60b8c7614ef1826604d4030805b1d853bbe1d3823700aa00aa776c4e30b513bae27885609dd318cc23783ce9dcf18cc23783d6970316c42d447fd9dca199a3f6c8090fd91cce39987fc8a7f120c243853f0b512dfe5c08b7f0b513b9676f87da9dc718ec02a83d29dc31f1c3cb4edf90161da276ec53b08460fba76dc1611db3014419381a49d5b1904310800900023ab433380cd0ee31f8c12187358e6a1dc205ec21101793b5e3f987c09dab16b421f84bb08f13b4e2458489059d3b4611c82729d9f059c0e64ecd82c20732765c121059d06660cc818700553b260c18193005508962d982249d8f16c428b4ec5892212747094ec39bde36242458dec845f172c1068121045d3ad61058eb49d8308e432e82729d7f0e2c1cd4ebd8f261d1e40087469d5b19047564eb38b02399a3cac20b1d6505f60be87950ea71fcc3a947e990021fa275dc80b0f21002e00580010c4e1a041da87e910021e4a3dfc81b0f7d3ae63af87ca9d6f39bc3e54eb58b6a3ace1c582269d631e5c3e3876e9d5f0e2474a47638b6a1d8a756c00b000218841da8eab8cce3aa63c8880b0fb53a761708e9c9d4f0a541664ea58e722052751c0bf0cf63a52750c19d0792147a74fc38907293a761b483949d370d7c7354e9981e2089a74bc23b047a0e1274ac29505791d7e407875e9d27091c1c682b69d23046c1174e8f82d208b2746c3ab075a16a2297c4e10a5d3a2e0b686cd0a313a2614a838d07093a1e1c78e85831a39a2741c22704460e3c0d24e81832a082273fc20d036e08b273ec63707a939ee3b38e7990121dca73bc161005539d6106822e9ce7138c28c4e71849a0a3a737c80f1019206640d88189cdb02fc15e435d86ba39ae1c383948ec7082c07a8391044d1ce639c87628e9f1d7c407874e844b082c0c782249cd3082c1124e6781520822732c4450941) (ReplayFast.packedGroup 6 0x42161f88668a1073cf478587d9209942067d685368cd73cf4785866aa0ff3aec83ec7db0cd141ee33987f2a0f31f843345077831205aa83ac61f0ccd411e01d9046a0e718ac1db50718fb241be73c8260a0db142c1ea5067896e19942249066a0d718841605011a0221a42834c38b1cd1419e30d83d2816f02dc07c506585fe05aa831c5170b3e11e2830c7ab0f25417e1e983d10c6e1462335c7d90cd319ac2f88668a0bb18cc815505b8a2639f282cc4430179415e6168c2f0b514156289870ca0a73aa48265051a09a188401f87db1d760eda827c065201141363108664a09719541f750498fb2198a823c4511e051df63be8f3ca08b18cc1e9504382c23f12820c5970b3e128a81ec4a3075640ce223802aa04f171473a4f938b5e088a3d2c1051f2609823bec7a50efa098280cc7210739400630e86629feb170c7bf4fdb80ca3db27e2c1cf1f4f172c73a4fa18cde1fda7cfc65d07dd3e5e7469018895310842544f9580ee3e5a7b6c6471f293a862028f9e9d3308dc7b64e8384163a0a6cac6470cd1206e3239026901f19247e2478780be1e1a405c3a72079202620090009007016c804480180be3fd23fcc05f04c11fce1d38fa68fa701b47ed47d187463e823e3c2331b291f162d88ea08f8716d474c424184660902122c23304890ece1d083b287730e841dc425d846a09721f0c3a307c1097e11a825e8f1f103481947658f1e1d923a8c78f0ea11e363e987d08e871e343a147278f8e1c9a398c7c70e611e8e3e387a28e9b1f1c3a647af8ff21eba3d3c7f90f4d1ea640787a88f5b203c3d6458b9036162a3d9c7f310051eae40087b28e8b202c3a2443d901210f2006c8090019162e3e1858a8f531f142c5443d8f5210f2393c7ab08790036393800c8e631cc40064fe784163f9a7ebc0671fad179e2d785e69f2301fc7c84fc980da3f223ebc4030fad3dce11b8f729e871c4c7a142438c52090a797c3ad1e5d3cf60368f3c9b0b0e9c6c24ee9874e3ba2773c3a71dcd361e03f8d86858f01e4163416b841e05aa365c7130d950a8611d82a08443082c11042238416088a114c20b0451096611b825887a30e9c1e843d7874e0f5a33cc7150cf10fbe1d483ee861308f418444ef875a13ba118c20d046108ae106822a87a70e9c1e943cf874e0f3a7fcc6591ff13b060408ec09dc70e9c771503f8c8e1e5a81ec46907a540ee1bc83409f5f19141edc3a31f5e0f6a81cc1af00551e5e20687969e4b191c03287e3012114361ac81d08583191c79242bb85760dcc16045038b22129a254c049075218dc2a683d30a1a140c25450378d361ada7d2c40d1f4917ce34885f30cc540d634d86baa06700fc7d24f9b884e0ea429c8f9aa0630124218502f8b1a164425144718c6611c2816c30b03491df63c6877c866b0cd41c24f23846a3c8c77e502b887e11f23acc6bf0a521d62792c2351e493c463228f10a05319147b04797807e3b147548fa48eb306b437287970eb1409e0488f210ccd409631086451ec5408e2cf854ea043172c21f84a09ef316d47bc501f8c3e198a3dcc80f0f713e961d086211f49407611c828ea037017c3338fff201d402e1d1900aa0331b0c2d4816909dd14162878504876f0e841db4fc5846a3f147eb50178c8a1e6a80ac127011509ce03e8239067a09ca809c64507bd40462f98664a01f00c40f3808ca01b0464015500b8a4a0f82804c64704c1401e31090058c821992801c1330115400630f8f749ed31d0c7b486649fff3da43a14ffd9e6202227fdc49b0b513fe61d4807f0a860fba7c4c0691f113fde2d885189feb079418887868fcf202c3f344a9887e16a2252c4a50b3212a27f9c62b09f61b4a3c3c78701211d2640487488fe320043f84fe38552189c22a8fe29fe31dcc16a47f78d221df43c687f68fff1df4369878d0ffd3fbe154845501a9098611a826087bb0e8c1ee4fed83f23fae02280aa9f833f047e4451f8dde0d1228dc51b0b1e147a7d8c06d1f613fa603680911f833f043be43d5874e0f523a5c1050e961e7a7f3c5b304453c7e2cf85990a891dce78f87728eab20243aa4471874e013c238431586360c541c24fb19f7a3ec40484fc380c23f0c0464fe5887e129a048c23501213f8e33786809fc30c840d14f4f9e9e3d6a7efc15f03593f76306802a9fb70e8c7d08fc91f633ec43d1447188e60f4a231c47108c616a27ecc6490d213f5e32483de8f23202c3c88faa900b01841ef47d780c23ef23cbc78d100917ee40587d70bf51cce39987969fab000c0824263846a017c048c64f04c5023e047800101213f4e1d08035076d3bd60f88ef49fa3194478e4fcf853a0e127e6c49d02b13ca679487909f9700d47d54fc9846a19441314f33846a077c799808e9f8f142c0804fc58f463ec41304fc38e863f063c687a51e793efe02581009f7b0e8c326852307c13eee3f086668fc71f8c3be4fb986221e1c7c54fb78c8e3e2c79085369f6b142c0d04fb39d761e72788cf110ef93ec63e3877a8a6f187433345338a6e14cc2d44faf8cce3eb678587d89f570e8431584f5076d3c463c687a507bd15361d484211e21152e2a585970a993ea627185489f4f1b0431b86189f4b13dc1db4fa38c6e14247894e7d874e39f2002c05d035a001404647e38f1a1f8c3314fa18c9a14a41f04f9f9eea01847cec7e1011a)) (q (ReplayFast.packedGroup 6 0x2c4c20886650fc21d0490b81e504ee2ca290bc08d22ba0184588921589162cc2909c3a916620fdc2608882a423034410d520f851a08dc01582510c31483634186870c31482e31986310a2948262e486ef03921522903c23b04720b2a902c1c1038e00aa901c3270b11480614d82cea3ff0e9c1d58476a3fb17240e48e18a3f706dc11551f98b9206e411851f78b9206e470c51f5838a08aa8f9c43f23e611da3eace571d7217423a8ce571d72174a09ec5d5027a1d443ea43e987d210c28f9c63720b60f548f8c0f1045147be2b391d6a047171c81184aa9cbb12f47f24e578192086a6afce571abe0fe472e51ed8cfe25828f5c3ed005547a6270855509fd46e605182f92371479e0c6832ea3cb028c17c815aa3c712fc77945898c720962225c589089613f28f0c5c707da12aa8efc5c7036615bc2a451dd831e3f9a8c3c38f230d476e089869b05d20b3a8ecc07b07dd46068c08e28a3af063c28b51d581d6088a8e9c36923a30bdc80c4399870e0d7c1cc51b59ff23e7c1a04811a36a20428e7c4470179461e0c68220a2db05b48c3471ba2da1b443b288170e35473636384eea3970cdc03e8ecc82c71b240b1436186c20e628b4c36b22d147263909176a38f0e2c1cc51c585ee0e7275ac0eb1d690e6e173839aa3870b9474d471b8cfe1c6a8e0c5af235d46fe21f8476a37b13240ac51bb89921a6c08984a6a3730dbc14951b786c608228dac7bb09fd468e22391a2a36709bc19f51b18d121a1430c51af8e3e3e0a8c5c0e90146462a8d6c57f23571c7c8d4c4c50bd9469e3688716a34b039406c802aa347042405e51a185fa0cb28cfc63307a9131e38f84c681db03b40ad519d832a14628cdc63707a5466634d82cca32f139c0b547bd8eca1ef28cac67b0e31464e0c6832ca323091c195518f87120b6c1cd518d89c6151a8c5c4c902b546261f58618a30f1b34196518585e21c848c1c36d0739131e26385eca2f716bc8bd5181902a1e342e7517f8d1603b415e517d86c20e728bdc7251f0545e62e28e7ea2ef0d5c1cc517582e608628b9c379057145c60cd8e68a2df1c8c8b5516d81a205e410a516b8ae616ac2f4516985ea0e7222dc8130f5e116a8b3c0e9044d459602990449b830d2c7354d4b84ca0b2a698cdc11a9601b40358d309a9737046a580691a69370602e805f00c237028b1c05f080619440468f1b07c1458631790eca2bf43f41878788a2bb016c0968088a1d707948758769011d456e02090fd1d623eaa73bc0771ced456609c808ea2af43b40998f2a82c7058c184515584b203d40d1515380f242ba8a8c03302663cac893514f811a0024047514d8c8e42d27d2c031201e3ca47d2507389f641ca8a5c0351d41452631d84291015451e3a087e1228b191c33351438c8e3b128a0c05b227f1cec73c9008a27b122423e513b8062103c8675139882e19a2887c63b221d44de316831301121da4122502d8c5e40b289ac5c91ce944ce0ac80fc8d8b1b14184513180960e9c289802b07ae037c0d3512f8f160d22896c04f07a141b620f906ca25700c40f28ea0a25300bc89151278c4643b2892c63b00aa0f5a891d0790115448632284050066447e311910aa23b00bc78e511b85420e1288cc035011941e63a09078a22f16a40b284eea00b188c80251158c4619043fe90ec9ed33da480ac02f00b64052889c161063a0692888c53b083e3e7a887c05507a944360178641026a442e7b4808a8a6b14d429885a8a2131074405510783b60232882c50b1b093d8e3208f62a0b7014c82d480b809e202a7fdc4951ff5440e32587f8a1fb0c3c87e51018c5e0ed287fc8170e3543f63168244a1f7192401781351e3943e622086788f131e241a450f78c96098287ac08b1e620982879c3fd0cc93c160fb8f049f6711241ef8fb3076943c675583b4a1cf019487350ef80de04fc0fb80aaa1db00e41528f06a1d700fc1868244a1d301a413050e7815e04a43d250e580da191c31083f71ec5438e12290e19dca19a286ac04107ee435412250dfa17a1f6a86ec2fd06853c9e16a8f270cd1436e2c68548a1b30e3474a50d7836605aa86acedf0fb63dd27acc4e31eb1434e2d8902aa1a3010431790cf061a1e6439a8244a19f13dc1db466b880219aa866c40d0c5e3c1c75883b6a1971ff43e3472fa016149439787a0a193191c863cedd218b188c3fe50c38c46430676e90bf9dbe1f6c33150bd9dbe091285dc18d21730e3c2da8e68a16f010431186650fb63aec76f83b51e0e11241518f98a16b188c33350b38c8e4132816c041076e0914278902ca1570cdc8558ec08903017c807447b88f6164424050b18d161ada833cef3087e1634250479f8c8a0ff41ef879f1e161eac3ec9066a15f0b2432b8ed0a15b00ac0df8122a157099409081d0a0a7414c8235091a1223c3a805c06b201540461aa83948cef19dc80850a98ba21ea43e5474b80ce1d2c7eb50a782c21f02852c29d0c31428e2cb859f094d42863208796a13f1f6c330509383f2424a84ec59d0b4e128a84dc51307ad1ec632087b0a02302d415047b18f621eac3f687dd20214186823845120c14266225858aa12f1b7428a4ebd8c4e02bc01d82a901aa3af41da5095889e3c0a830d061096d424e27881a0a1233b5c3d0508f80ca41aa846c3f10581422e1f88f6ca1131f64843cf0b1e79) (ReplayFast.packedGroup 6 0x330a005c05d00c2002c16a82a9165a2c4c5988627227619741da8b391b0e207a653c05d00c208441078eef041a0764653800b039e073467a8337173e079464c4cf580ba002c13b8cf50a7607940f58ba6801719bc58b800b179133d63378b29192a002e15484550015329e5d881e504ee329a644c061000e32fc6448cc319c2102c66ec48b19f132fe5968b310816122c59a4c8985520b543c087e70e8a3f8c06a8caf0916207a61cc02d0b4e16742ca85a3164a2c7461e813305aa1e043c287e70e8a1d047f18c2900a62e345a08089000e018406a905708a6122c6ea4b41841e08340ec81e503b630945de877d866e0732394c7290efa2f9a580cfff01151df63be8729164a090c3b587830fee1adc108820d1f822d5a3bec77d019e1ca46078b25005a2c7456586291e0e1d9c73c8b0122062c82580cb1d0c5200b47838edf0fb61d9c3aa8b3d0c8219941f88411080a10645968b311672014c8888f9f16262c5c290805d110f076c7ef477d963216542d380cf009211fc1ba837f057a1ca4607866f164a0844106877d0c52090c3b587e90f063f8c340881f0fee489c5b347f782520b523bec0491852115451c4773813a2ec40ba89628e53303c2ca85a70422083c777847f019e0dd41bf82bd00a2011c108820f1dde00b4126872905521df45768b9b02661fdc627864b00be0b543b982608fef08441078eef04ee325465d81e50c821fac29b8fff229d1fae1bd83f1080a105c20c8caf196632dc7608f9f0cba361c29c83428efb0aa410584550c4e3f8c4de8a430fd63b841da83b902f22b4c2088baa8e5319bc0238211041e3bbc0168b2d1596189c3948b21167a104432092190a6e2cd43ed8ebb21291ca6325805f0c2f1fdc13040cf86ea0dfc15e85a7041e16541088617019e08dc11f8eef0efa00ac23f8729110e0aa490f921d1679221e1d485950b4e11fc1bf820b1682347c65f8cdd110e0b3444b80d1109d221e324803b04f22c04687813307f22126030882381163ffc826472998160dd41bf82bd0b2a169c108820f019e3bbc23f823700561df411f8617243e33d2067c61706ea0dfc15e820f0422221c6448b2510921ca416682390056033c41192131679208e1d3845517ed033e592820b10962d0461c80cb019e208a837c3a909553f062648122964b2c9490d8b409913221c30b837506fe0af42d3820f0b2a084423f83a7005608e4166872990ea2c943948b40964b0a941548c38910f185c1ba837f057a169c1078595042232245928c21110e0aac23f83a7005608e467ac2cd10e9185e1ba837f057a169c10785950422185c6448b250efa3084443847f074e00ac11c8605189244f41218c7b0ece2b96328806d20dd221e61082ab041e0844424845308aa31fc63b83a7005608e430283d308560a323becb2519120dd41bf82bd0b4e083c1058595042208dc777802b08fe31dc1d484550c4e00ec63d888710b20324417877d115a0ed4053879915ca1d0c912477d87ee321230bc37506fe0af4107821124461df430b82cb241e08dc777802b075233d45908b11165a2cc40328fc107ee2cf2907c37506fe0af4911861705961df43948cf5855221d2394cb1d054e21d230bc77d06ea0dfc15e92230b4e1654248847d093a124410782110c2e0aa4424881f08a60e9c7778c5719a200ac6ea865100da181412183d30ece0fc439446178922083c108820d19ea2c741538849103e0e9c01586170c0a183430983d30d36483c053812299eb12745988491166a083c108820d046e3bbc0158b2d103e0fcc456869b0246318e053843296f73cc40454849841e084444288870055207e40f8453089e2cb240fcb3508aa32ca3bec37506fe0af4911820f0422318c3be802b046e181467a8cbf227a33743288b41046e30e4152820b109200e43028b7b110a0f4c06583f1103e3c740538b0096f72d0411b8c39054a169c2ca847d097e124440f812916f544f62d38595245a44f41e9522d88420a3267ac37506fe0af4631823718722d0415285a70b2a0ebc8b0847f0ece221473c845119ea3f242448cdc8efb0dd41bf82bd24461df2915d06f0ecd1df66878c63075233740368651074e32fc1fb877ca44f051c09152238b4e083c2ca8211047200ac1d383a908fe488c5a08cbf19ba00ec9138c3904f22c046878133082248a63228f1ca44f0e9c65f803b04160a94443884b0196208e6878823075233741d38cbf07ee1f1c441876f014e1d04580922580c2022a911c5950b4e0e9c23f83a9243e0a9c314888724462cb45988041167a19141fb90caa4470e9c01c845519760a9c1d483a7195e18a43229221a17e1f1a90fc3a9074e082c90f82a9110e212c22a8453019632cc6148caf104609e45768cbb080a136c441521f841e082c5968b31163a189c13b827916522b2c59e80350822018432286650fb61f8475d8741076e023427881d903ca0684589521386ea0dfc15e8b41164a2d1435b9213243b2d0430e837506fe0af4592820f04222c841668875054e2c7411b8eef00562cb41d48b3100da0fdc1604875841e084443a88710055484e320861d041e084411c802b074e0ea45968b3107ee19943ec8f0b100a484c90dc2a716392016108820f1dde2cb43208239243200ac1d48b3107ee09e44028acaa43308441078eef165a00b402380511596))) (q (q (ReplayFast.packedGroup 6 0x2c0600586a1041e08447778c25165a2d145988035200e01845804c258422083c7778f27198633843228c249e4f00bc108820f1dde19046128f1d195d3096017904d0fc21d045f0c08b00c22fea586cad9034e300c00586a10992122c2118bef06fe0b3c4868ae9825a04cc5884ad38b4e1674250477d815e04a43a541a797de083c10881a70efa2b2c5768eef15a62b723becbef0efa2cb45748668961312246574ae9826600bc3ed87e11dbe1d04893914f011630a40f5805f192a09dc627477d97de083c10582111dde1df458e8623006619a43ed87e11dbe1d041228339061607640f081e7162e2c4c570c0531ef91df656981330422083c7779079005e083c106914f011607640f581e100be30945de877d18390ce690b833895a743848934339811e453c09c8b34834f069c5f7432180c20f820d3d079034e3f6483f80350c420ebc3c783b71f5613c45f983210266453c04581d90672017c1058c6b1fc22e4219cc3210266022c030914f03c207641078211047209dc19c8b9f00ae3f8a19cc20b041a0ce2190c20b16262d2419081a303b207c4046805d162d0ce68e581a306422f820d3cfd915962ba40d386410c86191c5828b0d15c20ce48a98277159e2b7409482a51e4d069e01d8621041e082c33387970fb62b4c75d8edf076e3eac8b084f116122b741908051034d3f66310820f04163fbc33387970fb61f8475d8edf0e823f645658ad3007645841db8fab15ba13c45848051227b0c9c0d34fefa0fa191c322820f04223aec76f878f0cd21f843a08fd915962bc45708ad322c208e456e80511fc70ea40154fd9806a07ac047914f0272485c59a4fc18ce63cd27b4c23704720a2a794c3a7075210d2770c6331209347e107820d0a76073a57ec6210c4631dc02a8c2095f3190c3334a598c6610a4482c46707a520862049052900b01843f3c1eb01191dc6303868c8747208412141518e86453a005c00b17dd033e09b84511209002e0058c0a818f01740ed80888017033c1ba837f057a002c0638d1f02a202842d185950092011428b85a708fe0e8c15487e708aa295c52c8805174e1dc42038b9f09122e8a402c4f718051f9e0248bf682a3347c067800b018e0e8c57c87e709122bc40a88455100a18a41218edf0fb62bf432284010cc90546063800b019e0dd41bf82bd0746347c3f3815109122bc457c82a9005a1dc440282430ed61d1c75e8491159d3af6057812901a91dc62d38595075e0fd423f8a5682a3033c00580c707461f9c2d385950ee20ebc22a847f02a11dc61f8880515da18a420e8afd0ee22bc20a8c0cf0016031c1ba837f057a0e8c3f382a909222b3c094815112091f9e154837506fe0af42d3859508fa2bd422981370fcd347e1ba837f057a033c00580c715b20e8c0248bf70b2a169c024847f05521154592842f0912295c653cbfb07ee301a592c09b120a04dc5ff43a3805a2b2c0248047165a2c9458e8b3d0c4e1f1c3b78edf1dc21f6c84a8b3509122cc41fb8f74818f2c6400580cf005a04cc0638ca70746343c2488b769a1f018430e84050c8a442a1d1c061074604cc154802d015e343c68f8cbb00aa014c61a8bab0466090c3b3876b0ede00343a3874101a605bc0444d1f82660fe43944d0f8c3a10143228f68994f00b42448133055233646538cf58f020b52653c61d0b4e083c2ce85950b46084475d8edf0486415c7778caf0f0b115420883b4818f04cc15480830016033c016837506fe0af42d3859508fa1e146538453103e33c466880551baa08cc89387670ede1d0424e815516de016c063915c994f169c2ca847d02660aa4041837506fe0af43f348218ede1d048a747858b4e165423e81330552020c067837506fe0af43c287e782b624123c2c0610266114c40f8cf100aa44846ea40c7805a082c48288d91042114c40f80c700a600340b78ba28ee70ed4794808a8e53115475e400b86fe1ca4067802d06ea0af400587850ee6201415386291e0e1d9c3b587ed0fd21f9c582804919851f9e4028629054e0dfc33786910d0219243f38049103e3b4c65747e786fe2b2c57881371da62bd23b9c37506fe0af43c282cf0b4e16541d7847f0ee61f9c3378ca7159604dc7f18af50fca3b4c3f68fd915e1329e0238be68fcf2c140238c3c8ee7189c016820b054e3c1c3b3876b0ede1fb43f48ee10fce2d145828455008a26f43b983b88fcf189c1d7866f0d223f8c3408649242a207a3c2c02d0f0a1f9c5658049008e2cb45928b1d0c4e322616a8f0718733b7c3c047e785520b543c087e71dbe3f8c1218805900a01540248adc900b2bb40238c288f0b169c2ca8b45160a0aa4024847f1986115404d890480170dfc39482cd059e033c016800b164a30e43148f070ece1dac3f6878305aa0dfc09c8133166a2d14769866f0d221924598400b86fe1ca416682cf019e083c1088eef001604e40998b35168a329c769866f16621924030869107be1e8c3fa400b80a208441078eef005a08340058c89100a329c15482d50f021e143f387411fc602245cd81d903b607945e48c95197f0cdc7c74ca7965a0fe465f48058422083c777808b0e7a1cec39f8ebb1e161e0c16a82a9165a189c1da881f100a2cf2644cb4519860aa468984111e4d002e108820f1dde001c6448ca7011e1cf439f8ebb0e8a1e0c0058b451fde) (ReplayFast.packedGroup 6 0x1914569d0c5224d21de1fe8409195d21d601583a9094521c61d484a0909b2cd41528dd4905f3c9c596474d837a2e5a062c0d317de0dfc1ba8211041a20bc15b80c50e9a0b340918125109a3cec58c484d9a0e21d23a6c0c510ee1d32412c5a70b3a16542d18b31054a415a3a6c49d17f503165ff8bef104a04dc1bf82cb06ea20bc15b820b15a621c442682a5018a30745ad8065020a1d343bd8cf5983a413c61a4ad397fe2fbc412813706fe0b2c43b8375105e0adc069820f04222c745698cf50056341c1528c29081230d2683c09b11f52c761078211074e01240154ad397fe2fbc412813706fe21dc1ba882f056e034c2d3820f04161654108847919ea3f84015482590ee2ffc069820f04222cc45908b11075220940158049165a2b4c8478b3c904b2ffc1bf82cb17de2c44098815710492b4e5968409167921de2d3859d07b2128c68383d906ea0dfc41782b717fe034c5f7800b0b4e165458e8ad310ee11e47be83fd07e632ea7bec13704163df47f0c0a101363f6649588e301a2240a7bec20f04223df40154877841e0844024802b10ee3df67be8211041a029c34d81229efb21fc79dc2a517cd21de1ba837b07e20ff41fd919f186a3404284850b054a345c5d58331062621da58ecb21163a2cf41fe8f01a1124532309c6130d19341e5ff83a71a0e2cb459083f30ca2420c59e4d079e020dfc2d38595074e11e45ff80d32332341a793c2a51851341e1d38211041a048c5fb845107e6341a780c5a707b23cea417cbff0422083c77785a70b2a11e411b80d3008e00ac67a8bef163208441078237008e00ac7778bf7026e11441f9882f1a0f029c4564cf587522fea61cc37f04220834091849d05992e9e3a280d4972f1bbc1a14b73974e07ac5cb4b4581163cc487b4b1380be3ff487b4b0d89162dda582c20f0416014418e81fb033d034e0698c0695e300bc01a8b2c95db192478e47a580ca1e92574cf0101a92b761a8832c959f00cc0178b1c91b70fe446d4acb80a2480a46dc48919b10546290832081a7002c06986a102a11fae24487eb0822101458447eb95e20fdc57641518016034c339815117de0dfc1078375042222543198eef056e1fac5658add15ea0a9401c912707fa1dac5788747093a2b3c75e84490d191fae1ba837f0422083c0a888951dde0adc0698bef041a105c2028b0d166a375466882a5093a055447540d382a2083c10880d30fd63bbc44ac8950822105c659489595ea102457647eb81a605445f7889515962b7457a82a5224e04dc3f54895882e2c3459a8dd511270a9489387eb8ed61e0c16a40d382a20fc45f7800b06fe0dd43f582b7160a1064208840501a62ce458e8b2d166200cc319846722ca0f3c2458b130a122ba45888b4900b644dc0ec81db1ef9034e5ee848b1126034c618872b16e5224e614872b16cd034e245837506f618cc52c846700a60f3c284833101a62e345a9872b854a449c61c87f681a70dfc24582cf026600bc10580d3054a2d6c057805b10de0344530872b02e62d12437c4c911b51cae06881711126225439540d3826600bc67a87451dbe449c5ad80af00b6034c4378873146a05c43954cf5826633d25eec5a70b3a16542d1905717ba3382582c7eb17de2b2c5828add17bb190431190bf224d1fae0a88bef06fe083c1088eef0fd62b2c57683f715e2122c56782cf025208441078237075200ac10584c9097a236c487824901a223ea3f5c211041e3bbc5f7837f082210145968cc3195e04cc320848b059e2d9c057805b0f4a313c13b87ea968b1cf404448879762221c5ee4b019a0e401c65b484980b601745b98d8716a90ce621484670a120f3a0d3cd1f179105465f78ad9034e002c5808b0d067200bc0a888492452169c2ce85950b46415c8a8911500be016c02e8ce118a62dac5e690af158b0cdc1494a93995e30946144849805e2c342d3820f0b2a08447778479086621249148cae909300bc5498cd10c8a2122549c237005e083c1058211208e11448298799115a27a43228743005609348a78051152605cc5cf415195b2002c5f781a716020ce401785a7041e082c2ca85a304220ea45a28ced1e4e30c411b8eef005632dc23c843900a2411c2288517174e1e644f48ac502ea0542793d151222a016c683849d16e52d160058bef034e2b6458083391e4e2f9c580800b17de2b640d38339168a2c3479383a9041e084411b8eef005601447f08cc317363bf401787db0fc23aec3a0914f018e076468f8fd89fc30ea40178fe30fb61f8475d87411fc2411c8a780c703b2347c5e84fe3a00e418467c4b45961a41e45a24fe1841e084411b8eef005601445d1904717353f661078211177a2f44777904717912d16017914f202a022c0ec805d1a3e2d12793c02f224e454488a876f00b601743a0914f03b2347c5ee8b45893a2d5219ccb0d16723c9c5a28b1d006641e419c808b03b201747be4b459e4e0ea41078211046e18d4777802b165a00b40288b13168a0ce406381d91efb347c58b4b458e7a1d0475d87e120e6401c8268b49168a190c3238673169a2c843608f349e4f083c1088b311e4e19140308eef165a00d44114b0d827204cc59a4b0195b22fbc5868b0102662c62580c00b0d422fbc2d3859d0b2a168c5808f271efa415c88a8ce09efb00bc9144f27963a2cc4612c0612241)) (q (ReplayFast.packedGroup 6 0x43ac839878f193233943818cd487bf302c105821118f601841ef873501161cf43a08ebb1dbe1f843cd8b1101fe2bf47ba4b11889211b42398c7f1e0631da3cdcc0b05460ad43e38c208e6b082c108879a87bf0184605820b042204941ef802d006a03e42398c7687bf0494605820b04220f7c07c906101ee11242398c7f05460ad463b8f0318421e64350c7350f8d0f7e09286450416013461083df009e31dc57e86451f65000e0828c0b000604943508c7b191a018458885a70b3a41842504b1195fa3d8a1efc0fd05460f7a350c1251816082c09c86a100c219145888cf908da418407e802d009a0a8c61e83df8f8e3c341ef4b118c8a302c1058b1104da3d1407e802d009e01341518c290c46432a588c64500c23d8480346a19816082c6708cd108da41847ec80fd005a013465782a3185a401c77287c680070414107820b041a1a8411c8003245233843208b11200e18843ed87e11d761d041db808b011e13c402c805d03b22f340e68337193207947df8b9e9623302c1078211195e0e9c027802b0efa016488f4af184da082c108882501f203fc0a1874b856a3752136c46d08e632ca001c2391816083c1088001005a000c01a803300622b3c3be874b104a01e401583a715262e6c15a920304da331a3bec5a7041616742ca85a30422415c3be8cae959f082c1088cc30efa30f2412c20b04222d9c3be8b5a8f3700b401a803318ee30843bec473056a03fa350c6a1181e191c02f8f228d4304140418c0b18a6319c0308c25183a18d415a804d0522096418f8c6b04db187c7b141059816002c417800f00b22bc4082807900ee09b43be879b0d422c846298bc118ce00bc32290fb0116315c39d87411e161f848058cb714b2316a350c00b020a01e41368c0b15e21df43cd807700b220bc3238825005e2cc458b86a11ece3ccc30f8b290dee2d22412c00b00b220bc3e9d13f01151e6e0058059105e2cf462f8d13005e2d123bec00b001e2f743be8ee119b11df6202879a8d432cf458b8b21169a10143e9426d84da00bc58c426d905e002c02c8af1020a01e460586a104da003c4128ee11fa2317a136ccd916623344017841722450416578800b00b220bc605826d0efa33645b58b31015e1e6c80a873b0e9204123cdc41719a20fc42088bbd195d1df60058059105e1df42028645223a19142028b110f3642ba412c645080a20bc78e47d18c420ed23becc0b190a2ddc59e800b001e3b843be8d1315e2169c2ce86a1094509b6578800b00b220bc6058acf17ba022c39e8edf04da336463d88250f8e30b2136c82f159e302c5788bdd2452002c041828d04da01f44178059159e302c5788bdd01161cec785873d1dbe00746428c35167a2ddc5eb916122ae1df43e88cbb0c5a344c68d907b1a2d2f76005800f193a2f742028ee19dc20ffc6784bdd99b22cc420b8cd10d422f72770c40508060fe46808a5919752bc6005808301022bc41464ced883a3b8259acc85082231da578c00b00f6020403f8059105e020c6058291166a12245828af119da2ddc5af906b16cd33b6857873b0e8239e43f08cb71006440c6894cb798be319c8038c4e960b10745de4af198160fc45de8af1196e33b42088b97189e2f24582880317361dec3a080c699db2bc45eb8c5f1976103c8414cb796ee10445b34b358106002c040829100fe0164007882f1fc60fc40418c0b218a105c44a841917a22cd462b919f19da00bc2858cb717461cec06350c5967a2f5c62f8cf1005e1054841ccb71a021cec58280c717553f8e03d808100b2420c59e8b771fc6317a841c07b00fe020402c90c516be2d54588802f2106022a862c081215e1cec73c904f17d542be80a8b18a1071cec775ce791f153b5e75b8718977b119c77147a18c660e9c61884190472169c107859d0b2a168c10880531efa00ac82b807d0c8a2ef40f0852520161e8476b8eeb233e0f5c2338436965b014c59647338e663fca161c2c3095541862368f44a0a704fc0a2800a9ffb01bc84e4ff18f321d0c0474fef8a2644f27f1d015196e1cea7f0c7691db93f6602784691e893ed61fc83de9efb083c1088239010200aa7b2c62f00823cae7958f069e77169c1058595042203f407b804f08ed3c9e0ef808e9a0f017c0454cb79cf20972653c4170c8e447a411c895104632ca64ecc85080a31ea5cbc411083232da596c20f04163ed2592cfff0a6d26d61ff90fa920b3fc487b48778c3e3d92426c1e10a4a458a417c00b17de2c64094813316ae01bc56c40a1808218bc59691608137028404d83f7081a3352050ccaf1976100465b409b81423362005c00b01361aac60c40d38c6601242158904818b329c5fb40a187ea340204dc0a119e2034c0628239163a02846598621166a169c2ca847917de0dfc1078375042209fc13c82b7109a37548768edf0fb6026c01583a919a2033e1fb86452099026e6ea8c9d06ea082c1bd804501362e8c1948b25061a26d406588fc8143169c2ca80d3018a08e458e847917de0dfc107837504160dec1088b19026e09fc13c82b710ee0ea401580450136028404e83291fb2033c204882f17362364462817311f9033e65d8c35054a033a43bc877197630d466c845100760a943178f0707e62cb675883b490ef169c2ce85950b4621dc596904720a61e643228735224e415a596ccaf1852) (ReplayFast.packedGroup 6 0xfc42388b3501ca101420b8411112a2e5c1368caf07be003c016804b009a1fac5cd8c291986122c167862316ce016c096886f034e0224589873d0e76313c76f87550cba3e7c1228d870a4205c40d68bc8834f07640ed81a687bf0ea4605820b04223df407f8c4f05460ad43238c290ff200cc73d87c681cb000c0828c0b07e211c459a80830416084465d83f90816336467883a908da03947be83de81cb103c680840b19e20fe466c803507e2003c02580e511b62eac689848b16ee016c2d1808916261cec62f87550cba3e7c6c385211fbe2f5a2d1c1d903b6347c5eb42c9846e013401540e5827204b45868cf08007301c08280831816082c108800307520b242d1802d006a00cc0188f7d04da039407f877d0e95168e1648003020a1a842d1880307520f647be804f161232ca2d1c10500060b2435083a90b463df4027804b009a32cc63b8799025a122c5b345a3820a000c16486a10e6a302c10782110b463bbc3be8dd518ae1e6e31186c08b47313c2d1805f18ee1e6c5b3477d8c66442239acc0b04da003c02c808100f63d143d0812519da022c627914116cd1a861648003020a302c1d786a10e6a003c02c807b0f42122483081250efa022a3d0cc7f0f42315a39ac6a10592000c39a88038912315c02f8825091212743d0cb6f025a2dec40147358d4218841d782c900060ea408280830e6a312463f805f0f42013414647a1981611b4107820b0422418401580ff024a08dc1518f6518411cd62d1873500b61e6e3be878f825a022a3bec73b0e8239e43f09009196d1cd65af86c180be0b022d1c083020630e42d181250286190462b805f10451a861648003075204147be804b0e6a2fbc09686a11746122c5a946a18efa04941d48f7d009a197404086211816082c09685a30d8219043ed87e120a23aec76f874109ee1e6c57e808d01fa1a84151848b0f8e37523bec49d091231fc0968b6e8e6b041400183a91efa0134025862105921e8439a8ba3200e12245d8473580060ea47be81050096013431087a10592020c605820b0e6a1cf439d8ebb1dbe1d5457e878f0efa12742448dd50f8e0a8c8994825891231fa3bec3a91efa0134025808306fe1df41678ec105260cdc32e86a101020ebc8038b0119f2221c21185211f3d1df608186c08e6b0ea47be804b009a18843d0865d0116023c02d81e70d421274360d0070b451a8602d884916dd168e2d3859d0b2a168c66e8b7e8593000c08282c90d42013c025804d0e6a1df4360849d0f32188433487a1801e08343ed87e11d763b7c3a083b70116023c02e81d90f362e1465f8d1f16e51e6e3d08b408f3308346148b9b0c46330c32086650fb61f8476f87411dba023c0638c9503b232fc5e446c1809e1df4026804b0752302c3cc8c2917362d9c311805b01161cf43a08edf0fc2091433283130c8619046638ccb0d82330a3ccc04f0efa013402584ad0752020c605820b0f323c0c224815901fa0a8c412873d0e823b7c3f087c7200e41345c6864320e61e6a412c08b00b62d5a3ccc20d0f323aec3a187db0116023c826805b00ba07643218b5517060cf47c747a182ee09123cdcc3d188a3104360c6730d8218c479a477d9816082c0928139025e31dc5b1849d191a190482687db1d763b7c588879b01f91cd6350800f00061cd40928139025e30e45b14735820a1a84025800f0592000c39a808b011e017c02e81d917222f0468f81e718b51cd608286a1009a012c02780150592000c3a087e10e6a1df402f8ca68efb1d043f0873d1d760ea46058c4f196e2e44339865520e6413463586430c6231bc36086188e6b30a48598c1c8d430b2400183a9020a302c10782111efa1a8422484730e6a1df43d0808b0e7a1cec75d8e791e0630a46278237100600ac03d88248f43083c108805900be00ac11b8c1c8efb000c1d48f7d010608fc14647359816082c1088125027203dc3cd8eb116211a8600183a91efa04140418c0b041608441efc0ff056a0a32164c003075204140418c0b04160844000802d006a00cc01887351efa04e4072847301fe0a8c15a8c1d120a2b3c7ed849d104903966148b9b0c6a0ad412c831d0521000e08280831816000c1ef80e5005a00d401980310efa0b2425686a108e62fda350c20b042203fc15a8c29171a18cc23883d70a1610da164c0831816082c108826d15e203fc15a8dd518522e3431983d714b2144c61887a1188233d4790880881cb302c105821101ca0b24549812501f2418407b8afd05460ad43cc86a11ba92a4e16480e524522a4a57ec4490fa209b2549cc0b04160844668846d20c2050c07f8b6b05460ad402d8c2d01161da43e342c981ca04e4164873d17c10b2609c8c0b0b4e082c2ce85950b46084475d8edf05922fdc781844901fe0a8c15a87c72452415a164c139095a020c60585a7041616742ca85a3042218cc239847107ae03fc21b850905460ad43e3905718820184322861f01163ffc87940e59816003c027804d01ca2a4c22480e705923aec3e88caf04da30a43cec13918490396026800f054603941648edf0f8e2f9a164c2c90f3a404c5fd42c984220834030805f00b6314c5b582c902452a4e026804b009e082c10680fd024a2a4c39e808b011e018402f805d03b232bc5cf8c2d18a62f3431090eb197e3262549ca931d7618849148b9f185a)))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc11550fb8b1a164425550f3a06612aa761cec31eb60af2875c3e321c3171c25050d9808602aa672c5c719c91d3e27785a88277086c3a7813aa1ab0c5c1c250538b9638648298e748e731ce410d50cf871a094c0cb8328a19b010c15b50c584e20b32859c26b068142be16f82951d9531263448c48a14b03bc15b419b8b66066a84dc4530e31420e2da902aa08341042a3507b848e0d34132828a9d971a6c765507385fe41be7b78e74a0db15bc0dc8202a0c3171c5b1505d8dba06541975053835e3dba81cc6db049e0cba812c6d70e19403614e8d1699cb33942a35009849a0ca27fec24d065d3f8e037807704013f7e1f184a49fb7027412682929f97172c34d8fca9fb3163c2cf847e9f97048472e4e85847a344a5b5c38d230e3a1406e80ef0b1a164c5b58e8900553efe752821a9f7339bc3af821b0e3202fc33d90d89f6b1c5414c838499eb0e3412a86db065506d60da903881eb03d467a4fb384aa1b6c1974fa5835e465a7b7c11d1edd3e7e123828a9efb159c2718f849ef31b6c30c4f73823e4032744c20f05fe3a227b2cf4504313ac608d8eb09ec7065c8f84f459d4a1c5a79fcf5b001e3d5a15fc38d0d12095415f4f3b830a065c0154f33836e2d12791c3bb08f53c3627d905099bb0de41b9837f19b93b861bc837306553ac608a802a9d33093c31e4e91875641ba68fce191d1e074a68dc3010d951cce3998b829a2f111433c4d1385fe00aa642c5b10776321428a4d019cae33e6752871899eb16d41144cf1830a00aa672c59f0941338622084430541169e2ca85a71e7611f266ace6919aa089a66ece97214a0e1266cc04d1ee1335602580fa99a304d46b44ccb86020e12663c3a7075210c2633cc670661330e3f4876a90e30eac4384cbf809e0f5a65dc02103a532de1dd8476996702e4150419b833608a25adc5b316b532be25c847a994f1c5c0b686cd0a3532762bc91d699331d7c46d4c95897240aa646c39101ea0af25bbc38f16ed32162cf847698ff065428d4c7b849e0a4a63bc2ef161131be370870c98d7186462f82710681319e1bc82be98bf1ba4376861898b71a4c34b861898af0e3c7344c53848e0a4a627c5c7094d31261c682df04aa0a5415c46998d2a1a6430c4c4580964552620c417221930f631b913090df0fdc437482f883220ba3d0c3fd0f4130e632385368fcf017c3f34805880620121d1c039074530d62068fa4986301048664c2d87fa3d8a614c62f21a9308632290f2983b10248474bef87ee40925f0c0111ef12f760298e9895bb1b7456e4b3d887e2cf259cc2df167114be2dd852e8fd7187c57c462d8c5a1faa5ebc0611f692f3627591de9793138c8f740c78062031a394c1290e512f061c79192976300bc8a74bab85e645fa5cfc38d2321120620c8480973700fc867472780ca09821d2c3a50e4d10f61d2843c972f07747dc4b498b862d2257ec5ad15f92e4602091008eab01343aa4b8d80fe347a5c2c40f1f952e0e01f907296ff07c48e54b7b8722459a5bbc5b322e12dce029906c96df01fc88847c384161f0a5b5c20d1d212d9e1c58224968b172c5a2488f8c6a223a411c63710452d8e0408f9e96bf01547b94b5b9cd2089c059819895bb0bf40cd8adc96af1d7c737821922da1c5a5aac17504312d4e132833e842b11dc23d859f017e14740b68214969b1ba4376920c969310fc25d84a6968b04841184b418b7a174259ed05d08f12ce613486991d4d2cd607591dc966316ec2e84b2996762ce42d441c9839208aa2f2c5ad09761792590c5c50e4a17aa58bc5cb1627044473a452f8aa614ba588c6dd23392c361bc8371048e0ae2580c38d16012c261c68365048e2c068b9919095fb10fc25d847c95e3277c0658ab0912b22542534acf80a614148cf4a938b6a089a46ec4bd2055236e065821a912b3d6c03d84a0911f013415a8258910f10fc2d48465094d21d63188fc090df00d43108ea10c8a18847ba80350fb61f6475d8f0b076e155419048678066188c750484980be4022417c6211d563f2a412cebb1dbe40b2411c0532135203e020862f076d200e2d8843f1eb11fe6038816103de074a164c20f04220b223f5c31304890ce631983388f4301b47b1477d8c463dd239ac28106591a861dd843887bf12e47bf40998c421034160400380062b641ef8099080f01bc8294099981602641ef86a101260fc43be800b0e6a11c45ff8bf70812101c68046a187be1df460585a7041e1674108809300161cd40538875240e223a1efc37f07be002c417807300de0b2c10688ec87bf1df41ef8c0a834f18bc0d340998d42026403a842707521df4108820f0056002c60584710e6a301c5fb8bff041a10244334799815607f4145426d86863b02062c04d052502660018ad90132031413685a70b3a1a6c250426d841a169c2ce82110946414c09140c59ffa02663be809918160dfc069873504da002c039806f05960314049890c8efb003c021800a8eab082c10882b501ed069e02081a68e9701b4407409980062b64217874b0132002a3a5cc0b0b4e167402183df027e128a39ac14b20c11a860018ad88b4701043178f0687bf082c10880f70d1603e2136c12520c220ba0d6c01f1e7d069e1da8eb11e0d041608288c902ea2372082c17902ee2302072c7670eaa06b2001c08318160dfc10581050006) (ReplayFast.packedGroup 6 0x4a1c7b8874f11e24a8e24d83a902423dbc70c81bf1d814a1e95081170232281a69dc3a908723b9c8928683241a20348124cd180aa4a1a307c60f0c31065e1c78197009e08823a7cd3b19a10c0617f837d06021d3a8dbc581236d4a861c78e85065a0cac11b8f3aa53f16d423b529d85f2056280ec23720394a6e51288db13514a5694a88eaa53309cc70c4289846e0a2294bcee3065d4a5646b921111e94a4e06589a0a4f30a3493c8290a52327fc90889a881cf039c015507785fe41da7eec5b110063bcc7fd83ef0792139c7ee46138c0a184a86bc2ff21ad1dc62fe87709e970aec15c8f4b06f2489a946cee3251949e618e9278a51f1cd409681311a854a3628b83270a2949de008800f024549ce25784b5124542064908c4189662ac2607c1b30405302e10482070302075a603ca4924222752144c23905112fae07f815a869b49cc21c84371d8244941a682929633302c6078bff180e2fac56c8c4116310ab611b8635055a1a32689ce2f0c8a3852156c38d055a094c6894def8c660f3a65fc633197d379609681291a51192670a8d451c6238cc7178e090c9210148408bd6825737940958d6f024e350a095c12b025e34a26f2cd8f1ac604d46954d899b22379403292768e6b362439a8deea51701a41605289832206047b75287871a013c0298c66a50b35c47178e211c6637947188d451883187402f8c40a21b08dc13a90ad221934ee69d8d6f0266350a69dc137027234a2668cdef19a234ea941c3ef0c1213ba940c18103223dca93fc07700f2443293ec4310c661a3293dc4e31eb2120c2a352799dc60c7c28d52779c4238246f28e2f08123db293ac38f04163a5e74b8d139a260e1209ec4b302792a4e0758a92a4e70a348928438a4e339bc7144cb39c2a35146f88d711c6238bc01781331a1d183e1c7820b0c1e32cc665485d90d638a442e526f8b3e12aa936c55d125914ae2dd852a9977006465d4b7b8b662dea918c6d5246149ae2bd8ec9041121b63af8e6f04361c6405f886c979316cc5e44769811a1da4783433b81de062c11041678676059a6b4cd691a76049c6c4526983ea3862933c0210036048a364c49d092210c20b3c16706131b241845265823e0b42931c6310dbd497e2da818b24bd03d61c880f493ef05cc4fb52618b923ea2362c1670d89497e078822296a70c0c5a9524d8dce493292ec6e709d2151292ac6cd0e0d4936375920c901b196440651e982ee47a2646c68b1919491e2178fec96a70d645a9470b8dde15943854b39892240aa553c36f0521279e011801d024521b633d82ba8d2b491c34a8359154d1a56926924724aa279c55382d91ed2099492e828b16721a54436824b0c32317c18283408a071634281525d85b20994753525b884a02aa276c4ed0d95496637c86ff0d95495e320882ea4ab08bc92652538042004c07c46a18aee1a82928c38905b23d22891c3592245493e35e84910d6927de0bb89f69d4b48cc75291a68493092404e8292a49b491c53b524b8b022d8a924c24901e60aea923c9e7248b0bac1c48f48840b15ec10252438046005407b524182f2359291dc28b24760a4291fc353072d2af655e8d4aa4470b8c91149e793ce471451552238e423d4255ec37916a529561a9901893cf47144f3922304361d9440b8a551c5229dc7e58abca1a702fc869523d86a60e7291dc0470b114716390836b23893b2e1b98ecaa47319ec23d4f23899a3c8a91bcec70b3e3ab291ac75f1cde086418887168d731a6c35c46d98db21c42919c17904313a8e3af8e6f04363a8c38c52318db2186287fd0ff043548be62f86f9245b0eb41d38514a44f01340258328a44b38846a2812f1b21488e52a80c913cd1cd60978d3a86631cd4198521f8b963a3290ec32d00a20caa90dc019001e03ea8b3c025002e03da510d167045e288290cc5b108fe167c28e52178b0210e26e0cf5704121bfc8e54a21945628848b382e11b81485634d8e5ca4270f8c820c5c72081483e318868ca26704848994ec787763b1a12bc19704ae0cba903c29b239d480e11d8239059947467b991d0a3e30bf436d86d718d53f3e38a8fcea3df472c7b851df89c6158c2d883bb0a29475e0e281bf00554746168920104de00aa665c7131995472e025804d065d3bb62d88eeca33b16442238cd4a2cf0d948b34f638b6a0e3c7b1519989d616a2804c38f032e4022837c5cb1d1a41ba678cb77071e082c2da90bb0f862f846788c56a32708dc11e832aa313129c2528445231122de45b88b9005522563538894a3230ca431c832ca0e7172c839517f871e065c197804d044145ce03f81d2a2e3473c015516d85160a4c0398ed099c333841c24ffd83223ff2869c67b097a434a8b3d1d114ed45960c4832c9ce7159473951638b6211da8abc6db0dae316a8aac5cb1cb9446e2e58e7e8e5b1cb40464f459e8a395a87fc76521fd04ee064813a8177169405d84452235453e2608436a29b0a5416c82b89e8f3d6c0078f46a28313ac2a741ad835a3b4289ec17523d142961c68253214943361c68253219916662cc913781ba02f2899c69b05a13e7e1778f9ea2630f942524f9f86ca3e7a35cc4bd0d71448e1759018a24313a4373911f8dae346a88ed1b11a2e1862888c3f71ab5443617e833e8e7302fc39c51099c3201dc73a5103871a065c0778220a203)) (q (ReplayFast.packedGroup 6 0x3a148b2400981721c845bb81210b960d9400484ad097a1ac414892991df215442ea87cb0ebe39c4491830124222402004c0b90dba0d945bb91ef023a045c09085cb041a21c4004843f0b623ab446e84a10d5a3f741bb80bb106100262e5887101721b741b28b7723de1c8408e81170242040c00480c305a640741998f6f09ce062483b832f23ae3b8c28d85510279030e2e588710e4208343a780c30aca1adc7bc877118020fbc1498e650559030e77c9299052100262e5887101721b741b28b7723de1c84090810307e215dc21b843907c63a041e18dc105a61ab480e90df1ede4a8c0ae81890012030c466855903aa241c47480d11a51030e46885591261002652d84b31a8635bc6f181d5001200bc06680c3046a20dc3964a5b92d615640ea8a5b027627ca6e0c6b70c264a8c14849e9896612d44f440bb8b96386408e8121041a0bf48fe80bb236a1282102c1950409066e1c7819a99b31154456449589ce41da180c8d9092a239205cc0b905de0c0264ad10f055e11ea4f3c0f319a211ea324d26d119d0c0618080b8891f3cec734423b84760ae2091ccb30c92013c07c40b98172048c1b3848f0d5a1ac44f3843f19b232546e0856f0dfe0cbc8f7819108f623741ea8f530bfa47626e0c3670412081c0c88f7108f6237482d8f5319e33fe43864c95871e16d48f991e693cf02e4091848f0d5a1ac44f383670a5a370407e8c9493cf0d9c2e5811710e240744f392a90dfe3ff40da81fe891f048c1b387210172173467884bd091e1aac245852d1e7e370407e85b7140e0a24149903920cf15448db85bd13fe1f544d45039823e002c1048cb325020c9c92b8e8c9e7f0d9c0908117023a39fc1448291052609347688f3f0c16435a79fc289052206d43058ed09b830d9c0c68dc1230d39c64e188db1cae2942678c12306ce1c8405c92ad0d6e33c485d8e710dfe47bc3a788f09ce342ec1b38209040e06448cf8f7120ce3fe46c1c70d064e0a4a678c43f06ce172c09084a11cfe20c67608290905720ac2ad8830824702e46c1843f097a3cfc356836519e20b8c0914cd9a21e4a7c66c847a8247169c93392771ce201e47ad812308f62f841ea81a1207139c6147860f1ce133c621f85cb0242047443884a1203a33c47388ec123fa2d8a738ce71051e3dc4887847aa1bf0c2c7108d451c5e105c86f824d04ea3dc49424f219e42212279fc0b91b0612f421f8f3f06ca1adc33d86870d06000c144829105260b1c126910f21023d4c25090670b363dc41c790d518ad42061d4865d16c6448430c47b19c4235147198e2f0272105c3d884b6a013157c2ad88d29e7f360c25e843f0b9612841b2828905220a4c12692a29b071c8405c8365203a3cfc25686b10d56122c1488293049a093c7ab8d83058e345c50382692012253c2af8a22a01317342ea8cb30f96160c737912110ba18626c1c0790916123c29685cd0242045c80481170242122c2478649111a4a9c01592051b0540262c186f923fa3b44305802b240a450279fc0b906ca14b439092ad0d5a0b8c8048f3f192b389c64a92aea0130d942e5900906ca14b48408e26a01303f47ab838f233a402473884a105fa3b02956c0b906ca14b4144829105261adc126824f1eae1a343a792ad255e388c6a18e07082223ca957c8f5095e23ca956c5cb25463992955c06117dd49ce8e58f5691ab155c46a52579822302456d8bf924ae304a840d2732101310625a8c40a4b30a4435b87711da1389e7138d431ade381c7118e25005e11542088641209a3aa43e851b78b7a1744886c7cb0ebe4a5286bd28903fd409627590d69ef3248c25789209a77484468fc765102e38a264ac4b5096628b258cc65d2419279e2e588712511183e887929e8a5b3b8c1e78d850c6e0cba24ac5bd2301065e0cb83d0817302e41778301848e0d9414940b9898234ec35682e301723d4c2198437074e0d942c086f90dfe125418084951ee2325489283d7065e0a3c2fe81a1020201e476882ff06850c067a9838f0602089c05992a1023a281224ac24d00a60cba180c2fd065609d41a040b99a760b8c35682f709820f641d48495093601ec1f283e306ca279c2c0841f0df21bfc2968ec11ce20a3c11b824f01723dc423d85cd017216dc7b88b190602281c7b784ed0c321c5468f40b9a54202e468b860e8a5b1bfc37c855106ca0bf41a0823904ea3b84195832f0c7a345c1c7816d0c320d0c92c81ab09be16f42e887c90f961efc3af852d043227924f3c36507c60f9403d849b075210e488691b7040e06444f38ec118160a3c08b82370369279e1b282071cfe40944f382c704e6345c38686d71ef144361b2807b093612541d4910d1d8239c41478237224a3b0403d83a919e23dc49539284a21b0d9417e9025047209d4886870d0dae1b6c30c867906e602e416383290686014c8eb510d85fa1bcc139832b065e38641c7805324ce068286fce2f1a8a38c46eb86690c3a437a812c3651ce20a3c11b824f221a345c30c8c5f2049443605c910ca5534a2410452a7a54e26442ac8abea54f15742a98992a54b3adc38b413d923a292455180cd02794a1e07e8d70a1bf00cc86f4d3b89821adc1b28721052634ec2199125087e11cc250874f0b9623c269dc3650526093c126829100f20a2439084c10d6e19ec00183a9092a126c1f28d3b0dfe) (ReplayFast.packedGroup 6 0x4a5210bc5d10f9639bc5ee413d90621c8417f80230df21c1437f85510012173425684bd09821aac2ea87cb0ebe34ac17e8cb31ac60e3409e8dc104a60cb410b85c70aca3a440808e712045085e0b6838d1ad20af405f821711c135a681d90dd00fa3daa659c023097a1c140048cb29a57008c2a88831095a17543e586ab097a1c140048d2a9ac744342ea4d2b8ebe32cc46f92950ebe086c05f838d057a0de45ab42ff804600242c0856f05fe12945b18aa685ff008c2b787050dfe15444188009095a12f417f82fd178217543e5875f1a56314c94a4d2b85fa2f04659ca5b18a603f217fccb31d0e06345e090fb03fe0bfc03f81d6996717543e5875f18a603f452d929498172d5c10d83791cd92f764918b4d9c522402415cb6309490c061d48c4f07da40ca011c02305de0d9462980228337166c2d284a68243171c2a340238e4204841b28209031a008c25e80fd1d02130429686ab0d4a1ac40c08191040e00242e68a5b060220ac2db8b4d0336171c0dd8e9121e5066e104818d01fa296c740819a969b0ea403f8cbf0056002c8e783810a7d008e39080230d4e04841b28209031a06040c882071d02002439a8b4d17ba20ac605819b0b8e06ec81e4c0b87523fe48ab870c969b04841b282091062008c35386930d363a0421b8f2908720f8c1f3834d18160ef46c1901d18bd008e00484a5075204841b28209031a081c740883100463fe43868bdd0dae1b6c193892b0b8e39748c480fd025620aa495cb63051d008e10384a500fe0ea48518503041206340c081911d0244c421c83e3181624ac3568023224a0f5c07e88230c0a3b848b84023887e0ef423e80f7004602d468b861918be447a495c6b70c660f5c80e8679a41a2d3488f460f8b2e49ba18bc07f07dd06b600c800f01ed067632e8618833724942a9892682430d94004872102421a7c352869b0d261a9c39a819d0dba2ddc77c8bdd0336057489085c70dde06b421f85b123fe1f1423b83c70b4e3dfc46e8317101906b663d81ad24f1066e21c83c10335067639a819d0c9235147108e2f082e24820cec439069a0ef40cdd01d033504861b280090c1e1b745bb8ef9024212f426086b10d5603f40ce8a5b02ba138c377867921f64a34149467994b6057427183a909063fe48f09077203a49e47aa9207066600aa0cecb7701fa3014601892b19663b8c24384830a0a0cba090c3650c1e3be45bb86dd0012129428190a317ba196428c819d024219e421f8c4f07de057400c80f7025519e628c8189033a14541d48b77251a03f41e98ee1025618148e791eb02b9048630786dd0012428c2818515094a20c45bb8bdd07c60eec07e812b0241183e39083650012183c25e84c10d621aac296892b0c9219e407e8a5b9ad2379469581331ac519e6296892b071e467433c84ab0b8e4a9a33cc38f233a0ea465f912123c20fac52d901d052631ec12686190cf203ea52dccbf07d60ea41c78221203a31ec52d8f3a997f2d8c148492b9a8a36447178df11c6238240968411125619fc481460f86ca002425285030c1e32fc5ee86490e6a04ac35680fd087e313c23b8b631b13443c1474bdd9a8a3884717841717b932fe3078009094a1c841f883e3254e2f769128d451b22388471786690fba1f843d58741096e405422492868c1f0024252836517ba32fc21f8c4f16c636243248735051e1ab43074d89a44a35147108e2f082e0a44171890c997f0d9400484a5071e1c845ee852d197e19741f592a71b112f76281838f044e315c025820b094a0ea4898843907c60f9c5ee8d8f17c240742474d8f87ae208c300870d06560bf43784cbf8a06089c252919d243624be62783ee919f11cc65f415d82ba233c2ac892e8c93402432447358e6a4a3c69581391b1d19e614f86789ce333442c18e6b1ce13cfe2529131083e39ac14c4e71a2420fac14c4e6b8db639aa668ccd107a139ae12a863c8533186414c911c9b830e347a54d29a52e1472584c5fd07dd296e30c829f239d066e0cd829091ab167c2c88518906f156c492419b898210dc79486b7206e455c3498f3503363b020d6c6b7206e1a5c34981ac9063172c0048e748f63111c2514729831a082218bc02301ed0c067048d711b2238bc6f88d451c62104439442c78042004c07d428988aa35ba11dc165034104f611b823a80130024353869b06ca04f47358117093e0a241488293049a454c70c888d23ad066e374870c8173148c7d7400980120d9405c86ad18a502e605c86dd18ee00220aec55f11a9048e2cd85a50941002600483650172057425e84c10d621aac24587210dba49cc0cd8a07023e0464005829105260b1c77190670246146c92b82ad862e0c8c1c2415d82ba0b8c1b280b90dba00240ae811f02322ddc8f7874f055a10fc2d88479167a11f41d383c90d063a1418087b10af61594285850103a20cbc83b8eee8f6311247408ef90f620484901924c8f631ec46f8472d84724202180d203245e3d0c63542ad81720d94004815d0dba2ddc8f7874f236e154474090371df2184c09085c709c621c4149824d049e3dcc34690770a8639920eac1eb22bd0576004813d8e42281a090c8c30ab223e205dc29100f24962004c3650172172c36e8009017621c4061c6b10d562c2205dc38d01760cac197823d033a41ca05dc38d023a045c11b82531ede))) (q (q (ReplayFast.packedGroup 6 0x16842fe8de519ae103420986ed1962334c3fc910f01a6202c28c82bd0dba09626f2c4011809370637c8cea9b571be460d4d898c3a187c64e8cfd1ac7034c690425d9b12358c12e8cda9ac736246b18279210e318212ecd891ac639e413c8c611b562de4032825c9b5709e46c48d631cf2318424e8d150c96097a6c4cd631cf23624323825e9b1f3cf46744d8984f22fb26c1c56d0a8935a6213853b03ee3e526b1c7d90cd23022695c7150e2608dc1d3863b0c310ece31284f5089e0eca694c53720ea348268fc6450c8e315268dccdf01a6334a68bcd0501a633ba65fcbed209e2d62659ccdb197a0fe457f4c9d8c42187c6644c7b8ca21c9c73d85a298cf0a9c7834c5780ca0b02627c72106c12fae1c582208caf195c1464be186221cca5eec66f05561a025e0cb6309063d625c0c5ad1f0517be1c485ee9633028c94e417b887e2e0201fc1dd02be00fc0bd4769854e1da256ec37b067d2b262fc86d28c2f192c30b492f805e400a47ac0330115237e02e808c9177194479c4831854e0902408c3131b5520162a98b308eb316c423f47358b5614522c8c59f0b221452396c5b10a291b2e1c6824718cd1a7695285ce8d270044007809f24d51a1e3e5875f1cde086c38c80bf247119e62e58e7f11bd19de8d386d11021129649784a48c5b16cc64e4613806620122f9c20b17c10d8e1b18ffc89db060c7d2437f871e2b721a6c03d0c590c9608c9206860f0c1c27643198d3a4032180c37f000619ec1ba82bc85ff01dc856429f8c8217ca0c0c06d0eb105560aa8ab30aba26320aac55f0ab6264205ac3650169038e0888158816b002405a82f318a502d605a86a7203a0a4463d8293049a038c8a9800902120434088869b10be0bf4349915718be316c276802a81c7055405a40c58a760c5a05ac00905f202d205dc5590abe157456440b5801213240ac8109021a044c0ad80b5075202ec07180eb25421b6c35b86770d1a1c5493a40bb801213240ac810902b602d405d86b7018a03fc341868708e610e43968290816b0024264815b094a0424086811302463d4c05d914f053e19ec33b847100060bfc21f84a10b2e16e42e3909705260a4433d823906021c3432d8f550cf202d40c0430186320c941c242ff9ea6184c17f8c571e76180c308868c85ff031407f42ad875208e458c413da0b60ca205dc009099204f40868109053e40741488293049a02ec1d4865d1d0a00ac37f86f909da4a849068bea8177173400480bb027a0a7c149824d18f619ec00181090226132437f815b0cee0ab446784330b06171c73284a1087e1a32156c1231ea615dc5bb847101fe10fc2508597055a147214fc00909921ada05dc367053e02ec353869b05220bfc149429f81761a9c349869f001213242a8829f022204241b1829118a631ec1499153049a0bf437f86f90af616045e083d50b7a056c05f80ff237e163c3658f350ba21f2c3af821b108d0a7e05d81558d4e04f205dc00905f2002426480bb087e2a9c8dc86b702aa044c14f82ff86ce0824103832704e61c3214fc4c90d6e19ec2a88204842f39bc38c42058b7a060676b85d082ab1294627924b02a904f68de800881770d9c62980ba816b02d44588553115d02ee1b38009099240745538c7b23721adc346824d0ee218442228181010206c40aa8113021202ec015813d00460d345b141558a06428c0aa8c4f1622233c21c8b62836316042b783ee8303132435b8c7b0d1a184480e84a51cca044c08681090b2e02ec0158e85030206c40b5413d86ce065436e82050256146c0d88eee82570d9c82e40b58aae156c45d402383024092004c5cd001220c40118551027a1a9c35686b1094a140c39087350dfe1c1437c80b5087e397446e91bf189e16e405f91cb083e160c5b18b77053e0cbc15781ad01ee00840e783450ba21f2c3af821b13a902d6004813d0d4e1ac485180230b9a1ab425287350df21bfc68d87050752140c095838f16ee089c62b917f23260614180858307ca3cfc20f80fb016a345c74c86188257002409e86a70d62428c01185cd0d5a129439087350df21bfc68d87050752140c2a882ff02560e348c98f3f1ce104ae07e812b0b7a085a17fc5771a52142c17f4735801204f435386b10a06129435680230e0a15ec2c0856f16c61cd46c491be8e6b008c2c0813d0d4e0024358857b0e0a1bfc39085030d5a14b474382ff98ee03f40958f791c4d0a7e2859162827b04f4352869b1062002439a88ec84a71424196413d804600242e686ff0e0a0bfc09e820b16ee45fc129843f097a2f8462784a50b060ea41f392a084a7008c37f8705027a0e3c8c9917f16ee1c8417f86f90aa200242e68253094a140c85186b70e6a0ea462b8d1b030a0c042c183e52362467425385b9042d094e01186ff0e0a04f41c7919322fe2ddc17f80090b9a13042c185c722423a4447a82270b2243ec8f083eb2542473c14f825291eb00242e682ff004604f45bb84c10b06448435586ff0e0a0e3c8c9917f0df223d42c185c71d2244841c791931602037412a8e7125420a64811807d0cbd23d62e38e91071e467407d84ab016a0fac68b825398f6186209ec0230df21c1437f8009027a129428190a30d6e346c129843f189e32fc345843f07520f9420f920d248611e2129c023001204f441887350e0a314c47588f51a3e) (ReplayFast.packedGroup 6 0x102c1d48cf30f0e0c2c09385890496149c30c45898c9e08d42c482591a32186c31a86bf1a2217ec33784891a29049e0268b3f024e122c5bc45f598c2098c3bd874103be1b84695852716be0c2c3c3452798c2017c1578b3f005e0224093813516f233cc24584910cbd0d2620180050c8603d417783490cd2198c1f884170822101430e85270bea32d43588cce8beb443c5af830b0f0e077c4ee452798b2314462a8b0518c90d263ec87df0fc239e43c5874104c62f0c02e81df06920af41858b5f18a1097666b8cb91a12195469540f581222bfc5718ad71f1639e43ec87790f6601a432380911eda198c1f885f50c42187c3728aef1616149c887850915f50016201837d067e0244389800501ea2bfc5718ad7161e191c7c586591cf234ac37887d915de14e47628afa81eb0ea438a85a50e260e0c2cd8593046e03d46308bc318e201740ef8659101a34ac378863918a214e463682bd18ba097439e40f580be03d431f86591a3a2f947c581df0ef639e43a087d9057a333453683f10832443c686850b0a121b3a15ec411223103d602f83a90e2a1c4c11b8d2b0c32186c31c80f5058203d43898bd91a3a32f468c81df0de200d404685390e7a340c12ecebb170903d638980f51a3a32f4378840f0a72340a07ac713083210446668cb90a721bc2002c37d067e024438986171a56001415e825d196603d43788d1f0a421d5c202841119611d5e04887ff15e50016698800515fe2b8c8358aee800b1d5c0028a8a8eaf1c4c5ec8be5179e2f2c68f86f10a420f847d680ce800b077c0028fc91f16336a002c7130ef21dec3ab8741000a023429080350de23332545cc611786315462881df0c42452a30bc0911a62100c31f861718c22b8c5e18c5518e210143298c6915161cec3a08f0b0fc2402c83a8c5d0dea31b2545c1df080a2ec40468b23006a00c41578c5117262b2c636861f20ea30b43ec8c591e1645248058c5c8c2f18fc0488d310806185c3298d1d161e2f9467484051f16077c3bd8e790e821f64536cbb1011a41d45a780311a4e0abc5658bb68c2f024469884030c2e197a535cf0b202527760f581e517aa142c5c347ff87e2024457f8ad707ee3e245778ad50a16443a30bc63f04c239e43ec86170122336c6718efd15e610646e08cd68c2f18fc1308e790fb21dec3a087790f1617f4048861705de1ffc4ee8aff019e10041fe866315de151c57b861d00aa296458149dd8122077c202834919660c2c5af47ff812219a457f81df06920234185802d04b1185e56b8bd917be101477e45479a06101457d440381220a4215ecb0f19d20fe4666425d95c631541fc8c5081eb03d457d8cd707f232e207ac0f515de100c65840f587ea103c57940918e2a16941c1859b0b2608dc13c8283050a097460482bd012203d42a383a90cb2203469586350dda122430b46ed997e32e42048cee8c2f185c62e8bd51a1234143238fa11f15185e2068bcb18a2330466280690cde185a2a3c0f506fa0cfc1f8804707021c4c2cd85a11a3e151c6f286f10c760f4c32982cd0dda335c2098a6b19a613442ab8a6c8ddb10041fe8c5d1a2e36ac7e441819942100464d40f587e23e6c07a910f1f46142c0c08c9b18aa2eac5e741819f3603d47d183fd1b12347c37c86630fb239e47e48c7281eb347c07a83f7179631447c58e790fb21bd40b5cc9d0cc503d668f86ec81230af4604825d07e20a1413c816b1a3e024407a81810ddb31545e78cb10dda3e2a0c0c3f717f103d62cd85a10a9e011c1bb837d0c76443c1e98fa309e2142c196825901ea06046568c7117ca1b3e5db8b971a4d06061bb837d065a347c19f86cf189a2f1c64d8b99195614a40af8181151605cc4ee46cf9a3e1b3c5e18c55172631b4294831115151b3e3678be3170e2f3c30f83110d7e1ffc7e446cf9f161de43d986cf0a522eae6738b9717411b3e7c48a8b0dca1b3c5da40919a3e0fc46f2809119ae443c64d8c55179e33a42938f8920aa2e820b5c279050a0af412e83f10506166c2d0807502d615248258baa997f10342098cb497570e04166859b0b4215241be833f180a305c5dd852714d51fe66028413180105ae15e8c0904ba09e40b587f896e718ec5b947f99802305c5dd8bed0812190c7c58bf91cf23e8c3ec901f182505ae03a83a9057a302412e83f104f2011c1c085a506fa168411b84c91fda05ac015848b017a452460b8cbf17f2190c376ce790c42412215ec25d07e20a1413c804706fa01c43768ff906820af40fb853b1e0a35a482581d11cda066a15ec2bd04ba0fc43768ff90752302414282790e2a1c4c11b870d0c72186431f87f9081a2fe23fccc5d197218843f1825e857b0e0414186ed1a56195412e83f1008e18ec1e9854d050a3fe41bb8bab01a6202c15e87f8975742c43fccef904b11bb61418279050a097460486ed0ff234ac2cd85a11756389e375854497570fc402387f9221e3c142858baa8ff32fe41fb8bfc8ddb0fc4023837d0dda0d043fc8e2703ee3c140e88bab1cda39c673883fd081232c2738ccd307ee32d2736c59b028e39d25d5c3f1008e0e041bb837d0c760f4c7d1832d17560962713cd1f1bca2ff4048c40107fa31746868d1700da02446d5c61d0fc51bb66d58de50dda34aa6f2cde507ee100465c4de599ae103465846ed87e2011c1c083770b26)) (q (ReplayFast.packedGroup 6 0x325c65e8c791962190c09c8ccd0cd21f843a08f271796150c18f45f18be200d422783b50f263aec3d587db0cd2321c367c139096d0226048808915b51abe29e831e811302246044653806a1f6c3f08ebb0e821f440458449024a04cc0968b2b1eae2d92327c327111d0c7e389865b067a1bc2028c051222509768148808800b2fb4002816b81222b6a093caf708262bea002cc090c9e0014202805f1e2100163278e790fb21dd475d8c09000a194c093816b075e1abc677825d082e3bf2093c12702d705ac389831f0c721b7c27886cf0dcb18842088fd28d9f32e4357c4191b29049e093861d0cd20fc420c8bbd1a09194e3278e790fb21dec3a08c090c8e001414087030d5e198c02f861d0c3e194c6488ce71a42105c497841f08e22d2a357c0050e06193c73c87d9181205ae323816a8cd70ad4346465989123312329c61d0c3e348467e8b0519cd193e4248c088c2f19947ff8d068807195466d4005800a3022129c1e5175901b60ec8f5e800b0244148806d000a2b8c57786470c42439457982530002019456886630c8e1f6c75d80910806122c57b4403812220847818acd08920cfe02682af04c705047ab42538c8e41c431081278c8e198a002c00501131014334840500c240a2002c06d01220a4400282370112314402f8647024e098c73c87d91eda105c65a90010d5e3302093ccb1199a094c7fc861b21190226208907f17ea02242088127067e31b45c18b92867f104431086c0824f18842088fd309e200145fa8089024e1b040b080510e2a16941c1859b0b2608dc62a8c6d18e20ea45c28ff9101a31742c0824f0349049e208862106fa1b8432183410cce1f6c3ec8ebb1cf2098c62a8c6d00fe2e145c18c5d172614ec0b081f303a502262088621006a1c543898639024e190c33387db0fb21f8475d8e790e823f4c1da826309e2112436f824d048e0c9c3468b9318ca0794044808d011e2c8c02d81251eae2d82093c6390822188438a85a50e260e0c2cd8593046e049c1d48619101a18fc33387db0fc23aec3a08fd3067e13c419386de824f1044310803518aa33a48a287e10e82049c37a8cd6867f31c45db805f03ca0af2129c7150b4a0e0c2cd8593199a32c41d4880c80db2fd4048829104a601b419f86170c9e10142018659005e194c30f8d0b20f21f9a30bc64f0a26185a32cc09105221964695861d0c3e2d2c69082af08e61dc232ccbf501220a44129806d067e193c2018653880a3d9a201c40500c234ac62e81eb080600bc59182af16be2b2c636861f10121f643f08f0b0e821f5c0478c71024a194c6348fd7185a2d8462c846924e5100e62e81eb08063a84158861f159631b2327c40500c2193c62e8b9320f2403a327c5f5080a34ac327803117523ec45db86530e962eca30bc3d90c76015404883d7221e133421b45f583d607945d4440398ba31940f5861d1d410cfe129806d080a018431d8bf50e260cfc2fa8c6d0a121b7c1938403172517d6695863f1ec241d219fc06d04a634ac0488291067e194c37a837706fa185c2fa464f880a3f0a30bc4051a5618fc31d80550a160f5c88784290c2e33f430f8f668c2f101484387d920ea348c4da8c39169611cc690433f84a601b420280611a5618fc5fa833f0c2e21dc69346178c761c4c28486df064e2edc201c03103ca3e74334433f880a3fa2036c25301220a44571806d067e100c284908b221d100e695809106ee0df4585861f0806443c28585f4880701b41f8842910362bdc58787a10ca62c1a19fc0910cd62bea198c0551fdd094e31d83a701220a445fa87150b4a0e0c2cd8593046e094c579880d06620cfc57d870d1a5618fc04882ef0d5a2d7c5658b0306162b5480081e9225e1f7a19fc37706fa185a198c59b0c7608dc1d385930e2a16941c1880d0e121c3c284841f221d094e695809105220cfc1298c5519be017c15887710d5e11cc6698b33082e04d48944253867e2fd404882910c760e9c38a85a50706166c2c98237101a094c19886ad0e1d0cc66328d0500be10647b642538b3618ec11b83a70b261c542d28383101a0ddc1be8b73083e443c284833116be0ac463282531c810cfe048829106ee0df4201833f0c2f2dcc20f910f0a1217d619882ef16bd0cfe695859b0c7608dc1d385930e2a16941c1880d0c3a18fc2fa833f17d917d630e8c711a1a162602f84190581100e62a8f211a5618fc800433f8fc6098a129cbaf10023482093c4190fcd03d6017813501150016048871306fa0cfc201800515d631346518bc700be191c07a8cad024e094c64b904d0fc2149c3a08c9b057a19640f086f10a723282293cae50fb1094e0488aeb1946049c02f87150b4a0e0c2cd8593046e0e9c31d880d193640a40488aeb1946049c32383491956094c158853719490d26323907484a7166c11b83a70b261c542d283830c76203464d8acb173200c442686f51941049e2088405192e326c32c8d2a81eb02440028aeb189a017c5e38ca306ee0df47c5877b1cf21d043ec80f5024e0fc420c8411080a328464b8c9b16e62d7c129910e824f1fac6558acb173200c488340f5880600146518c4d178e3e2c73c87d90c8e0ac48008ca4811300bc30e8784800b100c04887150e2608dc00286e101ea0d246308bd900be098c0ef87750ef61d042fa8cbd074200d404680891966) (q (ReplayFast.packedGroup 6 0x5b47b244f3905a11341098017074e009422480cb11b603e43b288170e2e1b3427988af0e3e35ec27a8d7e89e70e9c1d68734889b084c00b83a7004a154434388ad09e6113441680f90196236c3af87650f96205c5988719116620342f185df0bb2207c58d8e8c901b0e9c6bd8b51089e22846be444d89e6154434388ad101a084c0148017074e113426e8883115e13842bf884103422d540ba871f0eba36b484c8dae910715cc22647a9874e0eb43af8e6f04321c5c0b686cd0a39113627985510d0e22b440688b30ba21f2c3af8e6f0432086c90887170e3205b405f844d110619ec3d484e1115e15ec366889a89e7154434388ad101a22c42b488b30ba21f2c3af8e6f0432086c90887170e3205b405f844d11061b3433d87a909e622bc2b3889b908245d4365889a901b16fc4588569101921de2f18c1911411a1e343884d10d20834450880c909b20042d6880d8b7a22ca343c687095a203443b88a11166174434e884d0f9616c43af88af09f60862450c5e30bae177460d8e8c90ef12b42ca884d1166178c60c484d874e0eb42e8869d0f961b343af821902da13ec28e88ae901b2034343c3a7100216b445986870ba1203640688b30bc61f7a406c869095a17543e5875f0d3a1b3410c816d074e39bc38c867b043602fc90c88af16aa21041d5847f0b1a39fc4504807874e3822400c3ab074e47fc23c867b0fff02fc27bcfbf0e3113d627a84f71ec91f7e1d38e1089f339bc3af83a70e2e0864366816d09f2146c45747698c521da23dbd04708123aaa3dac05b025e105c04547a180ba1e823d9c06100663caa3d0c03303be02321cdc38b07351e466f88d45025a3642050c45101411e163c28e2f1c420ff470a478b8c52319a3c3c57b0a351e163c28e230802384a3c2c41307f6385a3b9c62318411d0e02083b68e67402c5e346178c8e04e430b46f18b4a166c40343b38de20eca397c131096d1bc675d87db0a6d19ae099805f21e9194e7d58ea91d8917e63108b830e663aec2fc909e8c73019c80941e383c61cba2f8c0612025103e3ec8f0b04db19145eb425380c200c40f2808c84a32ff456d83f917f105ae5fe840515b5024678c8af7080a334a044c59b0b4a12aa036c7e3209d00161c0837d0122001413a827700da0fc4378865d16c634ac0b5825115fe102c2078cf30112340a128c3f116c619741c0837d082210342048afb01122bda0b5c3f116c619741c0837d15de32f420b8419196a32e4044ced3018a14e4136406d8de2094c044806d02d6001413b8275046e19740ce86350c72092c12885f10cd630243a187730ca6327a3b9c6690fc21d045dd874b80ba077c15e474398ea2f1402e81df0cd23ffc15e466b9812049401a85a50b2619ac099812d0e8611dc59b8f5716e11d0e6c38c13006a19a43ed8ebb0fa22e142248b3b1eae2dd2335cc911902361c3348c830f221f6a2f8c237000a067412782510c721974129808900da05ac13b82750b2616842f88c8718ea32043a58d870a2a19aa2f8c237000a06741278251049618e4040865d04a60224036816b04ee02442f8874318121d2c329cbc700ba194c803848919511d5e2448d228e9719a43f087411e4e2eea3a1ccf3193e2f4c83c8f268be317c46798cfd0e962e943348ea9170517c62c985a11b0e145433580351946346468185f11fe23eaa335c0350cd632ac650907f1f5519ae2f885f5a0f2023a2f8c1d91ebe17d2129cbf90113022400282370cd501b60b58089000a09dc13a823700da18e40ce8c9b19b631f409c85f11962094c33445f1846e00140368639033a02242f88cdf19b605ac38a87430892114434682b516651d0e310803520fe0ed22f8c005011208dc0368639033a09d425680910e2a169438985930cf617c423b84331962113c4568f350d6d17c60b5800504ea022411b806d0c72067463e813919b609dc64d8d2b0c7e14dc129c7e10e823c9c0478bcf03b207ac0f28cd71742142476d406d82d6001413b8275012208dc2f8806d0de219740ce8d2b0c36094412987430cca1f6c3f08ebb0e821b9464b8c79179604e47934743990e32f45ec8139006a113c02e877284a7067430d8081095a1d2c3ab86af04a6328c64b8cab1e1a2e62129c7850272094c25b8787089e1d047dd8cbc84a71edc3da87430fc2023c29b82528f0b31e46498c910f0a2e523c3c4b7011e113c0f28b9c8f0b1afc5f04757895a1d5a3bcd1ed132d1d2e1d4816100561d2c3abc43919e11d2e2cd853b03e63dac08b8e748de302245fe46e5806a4252036c089000a08dc036866b8c7606745fe406d8de217c40b5800504ee09d4335863504a2093c6528cc11916348469481390fb61f8475d87410dca2e0c793808f09e22ebc0368bda8cd71bc42f8816b0112001438a8237033a339c6589075006a20843ed8b331d763c0c224866b19bd067638a871307520672378c089000a1c54389823719b634441d4865d0e9517c60b58089000a09dc13a87150e2608dc31f8d2b0be21bc466d8d1107521d2e31a86188de3001413a8277011205ac31f8d2b046e17c437887150e26190c320874b02721d5c31a86190752338c34f8cea8eaf32947208d210cd21f6c3f08ebb0e822e147938d050d5e2f6a3a5c089000a09d438a85a50706166c2c9823718fa324c64583a90c6a20322f8c5f10de3) (ReplayFast.packedGroup 6 0x397c1fb8e62905b0aa410d45718ae21f2a40fc00507020ddc16d82b8903b0b6c78b48078b7a174c3e5881d108e326443548018b6648b23efc38b07291a5634a83a9074e381c70983f71c451cc61d387311c211ef62028d548b031b742bd8c7e89ff48cc3de84fe886b471445443978b0210d21a5c34b072d1e4e2da91d48e8f21643088603002e0e9c01280ff0d1a212c714867f102a396c6c0878d08a21752398c3a91c3e0fdc71f44fb874e38440148017034200ec42d84fb1b511b4e60d8c191d191b2e3e58e6f234d18ae25985d28bb70ee441688a28bb316b425d8ef08ae339bc42e43f985b63aba1fac03b10ad0ee61fc83f507520ee42068e1687eb0e9c1fa84011c1513ce322866288ab22941d888a6889b163473443f99c5e0e9c1fc83f71c110fee320900087f30ea470a43b987520e9c702439f872e0e1c8d38850865f136c400409b813600ec8d785af1ef6215a0bec5c310e105c635586b1057105be2e185a881370ea41d3809a80770ea41d3844d0076026e0b7817d02e2026c5fd83f3099505f61d48bfd07ee30220b8c17107560eb40be832f0bb2177c2d4432f87521e120bec3ab075a176c2f085a882e305bc1d48e1f0ae20fd42658e3682df1f7c1d483a717f238447028bf707f62134704403b874e00ec1d48e05089a20347058401077217543e5875f0432101469f8e0907e2381c0be8e6f0e321c5c366816f03fa37e40fb8db5172e377c188816d04fa09e46f5886d065e0aa443c416f8cf600dc0b680bf074e0ea4702839f003e005c055814f028e37ac6c582a900ce02bc22a83f90e6205c40b7883b0d9620e21fcc23504660fe21dcc3b9100d11563bd876f209e449c1fccddf04f237421dcc03b074e0ea4702844d1c16100470484051a7e084c1858ea5117a0fe41dc8d9c87f300a400b81f9033d0ee60b9857b108905f601d83a707523814226880d1c16100470484051a7e381c1f8801f002e086c6b5875f0eca052c3e588171fda02ac2ea87171b3a07f440383111bf100ee226880d07e2007c36983f907ea0fdc7118e2f1a8e20cc700803b017e052c10d8fed0ebe1d946d287cb102e175438b8311100d00ee22686d307ee20341f88e2307ea38bc1fc8d471066380471f801f002e35cc01d84550c563fb478280ab1b4a36ec0ec815f02fa1f2c2ea84f3106905f640f923502fa0ee2315c44d101a1b4c1fb8d7307f2351c71f8e23029e37cc31582a910d118ae22686d307ee20341fc8d471c46051c6c9814f1be638fc6b9845500760fd4014801f002e009475e87470f260ee43e585d5097e22da1dcce6f103e1c5c31583b888ab1154434c6ab1c7120ce00f801703fa02ac0a7814b028e0a1413f8df31ae6364c6ec8de7054a31ea369c44d07e20ea44068e131c2e387c2088d41081a38541d486f90e0a1bfc70e8dfb1c361afc321862104260ea43698dd3050609e46f68de110660ea400f80171fda3c146cf8b971b6d20ce1d4814b028e35b48738d8c8da70ea4014801700820c3c87e876d0ff63fcc36990931b3d2036226869587520e9c34a8e0507fa382a34ac3f30812385a2b8c3a9074e38441f98e1e89eb104488844f384261a5226cccf90431135e1c38c4e889b13cc2268869117a3a94403444d8ae21134265c87717fe30044268e2c889b113426583a9074e136421844cb889a132c434880d0ae2084c00b802501f220cc44184f509ad220e71085e11c6d20ce406883309ea301460185c31d1920ce00b8213004a113426580f910d215c426bc8b51066032c26b8d6e90d311344168577089921061c382fd06962d5a279c57109f22104279844d074e1f2c3af8e6f04361c6405f867b195d210640688410f961d7c737821b08aa1c62420c571089a17542a8882d8982331a279c57109f2203422683a70f96207c27988b4901b1134260880c886b0ea41d380a9086913ce2bb84f290030ea41d38c628fbf20043ef83a70bb617845fc8bf71d1920362b88801874e381a265c4cb101915c6226882d0ae220042a8856d0afa16042bb88bf108a22f42708840909b177c2ec8e8c90870ea41d585cb108521065aa81750ec21eec27e4801905a154440087351081210e08884a2900320b42a8880110831f2c5a04801905a12b41d3875f1cde086c38c80bf0cf611ec4418b550b02210a2b8c44d105a12b41d38841109a15c440088690f961d7c737821b0e3202fc33d847b110715dc45a48698aa22d022b8c82d095a15c440688b4900322f445c85b110012136226882d0aa23a9440f87cb109a2d04403484d8afa20b62568cc6901b16b44004807944222723d4c4531c191cd63af8e6f2136086a279c75f1cde329c10c444d875213cc4598735105a113425684b3115a20047a9869b1121113627988b3089a13e62de85d2889b11341d387cb0ebe39bc27c82190e2e05b4366851b115e207c403473589e622cc22683a7075a203445787a909f21f2c2de85d3095a213439a8514909b0ea4817811110d12106228844f09ed1ea622683a71c1221043e5875f1cde1ea410d87190b623362420c4f3168222ca406c4f31166113410983a709e220347048c051806207c3e585d50ba212b42dc884d0b6e3a3240fc75f1cde086427d8716901b0e9c27a8e110e42228a279c44d098e13ca39ac6870a2d13ce27988ad0b5a12ec40046878d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c2d08b4b0ca610d63828b2885eb306c1cb8bf90812188416980050e2a0e042d283770b2610d423c82b70d1a18c434f84cb0c82401c41087db163e0bd45a544cb800a30fc0508b46886b002460d839717f2102431080050e260ecc21a8adf09962c1c43a8b0b05ea41f2265c00515be010438a8641200e20ec3ed84491dbe168c151868d0c622c2c329848d8e0a2bea21ac39717f210d422ac00517d110d660d83b3027200d420486210e2a1a7c6088641200e20ec3ed87e108923aec76f87410e86168c122808f01160a8c0bb805d0d1a18c400482390b4a166c25380b305ea2ed45f1804b1ced0fd61ac8ed087670b4c002828c875702ac9348f5a872f306c002839707561c0431e43ab997a0ea40048cbd000a30ac66082a70c5232d42c985a508ee0e04169837705721c543898a5710fe114c35b86190cae2cbc79a8f9918a2315c5b443a98e0a1bb21cbc5930b4a11dc1698c1b000a0e5c31383ab0c7a0ea41fa83b31baa112c020922087670fd40028409074e310c1d984038e0a30ca1fac009000a0e04169837705721c543898c3719e60a9c2278a57110a0fcc35b84030c310ea600485930b4a11dc002838105a60ddc15c87150e2618fc30c83a9186e33cc153844f11090ea611c86430c8e0ea462c844f11550eae3808c1a8753102437686fd19fd0e9e3138041054e432a1cbccf71a22102438080091a22001438a87130c7a34841cb863f0c8e186411c8c64872f001461d80410ca61c14682437985522c7a17ac0411d763b7c3a186d104890b267d6880884a318dc0ce422d8296436210bc005051505f600485af0b86045c0be83771c321f0c73b8e6882fb002425d843f0b5e170c0be80f11d1e3dba0bec5af041611f423c8acf1f2505c61bc83730651039e00480db01cd00ee6d98d3d03b6366a014c0d7033d007e953801e80170024164800a804b004c7c6401f95822b0c2aa8994802f260440289828013009443280250012446c44f4009801210d48d584cb001210d4116817c801300242a8803b004a20fc42a855d114e20042de86cd0e2e20543c682510ba5002601d85cd05ea009400f8017074e20fc42a8829072e1f2c73781710b66176c2da88a7234e2264014856d0156228c22a808700123562014c2170052160a128c22d07520eac25683f5094105c6012803b10aa082c10b921f004a0e5c3e58e6f007621542cd825102e21b4a128c03b004a215417a83a9003e005c1d583a710f61c64714867b114a4a7c26680ab04a2228a0b8c20b1d1a0e04002822d07520eac1c8817109410fd62e5821687731b842974397845a0ea41d585d10baa16e425684a086d3172442342f585ea132434a432f81060a4a17ac025065e228a10bc02510c905f6256817c834b0e2474e4025a48a009204dc5bd0c5500a611683a90756172c26084a0804b026c21a80250052459c17a8571095a16f401d884b0ba61f2c73782171c521c5c33d88590eb21c8427d4029899215c2012c3690e4208b430886030d1a009417d86b4804b1c841cb82f5002e009407d838b0052005c1b081a517d50e5e2b884c906d216cc1c5802519a90da625e857085eb0e5c34782f50c16180c00b8025077203ec8c3836887730e5c347860b0c06005c85d836984b20da417b848d22d90e5e17b8f49072e0fd41dc868f06d2180c00b8371070e09641ce860b0df20a4c8b681f706851a3e1b482e120310bd61b480a305ea180c00b82931d36096230ac11305a115c6116872105ee1aea246c38b2021112e0028dd5054e32021d6c38110690e7e1fe84171aa50e5638f85ea845b08b404d8434866b13840bb8676862b15cc8d542a189c205d4225858a845b211434d822d10be446c444422d8d1e0e7c00b8025045a491407d422d872a184434d8335041a00a400b802517d61e542c985b3034a08b42f791c705420c52116c5cb0d4e08b21cac68f0c2a0eb41cf8017074e009407c8e2d0d3e0a2424643358d1e18542de83ad073e0ea41d388071c5a2ffc7038e1318020e2c35385710d2a388c310839510be3d9c4308295066a378a34ec721073515c62b885d28d1f0eb4347445588aa228a1aac3550eb518561d686150d1f210c40646158c2a1a6c4134615873e12cc34d88968a3b0e2c17b8f48891b00ec42c43ad908a0eb435286a922f90d2e1c3834a875b1aa435283ad0e62460c1cb88a2875b1aa435283ad107e48f441e43ad875a154435284ad0d1e16f42e987c90f962064737871d0e2e1b8492a43ad80760eb4428851d11310eb61cf86a90d4a00a400b8615075a067c2d9848d0da5147635486a51d7d0eb61d688550e8e0e2491f8852875b12b41d383ad0b66147436685bd0d39185635486a50c0600a400b86150dbe0694351885b1d7e229a351c1770da236c21cfc6a308920ea41d583a7073e12f494f869f10650e7e01d884d0b7a1a8c1d583a70ba61f2c42a884f10a639bc17387190cf6458c42d872106ae0e7a426c6a5099a00ec3988856834f0a9c0d348339cb2397c73188330c42191482690f10fb20004535483b8c42010487846a387560e9c25686a3253e20ea423c10f1ce920ee01d883a901b1a6c42f46a3901a20ec34f86a31d7e211634d888c90771a6c427483988a2113c6ba475987560e9c3ac42899c0e0a247124835800a0ae23a3c03b0e8d20ce1d483a71cb2) (ReplayFast.packedGroup 6 0x85a016c04503de00b21d9cd05082633da1d5c3a908020de21d4cca1061e342a189c31317e90de6673830f19350c4e1878c128623001463a8c23061e3242166c005059a309c6218311171d0b3678a830f06262e6215bc00506f2308c59382ab191509860028c47061a2eda11ac1dd12ed04de0028292805b01c417c80aa800f30241d4802d05a6001400380830519024602f88f4800f0ea40168007183602441d98137082a12241564137800a1c0437d870505ea0ecc20a8137169e31c42018c46826f122417a82d307020b3400286430cc61f6c09b8edf0756307a09bc64307020b4c1bb8005056e01d417a84890fb61f6476f8e79209e3e2c1308379026e08d48938f07168e000487b4235846a001461f8c430cde1afc43985fa84c30014069826121da122c5ae441580ea0dbc11642618b4a166c2c985a1165210345974137800a2f6c61d81f5224e08b45a14091805a0ea41698007183604dc04887010e0a0bd41308de51a3e00140248415185e315433187db0fb23b7c73c9127209e2ccc5b6814b08d23d5a20acd1f08023174293866287eb001461982a707e902461cb809087eb345c6f24137805a0ea40038c1b0e021bec38282f5026e1f6478583f51b1e31c21fac3b3000a04dc3ed87d91dbe39e41fa8c2f18aa449c8278f8b16662db45e7814b008601bc0fa80aa87eb3c2c1fa908718b90fd600285231f7a22ec02c836f183e08b41d5d12716450ea601682d3000e306c00286fb04fe0ea41d58adf161e2bcc311864304c21c147ba8afb0fb2148c7858f0e8757306c003802d05a60ea41d583f487530e0476983a887eb306c37d8705000a2fa460b8bfd180a188c3eb8fad15f109861308af287571064202870519ad0986200848c81231c146f2402d97e2306c358800787ea30240488c1b000e00b41d5800504c230fc3cd8c6884c30fd460480911836001421a805f04c2105437d8c46886b00b45f642618c82001402f82611cf21f643f584150e02310a20ac62305810fd656d8007050e2fc2048cc1b000e0244643870519e6340c20a828715fd024660d800701221c1414381268123024464043ab8d4e321c64083ab0123104c04843ab8d4e321c0028c230c46312c323859b0e02199c64887db0fb23b7c73c834d1f162e545e2816103e20eac03883591ece073463e849d1ce90eae3ec8e79190e312c4248ae685eb0014311861f188504de8a286670c8631c2093c127082e1064677402d800e306c01686a717e100b660d800704f6048c6478c870c8232040168239033a09fc573813718f218cc35b4137800a308c311804121e2113c6458631192220bc048c705190500b613d8c871902105c13f8ae6800f306c17a802d00920244238904508921a7c1d5827f0b4a166c2c985a1000e2cfc59b84130869001e00284b7000e37541fa8c36800f00e415284cb19e6318409b890505aa001c5d3878089972fb489387671cf2190412f44b7800a345461f8c690c46100e8938647217d0eae17a809108e2306c34f82ad800a2fa46088c09222a2c6a048c2f5005a132c156827f01210ab6024859b24d22c4c0554091855a306c17a802d01220b4c1cb838107560b34165849d14020a9c6888cdf1e0231921d5cc1b05ea00b404882ad05a60e5c1d58403096e188c50082a716fa315c63243ab855a132c17a802d00920b4c1cb85a50b36128c1d583791401132e27d802c855b306c0168705055a1e12225c5930b42417a156c09105a609fc22582ad096f33cc6888629054e31845bc806502620b543c0877f1dbe1d247ea8f06889709fc2258c5908261c1462e444b8122188c201844b16e2104c3828b748897191c036440385a60ab21d5c59b027e0eaa048c0051baa30dc04883f58826100a048c5a10b4a00142cd8593186e024482b8c3b0c3a0b4c13f8c1f18ae2d74156c49d0d6d02460028dd507fa30ec30e8c210fb209fc8438c1e805b0bd460d8005055a0fd422580911baa30dc61d8adf185e04e40308d0f005a1e7a048c4b7012219a43ed87d91dbe3c2c3e380010066404c57944b799e6344457f8cdb027218a41ff87b288971a7c09143f5800a0fd4238869f0896375456f8c2f163e26d461f444b854a2cfc59b8acd0f3a2cca1fac2d3000a112c265813907ea30ec6888c2519bd0fd6265813906f2013c00282a7186e30bc030879e855b0bd460d8005055a0fd426584b7186e0a9c68844cb800a2b7c1538b02896f306c17a82ad07ea3034169844b0272105c22586690fba1eac33f84b68897112c67b43f5800a0fd42658dd515ee188c01987c71dbe1f6c33186430a5d132e1fa82ad05a60e5c56d82d3082e04e44818fcd0d6d0fd61568005186e33cc6888aff0c5204e40198c8886f300141fa837918750fd615382a516850ea6040865d07e90ab61698397000a1c5438986330d1a0ab41464397800a0e041bb82b708e20eb217acc09072e306c002871505ea375465a80410d3e33ec3208571075220ec224868d0c6233f432984ca8ae300146ea8cb500820b4c1c0837705460adc3e3876b1dbe1e0c3ed90071ce21bb42088af7008601d40fe80ab024a0b52297c6fb19fd132e3828cee85eb0e5c60d8bf905ea1a7c26544fb80ea1bc2265cc1108aa19042048715014220ec85a84490fb63b7c2d182a30d1a18c426590b70335132e02085a50b36)) (q (ReplayFast.packedGroup 6 0xb3c0248113015500b632186411a4900a609b802d0472001c014819d0c6e019c38640b986262fa2033c007026e00b411c8029033a18dc002837d06ee0cac5b181271ff2019c3778ec1168a2852033c239033a18dc189845480b300cc46f4029801206f409b8127005a08e46048007000a1c542d287130b36164c2d0802920ae191405c813d0616085c32d86190fe6186c1668f7500a61f64785900b06420f845df8adf00b2019c139833d02c207bc5ae8eb11d99085e2d085a5000a166c2c990570172309c389870d0c6e416c36f8b8f09e207a48488560827b00b40de80290b421694002859b0b26415c05c8007026e049c1bb837d042e1b842a28a97027a1c3210bc009005a06f401485a10b4a00142cd859320ae02e4604812704721c543898c470cb6186430d8fae8173001429085230a4a311c18f8bbe80530024003802d026e049c11c80050e2a1c4c1bb837d005218dc82d8619065202e41358a86817300246048623000e00b409387130e2a08e409b80290c6e186482d865b037a085c05c8c9b061a2e8210bc261195900a60048007005a04dc11c87150e2600a431986190cb61c32014c0071812188c01681bd024e00a46528cdf1a4219147ba830f0fb61f6476f8f0b0e1a0914805800117b60f84290831e805300141be8377000e0cac6048623005a06f409b8127042e0de416686451eea014c3ed87d90fc23b7c78587410486402c5fa800904720c3c3098b4b17c62c2c03e816103de00ac01480aa842f00141be8377000e0cac0938c1b0e422a320dec137024e00b46048007000a16942cd85930b4230cc6508623037a335c7ba87db1dbe3b745d4905b1a160ea487e8241006600e457d8b2904fa11c464182a71a0906f60028c33000e04dc093802d04720ddc1be819d16c618dc19583a90e1a1bbc5434137824e00b411c8c09000e04dc65c8217033a41f40028c330082188c75d8edf1722168c12281bd0751085e0028c330c461c4c66b8c291eea0c2c1d487db1d763b7c3a18b910b4613c436f81bd8c6219fc6824137824e00b46048007183604dc22a8bf9037a326c322862310de3dd43cb8aeb0fb61f645cc819b1e161cca0dec62322b606f4128886f19ce085c02086230e263aec76f87431722168c12284f106161b7c318867f19bd0946311871315e62c2c6148f7506161f6c75d8edf0e862e442d184f10dbe18c433f8b02837b06f45fe42178fb62be43798ce8837b43448ad86230e2619146148f7506161f6c3ec8ebb1e161d0c80584f1037a2ed437986df04fa18c412841bd9776066e0b081ef008a209209bc13708a906060048383016604fc73b8f4e826f00b40938c09000e306c09b8239033a060433487db0fc23aec76f87411dba09f411c819d01022d8c32e80050b4a164c35686b10d4e18f423b819b05c60bbc17c8ed1042e2bbc27d81eb0f421de40de8bca842f0df42d092090e9a49dc933902d1715060630d8c9700821ab435886a7194a327c654844f0c8243c209bc1271812001c60d8181026e31d464b83971952085c88a8b2a872f31d464b8005070216941bb85930d4a1a7c64f8ca5057211dc153844f14ad085e65482170c821aac1d38ca4842f32a40cd8641216d06060038005052630240168239033a186c0938bf90082438c6048127005a08e40ce818117f22d8c32e8c1b0616304c868863100121c542cd85a10de648c42a4821704a201147af4251975e2e545db8643074d085e2d0859b0a9207bc5c54181a2b62fe2093c02d047230240038c1b000a094436681270dda37940ce86ab0c79049e60d8007181200b40c082510d9a00141be83770656187c11c821718660ea41d5819d0c663414093827d19060e5c1538f49147d049e0028c33024e2bec24480331a1243f41d9c6411dca40021d5ccd70c8a42fc66b83fd0a8e0014619824107ea10d210bc2510d9a001430f84190802104c10b8c2f07562bcc66980d319be1a94671864120021f6c76f8241054e09f463e42178826106412886cd16c60ecc10b8cfb0e1a1bbc34d8ec0842f02045b1865d000a0df41c08489042e2c1a1d9c239033a18cc0408b630cba1064002837d070211f458183b3042f012413e8ed30992100a0c0c00507020df46508181042e104c20680750cba2d8c13e8c9f192e3b4c26480490807112c8b64251847209446508181195610340ce8637192d09461288403047210542008413081a12dc23e84cb09f6067468d8de489f718dc3188cc0899733f46b18cc8896f10342098401047212dc0ce84cb0c6e1d5c67e44cb8cb21bb225bc0090e2a1c4c6f28ce719c618dc79a448d9dca3b7223ec66f0c8240043ec87ed0d21112e3a680aa882b09442018239000a30cc6858623082a1bb46f28cb9033a122402086311a123414320866f0d221fbc76f8c67086b09f4641441580120014619862304721c54389863720b618645d4863f2181094611c8419080a10446858cd704a232e2201c23915f62c2c200840d15e60944577402d800e0014016828e842f328420c8aea805b164c2d28c1b042e1ac435682ef05f212346048435005a100c23e84b70896105225bc0490829100e1bb8593008639a47b8402d805a100a246cc1b1812085c21a800517d22fb45ac862318ad10d635887f8882b30145f68b8b207e2fe2201cbbb17da3edc6064217800e) (ReplayFast.packedGroup 6 0x1460f880508c730ff431c43ad86ee0eb210ac5b104291a4e02f913e8cfb08348374321a4060c82189c5c70625196e6f78cd087eb0e3c1fa429986220a62158c2b119290e062bd8b10832f2ddc0cb42b787020ada32cc4bf10064274108820f07da039c01583c91e11195e27185630a5d190e2e392148c630a54646462b86de0732313c03915d23c1a30cc06921ee3e2c71d46138a023cba308c75f0f9614e2305c5571661179638f85e48c0f37746bc8e3f1bee38dc70882a51861180e2ae85d08bf71c848b445f9899a32da2fac40921e10d061b58f68847b1c8c8b4401d84720074013823d0682074a146c0ab051917c626f84fc83d30c3476e81e90f1101de03b807f205d09a600287150e260a2c7b482690279160616792030585006600c800f01f10f7e2e383e307bd0d3e2c08ee302550cb617e834f0659179e25f902a8bb7155c2eac4b50ba916e6088822a8b3749c43e545718b96158673a91090559151e010801b07c114e62ac8b308a6f16f439b91a68a5f0f8c0904527852a037408c91ce8a4b0d9c10145238a322b8428a44ff8ebe39bc10c8e8b0e2d13ee0bc84fe846b0c3411a4097813e025c01542a98c42017c8a382bc81ab0aa406a44cb8166012c00444b780de04fc7f6448f8c0e0d4417e86090bfa098223ec6730d1911de01e866520a21f6c0bb90bc88ab016c3c7405983b60162225d04f1e624572097ce2b1b2e04bc6a444358e3e1aea0bec4bb0bce15f40be90268287050c7ab441587fe4562004c0091ced100e004869287eb002424743e180124a8214cc00905310eae00492888753002493543a780123a5a1cbc0091e750df6004923086f300248eb41b5801206d219ec00924990c8600491d0863f00248f8431380124622188c00918b50bfe004910085eb002482942eb80123dca166c0091edd0b0e0048eb0856f002466e42b380122daa156c00916b509ce0048fc084c700248d84261801231aa128c0090d31085e0048c5e83ff002490241bd80123b220d8c009241906660048198833b00248d2418180120bfa0b5c0091e8104f6004861880570024015413b8566098a09bc05f227e0242091c04900ea10841f7854d10060f4a081c61f159241d205cc12f1e3900b60b081f30a7645cc5b7802d01130d4477b4067827217d2016c50b03e6429a014c50b0f81001e0148c1b0df202240338007181200b40148c1b000a0a2c3588bed0dfe0df41a08bf5182604dc600807b082e2b6c0a28d691fda2eec5cb8b8a81133024016802918361bfc17a86f917da2d647928c1680cf00b40148c091836019c0028bed17d22d64311806510360222033c007005a0014033828e81131be460b4067800e00b4002828b00de020c0818007005200141bb837d028a3fb4194806717d22fd45c5830d1519019e002837d06ee0ca4169859317d22fd47348b8b061a273448b82eb02762902016c007000a02e414980b9005a048c60d8007181200a4033838300e604f40fb80a302d606747a78088827b01cc05c802d0246306c0038c090052019c09e816b030206761568bf0830300141168bfd17d230446008bbb0c4601ac616416b8b3601cc0918c1b000e302401480670b4a0e0c35284a302d604fc7a7416b801200141c080b906ee306c38a869f05721a943898f35005a001c604802900ce164c46e82b714ae05ac0ce8b1a827b002403380050e2a0e042d2871306ee166c2c986af027a3cd430d869f0d4a0ae4251818116720adc52b888110fa05ac0ce8b1f16662d0c59b8b4f0ee6191433e87db0bf61b8c7d7419d800a06746ea8cd319ee449c3228ee50a6d0676002837706fa114422984fb194a30ec1958d21061e29020b5cc8b1902114c593413d80e6019c11c8005027a06040b58b27184631f401c86231eea1f6c76f82450dfe0c420b5c13d02d619a43ed84551dbe06041bb8593222a2cac76e8b15008a066c59782271f8d060602190ee82d700146718c3f1952188c7ba87db1dbe449c76e8b471766010c0c0413d982219a45fe87d91e163f5c5ac40b984fa001c05c802d1836302401480670dfe0b340b586af027905ae002837d06ee0ca40ff8bbb12f62b6c0ed8b8a827b001409e8c9b185e339c6748ba1091a1faa09ec2f5000a3dd43ed87d91dbe3c2c2f88adf15d63b7456a40b99836001c014800506ee0df413e80b90dfe0caa05ccc1b000e3024014812301721bfc033800517fa2fa45fc8313185102e6033837d00a6142c1ea85fd01721f0400d81611da21be41a140b9800a07645fe8be910ce2b6a016cc1b000e30240148067005a09f40b5402d800a001c0148c1b0dfe02e460d8007181200a40168067026d00b660d8c0900521bfc17a86f90d4a1aac01686630fb63b7c0028bf117d220c4606413797fa0ff460041239836001c604802900ce16942cd8123058a0b0a091c0091836001c604802904ce1c4c38a823904d2186437c869b005a0e0416781371836001c604802900ce048a09bc00505261bfc17a83770b26051c7f682cd1cd21aac331863d229a1f6c0248edf1ee20adc1208be880cf0df432e8b63018a14e41a18ec10d36019a093c04907a1019e37f837d16c614e432e80c506863b040408239033a019c319800507020b8c1498ed3059e044c7f682cd171630046098bf9081217e2033c005070218f40d882e30526))) (q (q (ReplayFast.packedGroup 6 0x3b8c2d88064806301646ed80371b2e38f46d38c15182e352401880af018e387406a83f10832443c71a85070a023fea06ac48b1a9237a402f8e3d1c5604e43e940c79a9202bc6f48e3d1b4e00c420280c70ca238aa063ce3d080a38f401b8d9700b2376c6d38031015e37a4323805f00aa0b04335861d1aee390423982b5028502be71e8da7006201646ed80c71c8218740918e430c8202bc70e84051a1e0184332813902661f847158d770e8245248078e34815f38f40918e430c82031c720861d00b2376c01b8d971b4e035424586651c561f843a080ae8247031c7208e3d00b2376c01b8d971b4e09dc701862f080a19145928252818f38f402c8ddb018e1d043f08123227238aa0a0c509221d048e8428bbc818f38f402c8ddb00aa369c0578e2b160a2ef452c8e1d07e238d4030900e815f105c09c808f03ca09dc7014059806e365c71e8da7007a00643118de9015e352402c8e410c66031c3ed8edf224e1f1c76e8d770546380c0278473028611f471586d31c85031e6a48e3d0246031c70e41239a9238f406a849d03cd01666a480191bd238f401e823f05a61e2c3b78edf0e821f6c0638e1d01aa42d402c86411b7a390c562915281ab105c2458e2a818f10143be40af9c7a02bc76f87db018e03540a08e1c81ab390471e849d01a9031e00c8de90c46305460b863301a638ac6108e1d0cba048a057d1270f8e1e2c6bb82a31c8211cc7cc40379c7a00dc6ed8623015e031c6a484210856387471586391f5a3082063c0af07e200dc6ed8e3d1b4e00f402d812d08aa4544063873d0e8235dc7208edf0fc218cc23987c7054611f40f3d0051c8502be01b8ddb1c7a369c01e80ae8283188c27940c79c7a00dc6ed8da7007a1e2c3b78741003237a422a80c7184a10646de8e1d16de38d2057c72b1aee11c40578e411c3a1e2c153876b1dbe1e0c3ed82d5026238ac24480d587f6390a057c6450c4611c472090bf0f1500de71e8da70c7602bc01b80311aee352413c8de9209e1ddc3bd8e790fe21e8c3ec81e71c3a18e4715842b101502be0a08d4904f205046a4863b1c7a37a482787750eee1dec73c87450fe21e8c3ec81e71c3a18e4715842b01a63b8c4058e41089235dc09480af01a9079e71e863b182a305c0918655053e390a0a0c63b00aa38f46d38c15182e04b409b81e503ce380c71a82771bd2413c3bd87410f6a341c71583f1080a0f4c2438e1c826f04dc1f88141028b387420e80671c55050609b83f122ba1cec785805b202504de8ae873b1e16112c6f4812d182a305c8878ee3026e387468786391c82119c715413790062d8a05cc3ff017103ee8438e1c80d300646fa80fb1aee013c0a081371a9201a41f884131c6a0a1c7d18f05096e0514701406980de00646fa8141009e191c31186650fb61f6476f8e79210e387421080ab050e380c76e90e900d104de31184170d8103ee07d8d49082e04d409b40fb8c4603ec70e83fd1ecd05167238dbd172e369a07dc049003237d40a2806f0c8e188c60a8c17093a108472180ab05da0a1c7208e030c66411423780651c6a104c863928b00d3369c0f78dbc80cb3cb47fd40198de2352471e846d1b2e0064092813f112635da00cc0651c1e1bc46a480191c3a03ec7158e3d0092108403a82d3047e096c3cc8069082638d2236c6f11a92006470e80651c1e38f407d8e2b0842413c39581310eee35dc3c1847105aa07d61538e4081f738f4323862301f601b60368d9680cb01942368e2a80cb01946cb80191c3a189c0328d970de235243258737014207d46bb4737881238f2317c49d1c39189e24e8e4288db01946cb80fb803202662458e1c80cb006470e86f11a9201d4169823f04b601943138d77008603ec09281311c56109471e8799013238d207dc04101f638ac60e8e3c81f71bc46a486271aee010c03280191c3a12240a58e430c9643dc3ba8edf0f16168c72082a308da03ec05687a48c4f019431780191c3a0a948b08129015e1d9c3138e7908a243dc39946f19c7a1bc4707862f00be104416047338e3a390a378c05f0032387471e86470de243dc8278e430e6312746cb46f180661dd473c8edf0de2449c3c583f10e4f35dc2388e408e3b122471546e18912390a328c1391fa1006671e8f011c7a1944169823f04b60fc420283fd07ee10046a48e2b1c1e38d4370801900921e64893806f0ece365c73c8726803338f4169823f04b635dc78083f1080a0fdc2008d491c1e38d4370804308d21e6400c921b225a16cc1c8850b1cd11bc631187d90cc91bb68278d968dc7422461046e18ca2052c0a38d771b2e0a9401c87270eea3b7c3e38e3c83eb42dc71e406980ea0b4c11f825b084238f4055862305820a2c0fa80691b791b4e32082390272105c576910b0cca387402e87e11b7a1d04265808f1b4e07640f390ab0d7f14ec71a45f58c82102482687db1d7618842fa8b91000200d46ed8d4904f20b046f446af9b4e066c3ed46a98996369a351c1e703c2369c2658dbc8d3f13940bd462985be3a521e9c3d307aa119422e85010b51160e2d485350bae160a229c50b119d0c06009800f03a50bb622986290486330c5ee40ed85da03b20cec20f033a0c02308c61122e91a661bc8b44863f0d4418f45f98b6217e21b0c38706c113d620484f48d2b017c497434185ee0d022a3c0130a8d) (ReplayFast.packedGroup 6 0x7ac0f08e031b7a05845bf833700563b441619200805b00a420e8e2b083e38d41f88031005a37d403381eb03c200dc701402d806200b42898e470052107c71a827504f6376c701803303a900b6014841d1c56107c71a83f1006200b4701827b1bea019c0f080379b7a2dfc19b849922a639d2016c029083a38ac20f8e3504720fc40188053182a07ac0338df504ea376c311803322be391c411802d1c820e8c3348d770fb61f8476f8741048a1e841858dbd02c230f2016c63704e63b9c23084990d8500a6018805320b6391c014802d1a9200dc6ed803321fa3b7c3ed8055233e39041fd8e430cd2101420b871d1c39015601b8ddb005200c482d8e47005a352401990fd1dbe1f6c3b687fb061e13c42858103083238d201bc03120b600a41a3910f0a161c32016c02d006e00e613c8dda806f00dc71a802d005200c482d8e470c3e305460b830f00aa13c428780390eda3b7c3fd87db1012040c70e8413178238aa01cc03120b6391c18790fd048200e46bb827d08e207d46fa40558062416c7238029061e00b430f8053233e390402a8241054e09f46fa40558062014c8cf8e411b0a112401b8e35005a416c723876b1dbe1eac3ed880907f63874721827d093a12246fa8d971c56104c3974037805a00c482d8e470052187c029850b04fa3614887919f1bea11246ed8e41054e0c3c120876b1dbe1fa43ed86810bee198a016c03120b6391c30f8de900ca142c8878ddb005a4a2c3cd8dbd1a9207bc02a402d80620194285910f1bb637a4014905b1c8e00dc6a484050066387487e802d0ece3bac6de40379bd200c4032850b03f201546de8f8b0eea3b7c01b405580a60f54302816100e201640154037806201940fc8de90a16443c6ed80191bea014c8cf8e411b0a00a482d8e47048600dc6bb80ab08d20152032c029068e00c482d870c806f0a0c0a48ddb1aee00e487e40298062416c723861f1c0600a46ed910f0a160a1413b8e351a9216246f440299c0600c482d8e470c3e014c01480371bd209ec13f8df51a9200cc032850b1b0a467c2248e410f160a9c3b58edf0fd21f6c34085f70cc9019613f8d49006609ec6fa80290062305460b8e3500ca36f402e81e122a21da439340658472014c0b08b7f03e201f419b81d30056172402c84470a0901660298d85007b17cc08040379c0600a4018905b1c8e187c00c8df5050e1b046a440298062305460b80371bd200646fa82871a92106420284171c6a387471581fb0a1600a46c2816508ba11942c140378062305460b827f1a92106420284171c6a3874715850b20c22d8c298848b0912221c6c2402980a6142c0148d8503420c6c2348465044d00c60368e1d00b201946de80d5007a380c0188df51c7a369c01b8e4722562e5c04c8d48806f01640368e1d007a380c01b8e3d1b4e3e8c2848d49221e10141298fe11bb501660368e1d007a380c01b8e3d1b4e0fc42168d4900c20162032c06501ab00dc71e86230c3e376c0a08e4680cb01b470e803d1c0600dc71e8da701aa376c76e876f0e8201947238fa31a9210141294065807a380c71e8da701aa376c76e8edf0fb601b470e8065006e00c46fa912b20ea35241fe80491e0a053c71540d580da387401e8e03006237d471e8da722560a0c6a4406d80ca00dc0188df51c7a305460b841f01aa376c13a910f1bd2142428385011c8e187c7fd806c81ab019401e8e031c7a430c6d3409984fa37a2032c03d1c0600dc0188df51c7a369c32286471c3a37a420f827516de2d8c13e8ddb1b7a14846a48edd00ba076c0af80e4807b00c46fa8e3d018e00c46fa80af1b4e01946ed81230286352402f803d009e35dc06a8e47069a1d9c3b7874101ea40547158d97210e026206ac703006d00f60328ddb1c7a048c0a18d4900be00dc01e8d7701aa391c31b850907aa10a4715869301e9035602f8da7006e0d343b3876f0e8203d4715842901aa03ea01ec0651bb638f409181431a92188c6d3803d1c8e1ff41a6403d9c7a369c01e80370c6e14241eb83d508d2107c7158e1d00d202e46cb414380620a1c6fa412380ca376c0188df502460a1c6a4412387e238f402f8405082e387471580d5009e35dc91580371b4e0d341218e470672390206ac037006237d460a8c1719da390406a82a3055635dc4058469029a17f4896921b08be141c29a83ee81ab38f46d3803d24561f1a032c031050237d202ac0751c560ff470e4037806237d40328e0300aa38f40188df500ca380c0638e35006e352420c8da70c46035480d8de881ab00c46fa806501a709ec70140c78c8e02be13d8de880cb38f471a8da700ca07a46ed40659c7a38d401b8d49083200c46fa8da704ea37a483c848080b3405c12940558502376a01bce35006e376c02a80311bea38f46d3827d050e37a48648e0280ab00c46fa8e3d1b4e10042098e1d1c56034c2448e411c860a1c70183b31db900de01882831be900c60328e1d006201646ed8055006e365c71e8da7018e10b47d18e4701aa38ac1fe80ae81ab051c14282791e0a380c6f48b971b7902be71e8031018e3e8c723861f00ca387432286650fb200c402c8ddb00ca02bc70e40c78062019470e80591bb638f471a84010cd21f64057c279210e37a2032c03100b2376c01b8d97182a305c032849b09520a143864065982e18ec60a854d0842)) (q (ReplayFast.packedGroup 6 0x39e40488e1d010201a46fa8061091209ec01640698fc21d040488e1d005201a470740a19c7a00a470780551a921f6c75d87e10e82024470e9047202a019c71540918052383c02a8d49255638f2040c0551a9238f40148e0f0122020404cd2ab1c39024683c8e3c810302047158e030052383c02a8d49006a38f431087b50e96365c6de849d1c86190433387b70fb635dc75d80911c6a44ec3f38da71bd208e4265409180aa352471e80291c1e14ec0628b630c1a37a426582a9010707946d340819c0600a470780551a9238f404087d90fc2103c73c8e1d0e821d2c6de84890916365c02d82bd005a07ac35f8b62810300a47078e3d0c423dd4036c66700ca3872034c0551a9200d422a80678916365a032ce3d0c821b82030c05f015d01660638e3c80ab38f402a8e1d0c8a00c46f480291c1e09e413f8ddb1c06016406790c70d5d01666de806b1c7a00a45f78e0e80ab015401b8df5006237a45b18e3d182a305c13c827f1bb6380c02c8d7700c238ac0328e43092614d483e80291c1e010471e86211d763b7c4078edd048a13c46d3830b03f2087c0d140659c7a00a47078641200e42dc3ee8d970f0604c416b4061806e37d40188de904f2376c02c8d7704fe380c02a80731c7a00a470784890296390c7f69007091a369a02cce3d0052383c88a80a10e65015671a80291c1e00c46f482791bb609fc70190d11b4e38f401b8df520c22d8c02a819b20f901560148e0f1c6a09e46ed827f1c06456c7238e3d008218847d4854909d201443ed8edf0f160914720830b24c501463348e3c806f0264018ce3d0052383c3108031006d00ce71e80291c1e18843714031806600c46cb40338052383c8478e3c806338f432380291c1e127472190070fb239e412f402f8052383c1da8b9b089e11446d38e410c9e35da016cde921ee390a014ce3d0066376c0168d49005210ac715842d1c6a0fc40178e1d0c8a00c402887d91e16402c31c8dbd1b2e01a46f4823904fa132c6fa8ad31aed01460198ddb0c4600a41f8802f1eea3872019c029005a352401880331c8e144c4118acb064e1d8c05481a2806700a41f8802f1c3a19140168d49085a38d40198dbd0592402a019c02d1a9200cc01ec2791bd100ce0168d49005200c40b081ef0066391c30f83f1005e00de7b38e1c8067144c76c402f805a352421080291c7900b671e803100520fc40178de9005a387432280371046391c01984291c6a00f46ed8867101207ac0f087d91c0636f4785807d066e054477a403d806e00a401984291c6a00bc6f4802d1c3a19141f8803d04ee449403e8e0309e2078c6de4033806e00bc6f4802d0052020c0188e2b086e00cc28591251bb500de0178de9005a387401483f10106014471580331bb600f413b807900fa380c6cb812f1b7a18e478d8f26806700bc6f4802d1c3a191401980b91b2e01e401b879d1be9014601483f1006210a423484671c6a35dc72080511bb60e8c0ec81e100c236f2028c46508d200a421483bb005e37a4041803100a600f413b801b00fa081c74181a0805f00a41f880310c8e00bc02a873d0e763b7c785805907760194214841d08d2119c71a8e1d1aee390480582431b7a01446ed40658052016422480550e7e1eac01783f11c5601946ed82810d9e37d2032c0550e821f84323802907e242d202cc0550e821f8401483f10062208c1a48e4680ab017c01483f1010600c402a8ddb0066024404681d900b210a420e8e351c3a07846de806110460974723406182c2014c1dd846908ca3a0c08040599c5601a40974055805e00a41f880310c760c741408df50d2a35dc02a83bb08d2311471581d922b1015611b8031005e0c744478e410c3a00a41f882811bea315c6cb84cb1b7a30e43ec8f0b0c8e44942858e350d46402c0a2402f8c8e00a41f880311c0601543cd8df51bb608dc02c802f1aee0abc5af8acb1c8e187c83a928b0fb236f478584cb00c211a40a6912516ee03f2030c3f1010604bc79e808f1c3a07ac20f8e3480b3191c01483f100621cec3a08e790fc23e2c83a8dbd1c8e05844118acb0ec60cc2017c02f00be0fc407a87e700c90156701808305a601546bb8291005e00a41f8802d1c3a01848a88ddb007a01e403e8d971b7a077c09b405580b20154016c0810059016616980830521015670e8e0300ce00f403c807d1b2e36f409681df00aa016471a406785a60cba032ce2b085238d201ec0371bea00b470e8645047200a41f882771c0600f46bb802f02663c7201ece1d0c8a020c01483f1007a36f40ef80591c6a10dc23481e309e2449202cc64500520fc4018842908a638ac7208b25082900f6018805302c2132c0158d97025a015471a850b03e600f489240559c3a1914041802907e200c42a881eb086e023c234874110461f8483a8e46806f00b470e8645047200a41f88031182a015472182c504f609d47018ddb006e00cc71a84291c5602e46cb8059024a04d46bb84cb1e9d0166019922880ab00b470e80551c6a00dc069405580c200a4018850b085238ac61689b50c3a35dc4678e40806f07ac43382751bb500b611c802907e200c420f841d1c6a38ac0168e430c8200dc6fa82751bb600cc85a87e10e821ed46cb827b1c0607ac3d08bb11b7a132c6bb403780521074715802d083e38d432e83f105a6019c11c803100a6) (ReplayFast.packedGroup 6 0x391471f861f0c82198c3ed87d91dbe1fb489386911bba19b431a813c80071a6c171802905a2099c7b480270dde1bac1178003206e0c64260837d000e00c427185650b8e082c2d98f851ce63b3493d403185c61a6c00186b50e423da401386eb06320df4373813d206e1324260802905a2099c2e392150aca00c431d83cd052602ac90081bd181e00aa018c6ef0c7a09e412580fd14b62472001c69b05c600a42e38f69004e1bac37384e30aca19ec00180310d561c4436c837d04d211142d48eff0a22391471b8e3f1b524284708403189c6140c905831280530b8c7b480270dd61b9c34d84e30aca171c014924f0e221b6435d867b04c60df436e82690916121400185a9231a16cc0b38fcf073a0e4a014c11f02320b8c7b480270dd61b9c2b286f3005a00a424284450b2240dc319813c805b16cc0cc8e728053009c379811f02320b8c7b486ef0dd61b9c11785650b8e00a481b83190982122c09e918d005a3e3c04e83a8805b047c08c81131ed20bac00481b30a3602ac31d82928053009c3798721023e046408982e31ed21bbc37586e70d3615942e3867b04c60cf4355800321d612840038543005a04f40188393005100c6199849505d500b67b486330c6a146c14981bd1fd500a614e8fcf00520ccc1d340298612058c00990450a35009e171822f09c615942e38fa90a8a3e1c1f680270e2a17fc18c86850d06111414e867b2376000c2d485b300521c3c3868ef90e4248ec1c982650d8a0e12014c5b301fa13c41b2836f06b23e3c766904504b2146c3808606804f08bc2e385651f52138c2a283ed004e0fac1be80290e1a3d0c1b783591d9d009e171869b004e00547b483210c5500a627185c70aca15141f583ed1f523e1c171822f06fa04f4386870706de0dac1ac871f1f1e3b340e68e730a363fdc46a80210b6618cc31d91bb01f240dc15d80ab095a122c52d89290b7a44342e9401d8d7619cc35e401982360454015837916a500361718291008e0a2a000ce3d0052383c00084091c560fdc70e80650c421f8c71e80291c1e00042088d49081238ac1fb8e1d001a376c244840d1c6a006429d8dbd0c3200f200cce3d0052383c00084091c560fdc70e83f116c637a424586ec801b0074701800107e200a47078e3d081238ac1fb8e1d00ca103471a84111a920e8460a8c170466010401681f703f236f46d3815f1dba0c343b3876d1cf21d4c874803f1bd2084c5b1827d0916120c6fa8d970a6a00640318d77001a010c0a5846b015a03e2016c01d1c0600041f880291c1e38f42048e2b07ee387403284111a9201d42068e35045a35dc00c8df504fa053c6f48fed0156369c0098edd0ece39e48748dbd0a76122c7e240199c7a00a47078001081238ac1fb8e1d0c42006200ece3d0052383c00084111a92102471583f71c3a01d42068e3507e218840fe8287045a37d46bb82851bb6006687682a50ed61e0c3fb8066800338f483c80371c0600a4000802d006610cc71580311bea383c6a480351c7a18843da874b1b2e36f400e805f1bd208e400c82751c86376c32085f508a219946bb87db09963b7c76e8da6803b00b40148001006610cc21c8d49006e380c7078e3d0e9636f429d80351c561ed46cb808d01ea07640f28d77003a1aa201bc029000200cc71580311bea383c6a480351c7a016403080370fb61f8475d87410fa21b94823808b089239046bb804b025d00de01480311bea0164707904d1c7900ce0008d490052383c71e862100661cec3a08f0b0fc209b40364033800235240168e3d0052383c019842309160f8c1f38e351b2e016c61a82bd1b4e07640f090431b7900ce0148e0f0002352404c8e3c806300a470780011a9200d471e80510fb21f84785874108aa365c01884910916390c70e864117ad00c60008d490052383c01a80510fc21d0422a8d970fb63aec0188de9047200b471e86211c5610cc09c9047093a022c0478d771c8601743698dbd1c06132c041402f889a386200cc05b0e6100060168e3d0052383c0178de9000238ac2178e35228600b40008e2b084a387401790891bd100060008e41006e37d40178de90032376c02382371c7a191c0148e0f104200cc60e8d771c3a365c09f80b3111e0ad403a8f991ee211d41fa40019c7a00bc6f48647005a00a470786210cca1f6c3ec8ebb210e38742128e2b212a0004160402f806e37d40168e3d0052383c01786451c3a109471580551c82113c0d3803880ab38f4016802f0c8a38742138e350c82390c0148e0f0ce619a43ed8ebb1dbe09e46ed80411722168c7d584490546483c723402f80aa00b40148e0f1c7a188433290f10fb2112478580691c56113c4108e411aee00bc2138e1d0c72365c85b8f99056a376a017c0291c1e38f402a86210cca01a471588211aee43c43ed8ebb1dbe11240168e350ca62e6c7238da7005e376c05485a30546010c81680a7058d01a60148e0f1c7a18843ed8ebb076e13c43ec8f0b005a10bc2128e351c3a194c5cd900b1c8e369c6de81ef0336058476c8dda80ab00a47078041007100b671e86690122387404080291c1e01546a480351c7a18843ed87e11d761d043e88449014235dc0168e2b212a1ed47208d97093a390c320804b1bea185c3698de8809700a47078e3d0c42018419f813b057a376c02584771b4d00b602a8d490fb2)))) (q (q (q (ReplayFast.packedGroup 6 0x16cc2b2813500f639a2120c24100c106f60c281bc82c7097c08fc1b906de047c836414f8982058a00dc01b07dd014679185f900a206b40a740ef81de00aa0c3c4e7030d0926363816909dd06be1a890dc812b099c04a8aa681730dbc124402f852a0e4412f802f0362022c05c85991ce900be0d7817f005d09a633d8fd88107020c8d6803684c70dbc6ff42618326080a12fc3910675097637f820884a3026425c83bf013e10e2041c03704a21a3c041425b85b63a6a041c25101063f2c51440839586094401b81ff1576020c51442598b36174a041c09b0f961d7c73788db1c52279452983910106089454891a7157d09461288a7484a71d7c6054251a3a600da121c57b027505262e5925f0013002473a40e5871a083417e81b723f63ed40728148844703dc12842078e263bea0fdc00d0031031e14b80c6806f08e401b8993048607ec39282e7044507ee1218037132608e44cd81fb128a135c4c089570b8a45bc0b08206848700dc4b9420792ce1c6c4ce4037848600dc103422389a240d20bdc50102f508461788222806f08e4108803684a32bf48cf8ed4806f08e401b825105ce092e262824a84a329fc0ff80cb141e1c942e283610bde45ac07e81a304a2359201cc039051109460b98175153900de11c8037040226c201bc4c5062a00da125c69b086900de4fa89f30e4a07fc1b085ef006e27440d189bf01fa27b40bb80cd0962359a103c243040e08e2122c2ef0d79081e514824509a216b44f285c5041a1764103857d0aa22afc0038b5502ea1d843b287bb102e1c6433d843f237e16a41d785f0848b27940ff8abb11b61d9440b87170d9a032c27b867b1a76294c18a8abf1d4a31dc5484243a38208e209cc3bb0aee04e2099c3910265045616f863081f30b7c14a8391041a312466590a500ce0b3c2c0811b022a03e47444241888e44da07cc59301f108e61208239045e29d2120c24315060904121c22f047109064b992450a3a07fc26b85bd048212b425984b5139228f47a28d010faa1b3433d85510aba29fc53d8c85150109062de81ff0ba61f2c3af89c91cae45d4523423f8e420bc48be4239a38a28a211bcea30f9508ce17e8b5684471a2c74f421f80da0132020d1031d0e461c06e80b9008108761a987de842f0d9c7d942118e462e02103c5730bc908062d684bb164107fe493851d03fe241c47c90af122507fe47c88e91a7624c47e5891283fb1c8475f41fb8e4a0e6a0c3c1871d8d07e616d835c83ef091c8dc41f58ac612e409d41f38dba477a0f8c6eb0dce01520f7c67b0bcd07ae14d80c68383159c02fc5b100bd05361f1843f0972438208fc17f014102062e481c1226901ee10e9135023e020403d814c81f70db407d809883d3138c1ef843f1d8e047c75641e787da078e06f80f1005504f6266813c83c30f9402e40b3816608047f180430055075692e843103a70ef40564009822e00220e6c803087e12f438980070bf201742b183bb07d1070608f8e18837b440c04641b5837215bc0c68524830b13ac0e0818520c906c6045822a8217042c8fa41a7871647220d0c17b09ce0232081c38b0205067603a8b090a99066e2d78f8083334a0c2d4405f887e3d642718211041e017c0dd83ed2319017e02f802b0792145a0c0c0070b5105f670481271a89059e1e883cf001e2c2209dc3bb02761b3464285910cf61ffc756416387c60484672904109d213ac36480ad078a02320b0c7250bdd057e2e285af0bd5029e05386a082a30294100414f8886017a0a6c5c92319052e125829282930bf41a8919100ca4372026c29506e20c0c15c8629009a00aa0a3c09b028b3ae446d4143a2421b740368c76804f00542d9820b07c60fb40038f59088a111c013414189763fd209ec3bb0af216c40c7862d20c6139c06f8097087104ee2d88f650e2e05b440a873920c504e62668438807f15748d38677102a16143c68602807300e401f413785b2352a004c5cb087e16d40468e8f06ee38640048e68826b0e441134033806604d449f8179133104d60b9817713d500ce4e6897b02ea2a52013c033004d00660198018826700cc2b8413180660672097c0330d31048e0198658823f00cc26540978066025a08cc033091d040e0198560820300cc0be40e78066039a004c033001103ee019840281f300cc1fa40f580660a62072c0330755035601983a881a700cc1cb40cf80660df2063c03306f102e601981b4815f00cc18f40ad80660c42050c03305fd026601982f4812300cc33e408f80660baa046c0330599022e01982c2810700cc159408180660ab2036c03304c501a6019826080cf00cc12840658066085a031c0331639018601981fe80bf00cc0de405d806606c202dc03303310166019818080ab00cc09e402b806600aa028c5f90b3e3b1a025c2230083163470c403380820d0401982392266222a020c34110c500fe41c8d6a807b12fc075908280730a2441c87a8806f15f42f640358b8215a42f2403385ee0b8c4454031819235e2016cf2f0b5100a62e284d10729009e1be802c802b138c2b285c707d6389a001c69b05c6009c00186fb06de1aec26084c9006200a411b801504720a32018c26724c900a6171869b004e000c37b8029005a0464900402985c61a6c01380030df61ad437386eb04c61aec26484bd0dee03f46bc8df71c92) (ReplayFast.packedGroup 6 0xfc546404785160a4402380aa80170a54005414f9cde053a0bec04907ad053e8ca8252825b0c3c408400b84de04b40058384825b0c14138821e825309bc40e411d9e9a03ba07ac5c70381033e0ef8d2c816f01e40378290804f091c7708e92802b005439082f1004e0e7205ac9710ab625b2047d19f1de501ae13781cb0a3d00ce2d290eb000d009e1b5801581ea00cc035801500660d940be4015811e02dc0198027032a085c8908014804f00cc05b8027016a008c890856f032e0124067819f037606e42fe811c819f15bc1b381290a5902de01980cf016d04863018eb916a902de05b80f580661a2c89081bb0db631da05bc027006603d42b685c7016a13041f1814f0862012417780b681eb00cc0aa912100d604b2047c033004e3124890806705be0a542e685c7000602d40dd80f50b6e433403586eb07d6099c78f84ab0532023a035d1210aca15bc2b6812102c618fc34b86eb07d6197c0e98e111c7e387c31083f70cc23eb403541d38dfe1c1405a827904fa01cc77090cd015506ee2e380f5015a0fac02f417d837644840be870e83771b6c388419f8d1609d41b385c700f612f421f8197221e0f5473e8255112a2c020bec6eb01e904a60a7817d029e04a20cbd121071a171c0b1827b0d2e0fac71381b903763ddc30786ab0d623b0a096c3651f3e04b4296826b02c5053e1f180b502871304818822c825b0c2c1b282471f3e14b46eb8ec11c5e38246148e14823b448408e816307960282090c3cf0c6e196a08ec27b01e9005600a80f4819f00540a140b18aca49842b286eb019d02a61e480f308f5017e21f84bd094100ce2e3803300be138c05485b10d1612f403d88dd237e001c60c84628153017c00180270162090202fc033004e017c25e807b1c5a02a408e829f0ade20dc71b40a9896a048202fc05f11e2009c02f8033029e01842b78e370ab6074c1f184c1015210da02fc02703aa00cc02f807b097a009c857812d0ade048425a8e610ab629ca096c1a31c5a0a946d4407b8ada04b202fd0af00f600cc013811d0ade06e402f8027032d04760d181051b51017e1f184c10a5e484c8a784eb013e0232019c5c7004e00cc2718565002a0474120843f0b621a2c25e812d22c6001c1e483c700be0a640cf80f50daa3fda120c8f104821f2c3af929a8483026c512417d800615942e383e3098209b492e8431078202b208ec033000602c627185652412299a019c02700660474058817d03ab24544928ea511c105f62b7812d097a048425a8e210ab6289a096c4bd0b8e0f8c0ea814c8163009c08e80330252065c00385cd0b6e15bc2e385bd188204842e987cf0f4e053c2ad8c031c421ac435586a51be238c47178e330cde05f43208e150906122c2d48d9109be1a4409690a90fea106c05883b10749053e55c814713c504a62b785c707c613048a78431013e02dc16f86a704d9047601981290ade06e408e83ed029e1bbc118d0af14cd053e34581b90ade2f34146827701e62372090cab313be3a94546411d897a1a2c2e38f7f2042048408e81170d4e13ac924802a825300cc2b781b9029e009c094819683a72ac40a389de832f0a7c48a8197124904a6857807a806700cc030ca13144e00fc4a7403382521be42b685c700661a2c25e81d31efe408408e81170d4e492403091410055074e2e3853b1c3100ce01385cd23fa001c2e385b703a600cc70c820d0b8e14cc2428e74806700cc1208e131c4608c41fb83d11c0d090625a84af123d08c67098e2307ee101470380491a8500ce0d1829f006631046d041d3841a171c29d8531048208c2094c5c7004e04a41f184c124ba453c2188049045a0bbc05b81d3029902de89283d70d1240dc15d8f47016d08b626083e30b8e053c03081170f6104a6013829d025212f40aa82a68253009c14e81550346368c15380330d6237c4717817d1c2a0fb42458d910f2204a41168d7082fb0fdc202817c838f02840e38276854f068c6d18e21054b12d4019429f91c624b4752891684ef023413b4299841e4662035c5211e1e0f74326806b05310a760d18649020a368a13bc27701c200aa05bc0b70945041608288e711a605cc48d426d89820f8c1364299800214f46df4027804e23c48fe802712390a261448bc8851b163c86d4289a3363df212ac2551dc20afa13bc2770055016e221805a850b001486a427f9abe13d43de8e5284f70fac375854a807f05dc01f40cf89c6033c0f883c70e5909de0b5905884cf16846c1800684833fec2a741bd87c6453a0d9c1bb0365065e2ad853681df0374077416380da39ac07a40c380ea496a03dca5f14e609dc538402782c601ec3b18a2501361f2c73787ad0966082c06184e30b66159409a80bf0e2e1b3428a83af08b210ec2e38027002a3d6492e80f50782001a061c763144a12cc4a78a2704f6157450980c30ada130471040c38ec628940cb8a23076238447038e090dfe030a03dc07b23fa06f48818a84837b01ec13f85c9030a06f40508267048109fe8fe8a8484cf44240b5407b8ec601ec13387cb1cde47f48d38aa484cf16f404d85d1157215744c741638ec60e44112826702c6284c13dca27144a09de8d38eb7013509d627185b1070109ce2578db8836706cc0154267a206099a136cf7703763392133c18d0046461c06e802b037615bc292407b8722)) (q (ReplayFast.packedGroup 6 0x34636884fa804f091c74980270d0e05c2065c065049625aa063c569098d02de6f786bc80cb2654911897480ab00647da8cf50dae019485980548157256c9208964810b24f44c8817912f101ae03580cd019624d2035c8c101a2231202cc059139e05dc4f8405982e605d454c400b80b2002c035851d154501ae035800d034e29c2035c1a71449016603585390f9639bc3af80590016021426b89e10e2e2a8c366815900320dcc5288e571246476c538408580d614e43e5875f00b2002c04280ab13b200344e240aba2ea2a240a79123053e395c0e04085854a2782035c00b003a2aec00e800b13e616f4035917509ae2a6a035c7210ebe1d943e588170ba2157c563808305f601868ca81ba80b301640058539135a1f2c3af81fd144a0e1c0ac8a1e80b300740058a32809b1d743b087bb0541011636891e880330e34106835105fa468490e832b1f6a33d412a8065018e4372005c01d00d603a40418045001616f402684b30ab205f404d87cb1cde08b4006c35905c6099400680191a9607ac55e404d8966065a022c00b003a01ac07480830b7a15642e887cb1cde2d3201cc90124222382005c06b01d205140058039143603e4533403980160d4417e837f219e33d41eb82fd06a23e7c5cf826b0dae058a005c061046201841c8820b00720a5416f800b040e1a240368067218900e600e8083009a0184099809b0f9a02142598391003a020c2ac85cb1cea38648848117035606fc02c80ef044205b43e0804503da021c05584c11c5a1d3c356803880c3286c03085b3026a04741ac82ef016e04dc503404d91e2013448a80f91215013647881f102662492005c2df052a0e44105862905720eb406e800b070a0b2c08d804c828b007403580e9010616f40a285590ba21f2c0e1814713aa051c1ac82ef13860a5413281fb1a95070e3af88e1123a45d448a81af871a05661a88232828b26a40a388f081ff1c846bc40e98a3a01ac92280e90ab216f42e887cb1cde03fc25987351c52236207fc06b01d216f42ac924501fe05140d780e9248a05640cfc2e714a905662de855901fe16f48c0827c828b16f42ac81450ba103fe2e887cb0ebe09ec8c080ff10822362074c01d010501ae035801d0bf62c5c2de8a290ab217443e58e6f050a132417980e907222dec0ab8221033e0182035c01d00d6056410f85bd13ca26a42ac85d10f9639bc8578e29137105662fd8159042e070c29c87cb0ebe072c603835105fa0ba47658b56842f42bc0acc159038614e43e5875f2521070e69d8a5282b30ba4514826d0a7101ae00e806b162e05620d7c259136d05664d485bd136215642e887cb1cde269c7149123134101ae00e8b1700d5053e17d8a5480d7283c29c87cb0ebe45d4908806b142227f411f8a1a80d71d7c908814f13fe01ac10b414f85f61c84891834b02b101ae1798351029d00c6377820b071e0d4408c82fd224206bc0358fcf00aa070c057919104ae00ac195829b04a9007613c8031003a08bc51242a5a2ea2a3a151c2e9206d09e63908278853f23948ba891883fb26b48ba8a16838307044de4031803a08bc01840ff91b245d447e403181fe253c00e80ff0b7a00c400a88c312920b9c259875103fa24ca13cc27900390a362598258843f1c8410f427985ce3d4210ec2e1043903fe07f801d04f213e425985bd0006180c47b427984f203fc00a801d0f9639bc34e82859c5227fa13cc0ff002a09e427c84b311ae34ec475427981fe005407e87cb0ebe0a3494a872104f1087e174869b09921aea07fc21f006200742de80ff050a173a10fc031043e007417487cb1cde38a44ff839101d2465474a40ff803a12bc07f8a22850b1574142429d800a002a10fc031043e0a364ff8d3b1351087e00e82dd006209b42de85d10c06157c089869b0006087c51742858006289a136c7cb0ebe26a47dc821682fb46044ff4031803a1a740184159a2ea48444fd40ff82261a6c10f40318e4200748c782e502261a6c264920102ae056402180fe803b00744b7817d0062171c505810314fa135c01f8a60806305f4390801d04da005451c890f01fa00c44e241c1a2ea290a00ec01d038212cc257890d028623b200ec17d05f60a1415181c1095e12b458b872114120f8c2b681bb003a49f2142c1c1096609b400a88fa838305f413680150382026c3e58e6f1c52171c390827d13f2040c26b8e2d147628d426080b50a6d09f60a389b284f309e46bc427ba30223fa13cc0cd252509de44786b684db17ec0be42679296157c50440938126056205ac0b50abe157453c41e98ac607a208ec39102390956191828484a70dbc759409585c6025205cc2ef0171092e171824a84231c8410842418e261a7a014c5ad005107c62aa833483a70054041419d8842067209bc295026d05f653881d302fa12bc537417d87c60fc40e984ad0a4225ac2b6914f03e210c40be861b0482157453942419c2a344c1ed8e2e82870f8c0a141f189c6171c1f184c11f0e497421883c103e202b473241d383a6281a116ce291491087e2618fde842f26a48ba8a12838323ec0e0890e83a729c40e980151216065e51b819703ab0964714867f0b0e116a0e9c1110392299a0e5d21122ea28fa0e0c5bd04b1053e1c6814e8377136c35e419f821204340694197946e033453841438ada050c8a740ab9566) (ReplayFast.packedGroup 6 0x38c33c4051809604640508051018212b425a91d30486293a060c0510b7604642e987cb1cde1d7c3e480a1009616c4224857b0436030438c871709fe189426f80ee80a3028408c80e30096083406f84ad096a01444dd40df809626e42bd836d0e42037c069c0d3137502868e980a081bf15ec12840d38b76155c38880d30b9d028608c80a1022212b4025820d1e8a090c06f4111896a12b4071804b041a277c028c5cb087e09040a784a103c20142059cfcb0081028602581190b761d442e987cb1cde275438b81b70d9a044405980a0823b038c8e989008233474c071804b023212b4470857b02762484033860a823316ec2e987cb0ebe39bc470891d04321c5c73f816d0d9a165c2bd8ff681bf1b3400380b30b96053c0c440518af2014206dc14714a102f60d88183040502ce0c983c90f0d02be1b780d4809702bc02580bd045e16f451d828d14f902be11780db00972c5c11780df010602bc8fc81b90ade047c009818b0166012a06fc09d008102f60a480af817a02bc06f911b028e29342de87510faa12d42a88aaf04a22aaa06fc22f015e036e58b8910817b02bc11789c6815f47dc1178041162e025604a8536813b1b2c40240958aa6020a011c30b00460152033c0f50f95008e04480230256093c2bd86dd06ce0654117809d012a094c101834f02a63fdc0eb84e500cd008e1178089017a06341b380af00461e4c4fe85bd01b617442a880a30e51036e3e58e6f1c52287a011c22f011202f48e989ff144e23c40448367031a0e3c04a82e31fb616f41468a250b6a08a406f81e307c2008c3668a2903461c5a057c18d071e082c17e80af065902f6117808901b602f447591c313fd02f608c80bd040a19ec08e411981b608bc0b940bd81b608bc04480bd135e235c2a9855b136203944d540bd81b608bc04480bd11ee470c51340bd9a7602242a9855b02e605dc5188a2d004602f408c41778112470c51480e5011105ce26b88f0823302548dc824d005503be2c586710d0210f43f240db81de135c06d40ef89ae03bc1178125144e154c2ad80830b7a0a34086ca2300f62892077c22f01de135c4d440ef89ae036c2de87d481b708bc4ff40d38d9a4a9201cc03912450226069830b00aa07e404480318062002a069c03101a6036c1bf80ef0016254c4a48d3b1265036e018800b01de2532069c4d7006200742e6801f006203bc2de800b0ba21f2c73780da80d3255c2ab895080cf019c17e8351023201a402e82b721f100c601884d7011303bc4a7403189ae00c42ac855d0abe03bc5138a2303e628a2018c4d702e616f42e887cb1cde1c5c36680ef21722ddc1c7820b0b7a17443e487bf061601545138a1b05fa0d44018810d14520a6c069826f236602240d583b882e7135c2de85d10f961d7c077817702e506d634d814c820f069c49f40db92a638a44a440bd8536041c22180db0179069e08983de830b10fc2fc410d85fa3cdc002832a8213156408440af9f9e02ba067c1dd019d04262a98557133103be185822f00a9039e2d8843f021a042407380ef005505de07a89a882e7289c5aa89a882c327d42ae894481eb1d7c737821b21a61c62047c5b5007a03ac04740338b8e00cc1c180f482ab12f48df40e58ade02940de409d8af606541b382751cce0d3a02ac0550082280a02ac04100aa1c841c3808da2ee281202aca070083015407180550082474c52f4041813a02344858a7101ca01040aa40e5921602345388a3701ca05560a389c281cb16f4485808d14e212cc1c78225036a29cc04185532301023604e90bb1216270c2de808d146e0394533408d8ea21f5404684b514e629bc2a9807b14e902361068f450ea21f5436684ad0aa2172c0a781611fc9015658b805509ae24244b4800b0b7a00244e0812114c6023453285590faa29748918a34811b08340d3405594be25ac005890b12d608342e6808d0472156429c8a670f960bf41a887b91cde05541c6805482ab0d4417e85bd041a28dc3ea8717040a270c366867b071e16d41bf8547234205cc539816d09c213f41d7847f02ee078a046c5bd1216083400a8a37097a01ec0e681550faa08144e1867b1ec6061404641a78b9200ca004c5cb07161f0c00441a39d6e20120c8c21b0e3202fc134409d87320d7c04c819106c6027412e41978aa6155c5594189834245520bec55312850206040827882ef49fc8fa40818b6a41a4040822682e71694670417180f605520b1c4b903d2195a0b0c5cb041a04ec3e28007034100ce25e8803029e00ca0acc4b50ea1055e33d820482a712540c481691fed053e34b843f048202b402e83c722c50516267813a826f1f2c30541358abe1752046c5b50b9210fc04688dd03ce128a099c4d501d6055a097c4db242d037625f91a301ba054a08ec4c90545046e174869b0c29045e17c86bc82230c0c0c1919682171354085822b02ae06fc07340f9821e07242e58b45087e12fc25381c5037e3dfc073904b064a3bcc1df812e81df0f2423c40e385f2028c26480e281d30be40518aa681bb043401540cb852e468a049c71f0ad246a203bc5eb0b72044403b8503209640ba035c10d0125019603280cb02c2032c0358064815717148b7406b849625bc11e917b01fa01ac0558937129619fc2e284d721fe45bc4b486d112e102ae49a89490b8a135c8b781a30155))) (q (q (ReplayFast.packedGroup 6 0x2cc200ec1d3002200342e887cb0ebe45d410c9233020a1f544b2401580120d54019400d805e002400a800d00621a74509400d803a0054005820b001a049401e855901060734020c1250ab2020c00581d902e100f6004801500163f2c00a800d0012002c08a803d040a16f42e887cb1cde1c5c02d867b0b6a00c451184b5097a46fc7108e2d16be142c382812d1ba900f601f800b00123f2c513400d802a00fc0058009001a157c01e80970082016c5114041802a002c00481d90b9a02b400f403d924a016c490400d802a002c102867b007a002448e800d11e10056020801500121a744c240418012087400a8009001a253a017c22f0011007634e8008802b0024019802f002a069450d4015806600241c8820b0a4e1a6c16f8295040e02bc138829d00da0ae2008c0330072074a004c0550082083400881d90016005458b8083039a16f400491750ebe1f2c2e8814301690026008800b00aa083458b8015010607340048041007e271a00ac011001612f400480550b9608342ac80e50b62017a008c055041a00740288b1703a60054008897280a3007400480550b9608340288081011a24dc06684bd0b62023c3908fe50d760304178867b1a022562040c0df00a3007402a85cb041a014406e80a90102051c53840818012270a028c06b1215007600480550082007458b81d3002224dc7528970803b00240718033230a002402a804101320294539400980aa172c1068081001612f42da8009011e0904028400980aa02040058009003a032a040c055003a172c0408971020625aa040c055162e010407380810129039e02a801d12d5039602a80410c220262071c055008224dc052897081bf015458b808d118d0376008896a80bf023c7f28157018101763e5875f22ea00fc4f140519cba017c060805d07ca001c02880f107923bca060d1bf030a0f2406040db807e239a054c4bd0d16023c0c280a922aa03060038050810347dc040408da30a00ca02ac08d0072015c02a894b0b7a03044d191750ebe1f2c30185d1141a15440a28266818302340608a06813f251404ec1cd041e0e0c04f8122811b015447685bd013a252c005803f141a02344d1861103a6283c4fc81f502b22822046ca0707161c84046409d91da015401981d3013a283406d89a3028e282c033803311da015406d89a3028e282c34581d3013a28342ed81851411036e02a803303a602745068b67140d03662de88c311de002c8ba81210c221d7c47b81ff0f9607d42e8855f11e5035e4a786111425035606a89a9035e286a06aca13013a289a069c68b030900560e6801481a305344cc40cd801625bc0a38936819701544b5803f14e5026602a809d138d007604c8032802b007400a8032819300cc4af87d51279030675a805681730224464409984be026202dc4cd02720eec2bb8187086201d40f18ead00b648da038c071039d02be16f8ea6815b044c32140a78d36046c089882a814b154c27080d08147133c053406b80d6028c052803100ae02b475a8a12815b01ac05180a50ab216ec2e887cb1cde1d7c018805709aa284c4d28a1105f61c84090821b0e2e1c648918a190d9a19ec4fd8215105a0aac5af8e4a814b015c05980a380d6156402b85bb0ba21f2c73787190cf600f403585590b7617443e58e6f0e3219ec02b84d5162e02843908116814318444d4406b8bf601ac01c894e812f0ba4087813280d700e402b806b05d2043c085898480d700e44b540578bf600e40058b17129d00e601982f3231600cc2e684c900ae0bcc05181f701d202e41b7814b00d603b458c8039026200ac06a849f015a454c24b85b70dd21b0c183408f897a053a028c5cb00a102061c5808080630764018405781b2032a005c1d90015014610681a0809710a41e94043895a174c3e5875f1cde064427f4033a3a600444ff8011011e00cc02184b311e1010e0ea80cd11e100ce02180330022012c0288a270096023c0088e290cfe204c40a87af0f1a015c0728a228097023c0088023012e0964257804b1445025e2dd8a28811f010c0088a2480af12bc1d882730b0e115a028c18f0ace2f247f3804f01ae0a240d981508087008c0088033008616f447880570892284c2e984b5144604f4513809d00a1015e3e58e6f0b6a284c8d38717144e1b340c7857b027a3df428c851b144628a426f859709ca0f1c50d835b00ae0f64056805e80af155c3e487bf18de14aa028c10d0105010e0198a9306e61e4c0bf925f01d62cd425f91a301ba025c047403380a2004402b8023097a010c1218032813f12fc0734091a34e276a01cc2f90072479202bc0111351014600889a913fe34ec5124033944600cc07a81371451012e052812f16be46e2021ca131d4a289a01cc2772371004600880e323ee020a008c0390096014407191dd243608941b884ed06ee16cc0488011008602ba028c1490073012c028803900ae047425984b514ae172c04c91090022027c05740578072038c02880fd00ae028406484b301fe2a8c7998a708143474c02b80511a76038c4914057807212b4071805101fa012c33c89e9013215e40c9809f07861d3c02b8281041100e68e980a10072014407180db1201028601c89b9009615ec1b6872101f6034a01cd1d30b7602843a8805101c6174c3e5875f007102868e980510b76028414689e08143) (ReplayFast.packedGroup 6 0x4714015401d85de084c1c683651f3e314c0138073017e494c27b867b00a1005601d80cf0079000e001801d004605e401740038006007c00a401793be005c02080171356015c49f91790061015e4ef80171356015c4f681f1015627aa020c0411399015e049801680632a84018805722f6275a02bca69154200c426b8a8700ae292c02d8aa90402287202dc0310e360c545554057a4a22a8202ac5ad087e05ba005c22f0015007e0ba801e80a3091c15c8b0d244e05aa021c04304fe13d41cf404384fe010c20583f31ab9010e6ab83ff1ca901063918360807f16b48df403d807634bc0f28d9880732e8c0ed8bd0806f2e2456c81db1771000e00189f68067000c032403180062ab2017c003133d00ae0018ab68047000c4c1401f80062a7a00ec003128d005e00189ee802b000c4e940118e3e01da006c07507dd002e0018a76801328ac001c009045e000c04480230012096c16f8a1b0006008c83d80088007000c00f821f0011000e004801700163f2c015800d0b7a00440ac8015003a00dc00b800b000600240da8a148023005400e8037001a16f400b8121001600ac0088003148a07d452080670269007600685bd002e002c0158011000615643ea801c802f003401581470b7a004400a8003001217344ad897d1cae0564680875f12f619ec3e5869b030a053400b897e8057000c00680150172002c0048fcb01b10036001800d002a24e400580091f962692008c01f002a000c0e985bb005600c400885510aa6155c05c897f12f6051c021897c80570034001801f0012005449c800b0d1626944e5881f0055007e00a800312f2002c00180091f96284a00ec0b313f500560048033034a002401990af0006284a008c1d30ab200c2001c0150006004400e8057001202b402b8551028a13540538008803b000c00482e900223a9402b8015015a01ac01c85cd133a45d405d8765003e205c39080608023005400180110abe15742ac8057001a00bc00e809d13d900be02b8039001a0024017803c80230054001800d0072015c008801d127e155c04f401d8146015a008c057007200340048943003a00f2001c0150012004401f805100aa016c041800300b6074c75285bd001201748e2804080bb25940ac869b01a1016e75285bd0aa2002429085590aae016c02f804312c2340402e898c80bf00242e689651a02007c02ec67b05ce1c8435c405b8ab214842de85510012016c02190af00d1016e29085cd0212084400f405580a20054008803f1d4a16f4004805503a6020c02d91750ebe1d943e588170ba61c64256867b0b4e017400388030c9101760fa892505ce3d7202dc0090006234a02ac5510a4215640ae88d3008704ec2d883bb0085014601f8011002a0034004805100aa020c03d805b0aba157c00189ea80b7001c2de8551001a24fc2ad84b51286174c2d884e30f9624cc737820d0b921c5c77686cd0882148c0584055801a00242ac8fcb1265014600a8011007e003446085590abe036c041816311c500fe0088009001600fc028814700aa258c680898f0cf61a6c39081a880ab002c4c79123130d0146008803f001600244688d3b118a42bc06c403f801616f400688c112820a3449a893b224624f2008c03300220db402a4011807e01740198009002a00442ab855100a2016c8578a2280a300cc345800905be0044028819680bb00cc00481a50066002401f805d215e051c512405d806600240d28033001242bc478405b8b6200442dd83bb0086090a01fc0150022155c0198009007e016c0d28033001a034c4ef405b8022155c2a98033001a27ac00482df0d1601462669036807f00540198009034a00442ab803f001a277c019800905be003485784c1206e19ec38c88150f1a026c4d6403f8066003400481a511c100f60b0855902f900be0d389ea803b156c08340158012005400e85bd005e17443e5875f22ea00e44a6806b06d2262a017c01d002a003458b89a6803b00542de801d0ba21f2c3af9175043648cc05f8b1700ae00e44aa85b103de081200ec015003a2c5c01783570b7a003401f85d1135e1f2c73787170d9a01ac390870b136100be01c800d001224cc03583691289007600e803d005e005201ec03d001a279201ec03d002a015c00e85b1001203e400680a0807b005401c800d127900762de8015007200742e8402f813a015a00ac015007a01442de802f0ba21f2c3af917500b600c44ae8e571195016e2de85d10f961d7c8ba8984805f00f4006802f134d0146028801116621f2c91a857b04c501460048033034a00344ea4031801200c40e9403d80a200f202ac75b001101460cf8008807b014401e85bd0ba21f2c3af9175001a002446680c903a608bc06b403d80a2003449e803d010647f44d44051802a014400a857b06b6002400689a9036e098405e405180222cc43e5835b0af648d46ff403d801a002411780a0802b002400a85bd0ba21f2c3af803d22ea086c91980bf131200cc102867b07f22a9201ec00d0b7a17443e58e6f002a024200ec00d00ba24f200ac00d001216f42e887cb0ebe00f48ba821b043248cc05f8015020a081472b867b12ca0fe40424015802a00cc00685bd0ba21f2c01e801d00123ccc06a403d801a002429b819f13c500ae106829507120fe41c280f301c20c0c0458129005500c616d8389046e)) (q (ReplayFast.packedGroup 6 0x5e57b81db17a5002e001809500e6021a000c0010016076c04b4005813201ac7748004802b007c0228058801f000c04a80730a19002e005800e8027019c0124011965a2e3401c400d82ce2bdc57a801a801301cc019800780ee001603380030e0a0182001c007011a001c001806b012a01cc04c800d002e2d8c002801100460022002cb8d1f223cbc147800500a90026009806b012a000c006801716c6001c03b8099051e0a4400282b10012024c04f843f00da00840d6875503310026105806b012a000c006801716c60a3c0028073000e027c03680550012223c00a83451299005604a80990dea151c8e6401380d602540068099004d00360068075000e01bc053400d80e6001c001806b012a003402d90d8801b001c03b80031de5001e001806b012a01cc04c803300522d8c0038013002a01ec04080231f3601d400687090c1217f436f802f016207740168d9c805f3fb41938062805b38fc0208e2c8047010c0ef80591a85005604780a0800f01ac01180070029008e011802900d603142fe8f9101323fe404087090dbe02545b18f9e804701ac01480c50ee201ac04a8029009a01cc01a80810d650056035802901323e4479780c50bfa01cc01a8095009a2e3403f8ffb011e029435982ef0155004e01480730066000c0358013002200545dc806900f60274042806b012a0264241804f004605948e6805c802700a4035809500e6026403a8051005a132403d92470186011c1418013006e4a0c027402d805a01ac0478dcd0082373a016c0031b6900a60338003004b01ac017400f806234d2005c03d1b9200ac6e34003801e01ac04a80730132000c025800b004a0234019812700290096034807b013a00941ea83d10c021174016400b800601a403d809d010a003c0358095013238647d3800b08ba00a2005c069090a0242001c08f0016023c039806b0132019402480530146000a032c08f00d6026405183d0801f003c0398b2d00d602648878095006d018e17c828a806f08340e8837506f60ca45dc8b8917ce08d45f9400f841e08340358099221e0254039800f00e2073c03e828e801f01cc596859d0b2a0dec04d806b01322b741a186f9001e018c044803700c9003e0078079014e0f4204dc06b0132443c04a819d1255011e03a8b63008d00d60348b8d013500c669c80351a6d000e019852d0006015a014c5a91f2e00a43844011815e00c4008802b1b85011600f802b008900f601d803d1b9502b66a380351a81025e2948d5a804f132417c802680bf412c35d404b80d201ec04e910500a6142c234845d0096017c30080ad02ca025c277409180f602742d480910c2618041e740ad80a60594741823a813701ec03f809b009e0764056406d80ee055201fc08d007e10fc049807702f614d400d404f8126120c02f401b80da015402783d50c0217f400d84ee813701ec04e8f910906023402f803301363cba048c091013a140402f408786b20c0202fc05f0b5201a404340b19bfa38040208df8815f34dc69980411a7102b60b4848b0a7e3f12055c7710d1a19d4252408b811e022a004c101001100fe01f800880bf017c004402180420022011c0230011015602a80088153057c00440a782820022052c4350011028e5c0800881433e0c004409f9daa002204ec5d70011026e2ba8008813315cc00440978ad6002204ac5690011024e2e18008812316ac004408f8e3e0022046c4bb0011022e2f68008811317ac00440878bd20022042c5e3001102062ef800880f7177400440778b5a0022039c57f0011016e02d807500e5016e00480070bb2016c76a8073027e412c5a44073801216b48f1813f0281016e00484d30b5a0be42e18073028204fc203817b00b501ce00485c300ea0674031817a80db2bf4004406b8afa0022034c0090bc6164c7c1406580ca0022033c4c500110196268803280c33e04004400b833600268e2800b0011017e2f0818080b334fc0208d4680af36846d2802b1a59010e02c8057008601046a840599c9a353c0088e5080af35340158e4e808b010c70540319b96010c6e2401f80ae350a001c01f03b21c7c001401f8062049c02c81d900be041400f80451ac1017e01882f9016d00c60ec84c5000500be018805f1c1600bc70b405f808200d4702405d8d861c22018ce131c0e00c471140218042004c111405ba3c62cf4789815a80af388c0088e06804f0a441498b63004d01467cd8b630689013632a831680231044008404589620042021c40b002101062048010807b1014008403b87fe004201ac3fd002100c61fb8010805f0fcc008402b882e0042014c5410491009e8878016804715cc2ee85d7222d007e0438010803b18cc789401999760c0407b40178866010c008d1c5005600442b991c5004600aa008d1c50056008c2a891c5003a2ad42df8a23003e005c5598011124200ac013898d00522ac45788b550ec201343dd913d008a131401886cd151a35bc00c80fc804f47142bf802a803b471400e8a4f238a00bc0138ab0805f007c69d8016804f471401a802a803b471400f80170056288c2e28ab3000e3a9454691f7131a05d426c8f650cf61b3400e85ad097610fc4f38299038d00768e2801f002e3a9454680110039008e8d491c5004500468e28a23238a00ac26e85c500224714063802a80471c7c015401fa382) (q (ReplayFast.packedGroup 2 0x1c140358099000a000400380ad007600ac70b4007813201ac04a800702cd0006004809900d6000c3828067000a00040518d84800b0a1c00e86bc8003019c035805700ce000c38286fd00d602540398099000a1af417c80830002003c0058359048a02a41e8801900ee40aa000c0170002059c0068011007d) (ReplayFast.packedGroup 1 0x6701160254035800100ce000c3828005002a0a1c03a805e800b004c000c0670006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31554 : (runProg 6 (evenMask 217) (s31554,get4 s31554 0) p31554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h31 h46 h56 h62 h63 h64 h80 h84 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s31554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z613 u80 80),(R Z5212 u15 15),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1826,(R (R Z6320 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2508 113),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4331,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1026 84),(R Z5566 u23 23),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1976,Z6464,Z1976,Z1976⟩,(R Z2757 u56 56)⟩,⟨⟨Z299,(R Z4802 u32 32),Z299,Z299⟩,⟨(R u93 Z1287 93),Z6010,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2164,(R Z6630 u116 116),Z2164,Z2164⟩,(R u124 Z3091 124)⟩,⟨⟨Z488,Z4985,Z488,Z488⟩,⟨(R u93 Z1497 93),Z6156,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2288 124),(R Z7030 u64 64),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3991,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R (R Z5253 u15 15) u27 27),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1848,Z6354,Z1848,Z1848⟩,⟨(R u49 Z2525 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4476 u27 27),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1091,(R (R Z5653 u27 27) u32 32),Z1091,Z1091⟩,⟨(R u103 Z2024 103),Z6508,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u120 Z2869 120)⟩,⟨⟨(R u103 Z346 103),(R Z4849 u32 32),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1349,Z6050,Z1349,Z1349⟩,⟨Z2189,Z6680,Z2189,Z2189⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z507,(R Z5058 u15 15),Z507,Z507⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2323 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z905 u20 20),Z5433,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u109 Z1905 109),Z6390,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z249,Z4733,Z249,Z249⟩,⟨Z1147,(R Z5733 u32 32),Z1147,Z1147⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6552,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u113 Z2921 113)⟩,⟨⟨Z382,Z4912,Z382,Z382⟩,⟨(R Z1408 u95 95),Z6082,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2231,(R (R Z6784 u16 16) u80 80),Z2231,Z2231⟩,Z3357⟩,⟨⟨Z551,(R Z5102 u23 23),Z551,Z551⟩,⟨Z1752,Z6242,Z1752,Z1752⟩,⟨(R u109 Z2409 109),Z7323,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4208 u15 15) u27 27),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5512 u23 23),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1956,(R Z6428 u116 116),Z1956,Z1956⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7802 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z283,(R Z4757 u32 32),Z283,Z283⟩,⟨(R u84 Z1232 84),Z5978,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2084 45),Z6586,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999⟩,⟨⟨(R u65 Z434 65),Z4956,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1452 124),Z6120,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2266 u60 60),(R Z6862 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3454⟩,⟨⟨Z574,(R Z5139 u32 32),Z574,Z574⟩,⟨Z1789,Z6282,Z1789,Z1789⟩,⟨Z2475,(R (R Z7414 u16 16) u80 80),Z2475,Z2475⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z617 u80 80),(R (R Z5225 u15 15) u23 23),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1830,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1830,Z1830⟩,⟨(R u113 Z2512 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4376 u23 23) u27 27),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1036 84),(R Z5589 u27 27),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 Z2009 103),Z6474,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u120 Z2773 120)⟩,⟨⟨(R u103 Z330 103),(R Z4813 u23 23),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1304,Z6018,Z1304,Z1304⟩,⟨Z2176,Z6640,Z2176,Z2176⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨Z495,(R Z4995 u27 27),Z495,Z495⟩,⟨(R u93 Z1528 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2306 45),(R (R Z7070 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4008 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z722,(R (R Z5262 u15 15) u32 32),Z722,Z722⟩,⟨Z1855,Z6362,Z1855,Z1855⟩,⟨(R u49 Z2529 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4536 u32 32),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1111,(R Z5663 u27 27),Z1111,Z1111⟩,⟨(R u103 Z2028 103),Z6520,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u120 Z2876 120)⟩,⟨⟨Z356,(R Z4854 u32 32),Z356,Z356⟩,⟨Z1354,Z6058,Z1354,Z1354⟩,⟨Z2209,(R (R Z6716 u16 16) u80 80),Z2209,Z2209⟩,Z3318⟩,⟨⟨Z511,(R (R Z5062 u15 15) u32 32),Z511,Z511⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6208,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2328 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z921 84),(R (R Z5443 u27 27) u32 32),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1924,Z6402,Z1924,Z1924⟩,⟨(R u49 Z2587 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z261,Z4738,Z261,Z261⟩,⟨Z1193,Z5768,Z1193,Z1193⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6560,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u113 Z2934 113)⟩,⟨⟨Z391,(R Z4922 u15 15),Z391,Z391⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),Z6090,(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,⟨Z2238,(R (R Z6791 u16 16) u80 80),Z2238,Z2238⟩,Z3382⟩,⟨⟨Z557,(R Z5109 u23 23),Z557,Z557⟩,⟨Z1756,Z6254,Z1756,Z1756⟩,⟨(R u109 Z2421 109),(R Z7364 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4216 u15 15),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z969 84),(R (R Z5522 u23 23) u27 27),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1963,Z6436,Z1963,Z1963⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z287,Z4762,Z287,Z287⟩,⟨(R u120 Z1237 120),Z5986,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u109 Z2121 109),Z6596,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z447 65),(R Z4966 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1456 84),Z6132,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 Z2274 124),(R (R Z6934 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3489⟩,⟨⟨Z581,Z5148,Z581,Z581⟩,⟨Z1799,(R (R Z6296 u16 16) u80 80),Z1799,Z1799⟩,⟨(R Z2484 u80 80),(R (R Z7421 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5235 u15 15) u27 27),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1834,(R (R Z6336 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2516 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4384 u23 23),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z5602 u32 32),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u103 Z2013 103),Z6484,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R (R Z2810 u23 23) u39 39) u56 56)⟩,⟨⟨(R u103 Z335 103),(R Z4819 u23 23),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1323,Z6030,Z1323,Z1323⟩,⟨Z2181,(R Z6656 u116 116),Z2181,Z2181⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨Z499,(R Z5005 u32 32),Z499,Z499⟩,⟨(R u93 Z1534 93),Z6182,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4022,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z776 u95 95),(R Z5271 u15 15),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1865 u116 116),Z6374,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2553 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4568,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1134,(R Z5708 u32 32),Z1134,Z1134⟩,⟨Z2043,Z6536,Z2043,Z2043⟩,(R u120 Z2886 120)⟩,⟨⟨Z363,Z4870,Z363,Z363⟩,⟨Z1358,Z6066,Z1358,Z1358⟩,⟨Z2217,Z6766,Z2217,Z2217⟩,Z3325⟩,⟨⟨Z541,(R Z5067 u15 15),Z541,Z541⟩,⟨Z1723,Z6218,Z1723,Z1723⟩,⟨(R u109 Z2360 109),(R Z7291 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z925 84),(R Z5455 u32 32),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1937,Z6412,Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R Z7706 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z4742,Z267,Z267⟩,⟨(R Z1199 u95 95),Z5960,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u120 Z2070 120),Z6570,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z400 u80 80),(R Z4927 u15 15),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u124 Z1443 124),(R Z6098 u64 64),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2242,(R Z6833 u116 116),Z2242,Z2242⟩,Z3399⟩,⟨⟨Z561,Z5121,Z561,Z561⟩,⟨Z1760,Z6262,Z1760,Z1760⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7401 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4314 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,(R (R Z5533 u23 23) u32 32),Z980,Z980⟩,⟨Z1968,Z6444,Z1968,Z1968⟩,(R u49 Z2687 49)⟩,⟨⟨Z291,(R (R Z4773 u15 15) u32 32),Z291,Z291⟩,⟨(R u120 Z1242 120),Z5994,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2136,(R Z6606 u116 116),Z2136,Z2136⟩,(R Z3051 u127 127)⟩,⟨⟨Z465,(R Z4972 u23 23),Z465,Z465⟩,⟨(R u93 Z1485 93),Z6140,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,(R (R Z6939 u16 16) u80 80),Z2279,Z2279⟩,Z3496⟩,⟨⟨Z594,Z5158,Z594,Z594⟩,⟨Z1818,(R (R Z6304 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2490 49),(R (R Z7427 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46),(R Z5240 u15 15),(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46),(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46)⟩,⟨Z1838,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2521 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4428 u32 32),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1077 93),Z5618,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2020 103),Z6498,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u103 Z342 103),Z4829,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1342,(R (R Z6042 u16 16) u80 80),Z1342,Z1342⟩,⟨Z2185,(R Z6664 u116 116),Z2185,Z2185⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z503,Z5014,Z503,Z503⟩,⟨(R (R Z1655 u80 80) u95 95),Z6192,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u109 Z2319 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5422 u23 23),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1870 u116 116),Z6382,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2557 113),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4604,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,(R Z5718 u32 32),Z1143,Z1143⟩,⟨(R u103 Z2057 103),Z6544,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u120 Z2890 120)⟩,⟨⟨Z372,Z4908,Z372,Z372⟩,⟨Z1395,Z6074,Z1395,Z1395⟩,⟨Z2223,(R Z6773 u116 116),Z2223,Z2223⟩,Z3337⟩,⟨⟨Z545,(R Z5091 u32 32),Z545,Z545⟩,⟨Z1737,(R (R Z6234 u16 16) u80 80),Z1737,Z1737⟩,⟨Z2382,(R (R Z7299 u16 16) u80 80),Z2382,Z2382⟩,Z3708⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,⟨Z934,Z5474,Z934,Z934⟩,⟨(R Z1946 u46 46),Z6420,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2615 113),(R Z7747 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z276,Z4753,Z276,Z276⟩,⟨(R u84 Z1228 84),(R (R Z5970 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2074,(R Z6578 u116 116),Z2074,Z2074⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z404 u80 80),(R Z4952 u23 23),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6112 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2249,(R Z6847 u64 64),Z2249,Z2249⟩,Z3430⟩,⟨⟨Z565,(R Z5129 u27 27),Z565,Z565⟩,⟨Z1765,(R Z6272 u116 116),Z1765,Z1765⟩,⟨Z2467,(R (R (R Z7405 u16 16) u80 80) u116 116),Z2467,Z2467⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4320,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),(R Z5544 u23 23),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1972,Z6456,Z1972,Z1972⟩,Z2731⟩,⟨⟨Z295,(R Z4778 u15 15),Z295,Z295⟩,⟨(R u120 (R u84 Z1246 84) 120),Z6002,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2152,Z6614,Z2152,Z2152⟩,(R u124 Z3084 124)⟩,⟨⟨Z478,(R Z4980 u32 32),Z478,Z478⟩,⟨(R u93 Z1493 93),(R Z6148 u116 116),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2283,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2283,Z2283⟩,Z3503⟩,⟨⟨Z606,(R (R Z5208 u15 15) u23 23),Z606,Z606⟩,⟨Z1822,(R (R Z6312 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2496 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3855,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z614 u80 80),(R (R Z5222 u15 15) u23 23),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1827,(R (R Z6322 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2509 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z4332,Z141,Z141⟩,⟨(R u84 Z1027 84),(R Z5572 u23 23),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z2004 103),Z6468,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u120 Z2763 120)⟩,⟨⟨Z300,Z4803,Z300,Z300⟩,⟨(R u93 Z1292 93),Z6012,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,(R Z6632 u116 116),Z2170,Z2170⟩,(R u124 Z3094 124)⟩,⟨⟨Z489,Z4986,Z489,Z489⟩,⟨(R u93 Z1498 93),Z6162,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2290,(R (R Z7053 u16 16) u80 80),Z2290,Z2290⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3992,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),(R (R Z5258 u15 15) u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1849,Z6356,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4516 u32 32),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,(R (R Z5654 u27 27) u32 32),Z1095,Z1095⟩,⟨(R u103 Z2025 103),(R Z6512 u116 116),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u120 Z2870 120)⟩,⟨⟨Z347,(R Z4850 u32 32),Z347,Z347⟩,⟨Z1350,Z6052,Z1350,Z1350⟩,⟨Z2197,Z6692,Z2197,Z2197⟩,(R u124 Z3309 124)⟩,⟨⟨Z508,(R (R Z5059 u15 15) u23 23),Z508,Z508⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6202,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2324 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4088,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z906 u20 20),Z5434,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1906 109),Z6392,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z251,(R Z4734 u15 15),Z251,Z251⟩,⟨Z1180,(R Z5738 u32 32),Z1180,Z1180⟩,⟨(R u103 Z2063 103),Z6554,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z383,Z4914,Z383,Z383⟩,⟨(R Z1409 u95 95),Z6084,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2235,(R (R Z6785 u16 16) u80 80),Z2235,Z2235⟩,Z3359⟩,⟨⟨Z554,(R (R Z5104 u23 23) u32 32),Z554,Z554⟩,⟨Z1753,Z6244,Z1753,Z1753⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7354,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4210 u15 15) u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z5514 u23 23),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1957,Z6430,Z1957,Z1957⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7807 u64 64) u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z284,Z4758,Z284,Z284⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5980,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u109 Z2110 109),Z6588,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u65 Z440 65),Z4957,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1453 84),Z6122,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2270,(R (R Z6886 u16 16) u80 80),Z2270,Z2270⟩,Z3456⟩,⟨⟨Z575,(R Z5141 u32 32),Z575,Z575⟩,⟨(R u103 Z1796 103),Z6284,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2478,(R (R Z7415 u16 16) u80 80),Z2478,Z2478⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5226 u15 15) u23 23),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1831,(R (R Z6330 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2513 113),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4378 u23 23) u32 32),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1037 84) u116 116),(R Z5592 u27 27),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u103 Z2010 103),Z6476,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u120 Z2776 120)⟩,⟨⟨Z331,(R (R Z4815 u23 23) u32 32),Z331,Z331⟩,⟨Z1307,Z6020,Z1307,Z1307⟩,⟨Z2177,Z6644,Z2177,Z2177⟩,(R u124 Z3101 124)⟩,⟨⟨Z496,(R Z4996 u27 27),Z496,Z496⟩,⟨(R u93 Z1529 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z7072 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4010,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z5263 u15 15) u32 32),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1857,Z6364,Z1857,Z1857⟩,⟨(R u49 Z2530 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z189,Z4554,Z189,Z189⟩,⟨Z1114,(R Z5665 u27 27),Z1114,Z1114⟩,⟨(R u103 Z2029 103),Z6524,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u120 Z2880 120)⟩,⟨⟨Z357,Z4859,Z357,Z357⟩,⟨Z1355,Z6060,Z1355,Z1355⟩,⟨Z2210,(R (R Z6733 u16 16) u80 80),Z2210,Z2210⟩,Z3319⟩,⟨⟨Z512,(R Z5063 u15 15),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6210 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2356 109),Z7240,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4132,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z922 84),(R Z5444 u27 27),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1925,Z6404,Z1925,Z1925⟩,⟨(R u49 Z2588 49),(R Z7511 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,(R Z4739 u27 27),Z262,Z262⟩,⟨(R Z1195 u95 95),Z5954,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2067,Z6562,Z2067,Z2067⟩,Z2942⟩,⟨⟨Z392,(R (R Z4923 u15 15) u23 23),Z392,Z392⟩,⟨Z1440,Z6092,Z1440,Z1440⟩,⟨Z2239,Z6809,Z2239,Z2239⟩,Z3385⟩,⟨⟨Z558,(R Z5115 u27 27),Z558,Z558⟩,⟨Z1757,Z6256,Z1757,Z1757⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7371 u116 116),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4220 u15 15),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z971 84),(R (R Z5526 u23 23) u27 27),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1965,Z6438,Z1965,Z1965⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z288,(R Z4769 u15 15),Z288,Z288⟩,⟨(R u84 Z1238 84),Z5988,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2122 109),(R Z6600 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z455,(R (R Z4968 u23 23) u32 32),Z455,Z455⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6134,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2275,(R (R Z6936 u16 16) u80 80),Z2275,Z2275⟩,Z3491⟩,⟨⟨Z585,Z5150,Z585,Z585⟩,⟨(R u103 Z1808 103),(R (R Z6298 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2485 u80 80),(R (R Z7424 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z671,(R (R Z5236 u15 15) u32 32),Z671,Z671⟩,⟨Z1835,(R (R Z6340 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2517 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4385 u23 23),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1041 84) u116 116),Z5608,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u103 Z2015 103),Z6488,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨(R u103 Z336 103),(R Z4820 u23 23),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1327,Z6034,Z1327,Z1327⟩,⟨Z2182,(R Z6658 u116 116),Z2182,Z2182⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z500,(R Z5006 u32 32),Z500,Z500⟩,⟨(R Z1552 u126 126),Z6184,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2316 109),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5279 u15 15),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1867 u116 116),Z6376,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2554 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4572,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,(R Z5710 u32 32),Z1137,Z1137⟩,⟨Z2045,Z6538,Z2045,Z2045⟩,(R u120 (R Z2887 u116 116) 120)⟩,⟨⟨Z365,(R Z4904 u15 15),Z365,Z365⟩,⟨Z1359,Z6068,Z1359,Z1359⟩,⟨Z2219,Z6769,Z2219,Z2219⟩,Z3326⟩,⟨⟨Z542,(R Z5088 u23 23),Z542,Z542⟩,⟨Z1733,Z6220,Z1733,Z1733⟩,⟨(R u109 Z2362 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4144 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R Z5458 u32 32),Z926,Z926⟩,⟨Z1940,Z6414,Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z7733,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z4744,Z268,Z268⟩,⟨Z1201,Z5962,Z1201,Z1201⟩,⟨Z2071,Z6572,Z2071,Z2071⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z401 u80 80),(R Z4928 u15 15),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1444 84),Z6102,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2243,Z6839,Z2243,Z2243⟩,Z3417⟩,⟨⟨Z562,Z5122,Z562,Z562⟩,⟨Z1761,Z6264,Z1761,Z1761⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7402 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4315 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,(R (R Z5535 u23 23) u32 32),Z988,Z988⟩,⟨Z1969,(R Z6448 u64 64),Z1969,Z1969⟩,(R u113 Z2708 113)⟩,⟨⟨Z292,(R Z4774 u15 15),Z292,Z292⟩,⟨(R u120 Z1243 120),Z5996,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2146,(R Z6608 u116 116),Z2146,Z2146⟩,(R u124 Z3079 124)⟩,⟨⟨Z471,(R Z4973 u23 23),Z471,Z471⟩,⟨(R u93 Z1486 93),Z6142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2280 124),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3498⟩,⟨⟨Z595,Z5159,Z595,Z595⟩,⟨Z1819,(R (R Z6306 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2491 49),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46),(R (R (R Z5247 u15 15) u27 27) u32 32),(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46),(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46)⟩,⟨Z1840,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1840,Z1840⟩,⟨Z2522,(R (R Z7458 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z179 84),Z4432,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1082 93),Z5619,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2021 103),Z6500,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z343,Z4831,Z343,Z343⟩,⟨Z1345,(R (R Z6044 u16 16) u80 80),Z1345,Z1345⟩,⟨Z2186,(R Z6666 u116 116),Z2186,Z2186⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩,⟨⟨Z504,Z5023,Z504,Z504⟩,⟨(R (R Z1656 u80 80) u95 95),Z6194,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u109 Z2320 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5424 u23 23),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1871,Z6384,Z1871,Z1871⟩,⟨(R u113 Z2558 113),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,(R Z5719 u32 32),Z1144,Z1144⟩,⟨(R u103 Z2058 103),(R Z6546 u116 116),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u120 (R Z2891 u116 116) 120)⟩,⟨⟨(R Z374 u16 16),(R Z4909 u27 27),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1402,Z6076,Z1402,Z1402⟩,⟨Z2224,(R (R Z6781 u16 16) u80 80),Z2224,Z2224⟩,Z3351⟩,⟨⟨Z547,Z5092,Z547,Z547⟩,⟨Z1749,(R (R Z6236 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u45 Z2383 45),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4164,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z5475,Z936,Z936⟩,⟨(R Z1948 u46 46),Z6422,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2616 113),(R Z7762 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z277,(R Z4754 u23 23),Z277,Z277⟩,⟨Z1229,(R (R Z5972 u16 16) u80 80),Z1229,Z1229⟩,⟨(R u120 Z2075 120),(R Z6580 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z405 u80 80),Z4953,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u124 Z1449 124),Z6114,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2253,Z6848,Z2253,Z2253⟩,Z3434⟩,⟨⟨Z567,(R Z5131 u27 27),Z567,Z567⟩,⟨(R Z1786 u39 39),Z6276,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2469,(R (R Z7409 u16 16) u80 80),Z2469,Z2469⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4328 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1020 84),(R Z5545 u23 23),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1973,Z6458,Z1973,Z1973⟩,Z2734⟩,⟨⟨Z296,(R Z4799 u23 23),Z296,Z296⟩,⟨(R u120 Z1247 120),Z6004,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2156,Z6616,Z2156,Z2156⟩,(R u124 Z3085 124)⟩,⟨⟨Z480,Z4981,Z480,Z480⟩,⟨(R u93 Z1494 93),Z6150,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2284 124),(R Z7000 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3505⟩,⟨⟨Z607,(R Z5209 u15 15),Z607,Z607⟩,⟨Z1823,(R (R Z6314 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2505 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z615,(R (R (R Z5223 u15 15) u23 23) u27 27),Z615,Z615⟩,⟨Z1828,(R (R Z6324 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2510 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z148,Z4334,Z148,Z148⟩,⟨(R u84 Z1029 84),(R (R Z5587 u27 27) u32 32),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z2007 103),(R Z6470 u116 116),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u120 Z2764 120)⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4804,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨(R u93 Z1293 93),Z6014,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z6636,Z2171,Z2171⟩,(R u124 Z3097 124)⟩,⟨⟨Z491,(R (R Z4991 u27 27) u32 32),Z491,Z491⟩,⟨(R (R u93 Z1499 93) u95 95),Z6170,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u45 Z2302 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3994 u23 23),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R (R Z5259 u15 15) u32 32),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1851,Z6358,Z1851,Z1851⟩,⟨(R u49 Z2527 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z185,(R Z4520 u32 32),Z185,Z185⟩,⟨Z1107,(R (R Z5656 u27 27) u32 32),Z1107,Z1107⟩,⟨(R u103 Z2026 103),Z6516,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u120 Z2874 120)⟩,⟨⟨Z353,(R Z4852 u32 32),Z353,Z353⟩,⟨Z1351,Z6054,Z1351,Z1351⟩,⟨Z2198,Z6696,Z2198,Z2198⟩,(R u120 Z3310 120)⟩,⟨⟨Z509,(R Z5060 u15 15),Z509,Z509⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6204,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2325 109),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z907 u20 20),Z5436,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6394,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2578 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z4736,Z255,Z255⟩,⟨Z1181,Z5754,Z1181,Z1181⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6556,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u113 Z2928 113)⟩,⟨⟨Z385,Z4915,Z385,Z385⟩,⟨(R Z1411 u95 95),Z6086,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2236,(R (R Z6786 u16 16) u80 80),Z2236,Z2236⟩,Z3373⟩,⟨⟨Z555,(R Z5106 u23 23),Z555,Z555⟩,⟨Z1754,Z6248,Z1754,Z1754⟩,⟨(R u109 Z2412 109),(R Z7356 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4212 u15 15) u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z967 84),(R Z5515 u23 23),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1961,Z6432,Z1961,Z1961⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z285,Z4759,Z285,Z285⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z6590,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨(R u65 Z441 65),Z4959,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6128,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2271 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3458⟩,⟨⟨Z579,(R Z5142 u32 32),Z579,Z579⟩,⟨(R u103 Z1797 103),Z6288,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2482,(R (R Z7416 u16 16) u80 80),Z2482,Z2482⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5228 u15 15) u23 23),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1832,(R (R Z6332 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2514 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4380 u23 23) u32 32),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z5598 u32 32),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u103 Z2011 103),Z6478,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u103 Z333 103),(R Z4816 u23 23),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1321,Z6022,Z1321,Z1321⟩,⟨Z2179,Z6648,Z2179,Z2179⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z497,(R Z5002 u32 32),Z497,Z497⟩,⟨(R u93 Z1531 93),Z6178,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z4012,Z35,Z35⟩,⟨(R (R Z773 u80 80) u95 95),(R Z5268 u15 15),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1859,Z6366,Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z4556,Z194,Z194⟩,⟨Z1128,(R Z5667 u27 27),Z1128,Z1128⟩,⟨Z2030,Z6528,Z2030,Z2030⟩,(R u120 Z2881 120)⟩,⟨⟨Z359,Z4861,Z359,Z359⟩,⟨Z1356,Z6062,Z1356,Z1356⟩,⟨Z2211,(R (R Z6749 u16 16) u80 80),Z2211,Z2211⟩,Z3320⟩,⟨⟨(R Z536 u27 27),(R Z5064 u15 15),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6212 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2357 109),(R Z7256 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4134 u23 23),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z923 84),(R Z5447 u27 27),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1934,Z6408,Z1934,Z1934⟩,⟨(R u49 Z2589 49),Z7689,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z263,(R Z4740 u32 32),Z263,Z263⟩,⟨(R Z1196 u95 95),Z5956,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u120 Z2068 120),Z6564,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z2946⟩,⟨⟨Z395,(R (R Z4925 u15 15) u27 27),Z395,Z395⟩,⟨(R u84 Z1441 84),Z6094,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2240,Z6829,Z2240,Z2240⟩,Z3388⟩,⟨⟨Z559,Z5117,Z559,Z559⟩,⟨Z1758,Z6258,Z1758,Z1758⟩,⟨Z2435,(R Z7376 u64 64),Z2435,Z2435⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4236 u15 15),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z972 84),(R (R Z5527 u23 23) u27 27),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1966,Z6440,Z1966,Z1966⟩,Z2681⟩,⟨⟨Z289,(R (R Z4770 u15 15) u23 23),Z289,Z289⟩,⟨(R u84 Z1239 84),Z5990,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2128 109),Z6602,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3034 124)⟩,⟨⟨Z459,(R Z4969 u23 23),Z459,Z459⟩,⟨(R u124 Z1458 124),Z6136,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2276 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3493⟩,⟨⟨(R Z587 u16 16),Z5151,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u103 Z1809 103),(R (R Z6300 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2486 u80 80),(R (R Z7425 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z692 u13 13) u16 16) u30 30),(R Z5237 u15 15),(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨Z1836,(R (R Z6342 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2518 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4387 u23 23),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1070 93),Z5610,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2016 103),Z6494,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u120 Z2817 120)⟩,⟨⟨Z340,(R Z4827 u32 32),Z340,Z340⟩,⟨Z1336,Z6036,Z1336,Z1336⟩,⟨Z2183,(R Z6660 u116 116),Z2183,Z2183⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z501,(R Z5007 u32 32),Z501,Z501⟩,⟨(R (R Z1653 u80 80) u95 95),Z6188,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u109 Z2317 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5418 u23 23),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1868 u116 116),(R Z6378 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2555 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4596,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,(R Z5711 u32 32),Z1140,Z1140⟩,⟨Z2048,Z6540,Z2048,Z2048⟩,(R u120 (R Z2888 u116 116) 120)⟩,⟨⟨Z366,Z4906,Z366,Z366⟩,⟨Z1388,Z6070,Z1388,Z1388⟩,⟨Z2220,Z6770,Z2220,Z2220⟩,Z3328⟩,⟨⟨Z543,Z5089,Z543,Z543⟩,⟨Z1735,Z6224,Z1735,Z1735⟩,⟨(R u109 Z2364 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4148 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,(R Z5459 u32 32),Z927,Z927⟩,⟨Z1943,Z6416,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R Z7735 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z4745,Z270,Z270⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),Z5964,(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨(R u120 Z2072 120),Z6574,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z2975 124)⟩,⟨⟨Z402,(R Z4930 u15 15),Z402,Z402⟩,⟨Z1445,Z6106,Z1445,Z1445⟩,⟨Z2246,Z6840,Z2246,Z2246⟩,Z3422⟩,⟨⟨Z563,(R (R Z5127 u27 27) u32 32),Z563,Z563⟩,⟨Z1762,Z6268,Z1762,Z1762⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7403 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4316 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1016 84),(R (R Z5536 u23 23) u32 32),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1970,Z6452,Z1970,Z1970⟩,(R u113 Z2713 113)⟩,⟨⟨Z293,(R Z4775 u15 15),Z293,Z293⟩,⟨(R u84 Z1244 84),Z5998,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2150,Z6610,Z2150,Z2150⟩,(R u124 Z3081 124)⟩,⟨⟨Z472,(R Z4974 u23 23),Z472,Z472⟩,⟨(R u93 Z1487 93),Z6144,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2281,(R (R Z6941 u16 16) u80 80),Z2281,Z2281⟩,Z3500⟩,⟨⟨Z599,Z5172,Z599,Z599⟩,⟨Z1820,(R (R Z6308 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2492 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3984 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z714,(R (R Z5248 u15 15) u27 27),Z714,Z714⟩,⟨Z1845,Z6350,Z1845,Z1845⟩,⟨(R u49 Z2523 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4452,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),Z5632,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2022 103),Z6502,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u103 Z344 103),(R (R Z4838 u27 27) u32 32),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1347,Z6046,Z1347,Z1347⟩,⟨Z2187,(R Z6668 u116 116),Z2187,Z2187⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z505,Z5036,Z505,Z505⟩,⟨(R (R Z1657 u80 80) u95 95),Z6196,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u109 Z2321 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4076 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5425 u23 23),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1894 u39 39),Z6386,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2574 u116 116),(R (R (R Z7477 u16 16) u80 80) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z244,Z4656,Z244,Z244⟩,⟨Z1145,(R Z5720 u32 32),Z1145,Z1145⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6548 u116 116),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u120 (R Z2892 u116 116) 120)⟩,⟨⟨(R Z377 u16 16),(R Z4910 u32 32),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1406,(R Z6078 u116 116),Z1406,Z1406⟩,⟨Z2225,(R (R Z6782 u16 16) u80 80),Z2225,Z2225⟩,Z3352⟩,⟨⟨Z548,Z5093,Z548,Z548⟩,⟨Z1750,Z6238,Z1750,Z1750⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7305 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4196 u15 15),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z5509 u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1951,Z6424,Z1951,Z1951⟩,⟨(R u113 Z2617 113),(R Z7770 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z4755,Z281,Z281⟩,⟨Z1230,Z5974,Z1230,Z1230⟩,⟨(R u120 Z2076 120),Z6582,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z2988 124)⟩,⟨⟨Z406,(R Z4954 u27 27),Z406,Z406⟩,⟨(R u84 Z1450 84),Z6116,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2255,(R Z6850 u116 116),Z2255,Z2255⟩,Z3451⟩,⟨⟨Z568,(R Z5132 u27 27),Z568,Z568⟩,⟨(R Z1787 u39 39),Z6278,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2472,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2472,Z2472⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4329,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1021 84),(R Z5552 u23 23),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1974,Z6460,Z1974,Z1974⟩,(R u62 Z2742 62)⟩,⟨⟨Z297,Z4800,Z297,Z297⟩,⟨(R u93 Z1281 93),(R Z6006 u116 116),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u46 46),Z6620,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 Z3088 124)⟩,⟨⟨Z483,Z4982,Z483,Z483⟩,⟨(R u93 Z1495 93),Z6152,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2285 124),(R Z7015 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3506⟩,⟨⟨Z611,(R (R Z5210 u15 15) u27 27),Z611,Z611⟩,⟨Z1824,(R (R Z6316 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2506 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z616 u80 80),(R (R (R Z5224 u15 15) u23 23) u32 32),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1829,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1829,Z1829⟩,⟨(R u113 Z2511 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z159,Z4336,Z159,Z159⟩,⟨(R u84 Z1032 84),(R Z5588 u27 27),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z2008 103),(R Z6472 u116 116),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u120 Z2772 120)⟩,⟨⟨Z329,Z4807,Z329,Z329⟩,⟨(R u93 Z1299 93),Z6016,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2173,Z6638,Z2173,Z2173⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨Z492,(R Z4993 u27 27),Z492,Z492⟩,⟨(R u93 Z1527 93),Z6172,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2303 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3996 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),(R (R Z5261 u15 15) u32 32),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1853,Z6360,Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4528 u32 32),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1108,(R (R Z5658 u27 27) u32 32),Z1108,Z1108⟩,⟨(R u103 Z2027 103),Z6518,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u120 Z2875 120)⟩,⟨⟨Z354,(R Z4853 u32 32),Z354,Z354⟩,⟨Z1353,Z6056,Z1353,Z1353⟩,⟨Z2199,Z6704,Z2199,Z2199⟩,Z3317⟩,⟨⟨Z510,(R (R Z5061 u15 15) u27 27),Z510,Z510⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6206,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2326 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4124 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z920 84),Z5437,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6396,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2579 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,(R Z4737 u23 23),Z256,Z256⟩,⟨Z1186,Z5755,Z1186,Z1186⟩,⟨(R u103 Z2065 103),Z6558,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z386,Z4916,Z386,Z386⟩,⟨Z1413,Z6088,Z1413,Z1413⟩,⟨Z2237,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2237,Z2237⟩,Z3375⟩,⟨⟨Z556,(R Z5108 u23 23),Z556,Z556⟩,⟨Z1755,Z6252,Z1755,Z1755⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7362,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4214 u15 15),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z968 84),(R (R (R Z5521 u23 23) u27 27) u32 32),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1962,Z6434,Z1962,Z1962⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z286,Z4761,Z286,Z286⟩,⟨(R u120 Z1236 120),Z5984,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2116 109),Z6592,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z446 65),Z4960,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1455 124),Z6130,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2272,Z6909,Z2272,Z2272⟩,Z3488⟩,⟨⟨Z580,(R Z5143 u32 32),Z580,Z580⟩,⟨(R u103 Z1798 103),(R (R Z6294 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2483 u80 80),(R (R (R Z7417 u16 16) u80 80) u116 116),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5229 u15 15) u23 23),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1833,(R (R Z6334 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4382 u23 23),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z5599 u32 32),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u103 Z2012 103),Z6480,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2787⟩,⟨⟨Z334,(R Z4817 u23 23),Z334,Z334⟩,⟨Z1322,Z6024,Z1322,Z1322⟩,⟨Z2180,(R Z6654 u116 116),Z2180,Z2180⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨Z498,(R Z5003 u32 32),Z498,Z498⟩,⟨(R u93 Z1532 93),Z6180,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4016,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z774 u80 80) u95 95),(R Z5270 u15 15),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1862,Z6368,Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4564,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R Z5673 u27 27),Z1133,Z1133⟩,⟨Z2041,Z6534,Z2041,Z2041⟩,(R u120 Z2882 120)⟩,⟨⟨Z360,Z4862,Z360,Z360⟩,⟨Z1357,Z6064,Z1357,Z1357⟩,⟨Z2212,(R (R Z6764 u16 16) u80 80),Z2212,Z2212⟩,Z3324⟩,⟨⟨Z539,(R Z5066 u15 15),Z539,Z539⟩,⟨Z1712,Z6216,Z1712,Z1712⟩,⟨(R u109 Z2359 109),(R Z7271 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4136 u23 23),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z924 84),(R Z5454 u32 32),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1936,Z6410,Z1936,Z1936⟩,⟨(R u49 Z2590 49),(R Z7691 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z265,Z4741,Z265,Z265⟩,⟨(R Z1198 u95 95),Z5958,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2069,(R Z6568 u64 64),Z2069,Z2069⟩,(R u62 Z2953 62)⟩,⟨⟨Z398,(R (R Z4926 u15 15) u32 32),Z398,Z398⟩,⟨Z1442,Z6096,Z1442,Z1442⟩,⟨Z2241,Z6831,Z2241,Z2241⟩,Z3393⟩,⟨⟨Z560,Z5118,Z560,Z560⟩,⟨Z1759,Z6260,Z1759,Z1759⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7387 u64 64) u116 116),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4313 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,(R (R Z5532 u23 23) u32 32),Z979,Z979⟩,⟨Z1967,Z6442,Z1967,Z1967⟩,(R u49 Z2682 49)⟩,⟨⟨Z290,(R Z4771 u15 15),Z290,Z290⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5992,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2133,Z6604,Z2133,Z2133⟩,(R u124 Z3035 124)⟩,⟨⟨Z460,(R Z4970 u23 23),Z460,Z460⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6138,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 Z2278 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3495⟩,⟨⟨Z593,Z5152,Z593,Z593⟩,⟨Z1815,(R (R Z6302 u16 16) u80 80),Z1815,Z1815⟩,⟨(R Z2487 u80 80),(R (R Z7426 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R Z5238 u15 15),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨Z1837,(R (R Z6344 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,(R Z4388 u23 23),Z176,Z176⟩,⟨(R u93 Z1076 93),Z5611,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),Z6496,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨(R u103 Z341 103),Z4828,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,Z6038,Z1341,Z1341⟩,⟨Z2184,(R Z6662 u116 116),Z2184,Z2184⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z502,Z5012,Z502,Z502⟩,⟨(R Z1654 u95 95),Z6190,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u109 Z2318 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4063,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5420 u23 23) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1869 u116 116),(R Z6380 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2556 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4602,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R Z5712 u32 32),Z1142,Z1142⟩,⟨(R (R Z2053 u39 39) u56 56),Z6542,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u120 (R Z2889 u116 116) 120)⟩,⟨⟨Z369,(R Z4907 u23 23),Z369,Z369⟩,⟨Z1394,Z6072,Z1394,Z1394⟩,⟨Z2222,Z6771,Z2222,Z2222⟩,Z3331⟩,⟨⟨Z544,(R Z5090 u27 27),Z544,Z544⟩,⟨Z1736,Z6228,Z1736,Z1736⟩,⟨(R Z2381 u126 126),(R (R Z7298 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3696⟩⟩,⟨⟨⟨Z87,Z4152,Z87,Z87⟩,⟨Z929,Z5464,Z929,Z929⟩,⟨(R Z1945 u46 46),Z6418,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2614 113),(R Z7742 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z275,(R Z4751 u15 15),Z275,Z275⟩,⟨(R (R (R (R Z1226 u20 20) u23 23) u32 32) u56 56),Z5968,(R (R (R (R Z1226 u20 20) u23 23) u32 32) u56 56),(R (R (R (R Z1226 u20 20) u23 23) u32 32) u56 56)⟩,⟨(R u120 Z2073 120),Z6576,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z403 u80 80),(R Z4931 u15 15),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u124 Z1446 124),(R (R Z6110 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2247,(R Z6842 u116 116),Z2247,Z2247⟩,Z3427⟩,⟨⟨Z564,(R Z5128 u27 27),Z564,Z564⟩,⟨Z1763,(R Z6270 u116 116),Z1763,Z1763⟩,⟨Z2466,(R (R Z7404 u16 16) u80 80),Z2466,Z2466⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),(R (R Z5537 u23 23) u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1971,Z6454,Z1971,Z1971⟩,(R u113 Z2714 113)⟩,⟨⟨Z294,(R Z4777 u15 15),Z294,Z294⟩,⟨(R u120 (R u84 Z1245 84) 120),Z6000,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2151,Z6612,Z2151,Z2151⟩,(R u124 Z3082 124)⟩,⟨⟨Z475,(R Z4979 u27 27),Z475,Z475⟩,⟨(R u93 Z1488 93),(R Z6146 u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2282 124),(R (R Z6944 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3501⟩,⟨⟨Z600,Z5173,Z600,Z600⟩,⟨Z1821,(R (R Z6310 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2495 49),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z715,(R (R Z5249 u15 15) u27 27),Z715,Z715⟩,⟨Z1846,Z6352,Z1846,Z1846⟩,⟨(R u49 Z2524 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,(R (R Z4472 u27 27) u32 32),Z182,Z182⟩,⟨(R u93 Z1088 93),Z5633,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2023 103),Z6504,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u120 Z2868 120)⟩,⟨⟨(R u103 Z345 103),(R Z4840 u27 27),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1348,Z6048,Z1348,Z1348⟩,⟨Z2188,Z6674,Z2188,Z2188⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z506,Z5037,Z506,Z506⟩,⟨Z1659,Z6198,Z1659,Z1659⟩,⟨(R u109 Z2322 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4080 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R Z5432 u32 32),Z883,Z883⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6388,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2575,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z2575,Z2575⟩⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨Z1146,(R Z5732 u32 32),Z1146,Z1146⟩,⟨(R u103 Z2060 103),Z6550,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z380,Z4911,Z380,Z380⟩,⟨(R Z1407 u95 95),(R Z6080 u116 116),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2230,(R (R Z6783 u16 16) u80 80),Z2230,Z2230⟩,Z3353⟩,⟨⟨Z550,Z5096,Z550,Z550⟩,⟨Z1751,Z6240,Z1751,Z1751⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4200 u15 15) u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z5510 u23 23) u32 32),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1954,(R Z6426 u116 116),Z1954,Z1954⟩,⟨(R Z2626 u116 116),(R Z7775 u64 64),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z282,(R Z4756 u27 27),Z282,Z282⟩,⟨(R u120 Z1231 120),Z5976,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2083,Z6584,Z2083,Z2083⟩,(R Z2997 u126 126)⟩,⟨⟨(R u1 Z408 1),(R Z4955 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1451,Z6118,Z1451,Z1451⟩,⟨Z2260,(R Z6857 u116 116),Z2260,Z2260⟩,Z3452⟩,⟨⟨Z573,(R Z5138 u32 32),Z573,Z573⟩,⟨(R Z1788 u39 39),Z6280,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2473,(R (R Z7413 u16 16) u80 80),Z2473,Z2473⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4330,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1023 84),(R Z5553 u23 23),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1975,Z6462,Z1975,Z1975⟩,(R u62 Z2754 62)⟩,⟨⟨Z298,(R Z4801 u27 27),Z298,Z298⟩,⟨(R u93 Z1286 93),(R Z6008 u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u46 46),Z6624,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3090 124)⟩,⟨⟨Z486,Z4984,Z486,Z486⟩,⟨(R u93 Z1496 93),Z6154,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2287 124),(R Z7021 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3545⟩,⟨⟨(R Z612 u80 80),(R (R Z5211 u15 15) u32 32),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1825,(R (R Z6318 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2507 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31554 ok31554)
