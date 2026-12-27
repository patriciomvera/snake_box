import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s38583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 57349) (lf 57349)) (node (lf 6509813789) (lf 117657945423896) (lf 6509813789) (lf 6509813789)) (node (lf 1548459) (lf 1130504671069667342) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 6051207674188580175886) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143286557491204) (lf 3408201) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815433) (lf 123158187999296) (lf 15637815433) (lf 15637815433)) (node (lf 1153027620231151800) (lf 1130504672546062372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 6493992586751244533782) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61027123585063) (lf 7527046288075924013086) (lf 61027123585063) (lf 61027123585063)) (node (lf 42336231399437) (lf 1130537659237564472) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 8707800041680603316260) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 1008895937332641822) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 9371954905720602493000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 8707538817509052563464) (lf 7852433429) (lf 7852433429)) (node (lf 17249001705) (lf 9002947957855609290808) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1204363) (lf 3293473) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 95668115193886) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 1130493676355878932) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 8560172033800502018062) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 139653010145376) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 792724804284579878) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1153022669743390742) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657349) (lf 13691543628) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781442908838841073806) (lf 7896125284738862252062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301381) (lf 140750642962500) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726385) (lf 9076590809066900946982) (lf 7315726385) (lf 7315726385))) (node (node (lf 3825410069) (lf 1008901984982138926) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 1130500272620437512) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (node (lf 208914994790492) (lf 1153049061109858372) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 1071941933398343700) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 6493992585651732906004) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421184014633310388236) (lf 8264916047727113371672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416069) (lf 140748629696550) (lf 5436416069) (lf 5436416069)) (node (lf 2023655) (lf 7231871364596804927524) (lf 2023655) (lf 2023655))) (node (node (lf 17044108140563) (lf 810731500307120152) (lf 17044108140563) (lf 17044108140563)) (node (lf 3691421747) (lf 7379517380278345973806) (lf 3691421747) (lf 3691421747)) (node (lf 1958097) (lf 1130534363923857512) (lf 1958097) (lf 1958097)) (node (lf 7852679221) (lf 8781478938181588418608) (lf 7852679221) (lf 7852679221))) (node (node (lf 237595) (lf 1008906383028650038) (lf 237595) (lf 237595)) (node (lf 1405154423445291032) (lf 1130538755527983112) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510256201) (lf 7231763265011608305676) (lf 6510256201) (lf 6510256201)) (node (lf 9445881521099197104318) (lf 8781713156148537688168) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 2617434119) (lf 2617434119)) (node (lf 11208532105) (lf 112162266251316) (lf 11208532105) (lf 11208532105)) (node (lf 17114325175) (lf 936833944711200790) (lf 17114325175) (lf 17114325175)) (node (lf 843843) (lf 7231952420594004721684) (lf 843843) (lf 843843))) (node (node (lf 10671480971) (lf 3391869) (lf 10671480971) (lf 10671480971)) (node (lf 130304812884133) (lf 7822338305145354944536) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 1098975076504469552) (lf 15638012041) (lf 15638012041)) (node (lf 7315742765) (lf 1153018272636338212) (lf 7315742765) (lf 7315742765))) (node (node (lf 100615985504407) (lf 900805692213452828) (lf 100615985504407) (lf 100615985504407)) (node (lf 64325255864341) (lf 8265096207105371308084) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 1130537662861443182) (lf 15101206733) (lf 15101206733)) (node (lf 13798700558169410289718) (lf 8781713125362212110384) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990895282651873420) (lf 1144026463994478659) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416622745) (lf 1130531059214909452) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 7674638245168773726220) (lf 1827037) (lf 1827037)) (lf 3482023)))) (node (node (node (node (lf 90119) (lf 3277079) (lf 90119) (lf 90119)) (node (lf 4362313753) (lf 94568469331996) (lf 4362313753) (lf 4362313753)) (node (lf 1564843) (lf 1130517865209397262) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 6789140487533087719438) (lf 761941) (lf 761941))) (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044931881714614408) (lf 117661166649416) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 565315) (lf 1130517866685792292) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8560027923010472411158) (lf 7315693605) (lf 7315693605))) (node (node (lf 46731190509587) (lf 10603749406) (lf 46731190509587) (lf 46731190509587)) (node (lf 91277957943850287122169870) (lf 7527055295275178770462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140365) (lf 936856485035114564) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718439) (lf 1153035864822644772) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 810742501865848876) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796967) (lf 138005219033115) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 7674584199774221926408) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985273) (lf 9076861034940148318264) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 109961766567966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094074909) (lf 792718756500865044) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1153035863346249742) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957888523) (lf 3490139) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417261) (lf 7084252369413516525592) (lf 1417261) (lf 1417261)) (node (lf 954875284611965060) (lf 1130511269750145062) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449944167) (lf 8781532967083465801750) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 14362001443) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 7527082324569524437036) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 1062963871671484496) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657385143260479536) (lf 8707745999584586399782) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 3825410057) (lf 864790088998453300) (lf 3825410057) (lf 3825410057)) (node (lf 135801968320663) (lf 1130511267736879112) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 8560226073697495678984) (lf 14430134423) (lf 14430134423)) (node (lf 1711431637323710524) (lf 1153051260133146692) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109418018) (lf 98967723868206) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 1130538756333289492) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474257) (lf 8560027921910960783380) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292645) (lf 6715425574329711493144) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899512329) (lf 882802294390292528) (lf 4899512329) (lf 4899512329)) (node (lf 7047274569) (lf 8781397866791225835556) (lf 7047274569) (lf 7047274569))) (node (node (lf 30238650327059) (lf 900809545872900120) (lf 30238650327059) (lf 30238650327059)) (node (lf 16308936883) (lf 9371765740242601426990) (lf 16308936883) (lf 16308936883)) (node (lf 1663119) (lf 140754334580840) (lf 1663119) (lf 1663119)) (node (lf 16443662549) (lf 7674728336952530599984) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269907) (lf 918839882200670272) (lf 1269907) (lf 1269907)) (node (lf 12416639157) (lf 698139315498287116) (lf 12416639157) (lf 12416639157)) (node (lf 12691792315561036808216) (lf 1153002877862707212) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304358772929) (lf 1153052362060709992) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 15637815463) (lf 139650057355316) (lf 15637815463) (lf 15637815463)) (node (lf 9371810785588483047582) (lf 1062934734277804054) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 7674728321559367811092) (lf 1990885) (lf 1990885))) (node (node (lf 11745222791) (lf 3506557) (lf 11745222791) (lf 11745222791)) (node (lf 8707655931444491223180) (lf 6641539521041959993372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249731208) (lf 140749299908635) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315497005) (lf 8707691955289546227748) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 774708756708950046) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 7527136373262611120182) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 140754334629998) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 9003083061446384140336) (lf 16577880247) (lf 16577880247))) (node (node (lf 6375596047) (lf 1144031961552699459) (lf 6375596047) (lf 6375596047)) (node (lf 1581241) (lf 1098963530625744908) (lf 1581241) (lf 1581241)) (node (lf 1810587) (lf 7674728317161321299980) (lf 1810587) (lf 1810587)) (lf 3211529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089473536049176) (lf 105563585773596) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1466523) (lf 1130533258372415502) (lf 1466523) (lf 1466523)) (node (lf 761885) (lf 9076536752677232869390) (lf 761885) (lf 761885))) (node (node (lf 13490004101) (lf 3359063) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 117661435084876) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 1130533259848810532) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 6494001593950499291158) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004465157) (lf 12080930868) (lf 29139004465157) (lf 29139004465157)) (node (lf 131403519221927) (lf 7896017198347805163550) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 1062957274601717828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712696983726) (lf 9076843009546522525732) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 31337759301641) (lf 963864884029186092) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508503) (lf 698139315229851656) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206549) (lf 1153012773199069192) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153056760913526968) (lf 8560226106682844512324) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 123155906297886) (lf 11611185285) (lf 11611185285)) (node (lf 499741) (lf 882790749048438804) (lf 499741) (lf 499741)) (node (lf 17114603743) (lf 1153052356020912142) (lf 17114603743) (lf 17114603743))) (node (node (lf 9887652997285959254020) (lf 3195235) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 6715326495137909162008) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761481) (lf 1130531060959739942) (lf 1761481) (lf 1761481)) (node (lf 7449927719) (lf 1153049058022850582) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136348821) (lf 15033172035) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477613) (lf 7527172396562072010796) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 1098992668690514000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 8707908129171172032550) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094446217) (lf 1008905283517022260) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 1130531058946473992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650839) (lf 8707908112678497615880) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884563509310) (lf 8707908152260916215888) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 112161863598126) (lf 11745419399) (lf 11745419399)) (node (lf 8523341871) (lf 1130493676490096662) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 1153011674492731412) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 7896026202248525037592) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 1044931880975925296) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908965) (lf 6789194542823244169252) (lf 1908965) (lf 1908965))) (node (node (lf 84022336846697872777953286) (lf 954846689523949592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 8265042160611307880494) (lf 1482805) (lf 1482805)) (node (lf 1958031) (lf 1099008061853302892) (lf 1958031) (lf 1958031)) (node (lf 16443416757) (lf 9076680886557006659632) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093878285) (lf 1144019866924638272) (lf 4093878285) (lf 4093878285)) (node (lf 106115288719513) (lf 747682759690207244) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549291054011318296) (lf 6493992581253686394892) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3187075) (lf 1153052362329145452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 12416589989) (lf 116560447045686) (lf 12416589989) (lf 12416589989)) (node (lf 106115691389105) (lf 1130538756467507222) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 8707908119275567382548) (lf 1892515) (lf 1892515))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1130511270958104632) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 7674728330355460833316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171532423) (lf 810734798842003486) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702591025317) (lf 8265042165009354391606) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 140754334695542) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 7674728341350577111096) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014031999119) (lf 94568200896536) (lf 105014031999119) (lf 105014031999119)) (node (lf 499755) (lf 1130485979371716622) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 8560226075896518934540) (lf 1826971) (lf 1826971)) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 2056347) (lf 140747891392526) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 8560081961807954444302) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3211609) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 123159530176596) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115941660810297348) (lf 1130537657895387172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 8707655918795945803798) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190675) (lf 12885450816) (lf 99516071190675) (lf 99516071190675)) (node (lf 131404458746023) (lf 9371765731446508404766) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 1098986071620747332) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 1153051257985663012) (lf 7449944145) (lf 7449944145))) (node (node (lf 3825410069) (lf 819750800632234030) (lf 3825410069) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 1130493675550572552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 7231952413996934955016) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753864818872) (lf 9076734940747651481668) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 100067101294636) (lf 15369281669) (lf 15369281669)) (node (lf 12685058221) (lf 1044920335634071572) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 8707538824106122330132) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3211625) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538124849165) (lf 7895918115857467949080) (lf 33538124849165) (lf 33538124849165)) (node (lf 1892567) (lf 1130534359494672422) (lf 1892567) (lf 1892567)) (node (lf 1908967) (lf 1153055655092715542) (lf 1908967) (lf 1908967))) (node (node (lf 7822230218758660702340) (lf 774708756306296856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460911) (lf 7822338316140471222316) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898083468) (lf 140754334384208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 7231952435987167510576) (lf 16577880275) (lf 16577880275))) (node (node (lf 828746454143238280) (lf 864791188510081078) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 1130534357481406472) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167513) (lf 1153051256106614792) (lf 5839167513) (lf 5839167513)) (node (lf 141304358887615) (lf 8781713142954398154832) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543577607) (lf 3309881) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 139649654702126) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 1130500273559961622) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 7231916391796985692180) (lf 942181) (lf 942181))) (node (node (lf 1215997189164187654) (lf 3449251) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103915728511117) (lf 7822284261949826400280) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 1130533260654116912) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 8707655926492527198244) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301523) (lf 810737553593761820) (lf 87421443301523) (lf 87421443301523)) (node (lf 64324987412517) (lf 7896026217641687826484) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 1130538762238869612) (lf 6510223437) (lf 6510223437)) (node (lf 69826975260727) (lf 9002947953457562779696) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 121506572181645) (lf 963880277192015939) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416639129) (lf 1130504670935449612) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 8707601870102859120652) (lf 778315) (lf 778315)) (lf 3260675))) (node (node (node (lf 40133852209159) (lf 3260741) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637880997) (lf 109964048269376) (lf 15637880997) (lf 15637880997)) (node (lf 141300197728433) (lf 1130494776941264932) (lf 141300197728433) (lf 141300197728433)) (node (lf 1089999768121016482) (lf 1153051256911921172) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 61026184060943) (lf 7379562406379015110684) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 1130531062167699512) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 9002893903664964468772) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551489900690) (lf 900806791725080606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322458773) (lf 7822338327135587500096) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 6789068426640514777096) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 1153029269094957112) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 999903581552459918) (lf 105563317338136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 417835) (lf 1130494775464869902) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 9076861010750892507148) (lf 2056395) (lf 2056395)) (lf 3260685))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 90117) (lf 90117)) (node (lf 4362330137) (lf 123155503644696) (lf 4362330137) (lf 4362330137)) (node (lf 1548443) (lf 882790748645785614) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 1153003977508569102) (lf 794717) (lf 794717))) (node (node (lf 1188989885655097350) (lf 3424585) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 15637880969) (lf 139650862661696) (lf 15637880969) (lf 15637880969)) (node (lf 1153027620231151792) (lf 882795697320525860) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 6789140491931134230550) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 10940022812) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 7895981169550786134046) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 1130538758749208632) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718443) (lf 8781587017975575740452) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910037) (lf 1144003926154002462) (lf 1677910037) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 138000520839195) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1153003977105915912) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001657) (lf 1153035866164822072) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 98966650126366) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575901) (lf 747682760227078164) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 8707745986390446866446) (lf 8523620447) (lf 8523620447))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 5829873772398985314328) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 1130500274633703462) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 7674728322658879438870) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339658901) (lf 13690830915) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651726) (lf 8265105202209998159902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 140754334285892) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315529777) (lf 1153018272770555942) (lf 7315529777) (lf 7315529777))) (node (node (lf 3825410057) (lf 1144009973803499566) (lf 3825410057) (lf 3825410057)) (node (lf 135802102669463) (lf 828747552714588168) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667543) (lf 8560172030501967134728) (lf 7986667543) (lf 7986667543)) (node (lf 208914994790460) (lf 8781713136357328388164) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199943) (lf 117659287601196) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592303) (lf 1130534358286712852) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 6789140490831622602772) (lf 794719) (lf 794719))) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 6715398552731947221016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874309) (lf 140754334040102) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 7674593222366639472676) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650343447) (lf 819738699561877528) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187603) (lf 7527091332868290822190) (lf 3557187603) (lf 3557187603)) (node (lf 1712271) (lf 1130537662458789992) (lf 1712271) (lf 1712271)) (node (lf 7852564533) (lf 9002839867066505691184) (lf 7852564533) (lf 7852564533))) (node (node (lf 253979) (lf 1144014371850010678) (lf 253979) (lf 253979)) (node (lf 1405158271937331224) (lf 140747891343368) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510256153) (lf 8559928838321111941132) (lf 6510256153) (lf 6510256153)) (node (lf 9408965512754617893054) (lf 9003074085033454960744) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9597689991) (lf 9597689991)) (node (lf 15637733541) (lf 116560312827956) (lf 15637733541) (lf 15637733541)) (node (lf 12819226783) (lf 1130517865746268182) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 7674674278363839266836) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 130303739076749) (lf 9371900836136794882072) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 1130537658700693552) (lf 128107132035269) (lf 128107132035269)) (node (lf 893005) (lf 7231952429390097743908) (lf 893005) (lf 893005))) (node (node (lf 118208171548823) (lf 918820090991370268) (lf 118208171548823) (lf 118208171548823)) (node (lf 64324987297813) (lf 8265105214304626065460) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 1108016360619688046) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086115580952630) (lf 9003074054247129382960) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 8117414155484147122316) (lf 963886874261880899) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515701) (lf 1062934733606715404) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 8707655913298387664908) (lf 1810643) (lf 1810643)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3293463) (lf 155655) (lf 155655)) (node (lf 6509797401) (lf 95667980976156) (lf 6509797401) (lf 6509797401)) (node (lf 1564827) (lf 1044920335231418382) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 7231862345302922264590) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490004103) (lf 3490125) (lf 13490004103) (lf 13490004103)) (node (lf 1044936279761125512) (lf 123158724870216) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 614467) (lf 1044925283906158628) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 8781388851895389683734) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004497941) (lf 11544059948) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524510375) (lf 9371729702649489375262) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 1130517868833275972) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 8707908128071660404772) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 819749701120606252) (lf 1677910025) (lf 1677910025)) (node (lf 31339772796951) (lf 698134917183275016) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319253) (lf 8707601867903835865096) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443580601) (lf 1153051259327840312) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 112160789856286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 499765) (lf 1130500273425743892) (lf 499765) (lf 499765)) (node (lf 8523603999) (lf 8707908115977032499214) (lf 8523603999) (lf 8523603999))) (node (node (lf 42333143932939) (lf 3539291) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131685) (lf 7379400274593406222360) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026932878649892996) (lf 936839992360697894) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986815079) (lf 1153029266813255702) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136316053) (lf 14362632278) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622125) (lf 7822230229749414133804) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 1130533262801600592) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260282928) (lf 1153029267886997542) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 84122774184073) (lf 900818892459933748) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 936833943771676680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 8707800026287440527368) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089087) (lf 1153052359644790852) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 100067235512366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309023) (lf 140747891441684) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 8707601874500905631764) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828892453707914) (lf 3195253) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318390292621) (lf 7379508360984463310872) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 1130511270421233712) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 9002758795676143108132) (lf 7047258185) (lf 7047258185))) (node (node (lf 47830836371475) (lf 900803493190197272) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 7527136368864564609070) (lf 12282388627) (lf 12282388627)) (node (lf 16040681615) (lf 1071986461069115419) (lf 16040681615) (lf 16040681615)) (node (lf 16443662517) (lf 8560172052492199690288) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 698140415009931276) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054145634328) (lf 6051207673089068548108) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17248821441) (lf 1153055660595642472) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 12416508041) (lf 105565330604086) (lf 12416508041) (lf 12416508041)) (node (lf 1581121) (lf 1130533258909286422) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 9076680871163843870740) (lf 1876131) (lf 1876131))) (node (node (lf 11745353871) (lf 3539325) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486540) (lf 7379409283991684235292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 140749300785200) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8781478931584518651940) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488019) (lf 774706001822973982) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322573477) (lf 7822284278442500816950) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 1130538762775740532) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 1153052358302613552) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696838159) (lf 1144037461594194016) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953526425) (lf 140747891376140) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 8707745985290935238668) (lf 1827027) (lf 1827027)) (lf 3227913)))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 1297089473536032792) (lf 109961632350236) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 2056371) (lf 1071941932995690510) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1153011674090078222) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490135177) (lf 3408215) (lf 13490135177) (lf 13490135177)) (node (lf 3154485291) (lf 123158993305676) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 1071946881670430756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 1153012774138593302) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801187861) (lf 12215148598) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458762415) (lf 8264952079822667284510) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947084) (lf 1130533261996294212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 1153049058962374692) (lf 7449976937) (lf 7449976937))) (node (node (lf 1677910025) (lf 1008900885470511148) (lf 1677910025) (lf 1677910025)) (node (lf 65424633258023) (lf 698140414741495816) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 7231916385199915925512) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999134904) (lf 8707800059272789360708) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 139648580960286) (lf 15369347237) (lf 15369347237)) (node (lf 12953559221) (lf 1130511268542185492) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1153055654555844622) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887797112474035109892) (lf 3309923) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59926672416805) (lf 7084261376612771282968) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646727) (lf 1062940781927301158) (lf 1646727) (lf 1646727)) (node (lf 7986798631) (lf 8781713111068560949270) (lf 7986798631) (lf 7986798631))) (node (node (lf 6641530511650192507012) (lf 17046986878) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369129474381430828) (lf 7822320301741961707564) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707800064226900869260) (lf 1130537660848177232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 9076861025044543668262) (lf 16577896691) (lf 16577896691))) (node (node (lf 828746454143238280) (lf 1144013272338382900) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 1062934733338279944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1153049057083326472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884026638398) (lf 9003056057440805912656) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 7231862348606289805445) (lf 3178809) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 116559910174766) (lf 12282290311) (lf 12282290311)) (node (lf 8523341855) (lf 747682760361295894) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668560) (lf 7231871355800711905300) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915728511141) (lf 8264961083723387158552) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028745) (lf 1130531061630828592) (lf 7047028745) (lf 7047028745)) (node (lf 1908937) (lf 7231916400593078714404) (lf 1908937) (lf 1908937))) (node (node (lf 84023517438318590189256710) (lf 963853888912908312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579237) (lf 9371846805035894243374) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065159822) (lf 1130537662727225452) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1103514964915290292) (lf 1153029268558086192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 33537050976269) (lf 918844286085726280) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526455) (lf 1130494775330652172) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 6789140486433576091660) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 9076897092324469669996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 117659958689846) (lf 11879620745) (lf 11879620745)) (node (lf 141300197744825) (lf 140747891458070) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1153049057888632852) (lf 1990891) (lf 1990891))) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (node (lf 26941189349415) (lf 8264916049926136627228) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 936849887965347896) (lf 1925323) (lf 1925323)) (node (lf 130307833036972) (lf 8560172045895129923620) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118209782210711) (lf 819744752982736926) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025301) (lf 9371846809433940754486) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 1152998479547695112) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 8560172056890246201400) (lf 16577781943) (lf 16577781943))) (node (node (lf 855771350710796430) (lf 95667712540696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499739) (lf 738675560569667598) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 8707800028486463782924) (lf 1728715) (lf 1728715)) (lf 3178765)))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 123155772080156) (lf 1368227) (lf 1368227)) (node (lf 9224227824150015983770) (lf 140754333843470) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 8707655914397899292686) (lf 14832803997) (lf 14832803997))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 139652204838996) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 1130538757407031332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 9076590800270807924758) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235091) (lf 13423108168) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403384938639) (lf 7379562407478526738462) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 1130537660042870852) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 6789194543922755797030) (lf 7449944113) (lf 7449944113))) (node (node (lf 204821) (lf 900815593925050414) (lf 204821) (lf 204821)) (node (lf 93696104730989123407855654) (lf 747682759421771784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 7674674271766769500168) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089211) (lf 1153035866970128452) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3375405) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 105564659515436) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 1130531059751780372) (lf 12685058205) (lf 12685058205)) (node (lf 2089183) (lf 9002686729286012026900) (lf 2089183) (lf 2089183))) (node (node (lf 112711552835723) (lf 3260777) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761415) (lf 1098969578946330662) (lf 1761415) (lf 1761415)) (node (lf 16577847527) (lf 1153056754604359702) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957683957892) (lf 774702703288090648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 8265060173910305767468) (lf 12953460909) (lf 12953460909)) (node (lf 1712331) (lf 1062977065811017832) (lf 1712331) (lf 1712331)) (node (lf 16577880243) (lf 7674674293757002055728) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165338640520) (lf 900819991971561526) (lf 101165338640520) (lf 101165338640520)) (node (lf 31339772813337) (lf 1098963530357309448) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272585) (lf 1153052355618258952) (lf 6510272585) (lf 6510272585)) (node (lf 140204310388927) (lf 9076861048134287851600) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 100067638165556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341567) (lf 1130504671606538262) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 7674638249566820237332) (lf 827459) (lf 827459))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130304812916909) (lf 7896071238244798824472) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490495625) (lf 1071953478740197424) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 8781442902787499622436) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615582834835) (lf 819744752848519196) (lf 100615582834835) (lf 100615582834835)) (node (lf 64324987412501) (lf 8264961099116549947444) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 140753326931995) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 1153035865627951152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 846763051944411276) (lf 1144024264971190339) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526453) (lf 882790748511567884) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 1153011673955860492) (lf 778267) (lf 778267)) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 3293509) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637717129) (lf 112163071557696) (lf 15637717129) (lf 15637717129)) (node (lf 141300197695665) (lf 792723704772952100) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1153052356423565332) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 109962102112323) (lf 14161191059) (lf 14161191059)) (node (lf 25841409253391) (lf 7527172387765978988572) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 1062950677531951160) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735147) (lf 9076680879959936892964) (lf 8523735147) (lf 8523735147))) (node (node (lf 7896026202252887867526) (lf 918821190502998046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 7896161332227578953792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933445) (lf 8707529810309797806088) (lf 5704933445) (lf 5704933445)) (node (lf 17249001717) (lf 8560226100085774745656) (lf 17249001717) (lf 17249001717))) (node (node (lf 8191210140077751713934) (lf 109961363914776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11584834534455200006170) (lf 792718756098211854) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 1153051256375050252) (lf 1663131) (lf 1663131)) (lf 3162383))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 6509813785) (lf 139648178307096) (lf 6509813785) (lf 6509813785)) (node (lf 2056381) (lf 1130511268139532302) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 6125057700878335901710) (lf 6510321693) (lf 6510321693))) (node (node (lf 1188989885655097348) (lf 3391821) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 828759099600830600) (lf 112163608428616) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1153027620231119024) (lf 1130511269615927332) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 7231862349700968775702) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944596496403) (lf 10469531676) (lf 15944596496403) (lf 15944596496403)) (node (lf 91276186993368266130636814) (lf 8264916051025648255006) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 140749837656120) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 9002947946860493013028) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13745439023113) (lf 1144001175226966046) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 138004682096667) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 6493992579054663139336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577798329) (lf 8707908139066776682552) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 100066161770526) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 532541) (lf 1130494775867523092) (lf 532541) (lf 532541)) (node (lf 6510338079) (lf 8781532962685419290638) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 6346382606463792283672) (lf 15771984011) (lf 15771984011)) (node (lf 125908377182341) (lf 1130504672680280102) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 8560172038198548529174) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108525703317) (lf 14228414548) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 7527055302971760164908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 1044949473161969744) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 1153022670817132582) (lf 7047094321) (lf 7047094321))) (node (node (lf 204809) (lf 819754099167117364) (lf 204809) (lf 204809)) (node (lf 100617327796375) (lf 1130504670667014152) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672278) (lf 8707745983091911983112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 208914994659388) (lf 9003074065242245660740) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 123156845821996) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592287) (lf 1098963531162615828) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 7231862348601457147924) (lf 794705) (lf 794705))) (node (node (lf 774704907278172292) (lf 3408241) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421238057828838834188) (lf 7084333434206809341976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535120437257) (lf 828759098861748272) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892519) (lf 8560036937906308562980) (lf 1892519) (lf 1892519))) (node (node (lf 47830836387863) (lf 864780748853870616) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 7822239238048180518958) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 1130538761970434152) (lf 16040730767) (lf 16040730767)) (node (lf 7852433461) (lf 9076626843361478115376) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286299) (lf 900825489529700416) (lf 1286299) (lf 1286299)) (node (lf 1405158271937314840) (lf 140754333794312) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5704851481) (lf 1152999579327774732) (lf 5704851481) (lf 5704851481)) (node (lf 17249067233) (lf 9076861061328427384936) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 10134560903) (lf 10134560903)) (node (lf 12416589991) (lf 117659824472116) (lf 12416589991) (lf 12416589991)) (node (lf 17114325167) (lf 1044920335768289302) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 8707691946493453205524) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936768500368374268044) (lf 9371909843336049639448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 1107982275759226928) (lf 114912455598217) (lf 114912455598217)) (node (lf 892973) (lf 7674674287159932289060) (lf 892973) (lf 892973))) (node (node (lf 100615582834823) (lf 954848888547205148) (lf 100615582834823) (lf 100615582834823)) (node (lf 93091568025198314593337364) (lf 9371954894725486215220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 1130538762373087342) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 9076861030542101807152) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302559) (lf 1008922875703066708) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1130533258238197772) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 8707691942095406694412) (lf 1810635) (lf 1810635)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3326231) (lf 548871) (lf 548871)) (node (lf 6510092317) (lf 98966515908636) (lf 6510092317) (lf 6510092317)) (node (lf 2056383) (lf 1130531059349127182) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 7674584203072756809742) (lf 761933) (lf 761933))) (node (node (lf 10268778629) (lf 3244369) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432230536) (lf 139651399532616) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 680003) (lf 1130531060825522212) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 9076536757075279380502) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190542357) (lf 11543273516) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524510351) (lf 7527082316872943042590) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 1044942876092203076) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 8781695104366632828964) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 864785690951942188) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 698136016694919176) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 1153011673687425032) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248886969) (lf 1153052358839484472) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 116558836432926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 828747553519894548) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 8781713106670514438158) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217674763) (lf 3318163) (lf 42334217674763) (lf 42334217674763)) (node (lf 26941055131661) (lf 6346391613663047041048) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276696404100) (lf 1130517866820010022) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274535) (lf 1153035863883120662) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719405) (lf 8264952087519248678956) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 1071971070926241872) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385142991847472) (lf 8707800042780114944038) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715094462613) (lf 954862087988478004) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 1130517864806744072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716439) (lf 9002947931467330224136) (lf 16577716439) (lf 16577716439)) (node (lf 1720444884563640414) (lf 1153055658179723332) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 105564793733166) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341879) (lf 140754333892628) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 9002749779680795328532) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 7822230218754297856024) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047094345) (lf 936845489918836784) (lf 7047094345) (lf 7047094345)) (node (lf 1621353597059760200) (lf 9076545771971115532324) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47832446984211) (lf 918817891968114712) (lf 47832446984211) (lf 47832446984211)) (node (lf 16308953267) (lf 9371810776238875213870) (lf 16308953267) (lf 16308953267)) (node (lf 1958111) (lf 1071986464089030764) (lf 1958111) (lf 1958111)) (node (lf 16443547861) (lf 8707746005082144538672) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 963875879145463872) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 738675560435449868) (lf 12416639157) (lf 12416639157)) (node (lf 1549285556453179416) (lf 8707538819708075819020) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 141304291655872) (lf 1153056760107286632) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 11208351879) (lf 11208351879)) (node (lf 15637880999) (lf 109963377180726) (lf 15637880999) (lf 15637880999)) (node (lf 4362543153) (lf 1130534358420930582) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 8560226080294565445652) (lf 1925351) (lf 1925351))) (node (node (lf 783713206178758790) (lf 3359103) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 9371657643955939688476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 140754334122032) (lf 1679563) (lf 1679563)) (node (lf 130307833233612) (lf 9076626836764408348708) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 118208171532435) (lf 783715955963707422) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322573461) (lf 9371810780636921724982) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 140753864188020) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 1153055656837546032) (lf 17114783959) (lf 17114783959))) (node (node (lf 52228882882575) (lf 85772107743256) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515673) (lf 140754333827084) (lf 1515673) (lf 1515673)) (node (lf 1827019) (lf 8781532961585907662860) (lf 1827019) (lf 1827019)) (lf 3260681)))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 112160655638556) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 1130534357884059662) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1153012773601722382) (lf 15101305037) (lf 15101305037))) (node (node (lf 900803497552822404) (lf 3424599) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7181017131) (lf 139651667968076) (lf 7181017131) (lf 7181017131)) (node (lf 97926090784102505085681668) (lf 1130534359360454692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 6789194535126662774806) (lf 15638241477) (lf 15638241477))) (node (node (lf 83418980840614172431630340) (lf 12214362166) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131403519221903) (lf 7822239229252087496734) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939107644646129676) (lf 1071964473856475204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976913) (lf 9003074047650059616292) (lf 7449976913) (lf 7449976913))) (node (node (lf 3825410071) (lf 1144008874291871788) (lf 3825410071) (lf 3825410071)) (node (lf 65425170161703) (lf 1130485978969063432) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653364932) (lf 7674638242969750470664) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135256306679992) (lf 8781587035567761784900) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 95669054717996) (lf 12148056197) (lf 12148056197)) (node (lf 12953559213) (lf 936833944576983060) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 6051207677487115059220) (lf 1827031) (lf 1827031))) (node (node (lf 9887797121270128132100) (lf 3342691) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538393350157) (lf 7379409281792660979736) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503909065) (lf 1130533259983028262) (lf 15503909065) (lf 15503909065)) (node (lf 16040927463) (lf 9076861016248450646038) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822122132367603810436) (lf 17046683715) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 8265042159511796252716) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 1130538760359821392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 1153052357631524902) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122707067016) (lf 1144013269854871604) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653868811560468630) (lf 1130533257969762312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272597) (lf 9003074032256896827400) (lf 6510272597) (lf 6510272597)) (node (lf 14093884494345342271550) (lf 9076843033735778336848) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1105927) (lf 3211577) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 117659421818926) (lf 15503646887) (lf 15503646887)) (node (lf 12953575607) (lf 1130494776001740822) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 9002758786880050085908) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9961448981879698046982) (lf 3309943) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 7379562404179991855128) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532530700077006856) (lf 1062946276330831899) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449976939) (lf 7674638258362913259556) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517546404981246148614) (lf 1144003925751349272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64325255864371) (lf 9371900848231422787630) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 1108015258624950299) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 8560226095687728234544) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 918844280247222339) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639129) (lf 792718755963994124) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 7231862344203410636812) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 1153056760375722092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 15637815461) (lf 123157516910646) (lf 15637815461) (lf 15637815461)) (node (lf 141300197744817) (lf 140754333909014) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 9003074038853966594068) (lf 1925283) (lf 1925283))) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189316623) (lf 6715398554930970476572) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 1130517868027969592) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 8707745998485074772004) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6715326495144419672198) (lf 864777994370547742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 9371864823832450269238) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1152999579059339272) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 8707746009480191049784) (lf 16577650871) (lf 16577650871))) (node (node (lf 999886538786652302) (lf 98966247473176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516147) (lf 1130493675953225742) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 8707908114877520871436) (lf 2056403) (lf 2056403)) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 139648446742556) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 1130485979774369812) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1153018271159943182) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 3293529) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 123159664394326) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 140748495478820) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1153018271696814102) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010555477762724118670) (lf 8265042151815214858270) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871749) (lf 1107993270875504708) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449747505) (lf 7231916401692590342182) (lf 7449747505) (lf 7449747505))) (node (node (lf 31337759285257) (lf 954858789453594670) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 1130494775062216712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 8707691939896383438856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 8707908145663846449220) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 109962706092076) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 1062934734143586324) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 1153003977911222292) (lf 1826975) (lf 1826975))) (node (node (lf 95118293049477) (lf 3309929) (lf 95118293049477) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 7084324427007554584600) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 126458200129670) (lf 1130537658029604902) (lf 126458200129670) (lf 126458200129670)) (node (lf 1958119) (lf 6494001601647080685604) (lf 1958119) (lf 1958119))) (node (node (lf 7822230220957885309060) (lf 783715955561054232) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995961004) (lf 7822230230848925761582) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730827) (lf 1130533264412213352) (lf 16040730827) (lf 16040730827)) (node (lf 9224480056519836713138) (lf 8560118009296671146032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338624136) (lf 900819985864613942) (lf 101165338624136) (lf 101165338624136)) (node (lf 35737953558553) (lf 1130537656016338952) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 1153055654153191432) (lf 6510272537) (lf 6510272537)) (node (lf 9445881521099734106334) (lf 1153052360450097232) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 1543626759) (lf 1543626759)) (node (lf 11879637157) (lf 105565196386356) (lf 11879637157) (lf 11879637157)) (node (lf 12819292335) (lf 882790749182656534) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 8707655917696434176020) (lf 827427) (lf 827427))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304007577741) (lf 7822320290746845429784) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 1130534360165761072) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 9002803831672416895012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118207768879251) (lf 864776894858919964) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 7527136372163099492404) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513262256791060552) (lf 140754334613612) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13798732086116386390070) (lf 8707908134668730171440) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 990878240020267148) (lf 954875276826345539) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288703129) (lf 936833944040112140) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 8707610877302113878028) (lf 680011) (lf 680011)) (lf 3293443))) (node (node (node (lf 9740205143286557491204) (lf 3342661) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 116561118134336) (lf 12416589961) (lf 12416589961)) (node (lf 869299194305118384) (lf 1130500274499485732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 1153055654958497812) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 10200834072) (lf 12013723795) (lf 12013723795)) (node (lf 61026049810471) (lf 7822320292945868685340) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162635) (lf 1130533261190987832) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960495) (lf 1153029267752779812) (lf 7449960495) (lf 7449960495))) (node (node (lf 7896026205551489900678) (lf 954849988058832926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 9371900858127027437632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 1153002877594271752) (lf 7852433477) (lf 7852433477)) (node (lf 16577896681) (lf 8707800052675719594040) (lf 16577896681) (lf 16577896681))) (node (node (lf 2080612377) (lf 112160387203096) (lf 2080612377) (lf 2080612377)) (node (lf 1564861) (lf 1130500273023090702) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 1153055654421626892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 548869) (lf 548869)) (node (lf 6510092319) (lf 86871887822876) (lf 6510092319) (lf 6510092319)) (node (lf 1564851) (lf 936833944174329870) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 6493992582353198022670) (lf 6241820749) (lf 6241820749))) (node (node (lf 10268778631) (lf 3440973) (lf 10268778631) (lf 10268778631)) (node (lf 1044936280432230564) (lf 116561655005256) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1153027620096901296) (lf 936838892849070116) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 7674584207470803320854) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465171) (lf 10940039198) (lf 29139004465171) (lf 29139004465171)) (node (lf 91277957943850287122169894) (lf 6715398556030482104350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 140754334187576) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 9076734923155465437220) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759301653) (lf 783720904101576748) (lf 31337759301653) (lf 31337759301653)) (node (lf 1499191) (lf 138005084799003) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 7231862342004387381256) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985321) (lf 8781695115361749106744) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 729663413244969092) (lf 3227941) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10773348927599370608674) (lf 105563719991326) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4094074925) (lf 792714901499109396) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 1153029266276384782) (lf 8523604055) (lf 8523604055))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 6641530511643681980440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276964864197) (lf 882796796832153638) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892455) (lf 8707745990788493377558) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 14227767363) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959233624260750) (lf 7084360466799689891884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1130531063778312272) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479568) (lf 7674728331454972461094) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 466969) (lf 864790095440904244) (lf 466969) (lf 466969)) (node (lf 105015642742935) (lf 882790748243132424) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650899) (lf 1153029265873731592) (lf 16577650899) (lf 16577650899)) (node (lf 208914457788476) (lf 9076861041537218084932) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 139649520484396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523358271) (lf 1130537656821645332) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490641) (lf 7674584206371291693076) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918820095354028164) (lf 3457393) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90673421238059478307602444) (lf 7822203197156533583896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028805) (lf 1130504673351368752) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 8707610890496253411364) (lf 1908841) (lf 1908841))) (node (node (lf 47832447000599) (lf 864774695835664408) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 7896026214343152943150) (lf 12148170899) (lf 12148170899)) (node (lf 1958091) (lf 140753058881640) (lf 1958091) (lf 1958091)) (node (lf 13724904574675183108148) (lf 1153022671488221232) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 900825483422752832) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 698136016963354636) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510157849) (lf 6051198665889813790732) (lf 6510157849) (lf 6510157849)) (node (lf 17249067201) (lf 1153051262549065832) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 11879637129) (lf 123157382692916) (lf 11879637129) (lf 11879637129)) (node (lf 17114325151) (lf 1130531059885998102) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1153022669609173012) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3473789) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488486564) (lf 6346391615862070296604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035209) (lf 1130538758212337712) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 8560118002699601379364) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879239) (lf 1144000075715338268) (lf 118207768879239) (lf 118207768879239)) (node (lf 93091568025196665124454420) (lf 7379562420672666271798) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 140753461534830) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880279) (lf 1153051258790969392) (lf 16577880279) (lf 16577880279))) (node (node (lf 2080563215) (lf 1144030862041055299) (lf 2080563215) (lf 2080563215)) (node (lf 12953526425) (lf 1071941932861472780) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1153022669072302092) (lf 2056413) (lf 2056413)) (lf 3178761)))) (node (node (node (node (lf 155659) (lf 3375389) (lf 155659) (lf 155659)) (node (lf 6510092313) (lf 100066027552796) (lf 6510092313) (lf 6510092313)) (node (lf 1466539) (lf 1062934733740933134) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 8560027918612425900046) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936280432214152) (lf 116561923440716) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1613893) (lf 1062939682415673380) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1153011674626949142) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801155093) (lf 11678277678) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524477583) (lf 7822230222052832739358) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 1130531062973005892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 9003056033251550101540) (lf 17114718383) (lf 17114718383))) (node (node (lf 204823) (lf 900814494413422636) (lf 204823) (lf 204823)) (node (lf 65424767508519) (lf 1130481580922486792) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 8707610875103090622472) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134952) (lf 1153055657374416952) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 117658348077086) (lf 12148121765) (lf 12148121765)) (node (lf 499757) (lf 1130504671472320532) (lf 499757) (lf 499757)) (node (lf 1843423) (lf 9076861011850404134926) (lf 1843423) (lf 1843423))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 6641539518842936737816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276964839556) (lf 1044926383417786406) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986864231) (lf 8707908120375079010326) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525670533) (lf 15033720928) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362477615) (lf 7527136367765052981292) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132676) (lf 1130534362313244752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657384043480219696) (lf 1153035864956862502) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 101715094462601) (lf 963869282075697204) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 1044920334828765192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038103) (lf 1153035862943596552) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884563640382) (lf 1153056757691367492) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 109962840309806) (lf 12282355879) (lf 12282355879)) (node (lf 4228243487) (lf 738675561106538518) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 9076536755975767752724) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 918828892453707908) (lf 3162487) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 95119232770189) (lf 8264952076524132401176) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416009) (lf 1130517867491098672) (lf 5436416009) (lf 5436416009)) (node (lf 1908967) (lf 1153012775078117412) (lf 1908967) (lf 1908967))) (node (node (lf 47832447049751) (lf 954852741401444376) (lf 47832447049751) (lf 47832447049751)) (node (lf 8929043885775664726162) (lf 7822320302841473335342) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826959) (lf 1130534364192292972) (lf 1826959) (lf 1826959)) (node (lf 16443547829) (lf 9002893910262034235440) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329101) (lf 1008911880586788928) (lf 1946329101) (lf 1946329101)) (node (lf 12953526455) (lf 1130493675819008012) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145536024) (lf 1153003977374351372) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3162371) (lf 9076870070726705397868) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3522881) (lf 1171591) (lf 1171591)) (node (lf 15637733513) (lf 112162400469046) (lf 15637733513) (lf 15637733513)) (node (lf 11806208975238779568176) (lf 1130537656955863062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1153035863748902932) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 6641602571436743295004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 882806692436803640) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233580) (lf 1153022670682914852) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 100615985488007) (lf 810737553727979550) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973625493) (lf 7896107283534492270646) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 140754334679156) (lf 16309199059) (lf 16309199059)) (node (lf 17114783927) (lf 1153056756349190192) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572064459407374) (lf 86871619387416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499763) (lf 698140415144149006) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1153029266142167052) (lf 2056415) (lf 2056415)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 2056363) (lf 1130538755930636302) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 7231916388498450808846) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 3178841) (lf 1138699) (lf 1138699)) (node (lf 3154468875) (lf 117661971955796) (lf 3154468875) (lf 3154468875)) (node (lf 97926681079912863791333380) (lf 1098968479434702884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 7231916392896497319958) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321931657363) (lf 12886237248) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403384971407) (lf 7896026205547059920926) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 1130534361507938372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976881) (lf 9076861023945032040484) (lf 7449976881) (lf 7449976881))) (node (node (lf 1677893641) (lf 810743601377476654) (lf 1677893641) (lf 1677893641)) (node (lf 65424633159703) (lf 738675560167014408) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 1153018270757289992) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753999036600) (lf 9002947964452679057476) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 98967589650476) (lf 15369412773) (lf 15369412773)) (node (lf 12953559197) (lf 1130517865612050452) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 6493929535256949604372) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3178857) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416781) (lf 7822131139562495524888) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430052487) (lf 1071947981182058534) (lf 14430052487) (lf 14430052487)) (node (lf 16577798375) (lf 1153051257046138902) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309074) (lf 711652308504789016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783085) (lf 9371846803936382615596) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 140751448268880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 1153055656166457382) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165338640532) (lf 864791194952532022) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515577) (lf 1071941932593037320) (lf 1515577) (lf 1515577)) (node (lf 5839167561) (lf 9076861008551869251592) (lf 5839167561) (lf 5839167561)) (node (lf 141304358953199) (lf 1153049061915164752) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 123156980039726) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 792718756635082774) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 6789194534027151147028) (lf 843877) (lf 843877))) (node (node (lf 1215988393071165446) (lf 3342711) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 130304007577765) (lf 7527136356769936703512) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 1062946279485440048) (lf 14027399365) (lf 14027399365)) (node (lf 16040960235) (lf 8560081973902582349860) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546408279848181766) (lf 1143997876692082712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 29140480991253) (lf 7822239241346715402292) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 1108015261108060268) (lf 5436448841) (lf 5436448841)) (node (lf 69826975260759) (lf 8707800048277673082928) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 103914386137229) (lf 954873077803057219) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515703) (lf 828747552983023628) (lf 1515703) (lf 1515703)) (node (lf 761883) (lf 7674584201973245181964) (lf 761883) (lf 761883)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 139650191573046) (lf 12416491657) (lf 12416491657)) (node (lf 106115557171377) (lf 747687708499165220) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 9076861015148939018260) (lf 1990819) (lf 1990819))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060967) (lf 7379508363183486566428) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 1044936279022436408) (lf 15772246155) (lf 15772246155)) (node (lf 130307430383788) (lf 8781532974780047196196) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7895918115861830975622) (lf 900809546275553310) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460757) (lf 9371846814931498893376) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089988771796639890) (lf 5534689829625983565832) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310192311) (lf 8781532985775163473976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581552459926) (lf 100065759117336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516139) (lf 747682759824424974) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 1153049057351761932) (lf 1728667) (lf 1728667)) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3244321) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 94568603549726) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 738675560972320788) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1153022669206519822) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3342681) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 139652339056726) (lf 15772000427) (lf 15772000427)) (node (lf 117111478853765) (lf 140754334023716) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 8707691947592964833302) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670547) (lf 13690830883) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 7822338308443889827870) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1130538759554515012) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 8707655927592038826022) (lf 7315726417) (lf 7315726417))) (node (node (lf 1677893641) (lf 963865988708352046) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730988573316399126) (lf 792718755695558664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653250196) (lf 1153022668803866632) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 9003056050843736145988) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 1130533258775068692) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 6125057704176870785044) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093893) (lf 3342697) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651620) (lf 7527046284777389129752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 1130538757541249062) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 6789149506826970382372) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 810737553325326360) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 7084369475098456277038) (lf 1466419) (lf 1466419)) (node (lf 1827025) (lf 1071984265065775208) (lf 1827025) (lf 1827025)) (node (lf 2007157) (lf 8707691961886615994416) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 954863187500105782) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 1107970729612066824) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839069209) (lf 1153056753664835592) (lf 5839069209) (lf 5839069209)) (node (lf 9445881521099733975230) (lf 1153055658985029712) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 2617368583) (lf 2617368583)) (node (lf 12416508069) (lf 109963242962996) (lf 12416508069) (lf 12416508069)) (node (lf 12819292319) (lf 1130511268676403222) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 1153018271562596372) (lf 942183) (lf 942183))) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460010125) (lf 8265042148516679974936) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 1098975073886666779) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 9076590807967389319204) (lf 1941613) (lf 1941613))) (node (node (lf 87421443301511) (lf 900809546141335580) (lf 87421443301511) (lf 87421443301511)) (node (lf 64325255864357) (lf 7822320306140008218676) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 1099009161364930670) (lf 14027432137) (lf 14027432137)) (node (lf 13798732086116386258998) (lf 1153049059767681072) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 990895282651873428) (lf 963882476215304259) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526453) (lf 1044920335097200652) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287955020955674) (lf 1153012773467504652) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3350935))) (node (node (node (lf 1188989884648439812) (lf 3375433) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637881009) (lf 117660629778496) (lf 15637881009) (lf 15637881009)) (node (lf 9445602264933595545776) (lf 828752501791981604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 6125057705276382412822) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161207443) (lf 10939990040) (lf 14161207443) (lf 14161207443)) (node (lf 34637770711055) (lf 6420241643651337650206) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 1130534360702631992) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 8560226089090658467876) (lf 8523735087) (lf 8523735087))) (node (node (lf 7896026205551422750854) (lf 963857187447791646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 8265105225299742343240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 6789077433839769534472) (lf 5704818709) (lf 5704818709)) (node (lf 16577896633) (lf 8781587028970692018232) (lf 16577896633) (lf 16577896633))) (node (node (lf 4362330141) (lf 116558433779736) (lf 4362330141) (lf 4362330141)) (node (lf 1548467) (lf 828747553117241358) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 6051198666989325418510) (lf 1810525) (lf 1810525)) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p38583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45fe01f912ca2fb01740f38152a19b0854866517b842e45aa8bcc17b002e02528bbc21705ea092c06a9175906645ce46887fca2e3005c0098174a2df004c0bb516d842e092c87b8080a2d71ab4030824ca2d3085c0788187071a09340aa9167906a45964608808870b1db43b7817887030e141ff8380a2c7184c8b0c62d0c99457e0b186390b654576092861b0b3141863178650964f1194830417d884a10bc593417982fa00740bc515b81ee04ca8acc6130c991bde01080b9200d1bce37b86670de5455e161915591ce20fe464883ea2a71dec784515185260c228a7c6a3047d45362c485fc91c323844718842a2971b5c388514988060ff431981f8a24f449c867514781c2009a8a2c45f08c6096a7f7c6e51fdd450e22e83aaa28319dc013513f81ee05da89ec6650cce1c4289dc7cb0ca544e634d852d0ded3fde7fb83089cc7069c0cd8e62a26f219c45f512b86da04ca41ed12b107944d634d903e8453085401a82bb045144ce07b8138a263026c076512f8c6a17f2896c09b019143961fd90e511bd44ae47188f0a033071c80c85fca237047c88d512984361b0e361825aa24f184c30a84aea24b0fa424241f78c7a07da32ac33b0905194e32a85e10ca5448e30b90cea24323e4432c3fb10e2219288fc39d223b23cc428c8d910a1446e30d8fdaa233118c83151178b022b320f0c1c503c144561f4847c8f731ee4889c4570e214446319864ca21f026c063510d8396071406348cb91ba232a885c21d053a009a884c38f0499441e22b847ca20b007c33c431386261ee43885103809e1662880c829119b230446650ff868a106a87ec403082a0b9287dc21b0d7e19e287cc24d21ef3fec3f350f580fe209641290f391ba1fa2423c8d1108d43c67fd88b6988f34041ae8c46a1df2394447c8d9111d43b602284aca1d719e43ce87390bf943a602784aca1cf0fec43490e591de216a871c44308dd438621287a2a1bf180c3d044978912125a86ec5e90bf614c257cc21504512bae57c8aeb04062aaa86dc065012943664f781ff13f1435e50089f7029e27ba86ac42b0f451cd63ce8734a1a7122434084c3092d43462768530a19f18bc32647358e6a17f2866c35d0d0600e411550cb8d02131c36650c9842e01841c6824b218f0f04862c82f11b6214a861c0f70269033e31f84670f81032e0658015019d400622f9000a183186424e8530a17f116c3cd87650f8e1efa2eac42f0dd21e9a28bc1c703ed121e31884868a2314442ea8516a17b18343718fee890f1e6c3e4813d88b61f0209bc137002e04f2242c48707fa121285dc04f09511f5600887d50fa5146e04f851b019140be19b902ea17311943e150b78d2a129a85ac0850b9a41f43f650b38d0608a2858c3d90f2d42be1d785b3068a15b409d47db8b0e16342fe47d190a6215c3e887db119e22ec83fc7610cb21b32006c00d000241fa856c34d083542ae3a88794a1531374853c6b9097942961a283aca147013c09c50a1809e164c09c4803905a2152005c00b0002200c1e0509f85520cf284ec0f702f51f0e3cd87c2a137230442b50998432014401350978ada17f284ac4af0abe12b2401c11510062152849c69b0a52129a848c69b0a5212ba847c6190bf9421e84386cc90072374401508d8a7614fc845c5a90bf9422660a8c130bf9421e41688b8a10b1a8c02884aa90f722b443d5083913220b646e88248fbf1f7c41650818396029283fc6810d9a410c24c507d9182226a83dc61509da158429850798462009a83bc54320eb150419150738f36096c35f86c30f8541c610d825aa0df03dc0ba45658aca1932409c617102541b614d8335064541ae21e81dea0d304bc833c11f004d419608d8129004d077e30d81dea0c718f40e380eb03f141460e29050a0c31e6c31d870f0f81417e10d86c504b5417621a8480a0b721dc3fbc8d10fed413e0e2904e900b230440250598c2a14c282bc8590789415646e8874912323bc448505391c620f2828c61d209f10dc0f0504d867211fa825c87b115a20aa824c87511ba22627eec61d1fb9411e1f681bca08b00340008681092e1b34821c87511ba22e2820c32f149d40fe36b86eea07b0ce4816503b91da1caa81cc84b11b2239281bc29b063d40d63f188e891db23b447788c2a067404c37288e7118f1cac3f0c7e1118d404e2169012a0633f9c46f502f886a11f2816c3e708f940ae1ee8fe0a053103c1935027817e0782812c21d043e106a811c29b05d540860b481b4a00b1104802481191c6204280fd00d08dd4076117843905c9406e07281f8a03303fc0fb484990d6238c4245017818208ec1764fed9fda1cba80ac6e50585404e30886e50f4d404614d84390835403e1988a3ca01b3fac435500b8876048c7ed500993f60824509500783c2077421d8138a00b0d041ce50038c221e92800c1c702c207da7ffc69f09593ff64118ffb91b620ba437c8f908de1f963f2886e9fef3fdc3d94ff9810e05940dd4ff791ea21164648844908323bc4204ff581ee009a7f9c1c703f13fc62b685989fdf1cac3d38fed918a3fae47188e0902f23bc40b4fe991ee206e457881a9fcf23bc4764fe587fe0eb27f1c3db1fc310cc23e4fdf88720b9a7eec1c50186204e21e81e08fc71f8c40941df838a04940ef4fdb838a077a7ecc09303793f5e36e84150bf9) (ReplayFast.packedGroup 6 0x14ac6c484d306521b1c144807524363a1c1d0921510ce1fc484e8e47010b00b40cf8084a3eb00b48fa5215a42a14aa90dc52b09a6064c04187f110ce485645f92151e0e1aac90cc6cd0cfe485e78287891e1148563c18f08a427038c01348579176230442b91b8a42314ac3638329051d468e10b91a2912b177c44a88d91149482635691b4a407027c2fe51f5832e02028dec69923631b5c3765137a26e1fc277fc70f217114ae77f91bd0a55440e078818902a943a687b807a861b16b418648b59072198c43388b4a16b01cc2d884bc8a5714ac76191b11e0e1acc7728eff0d7242d425f910300d212f487485a1042e3c243c38f050e621d8446988c1106a0934124805f1c1a154478182f7241147ce0309168a3c318642cc4b579e0a3b9472383810b360d845ab51c591a6230441a9108a20714ac7618ee5216a12fc77f8d8900b6440c00980731d0e0e348d88f070d66168c26488cf22d23bc47828e470d2a164c25651039b1214ac7618ee51dfe1ae485a84bf1912321c25e81a90b4243a431a91c51e0a233c78385b10b4e1dd42648ef10d2a424c723838103720d845645093809e12b4255858f2415233e02d91f48a573bfc1378eff0d7242d403a821b1dca36240d4852b09923bc446782690aa2151c76a8e0d00ae01ec3f787e7115a236c42c87fb21260364178825b070e46e2849d0b5097e3bfc35c8075097a18d410d8c89190e025c04c91e0919f46c47838d89238a3bfc85a84c91de21a5425f86b900ea12f431a8ee5119e0e4474385a922063bfc7728d89238a46c446782691daa1ae485a84bf00ea12f478383911d0e16a431a8f0309923bc40d48c89190e15242fe91f32126480a8f9c58f037a47ca467cf071e061abc77f86b9216a12fc03a84bd0b423c143988761119e236c4298eff035209a4907d1b91da947168e28efea3c347846eb51038aa6179427684ab220642da419c8ad10b11ff641988d10ffa46ca906c19d06c2431a8d8d1b11dfd482e27685fca4130a0476a50c7871e431c884520781b2481646d87faa4071c5c78051b383ce036a42dc8ef10b60fea8c5c80911821fb285aceff216a015403a807300d23b0c7438d8923661e143c58f071e0a064c1cb86b30b461cc43b088d311ae230443387ed101a462a8d9c07300d201d47618d891dca015474391b321f148063688678a3ff067c2c085cca36b085c8da51f9918220240f38156a3ef1a448e051f18da6025285ad0b51b123bfc1418ee50d72138425e826f1d8643a48fb91f123f247f60208094a3f745d406c51f99dca391c0d089faa3e306ac8f851f784de167c53651f58d6644243988761239b473441c459f8eea0ec22cdc59b0bc6167a8f9ce471dca3c141c0836113e947c67238ee505023b542368a79090a1e1c782838106c2297a0ccc0410332391a8f7c61b03b947b6200831ca3d7236c40351e98cba195c8f3c38d0499476602591d8a213085c884452b8a56461a874c38f071a43a478351e590ea15fc46e88990ba107de0fb9130a3c703c40aa452b8d7232246438029006200b47788e470d2a136425584ad0a56147c25e8589225d478634a804b09b212ac256852b004e477e2b885fca3bb19c401351db8d22012c26c91d98a5a12aa8ebc52b0a3e17f2186c5a70bf90b3618682cd01420a9a8eac51d0bf9474e3b28678a3a30e1c12d51cf8c761f0a8e6c86711ad22c646e88b10cc5472e46d88cea3931d8c03e51c7800a05528e2c7871e11470e10b805b22131acc88451c18dae1bc2041c083000202128dfc4890062126284ec1ad213946e623683c2a16b3bfc85a8ec323723b948dec78d1e1146e602d86b90352020c3f487ef11ba22b443a883723720e341c78e871e0e16c48de51b9842e09348d9c6b3236543a62d88e86a16b46e435c81a90da21b4c25e85a1216a0004014803101063bc43f884ad10ce15e444f85cca16b06a485a85791e121e1c782857d0b023bc48748e46a1e70a8c20d4763a1e621d23afc7630cbe1d7a8dec77d097a3c1426c8ef1237700c48d051b984da3b928dbc1e71c1943e610b8191071a43e404151b585ea092a8d9cf0723631e0478451af88ce18fc28b51ad8e621d828d5c8bd0d9946a6863917a85970b64165841aa34f0dcc09c4151842e06341c6815122ce09328d2c67d0d99468e17b824aa3431224345857d0931467e1788eff09d20a3c19a830f0e26383478080d9013244e46eb519d8e363b52876c4db21d9465e03a86c509b6011425e8635232e06ac0d885b30ada12b434a8794a32f01d436284db097a3c147239197035e09bc3ca51978c6a168402281811e0e3a1c1358ee5232e3bfc34a84ad233715b42d951978d561cc41b083910ec2233c46d88530781464e03480930d8a12f431a85a104ce3b541db81810d8e464c2e6889b112e230446d87ff100e1c6c78185510a8e38348ca9196a3331ccc34f8678a32f322464381b70b6216a42fe8a870b1a1e528cac18103563a1c8be805d03ce003c06b519384ce3b54049808d0af212b434d87211e01463e0c086c709121a0426390cb117222f446e88ad10ea1fbc8c781ab1c8e00ec8c8c57f0931463e6c4828f0062020418780571c19463602c918b82aa00140405189872e45ea8c3c02f0056375a8c2c8bd0102460e45687eea3031b041d9c06909790ec61d884070765)) (q (ReplayFast.packedGroup 6 0x37218cc7750b6503763628e871dca0654295815300d23b5406e8319097a16843e88f070d560e448dc47d18d8a054c03484bd0b4214ac772877520be464c77882551dca0654295815306363834784877b1e0a15f42e688991136225c46e88c111b621d43ff880721e24654723431981ba024c0a940dd8a563b94743819502a6037435585a307221f4490a83c110ce0d44406910302aa391c0778041027215e42e6889b113a230445688bb11aa41fa06ecee51d0e06544fd8f070a56054c26d8ef11dca3b54743819500d2321c784877b1e0a44dc82f809101ba1aa47818319063612c42a681fb21ad0376178857d0a561a04244821b1d0e06540a980690cce432c72388b9116e22ec42b88dd11b6230443a87fb1136468424985cd000600dc27c814f1bae037470680eb01c6443c8338ab6a26f14ac362876f0e361c847818f010dae093c38848579d0e065442b50f1807607c2850c6ab074e46226c4c69b23b1218e45788628fdf0d4409c47d3839e02ca3aec4ed0a691bde31b90b88d871b5c33c46678076432c82181f08cbb44241d3d0f10d990c3e10d914503e5095638d8f0283ef086c12a824f03ed0b3631a85b284b7187437b41539b1214ac26980a59b12096c761805b0a56096c76186ad014a36241d38e4702a63a1c2d485af061e3bc41668659917a22b43f783a5834a020a187c52b034a0e920a9cd8902a6096c761852b0d5a484476a8193074a3bc432c86cd234a19fc7808f052272461c18780808cb336240c9919e874f362405281530b4247d43f88867113e47fc90b430f8fde22b441b91890efe3c1a12dd22502a507c624486812321054e05285a124223b546c4852b1dca06a40a9805500b6016402b8ec31d0e383410d86c50b620c3c783825b070e487c90a41539dca36240d4852b014a054c0f885a90b6216bc78386ab074a3bc48cf82cd809e14ac6448c870d9a469433d867f1e023c142c984af212247520f8c52b0d8e07c403a828a83e302942958ee51b123a1c8c68f0703e21b049088ed5059a454c35486ad1e063b0c188877504b50b366c481a9233d07c629586c704360a2a0a9cee51b1206a429580a50b42484476a8e4723ea1fc43f78867115a227c45f88d7106e173c32081530b6216bc0398f070d56442490a86cd234a3b0c1c386591e02086c362825b0eba0ce485c87cd1e11054e05285a11b123b940d4852b1c8e47d43f388db100e1fbc456883724223b54743918d23ce48740788f071d860e1c0a9821b00ea1b0c18791b6814b484476a8d890a5602941d386671e0e1aac0f881ad01ee01cc132909d1d860e1c10b805b049a20e443388bf214107c605292111daa36241328ec300b6484476a852b1b12391c0cf86671e0e1aac1d28ef123ea1fc443388bf0d9a4694780867f1e0a44e46eb865d0fde22b441b80a5074e0994761824d070e196c3f488dd0fa601cc0168c89190e0fb40bd8179004a03bc07e80ff0c7a004404c8e0d0a9207c42fe858d0599199e1d380a50746199c72380732139199e05292111daa3624295877f04ca3c14761867f0d5a016c366913723e90e9e7438d89032602941d38ec3010614ac35687f10fde219c45688bf106e1b348c4867f1e0e1dfc78243a7a44a029629586c7014a0a2a1d2c031230a432a052c66700e6362477281a90a56484476a86c71912321c10d86c5097a13a490d8f070d56029402b8e0d061e153c2a4825b074e0e949178e47229a4742917c6670d8a01cc10d92111daa362405280571c1a0c3c12d83a5074e0e1c2a4854f0a56486c78386ab0d8e12f42748ee50352002c8e8c2cd233f22f445687ef01050b362958c89190e1b348d2867f1e023c14166922d083614a416d86f280173224643857900160d843ed8f04814b362477281a9010614ac90d8f070d561b1c33380730d8a12f4274821b1b12484476a8c89190e1fa43f888dd10ce1fd445f86cd234a19ec33f8f011e0a44e46eb919f230e03dc0278593004e4244257809709ea13e405a922d0552153c37786d90149467e6c492111daa14ac77281a90cce01cc36284bd0d8e486c3f888671e0e1aac46b88bf0d9a19648d28f010eba3c0c8e887e711b61fec0de8a05233e1bfc4f9475d84360c4436b825b0e220e1c3d5875ca45b1cd42fe80ff0aed474610d87ab0c761d7485c91d0a2730b7489c521b8a56199c6c48ee50352484476a921b1e061aa491780828ccf3624772852b0d8e3a1c8c68f070cce0a2a8c6c5a32319199e6c48ee50352199c04141f7a26245140fb46678a561b1c03a86c5097a13a410d8d891dca06a49088ed51912321c3f788ad10b206ec91786a91e060c442a685470d860e1c91683c10e220d443338f090ef63c141b08e47009e453409b8139095e1874918c0fb0bf948be3f88867117e454a916c7b71e1145362c7914ca2a714ac366867f22a63c128c6c39103224854433918ca42b1aac90a522b842e0c0c12552298b06489e2448498a44b48441328ed4a447085c12651e7842e1ab48f342cd8db20b3290dc311243301c410d83a90d85485645f88d720fd46363f8880d231948469088d89242a486c74385b1034a4862910c04f004d48662958f070d56134c90c921f90ce1fc404152198a5622fc90c51b98fa246e290ec05923ea462c88150a1a1961b34778867f1e0a0dcc8505215a422) (q (ReplayFast.packedGroup 6 0x21864718884901323bc404484d91de213242fc8c111a52176468888c903f234440f47f591ba1fd23e7c8db0f9d198e45986628bbf22ac2ef4839914a177a409c8a70bbd202645085de900322a42ef47fd9146177a1fdc85f07f51fee43083fa8fb321741fd40f5900203d2008c7d900211f5e3eb80108f9f1f3c00847dd8fba00423e8c6730ddd1f060e291ee8f7f185c88847bd8432453a114c68904511cf622b902e827b1e6c09e46dd838a204a080c1c90201199e3ce873c854f0874153458d8f361ef2295c79b0f7d12663cd87c083b707140ed41dd838a07720f1c1c503c508fe10c823e87531e7c36e434f843e0d3a0fac1c703e907ee0e381fa83e7071c0f9430f8862400a12ac63b1dfd093636090b4819f1e6c06741f980ea417a0ccc30302ab085c8fd824a82a7149425540dd881e10241d6400f82b2009a005c00b02a609ac06e8ee4801714ac0a9800f09b63bc434084bf1d861ab400581810cce432c72388b911ba21d406e8ee50932000412a883281bb069c005400f9d860374772852b02a6003c2a8830f1e05003e29586ad001606040a9800f00ca383402f87fd0b4216a42d885af03f23c1a06ec00b0302054c007806503320252005c52b01ba003c00586c5216a3c1c355815300ca05541268ef1098e199c8fe8e46849b037400786c5216a054c03284bd0b5e09ac29586c7190e32242c6879482ab14ac00786c5216a3c1c355815300ca12f42d7826b190e32240b4905f231e3bc42c69196801714ac76186ad01ba003c64381531912002c2d085a90b6216bc78381551dca06bc3e88e0d0a9217f41268ef1098e199c1f18e47008203dc1d4424d82a6037412647d180be054c00781af0a561ab406e806503f307e41c387d11de2131c8658667116e09f472388db1daa41bc3fd82f503ca036a3e8c153049b09f440441f983f214ac3568217190e054c64488330fa209320aac00f0a563b0c356815300ca055404a804500823bc4723882f898e199a0aac00f0b5e16c464381530a563224417858d1de2131c0aa482f876e14ac36387948fa3131c41c8ef110ce163446b87d08ffb054c0078065097a1af4781852b061f09f48ce400b81ba054c0078065097a1af433291811e0e14ac761800b098e3bc402284ab09da1ff4706855300be18bc31d863d10c63b941c79109061e20ba431c1af10b30f5c0bc47fd82a6003c0328045230214ac3638c871912153c2c68095035e1e52005c0dd02a6003c03284bd0d7a3c0c8c08f070a561ab40058e0d00be1c6c76a827d1dca0e3c32e910903f220bc317863b061f3c2446d88530f9a11ac1e1400b81ba054c0078065097a19948c08f070a561ab42a7854903f20c3c772838f0cba1b3445c88dd10ea002c04a80410ffa391a005c00f02a606ac0aa8e471de2002c876430f80ca06bc1eb917883f3321c0a9852b191219fc3408f050b1a3bc206ec153001e019464380dd1d86086c362830f008203dc0d58027096244fc8a2863d01c207e21d4d15b0c3604e2187c15301ba3b0c362830f0a56136c77884bf1c8e15fc878887511ba22642e685a10cce3bc4723857f001e054c29586ab0d523c1c781826b24320ea43878b5710af1ccc3bc4499801e03dc0a980410a561a04244849881bb12fc0a984db1de2055429586ad061e1a040078065190e322425880dd008203dc89f817b08be20cc02f800d1c1a15e407090c30272009c21d902490671ab410b83a70499037625f815309b63bc429586ad01b9202e1b6841a861f0954761800f02a60e1c049806520be1b1410d84b102f24514831425582a6136c77884bf096214ac356838702a6003c032815502f603dc06e41558a561ab40078153035603763338e46801f3a1c0aa8ee5031a054c0078e870a56037402e82551c190bbe27a85fc82af079c2368157078620cc40542e985d2100417740dd90c621647068c8902a6321c0aa80dd097e003c3628067097a18d429584c71de2163442b8e870d8e0c3c0f38ab10eea1e5244bc5e50aa5216600781530a560956133825490af003c362815300ce055406e84bf097a16847728e8710c6215c70681e702ae202c456885904ce483a2c6c0450d3e43b4255858d0b0e482a42bc15302aa037429584c71de2003c3628067097e12f431a8c87191215242a88f0310ae391c8a690ed0d361c4c780486382a6055406e852b098e3bc400786c500ce12fc25e86351dca3a1c1c88f0704ce169c404c8091da9215e0aa880d820606da404c153008a321c2958c890e421c6c7808f030d36151c876908f095505560a9826b001f3a1c7618155001d126624c91a10af2469c782425584aa3b52403c5df07f6218c45447ff80c2085c881916722d51ff60a9852b0052011477881f1898e07c20aac52b02aa3b543fe8e0d04ab154412a47fd8a560184356821705ea1ff412547d1a35a3c120aac27d02a5003e0a98e871d860184034852b0d5a3b9406e838d097e45ec4188839105e20d446e886711b623043fa889f10a620240ca84c707860f047788351008a1f448b4815702aa391c0778005001e081c0ff85cb0af212a4876813b09f219ac05980270172375a3e8c7d102a5037674381530a563b940ca80dd1d86085c356838d22d620e4433889f117e432c3668ef10cf6136c87685790b9a1f462d085a323023c1a06ec15304ce) (ReplayFast.packedGroup 6 0x3bac70886c10a8e153416c45918d5a017404984bf23ce0e347fd88b7027e0654865859107623bec3ddc5a315a11646366867f0d023bdc77c40ef919203bc7008e051c1e09f470486ad0116024c04884bf09b6382c41790cb1bfe22ec07b909b02f60e1c6ea800d0af204e41a881a7078103be464800b01de3a2473f86ad00be09f46278c510126024425f84db1d063a143608dd5105e432c1c38e35117241547458e470a8e15346e582d98f7616442fe81d905b21cec44687790f6e1e622c8c7390ef215dc3db858b0f310b660ec81350266164430c837d05b2032a3ddc02101f603e42fe81d9018e031430c82d9059604dc1be87bb10ad322631f8ff291fb1a0436640ef81de09f4464808b0126024425f84db11fa3afc6448e119dce1ab470848fd834e002c47e8e3f11ad390e30a852e9c7f3bcc01080f701fe39242bf89ff0b2e186430d80c691fb23f46448dc79d8238fc2bf8dc70b3627fa47ec6ad00be23f43408dd5219620bc32e8387117222dc0bd817920aa481407b81e51c9e035c72880030ef6468472648fd80be390c77c867f10660e1c0bd80f711fa3912721ce43071e3bec77bc77b1df9390e419867b0cfa3bd416e8719207e3bda077c27d1192022c049800b09b603ba6eac6811065371e41786ad0d563b3c3bd8ecc91fb166c77c858113fd03be0778c890336069c72140ef91ae23f448080ef01ee03fc6ea91671c7e371c724805f013200dc78351679baa15fc4ff85970c2619145014dd59baa39140e7864513da238c50151538cfe1b32723c0371c8d453e3459226919340bc4644f058e4a3af277fc7b722952c762d18ede9193002c4648b1d1e0a01a47728e8b13f62a240a381451dfd406e80d80d8a28b0114743c6950955036e74380daa27f06340f3901513dd44e64fb814514e544de17a81549d173a2438c8e8a9e0b2c740058f0522570114893c0690129440e1378e0f04ce1c947034eff94523bfc53650f1886e3f6a803c45903e53bfe22f81f29c233b8c721882f1dcd2c8e1a38100963b23245918e1100d23b9446990a72302002c46e901507da2c72591c00b1e0a002c5918069214e3bfa5b8c34b02012c8e5b8803f1192002c0349181214e3b9425e90150cca12ac28f85530c5e401c0f384cd1e2219142d18b22a16b18740ee4f079e0e391a833c657092d416e90280d6a03745cc3eb4b71a03623240058f0516e2384276ac5ed0c992dc6817800b20363c1446480692302234c7728b709d1b0e345364e839d123a0c7428e8d1cfe1a0402f865c96e3002c46e901520b606c458ec3b11daa2c747468e7f0c8a0e3c5b8505ba0b62c760f386451639416e6e58e891c6a419c742809910e200cc283905b01653c1603490a71e09384670080692302234c7088e05072e168c5b790b387b20ec280dd02f2035419e8338dcaa0ff12ac254869f0b3141ce31981f4a0cf073c71a5063871a19fc419505f8d361d727ffc5931ffd406e4648069230212f43328045095a0fb480d502f80d2429a813c63f03f513c62789080a03706dc2c98794a02b18f40fa5007899a3a22802ce83072e3bb2801c1e71cfd3f961c6838f1d193f5e91187dd106d3c2628384969e0f1f3c43948c980ca232400b808d11ad3c1626684c11de5232603290a711913c0e02f92089e031ab41254ee58d7a12f2464c8c900ca002c25e86bd11ba3b540d788d704fa03dc77288db1c8219140cd8ade9dcb236c7724eff899a383a778c05f05ea092c8ba80da91b71c9446d4ee5899a3b5a76aceeb0e323b9a761cfe508fd3a1e8ba82469c8f141c8694e0d8f321ccc3cb4dd78d3612aa644c0f711ad321e3e5848496af23c47f59012956f03dc89f817b08be2ac63198ff291df1f1432948e38c2e07720ccc09903312376867862f112d236e38e8f0c91930194464809491b318f42338ff28023201400848d782ee05ec22f88d18c7a3fca464c0651192234246ac7870909232646481ab00ca0a0413384bd0ce21af401384f50aa618f40bf800b0c8a0edc25e824d0ce21af406e802709ea42042a985eb0bc218bc46a859711ae3924779857f1531235e32284cd151523563228d891516133478687151e15232603288c911a32344469c6c5097923461db88cfa14e0a1a464c15b0356002c14082671192233c71f8e451bfe392402f8681098619741268e4e919f019400588cf11a23bcc2608a6c919f002c2668a6d097a0934353882f1df60e3c76048c984ce0a040ad8065119223440058645099a233a468cec5071e093478848cf80ca12f433284ab21da18648678a8a9193002c32284bd14ea1994893415780ba055a0a8c6ad02a1230602f9176917f01ac8bc48b380b645b2457c1c5200d1976356865c915b016c86348ab843641ca454c79f1fad229e2179014914b015c90448a3871e233a450c05b2419227602d91b4913701848f4488d81f244aa445c2152165222630e9026844f0854113422d842a08b2112c215044908ae10a822a83ab07040ea44938912124a24ac4890929126e244849a910b0ee480241ef838607ba123c217048d092e10b824a8493085c124488388c6406a438c4c721e103d643880f4902b21c440a4801915e2002433c8af11151fc643387f08fbb22b43ee4821915a208243ac8c91111218e46c88829097236442547fd91c61ff23ecc8e30fb1)))) (q (q (ReplayFast.packedGroup 6 0x3e9c26684a90a4a3eea299ce011ced07de1568df9000a3d940fb8f8905063f1438d8e8a83ef3ad429980051eca3bcc4298ffb1dee07dc7e2826f1e66018412382f71d1507de1db8063000a3d946ab86c7050e07dc4644ef780c600147b28387071a3ccc1378e85100a3f12779c54f070e3bcc1c68fc504de3cca779c3b700c600147b286c7050e232674288058e363f3a2a7c00511923d92299c09b00c635646ab827704c209ec7c48f331f8a018435691e71ff622dc8658fa70d46426426d90ed0a92153c842861923bd0ab675a80051eca0ab47178533100a09dc130827b1f123ccc7e28ee380c2479c1c688352136232623688c8900b018c05380051eca3c5c1748035056228f47718fa7008a025440283ed1f1120160c080451e2e00147b288051ffe3f4c236835f078a200c1124805876e3c5c73b80f106ba28dc112838110521a7c40284ad0af20452778c04305d123063478af92096489a299c0931d6a00147b285331e6623047c482831dd73f14765c4df1d8b1c947dd48c1876e06541c683b113ed14ce05380051d8a3d92156c0a71d6a00147b28099055a14cc0f2809311823ccc762c26b04c23e2478b82e9032a0ac44f848c1800a3d9446086ad09c23f12299c2ad01260ab404c8eb500ba029c26d84e109be3e9c7e28fbb0a66122401b85071c8e247c51589fd10e605043e742ad800a3d940538eb5055a01a404a804300823c5c1748e77056206244f8480d865627c2156c0051eca03440538eb5101a39dc02081b11f1211b40f38eeb1452289c156838b886a11f415ac40905d50ab60028f651d6a079c2368a271d963c5c0688d551d8a0ad4156838b20561ef413d8fa7098e3f121c5c43f08ae115422d8a21144a28cc17c838b1ddb44843d74eeb83e607d483984590c7229e454085bb14fd3b2e06880a704420ac41748ec59476401c50f480d800a3d9404c8eb500ba029c0788033101a073c13b8f1705d20854158890d01621f5e3fb87d6800b00147624e8989b6137c744415184563c5a002c27d1f1205440028e77050209cc7e28f170d5a433475fc683210d05460a88fbb1d7e38bc02f80051cee0a047e286ad04fa09cc7c48f17219a208c7fd824b06063a362a08fce82a3133476540058082001475a81ab02a1374e1348fc482a3019475f8095097e136c27084df04ce3f147448f32800b374c7dd8ebf1c5e079c02e804109be0a04133827d04e63f147998f891e2e479c1c681510d0620c40028833105a131c1158fa706be3ffc7e94dd39d9613343228ebf1c5e079c0c7813f1ba606c47c4826701263a347994ee78c7a145a771c4c10a863eea766c80510513afe75f8ecb85023f12746c3b11d193afe2a18ebe9d93048c21d861d1fb53b161338f329d831a0c3664ebf9f761c64745c5511f9d3a260488fbb1f4e38bc3928f6500be1a04356827d1f12375441786cd071a39dc45c8eb50356415441680f704e63c5c3f7c03d244e08ac2bc87ee8a73016c8fa45338a66179429c449580761252742c31b0d7e41c2741c02702d603b2464c195078503be46480ef2206002a73fc3d108f9394622a847e9c9f1c9438c8eda9c9b0d141bd4e498202009a71fc691236138d62c984ae9c2344640bc4e0b86660364154809701912ade33686ec9193382c55b800b0c8a2322707c4f90de5232607788c909c209ac0498ee7034e11b4501913b13f1382e0058725156d2b4602e91b2956f03bc464800b00ce12fc137826b04ce024c76881a70c8a136c5018ad1156e44fc7404e0988b2120a702c59502712b467698ed715a23902700c0f122f912562bf84949bff118420d4dd3940641cc4f74dcb80c2479a6e3c3730b292b46322819b11192aee16e86f2911b47944384859872e168c3ff42d98d024282077c8c90da6232407782d910b121e6309859690b312fc7078ec51dae136c779828701262164744887900be46d477891371062000c82a91a11e1e22343bf8f10911b0e5c1eb913890b33b14143809310b221e63598f110f063c4a42cce0f1d8a3b5c1438ef103ca216216cc0ef050e232400582d9097e136c78287251da61a048508edf0b231e0c77042d981de232400582870116024c04884bf09b60b647008e051c161ab4340882f1bfe03dc84e8387079220cc09c857900190b6678287251da61ab402f8681219620bc41988b7070e3fec7818e81213a3902077c8c9001603bc16c8ec504fa3b9c1c68e0f00ba024c25f84db1de606542c886570d4e1ac43598f0d1e223c4c3db877b1e1e15f4446883510f2091c24982f10a0a1c4436b8f0a911b426c83e83c30ba2215e23586410f99164677381951d8a0e34707805d244620c441a905520fa3c4c4fb813f1dce06541d8877b1e1e1a2c2be84930ab21742189c14b0fa90b66077827d119212fc16c8e051c1201841c688330d02136c70542d981de232400582d900162324049827d1d7e136c2c881951b8e1aa476486a70a9a04fc048871f1d9e3b1c36b831303f6435c0fd800b07560d2c1a281390c8a400c8ac8aba8b2309f475f84db1d821a0425f86cd117641f409f8093032a215c3dd85911d991eee0ca83910f75215e1d885919d9e19142e8857d0ef63b2a16cc27d09b6164413e8ee30d02320463f86ad00ba024c04884bf0d9a20cc85088b9116e0e1c77690551ff6391c1258dd30606) (ReplayFast.packedGroup 6 0x1cde39b834ea31f00146db802f00ae01ec3f4882d1e1e3bee77d8fd29dd71fb484d83c09ba7374c7468f169ba719ec35186a11dd63e9a0fbcdd303ed45a602584a89f9f1a0c76246db8d46014425742a78db60a9a6e9cdd3033238bc0028db71f9e45a40028db700ae097478b802f00fd45b601880809f9f3f3c12e8f16a2d313448b2c5411f753f3e0cc8311000a36dc01787e9105a09947c481f9070e222c15487ed213606a41e1846b0679161e07d8576833345a471781991f8a161c78b868322da45946fc8fcf0d5200146db9177a2ee45f6015805700fd161e8be81991f8a3f3c38c85871f7545f68b69175800a36dc8ba80828b0f45f47d384d70b0d45f68c188bd1f9e06647e286a92195161e0cc8fc51f9e460c45e916d0d521a8c84280510a42146425686cd03323f146ac8d570cfe3f4c2c3917ca31b01442565187917a460c03f5185a086125a8bec53f0bf945ce00284d31b6d45b60028db70332134c7e2516583323f140028db709a64592766cecd045545960028db722ca015c8b95165a2ea06647e2916d1e2e1a0c8b28fcf0d5200146db9177010145e627c8496a2ef460c8d55175800a06946db516da2da45ce717916983323f147e7854322d145b68b9916d1ec945ce7e781990e363f128b6c0051b6e015c8b2807f000a36dc02b81991f8a3f3c3f38ffb04ba3ccc1818f00a2cb00146db80311f4e00bc78b86a322d645947dd516b89ae3be28b4c7191f75459e0c28080a2cb3f3c0cc87191f8944fe3478096a2731a542718ef89fab013c7ff4ef98096054a15cc8751025066615c81991eca3f3c2a1871d1f753bce34a8eca8fe71ac48d142b983323d947e780051b6e38bc15c8f890fe63fec881826d1e651fce15c8f891de600146db81991eca015c3f387f300fe01ec7ea8df9013244e477c8e76a2733f546fc84bf000a36dc89c84c91f4d44e67798695009e09e42558f1709f20ac405a4fd5897e00146db8ef91cee011c7ea8fa7099e1a5489c4fd5800a13246db4ef3800a36dc01782791e2d0ae60028db703323d947e78ef31bf20ae40148003005e00c478b8fa70d2e06a47ea87e7010612fc267913982a63eea7eac0051b6e0be402b9206857300146db81991eca3f3c02b82b90fd21f9c4168ffb22063ccc1318fd51e2e1e1c7878fd2a2071ac444e4f0f86be44e277dc7871fa93bce0028db703323d947e782f900ae00ac04c8ef3057300146db8211835201ea0cccfcf1e1e08446fc82691e661ac415c8efb033238ba77dc0051b6e150c2678fba85733f3c1348f33000a36dc1088df91e1e0ae47dd83011df53c1627c85498d1e125a180c6b100563c1215ccfcf04d23ccc358827f1f1209d478b80051b6e08446fc802b1e1e35546ac8d5722063c1c03f90f91c5e1fa43f38eb500de41544168ffb214e428412592230b5e16a42a48fa705fa0c041c485fd0d2a17fc8498e7706ba089411582b90d1a219447587a8a2731a341155103897e00146db82111bf200ac787807f0fd2415485084d91f4d42863478f08a10f13bc1d45003868a0eba788c22b1007200c1e04f0f800a36dc02d82691e653b367668114842309fc7c48f111f9e09a479986b1000a36dc02d82751e2e0844787824b06063bea787c0051b6e00bc874481fa30601ea108c0051b6e3eec2678fcf04d23ccc35880051b6e016c13a8f17005e09fc7c48fbb1e0e38bc04d8f0f1e2202043f487e70fd620b47fd881f24463a2c75a806b01da0794322821108d60ee484f82249e2300140d18db69e1f00146db82f1034622ca786c78b1fa53c1e358805b1e0b0c0c03f90f704953bee2a18e2e9df300140cf8db69def026418180d89de7481c3f34eeba4523f4a765c4d9095507de0fb8f649d13017c7444ec5806a0ac457c4e8d80760d741154e8b80c20e349114e89813244da705c46d078938062f085b29193057408048058ada44ba166c56d0599153e2f5864c8a8f00f4347809706ba21f43ef822a82af073c50440978afe489a002c15700ca00147b28097005201140218041007e3e9c78b8e771bf20ba42bf82b10a8e153c7e290a70b5216bc158868f1ab2355c4608af9098220ac7dd887b0a76126c2fe8a4109f2184c2b3454f898e23022a3c4bf1181025e04b8e2f000a3d942a18fbb0aa21c747e7409782ae00147b2809709c23baa04bc0051eca025c0fb8fc48a670d7486682ad90060f120fbc7250e363a347dd4097800a3d940328095035e3e2423681ab1cee06046ac8d5704de429c13d8f330b5216bc78b805f05ea0d7401c81f7236a195c358822b1f9e208c4138547240a211c2fe80d9012e02646fc409786660aa406c80971c16187406241f7906a426c1e24157800a3d9475a82ad1bf200fc0fb8e2f00ba01a40ab8fc509c209bc85380951e6616840c0828305ea3e241c6824723f220d20abc0051eca055c3548fcf0a823b120abc1f7000a3d940ab85331e663b2c2a745338b4201a40028f651c023b94402415780d23ad40fb8e2f00ba0ab46fc803f000a3d944648f3305ea092c41a91651c0202540c08533030200147b281b11f120e340ab4e01897e3a22464ceb50a9e024c1358f89032a12c4500454f80d207dc71782ad1bf23ad4469826b0c6a3e242d9856d119222dc45d92052136153c1c381f905e22b42464c2611e2e1a0c01f90cb0d9a)) (q (ReplayFast.packedGroup 6 0xdf2914c3eb23fd46ae21a83372355489625c8678a43b0fac242521ba3fe1f2c90b52198ac22a1290bc3eb0676121290ac12b06fd484637f8b1aa41f15dc78650938cd2424a906c61724131f2c903c62f0c9d47fe32889faa24b1f2c89251f98f960f7c24251c98e8a477c3d3503b88b62ad63e384828ca308140fe820314262a2c53c8fdd0c2e18bc5428ab506520cdc5278651151a1f243274651889e185c31586ff0f9619442aa86e3163740ec3d94ab583fa284c1028a8b03022ad41018a790c5e47245468b1b0dfe293c22b87cb09052c6e8e48a8d0c2e3f7454287cb0ca2120c242855508ae11541db8a4f14da050c31584530c1a1b8c3d988f111e623d447b8feb10a21f8440d87a70e5607bc1f782f507312bae514820313f52ad621a843d15d62c6c10481ff15692c6e56a81fd163547be3199000a3d3455415f51e7908a0c1a8d6c75b068246b28f2c45507a612028efd03906c9476620782e6a3ab102417351d1814e07528e4c45b0f92120a8dcc1311fb546de81887a4a367200447b51ada2421ed28d5c4570905469e22b8322a347185c878519f8eb61ec28cec7cb22e5465e1a0885aa32318b432742b98572143a8bbc4270c0e02bc8bac11303a945ce309864e90cf219c474516585ca0a7c376514f809e375a849c6730dd93f8622a83c71fc140be22981ef0f6204fc3aa83ae9fff093c18e4ff58c2e413a7e9c61703c10f4622a83d109013f163478ec49f7713848174fa79e1e0d7c4014fa58d261a547d24f8980ae01ea7b2c19d1d1a3cce41280829e2f00f4787904b23413c36023813b038a07642fe4efb8d2a424a75ac06b1fe9066632b824a800b00142a881989d0b03e41a74e77854e106a717c06d1d0937e6341802f0fd21f9c4168ffb111608ac7808dd3884e0a4c6aa4db7805e43d47e74d598352020a6aac6ad00b63c049118341108f11243fdc309108a1fea32dc031035214268e491a083e300b48fa876303e107de2c1914e81631ab4366400583ee3ccc0588fa70a1200146db8e2f00ae00c403f9183117a17247e287e920aa468477d45c98d5a432a2c7c1e7144914260cc80051b6e02c47d384c522c913fe0a487d485ff1a0c01786ad00ae1fa43f3882d1ff6222c11588a51e02488c1a0842705f60bfc0a8c85b10760b0a058c1511bf213fc0588fc489ff00146db84d322ea07dc79980051b6e38bc02b87e723063fec45e858f1f8a1ab426988a50a12488c7b2919709fe3e222c7c1511bf202c6058804f033235646ab869509b23b2c256851f0a9a4532284d183117a07dc79980051b6e074e35684d30d990546058804f03ee3ccc71780051b6e05447e286ad03a63ffc7e9867f09a645da0e9c1f71e6600146db81511f8a1ab471784bf22fa1f9c7fd80572446460c45e84ff03a63e2227fc1f71e661ab4058804f071a3ad436680f70cf61a0c33f8f171fa60de42c9823f0db63f7409d41d383ee3ccc0028db71c5e05447e286ad22fa1f9c7fd889d233a3d920a8c6950162013c76584ed01621a5402784d9095a163c7658199014e150429a40f3805a132404b40d790b6237c3d140b19cee00146db8f0d1f1206740fb8f33005a38bc02b80b108d6035c8b98fbb00f61fa43f390551ff613fc8da8f6503a63f1414580f31f4e391c0a88df883a700146db802d00ae067403d87ed213609d40e98f1689ff38bc0028db700ae39dc0168f0d1f1206748b98fbb00f61fa482a8657099e46440798fc5000a36dc73b8f0d1f12067426c81bd13f503ce0028db71cee00b47868f891c5e015c0ce807b0fda426c3f4882d01ae02c423590cd01e63c5a199c4cb11f903ce02880f30f79074e1ae83c482a31fa44169055000a36dc01681510cf61a5c6e984cb1f89054602487ed213611ac0028db7033a08fc079c3510789035e15480b108d639dc0028db71e1a3e240ce81f71e6600b4717805700f61fac42380d71eca0bd419940d7867602c673b80051b6e3c347c4819d03ee3ccc0168e2f00ae054432b865b22e63eec03d87e90fce20b47fd91b50496488c7b282f105f60bfc1c4833d055202c48c98f16816300146db8e77005a07dc7998f0d1f1238bc02b819d00f61fb483e87e7240a1fa43fa82171aaa0aa416a8df9013202d405887d509f2141c27f850903a603cc0848fa710ca42142ef84bf01ae18a431285c8a3270d74112415182a23eec8b9c541033105460028db71cee00b40fb8f331e1a3e247178057033a01ec3f38ffb0fd241548b98fc502a23d9417a8247099e025c7d384d914f20a141dc900f045e297a0a8c0051b6e133c7868f8903ee3ccc0028db71cee00b47178057033a01ec3f38ffb0fd220b48b98fc523260bc41239055012e3e9c26c8a7904ea0ee40a85193867a09d41548af91e2d45ce0028db71cee00b40fb8f331e1a3e247178057033a01ec8c188bd0d5a13443664f0d9cee3c347e291931eca07dc79986ad000a36dc0168e2f00ae45cc03f919da30622f436691978d0609c478b518d8d4646328c9c1f71e6600146db802d1c5e015c78188372306067c03d4f0d800a36dc0cf80051b6e09e478b802d1c5e015c8c78f0ca323025c7d3518f8d1a0d8c03d8825045507de0fb8fc5232200146db81a3231d1fbe34787eea31f464c78b8e2f03ee463c7e251958c723fca8c9c1f704c63f128c8c26d1f11) (q (ReplayFast.packedGroup 6 0x17ec2f484bf03523e2403d8bf300b2313c2a188d302d214d4005850b157d2c9602c818523c5034e9648c930d122f9c01485fb0bd208a4413882b0fee460c43d80d3008a013c5db8c41259e14d4696850b16494b3e2fd85f10bd217dc0cb8f8925c52c960e292ce81a72f9c01485fb038a17a40e385371a2a14345928af11602125c24d80d3176e01040468c41021a2afa069c5fb0be217a42fb84c5016a34b406992e38a86422296dd2cb0806105417585fb039207142f481cb2132013429b87171a2a2f9c620850d056e4b3e0e78af0a5974b649678403082a0bac0e4840b03964b6c96592cd063d4b2e96492cb25be07240e592cd25c14b2697192c917c54b8e15882b7191d4b8697082f905ea32da970c5fb0be217a42fb8bf705ee422296fc1cb038e03b296dd2cf0806105417581c90816072c0e38cd717aa336c63d82bb004e086c18f8ca125960c0c0768bfaa59f100c20a82eb0392072c9678cd717aa4b6463d82bb1216009a96cc1c903964b42967c1c903964b3c968c219004d4b3e2058403082a0bac9678551063a4b440e481cb25b64b6401352dd994e0bd460152db97a22f1c5e682f505664b2a96cc403082a0bac96882b712154b5e3918bdca5ab43dc03f52d3a5a6142c2828bdaa5a72f742868d08a5a3100c20a82eb0392072c0138be30432323c158890aa59f07240e592cd8436009a965c1c90396261c01352c985662f32963c24f07aa0a32962c21d04360c72051c61b0146026c2fe840503c14b0e106820f13d94b060b68171004d4afe2b68596a57b0de495952bb88be18e40b98516a573117c0b081f2a4a718e40b181f49efb18e40b1851687e3117c0b781f2858f17cc2f685b285830b1c1f882c095d728441008a268ca319445758f7c84a7094c1d84f7d9efa29e27b0c32d0dfe3d82328cf7d145219449298a78a4ef10841959276a56f1a6437792b58ce61d4a959c6a1047d4ac61288284864b1db431b852a86430c942048320a55f18d40ae85b2a55b04943e0526b887649aa955c76d04a949de14982c28ca33df43288a78a46b093c1d8465194523df491a865124ed2b5656a87a6a51b1ddc94652778c2e49a454646519452111494b83ed0ca218ac52f8a3d083e448c2aa8561150a49dc807927f1636293c37c860d0f4e237c47588171fce1f943d8846f0eaa0ee453692a9849e11741d880dd064e4a9e09f80d103dd4a960928596a547093c06e831ea543059c0dd52978c2e402a93bc6e7150948d650981ff14f1482622d87c925293df693b8a290ca248247be503d88ae40f27bed235086e070c1f58a8b147a180c372842f0f4e237c473883f252e293c227832d052649b442d82bf014e076c82881230ace1bcc5428a5f0ab20d4c7be529787d648d421b8457252d4a7e22a9298a53b1f2c8c852098ca228f4372929d24114a6e22b929aa53b185c30a80cb0de6284c54287cb015e37ea94dc43725330fac94c526f87d649ba94cc7cb09014a5e19c847c9fd318ac229875b1fd14a5621983dd09014a4e12688d307594a4675781e71c554a3e37f928aa51b05a41d7528b88a618ac3d952898c62193a943c4f5210149ae09181daa2ef1b8c2ac8b1a902b10b48bb8745102a23ac935528588aa11f2941c60d0f4d05461498150a5030e84038906ea4ff0cb4908511da23a1ed27f4c14f0f6a3fa40f75277945249dc3e5927e9077216c41d82bea4ff27ec1028a8aa4ef49dc21b8a290ca247944fd8205147a2a2c53683e90c2e3fd48c8844b090a12040538a8906520ce422d8629149e2a3414986ff0eb61ed44789053114d49f622b927b87be120293bd277145149e63b7852aa4ef27ec0fe8a1286af0d5c0ea5035a4d640d40ea52758c264642939c7c7164d49c608181daa4df10dc240526d85260cb4161526b8dd218343d452698c621f1432745d58c1a1752933c4ed0a5d49961a092638e8a477a930c46f07ea0d923eec2572285198e3ee8662a4bf111c3d84e7f88aa39fa643c3eb190d497621587450f4919463288a28a4b70f3c23e48c78dfe42f2328c8c70ca229e292cc6e30f5119460ff86511425495e117837aa49f1bfc3d9524b868a0dfa91fc69b09592b5640088e88ca307fc21e92530c2e2bac7ed924f02462b543288a6d06820ee492546518ca2494c575843d0c2e246c7fc923ea4ab407c3d25253840e2a2a928c25307552b7e1f68ade8ca319441f68aeaa49f10f430b8fdb0246297a926c46f201a1e9a925ca1314be10f47ee906b0c2e3f6c5428a870206181c8ef4ad59426297c8358745150d1946463865107da2b52924c8670a1d491e88e87b0a48b04ac2cc52438c2e48fa920c6e30a1d48fe36e8fdb008e02dc08b8026a47b0d048efc42b23be1e9291dc69f0955486e7f387b2a3ff15c408048c7a3fe231c90d52398c2e481a1f3c3e7246f021c0dd521b951a116c3e3921aa4533fb43d0521b886a2bee1f58480918f47fc90d92290e7a2bec19488c6a46b2a2c1008a12918f2a2c31584530402293c50986ff1fba1ecc54288f50ab21b8c4634afb8e7a293c21a847d080e18ac22986ff0f6623c47f58a8b040248d457d92370dc62a1291bca8b086a11f4203860321be1e9c39f842b2466297a57dc6ff0f6623c47f58afb0c061b8c3d390df08561cfc9178af6a46b08047ee8a12a467048c1bf522f845e) (ReplayFast.packedGroup 6 0x72c84c921f18f6009c341821b0d9a1ab465048fb815602a447d89498432086c14348fb91f602ac668807901b2131c96d92e491f707240e58091004d02a61f680ab19a201e40e481c7015205dc0ba838707420e8c6508ce511f64b8c96488332502016c45c8b9f20aa4b2a47dc1c725ca05062588650815307240e58c5725a605040548027043632820a0c1c90bd217dc0e58cc9026630a42cb857f0312253c0134133839207142f485f7026a371c09940a998ae02ac66886ad00f24b4c9728bd5082a072420181cb2132009c1728c7b006a02a447f819309b62e7a054c061042e07140e3894911f6257c4c78977015205040a18fd6a5cb12fc26384cd1992333496bc69b1e654b4e62b80ab19a24b4c65092d725c7134c2638b9f25b7011466452d78d5a4b2436688b9117a41548c192cb173e064c04152d384d633440148c570be217dc5cf84d303264b4c66492d719ca16cc2d18a00a5af020c3f4905523421dfc67052d380b2134c964802900a2013c63d8c2923ea1fa48c1882d117a08ac1b18ce125021dfc67252cb808a0104664887118514b2634086831992014463d52818d561b3290fc051009e31ec8668c28a28307240e591409e67148c25540ab8392072c0558f33004d477634886eca32706a40404f3380f20864201841505ca19d4707c6910ddd22ce0e481cb23b902ae0558cc9005201e43488415080622cc36b8e0f173e010c02082e518f630a4378868f0afe13e424d887d0fbe0a0c7468cc49c1f22cc03c86910dae02ac2a0807719922f5466690dd1c1e3cca459c0ab19922f548c98b9f099222cc66685071c1e30a40cf81570929383e2648029038e013463d90a110fa1fc4041807f030206a40c9805b198a315c9408ca0916702ac6649193173e13240148079082a100c459804d05ca31ec34783a50fd241547078496916702ac6649193173e132466d80291852014c0cf80830fd24154079865704c6328445983030a862fea8c9c0ab199217a42fb80411852165c2bf826f19b610542058ca1063e4b7c5fd830314a53cce0298be984621bc2055c079082a100c02882e509b201145cf80ab1667148c37940ab999a133c06c4079a59601e466b8bd5015633240278c29008a2e7c0288c7b0052067c59984cf199a150c5fd805704522f36412807a966701145cf804f1852067c0288c7b16573ccc11440ab80f22f5466b92cb0d0e02ac15d8c7b008601345cf8c290992067c578c0f302af487c43e40ab8bd217ec247853700f22f5466b850d2596100c20a82eb015601340ab82351651055e61481c515e2123c97340ab8bd217ec247853700f22f5466b850d259600a4201841505d602ac5cf8c7b0a1a1a1c114882b10f6132424b40ab838a2bc402081cf185101e69658403082a0bac0558be300f22ecc02192c902ad1a262838a3e82af010461e81c502ad03660e3865081a7150c60740798156100c20a82eb2596034c6888be3005201e4647804d01b234ec34485510e363532344c0ab0806105417592cb01a634440148be300f2323c02680d91a76132c61e8c0f00ae07c206ccd11099230f459587e920aa30f468881c50bd217dc2cb84950afe141c69484dd166602bc57e4079979a3f14415887b2306208c902807922fa42843444079898a01e469485410a863534607809905f203625e6cfc51056460c0418f89098a1a22069c02900a2011402792c9191e2ecc61e80d316552f2602c818500f52cae0cf80831f12133c344cc0f0a17150c69440d397c61fa44168af91f9e464c3468d3b19f61e2c6a840aba596100c20a82eb01a602ac34485e9008a17ec29b850b008a0adc2a092d3147d1a2605580d32596100c20a82eb0a1615043444abf813202d2344c2b70806105417585fb0bd214d496d8baa8a172e2c022804300824b243908bdf0a161e1c5f5450b97922f345ed84030bd210442fb8be90706167459540ab81a602ac2a092d68157034c2a080aa820b14342658496815717ec2f4853501560adc201841505d628fc28587211a4902ae06992cb157e4b8c2fd85e90a6a1a24762882b2306209c3fb8823042a0adc0148403082a0bac972807b0052071451f8a09121a142c96980ab009e1f3c0828c34a5cb002402b80b50a163112971c54101a531162a88c06957f0adc96580290806105417585fb039217a40e58abf25c64264026823504f214dc62292e50a1a33bc6538c31033a016c03d87e71ff644243be8d1ca5cf17a42fb92e6a5cb07145788b290bd217dc97292e78226165c59c52e598621b4c2648b30988b17a42fd8537038a17dc2ce86e316522bc459c874502263112971c077050a1e3464e4c4f892e1d8e3b1807e957f4b9406982b7259600a42f485f704c64b9c5f992e3157e026462787e90fea02d427c850d1906013c34a84e3216e43ec3a48598a5cf1514391800a957f4b9406986b52596100c20a82eb17e6026455f870720e1313e01481a91f112afe15b8029070e2afc3f487ed0fea426c05a850d1906013c60f8c4f07820d8464bcc9d0f0e325a972c26304da31fa971c403082a0bac2fd85e90a6a002c96dc50b147d2cae2c183631655034e20a840b01a60c8c38b872323c54b3e1d09170a3c7150c6964c4f8392071c0c0819d030a31fc62783a102e9034e9658403082a0bac96d871701a52afe6ac92c90052))))) (q (q (q (ReplayFast.packedGroup 6 0x424413804325c533ce2638650904f07240e58827157f19ac01348278392072c0138079082a100c10c8675157d139634d804509ca3cca344c109104e086c34480a9082a072420181cb04d6098417292d3004e002c67984030822010461a837b1acd1a262fd85e90212209c10d92f30a6202a420a81c90806071420881cb25ba09bc135826105ca009c0208091011a0dec974868909862f6c6188a0913e2042c51b46899a1a322c1588688a5bb042441380a904de4bba969cbdd0562002a5edd2e717b544d61ec8fcf82d24702413c4150816072c0e388271f9e0c7c0764fcf8aa2209a65bccaf0e3632da413c403082a4b4c1728827015201e497692eb25c2125497892f51f9e20ac43d91351c8e4b7297acc0b05ea32ba978cc7705ea2fca975c41508064b4c172807925d619ac33a86eea5d7209c05492ed0816105418e840325a60b9408480790bf617a4979853125d64bc451a82b11906130c64552f18bf617c497852f38392072c0228026a5d74bb420a840325a60b9408485fb039207142f481cb0a624bac01352f1a3ee154a976c41508064b4c1728827021202a403c85fb039217c42f481cb0aa64bb401380450a6247dc977c72517bd4bb62058415063a02a45e88bc705ea243a975c09125d32a1450980af14794b9e1588c82a5a704240e581c91f8b086402180269abf1a743764827904e34c620a840b0396071c0768be98aa20c7a55fc2e50de1209e6558bdd021202a420a81c90806102c0e5831d180e0bd4487802700860b94969800a892b1a4481f43a58fd201fa084cd5f074a02a44138d2502121c7469f41098152357c1d28827175e34945ef81cb0392125410d8027005201e42fd85e9021214c468687d719161b5c34e8be88faf13147e2410980f21b5c1d2882717be072c0e484950436009c054841508061a6c84c82e51916085415886f5009e30e45d78bdf0052071427c84a30aa2302c5208a09121a015c04c8abf02121f5a413c49500f210542018691104e1b5c13182e50ddd209e6988d5f104e4b945d584c1174d4b9626484cf1a114b8e17286f2a5b706a467751c18eea0eba698c4d901b202a46af8495080610540e581c921320b9469892db0396072410d8027009e42642018411099e002c61a82b104da0dec6798d6786ba28da698d1c1175512566af80a9092a2eac8e08d5f1ace34c497290dca3831c745db4be78d2210442fb86d70cf21e2c3c28666892b02a46af8d6700f21a442fd85e9092a2f4402d92e3238214c4965807f0fce3fec3f991b117cd47068e092e3892a357c96dc4cf17b912566af84951ace4b8c97292db099e34b2972c403082a072c0e4909905ca02a42058551063a0a141f49136a5b710540e58d5f0bf617c420581c70df24b6a971cd5f0bf610542f8840b0bd2072c0e385311a624b6e18f80ed0aa5487e65584c5194d43a602d90e90fe534c603c8691082a072420181cb0dae1bc469882e4892b02a46af8d6700f21a442fd85e9238214c48d8802b0392072c96d8219004e013490f805b00fe1fa43f390551ff61fcc6968d151882141c24a52db80564b6c6558ca718ee3f167e2904b21414b6e015805b00fe1fa43f3882d1ff61fcc6498fc51a2947060548d67082a072420181cb21320b948e0521f99561c7465b51c189b20a141f4921e9acf357c1d280a90392072c5ef8baf1a4a32bc8e0871d1a7e016c0158507098a01fc3f487e720aa3fec24b8657113a359a969c2b11469470668690990511357e20a84031abe4702965c02b00622f6a8e0c541082a102c8e083238a860c8a964ca45257b28241008a1ea43f403c53c51c1a382100c2059114a38302a489bd137065e0cb451d5137946a0cc452650fb80be44da59ec58306c22cf27ebc3cd06fd371e7fe824a9acf15446054d63809a4af26afc2e503960724698c21920f1209e36980d8874b34c42a080791a621b5c1d280a9082a072420181cb1ab21a6c84c82e51abe2e2c5cb82b1006a3f3c41387f70aa22e3455f84f90de9357e26983a49ab3356426584d11a1135665d584c3174d34c61d280a909a61b0a4afc0af146923ee34d895e8d871c6c5db43a581520e94361871b11f62eda361c0a90d861c6c3928d15131f150468446c3815201e420a81c90806072c84c82e50d86263a622c04f22b5263e38d872517ce15045ee46c38d86072c0e490990d361c6c3928c930016257e29191c08d873f3c38d882b23061c944c743a5815201e41d287e92306415445e86c321950e961d2895e931f263c5ee8d2d22fa31124c7c5410a862f9c8be8c1292bf257c5c58ba3131e1ab45cd825f172e3f3c415887b0d85263e01b868103920714366882f11722e4482a882d244e46847e2857917762e5c1b9804d0275257e34081c9038a257c366882f117222f482a882d230635645c58b91006e3f1491391a1172e15e45dd804d12ef0de409d495f8d5225dc3f4895f1ab223ee39288fa92ef4154361495f9ab22eda361c6ad0d561aa434087250d862edc47dc54117551b0e01891bb092e13e43618d5f0a8234c2361c6990d8646c46b146c38d321ccc3bd8d67198202ae36b90fa815301e45ea80ab19a202a466288fb173e00ac26981a901061fa48c19055105a22f44af8cc90d0246842e490cb2502338465086a70d52339434c873304361b0c66d495f8392) (ReplayFast.packedGroup 6 0x65a285c1550a15065e6a683270606243a059c9d317c6072c0e49099191e00d40aa8d29008a013c5d98c3d19ae13e42a18c0f0132015c0cb81cf00f602cc3fb87ea99af01145d9841513a6100c0e581c921320bb45f182ff1a76071426992e893a70bfc69d81551a52071c3eb8d1113a600fc5d984cb0ca1274e17f8d3b02aa34a42a08d4d0d521f5c6888681039207140e580c51d82009c2a182a9196608646078c8f00be0c0c01e8dc68faf012c292910c8cc3105420181c50396031c065804905cd0bfe33081551a520bfc89c8d110062274c61e8db7191e1a3c3eb8cb304da33ec0ce8e8d1056460c7c480d28faf0bfc3eb89d3187a36dc6478cd702aa34a402d8df910e63fec3f985411a9937e60aa8d292272344434780f29aaf13e40654d2d8432012401349d38fae10540e484030396011c4e992d105cd274e0e281cb01891f5e0aa8d2922723444018827504fe323c67d868f0fae20ac43d89d3067603cc61e8047221a158408a49d382aa34a489c8d110d1e07140e580c5008e03cc61e47d78d1e07140e58af91d1a0aa461e804701890bfe0aa8d2917c601e42a18541181e353404c82ff1766015c1348149196519865d982ff882a100c0e281cb04f60a0404882e7007e03120aac15517c619842aa8415080634b43eb82ff0502133469d47d78fae0bfc26d80d885ff05545f187d7009637e46078661191e06fc5d9802f00ae3b046598f0919f6274c03f87e90fce0bfc4168ffb1a763c3c8848d510efa355a784cbb3099e1f5c0aa8be300963b046598bb31e1237e460780570cc2323c01781bf00fe0bfc13f8d3a9e1319840aa8be30aaa10542018d2c9d8307240e5821b00ea009a3ebc5550bd217ec2978d111bf2303c3308c8f02aa2f8c3eb910d055200fc5d984c500ae391e347803d21ea2be26e3cdc715f137e60aa8be30aaa37e466b87d70396071c037833501d937e6330815517c6155420a8403065234b617387d78bf607142f481cb01960314025852e8cc305545f185550bf607242f481cb0092198402a87d71a5a32cc0aa8be3009215542fd81c50bd2072c034806f00e62ecc6078c691bf234442978031019a0b5466b82f50e4a01fc69d87e71ff6092c12386b3071a355c3c28cfa9bf301cc03780691766015463487d71a5a32cc6fc8d3b0d5a43e467d82710e4a335a6fccc69181e32cc20a840b0822136413a827919ae0c7467d83ab05ea0e345a047d793a601a43eb4db780924b62696c0750fad21de0c880828faf05545f181cb009215542f485fb0392198684c852f221905560538155181e1f5c6968661196601b412e80788cc31f5c0aa8c0f014e198469d806f04ea01e2330c661176600ac02d807f0fd241543eb8155181e07240e58e471a2201bc84c47d78cc22ecc0158155037e323c3eb8d3b09a221dc659805b0e3201fc6db8df890ef323c3308bb30fae34ec2688155181e029c0e481cb043601b403c826519f6068c04187e920aa20b472390cd1a22488461e47d7991e1f5c68888771a5b19844e9c4cf176521de0e384d90ca11f5e3308bb3005613143eb90a119ae21f413487f119661f3e02d807e8cc3055460780a700c634b403c83151a9a1c64760415582aa2ecc2aa85fb0bd2029c29a84150392100c0e5806900f21984688850710ee1f3c4e9802700860bb243bc5550bf617a4053853502aa2ecc3308d110a0e12fc2708d3b1c8e21dc42e855d8c8a15724e9c5550bf617a4053853502aa2ecc3308d1100d201e40e289d31d830a0469d49d389864ba23e7c9d30502130c69d466180d2011497984db0cd612aa0aac0a702aa198403a80908cc3198467d8155005607240e284cf04ba09a48be8c8f1a761fa43419055105a08ac8508f0f219a0d446888d51187a013c2c9813a8cc309940aac4cf22fa43dc04c8057196605546348217005645f43f487e72306415441680d5117a0bd466b87cf244645ec33086b31a761f5400280f10f0a30f467d8ec104ea323a760c5550bf617a4053853521423c3c6888fa5009e3b2a3e7c38d048a0e5c67d80050f0a34ec1388ec1191d0556659802b00ae133c8be87e90fce41543e78ffb24460e1c0aa47cf8cae1ab43598d3b1aae093426c8f091a2105560e481c700e605040bf414986061ac40aa40d5842e48147fd824b048e035433081490f9d359e17a8a509a5b072c0e3806301d904560e281c7022a07140e38d6697b728c40fe8a1a90db333469687f31955209e30884310f4d1a260c590e8864720fc4364115822a281c1038a1a822b08340ff8a30821317ec2f8855281530244054806f171900460088114815302440398b93173e01d45cd82f50816034420a831d038e079c5104091821202a40498091039207140e581c7004e241c48181fd11fd02a603c84150806209c05482e5046608c437582191166450433c40a9821207240e58fc5104e04241918bdb259202a415892dd02123ccc34452dd8a861a22799c1c70ca2105420584c7191609bc83b92f11e654b260e481c50396071c4858a1f1412009c0fe808d13e12f6e054807902121a2427281c5038e2f6c2b092c886474b74344841508160c8c2a08688a5bb0424054840308164b7c5e38f3305ea2f4413592d388fa44da799c1c9038a072c0e38a0b1442243c0fe8027011a27ca6b3caeb1501209e03c8403082a)) (q (ReplayFast.packedGroup 6 0x1fc72387e90fce0aa482a8ffb0a921fcc27c91f7188103ce02592e500b600a403f87e90fce41547fd87f301e6012403c868f1926030634886d70dda03043774301a5ca016c03c8c311906067c8fa90e9231e1f9c68a8d191ff61b5c33c87331a3a1acc44e8551180502160528301010a137406c4085814a004c04880490602021402580290fee09b40cf80830fd24154416898f19de44fc63f498f8026024402580490052263c64181f7192d263e4528f0f1a321e1c69048a58d1e3a32438c87113ea043450648718226043c4f647f7814a004c0488301010a011c3fb826d18591fde00980910092011c60f804b18621a3c61a8029014a01e40d480830fd24154416854915f213e415491f70e3a3102042c301002602440248047009600a46538c2318ee1a3c4c780848f6f004c0488049039217c42fb81c721520a141f6878507ae05d42d943018992004c0488047009630c4653819f00260244024804b1906011c61880a50052105420592e504da150c83b8cef180607e41ae8f89070e3baa052c07700f20c0405284bf1b121edc3fb84cb1ab2150460747f7814a0c0403c84bf1b121fda052c0a5159a32bc02d830119a221c4686803100f207140e58af1002601bc4528c0b00fe322c3f487e705c641547fd80cd236a13e48334af1814a0c040e481cb15e234b46454af186022b340528caf00b621c4686803100fe1fa482a81c51c8e15241548d56959b029418088711a1a071c7608047009230e4645868f1eca2b3467b805918ca4b3c0c08af0959b029418088711a1a3b040248c8b0d1e011c61c803100fe263e3f49055012d22964388d0d0d1e00c40e281cb00fe391c3f482a920aa45e4066487180f2012c296910c814b0c0403b8079038a072c5668871005200c4017802d1d822f745f980cd180e0b8c0524871959a0c044388be3114a3b04025898e97c70c044388be31d82012c6648c0f8e363452603c69b22d521c64388acd187a22962a08cab00b6303c2a08551180e4b544524c3d90e22f8e566830100ee2f8c6668c1300920a22609c1e900f12f8e60992e117c6015c03f87e71ff63c0465b4c1381a22f8e38d8be290e30c047608047159a21c46148c350e3615046204c0f8a8233325f1c5fb0be217a42fb91e321112b3656683010096155403b81c709d21942566cc0f060201e40e481cb1d82304c27c852d187a318403f87e90fce41547fd8be321a6320c6538219114a009c0378acc98c307240e5805500b6009c10c8c76987b3b0403b82210511304e760830100ee01e40e281cb019a0b8c1444c0f860201e43928bb297e7320c618869d05c608fc1b7828c97c713e4293852d199a434c6644bb3838a072c5d94bdf855203325eec5270a5a3422566c1c50396300c5668bf2976700a4018802f199231ec566c52d157f0b8c06649d38d02125a180c09100ee01d41808288900f135c96b47b799a2132c664450b8d621fcc125830317f50c06048806f00ea01cc02a80790f6e15044bb850b19b633246508bfb19a22f5426583008a17201c2858c130e36302a285c50b0fce3fec65b88a5220634fa4bbc4d70fa9201e03c84bf0faa134c3fbc4c91a191ede04887b70fee134c2678d248fef01bc039807500aa1fdc5ef8c65181632bc97a89d28fef015403a807300de1c943ebcc0718c22f74655850b0056026417a87f68a17020c8be850a8f6f102c048806f082a01d418e807300f232845fd8cd117aa315c666802b09a23c1c8be8cdb0fce1b5c35e8ffb2312339438887b719d51f56291908486871b5c34883428bbf16041b08acc8af70b7429380ca83db07140e581ec8a17062c5e5434385ae1bba0f8c169036d07b616e80c483d730a42bf8cc883d3149c88641bf8a621bca0aac6910de103d686c89ec81a707240e58abe816707240e58675004d02b633686ee80f301e40aa8d290fae02cc688850b191e00f403c84bf01a602b40d28080815b034c0f88c3d0a16323c0aa8d2900f2137469d80b31a221a3c01e8215091212fc20c85fb039206fc0e285f10bee071c3f49055105a489c24b822b111615e4303857b06a2109c7868be3055e140405780ad0faa0d0c2a18c0f140e07ac07a81e90bbd07ae0f581ed100d034e0aa80d31a5107c60aa8d2900f2137469d80b31a2212fc0f880d380ae034a285c0b31a2201e425f81551a52142c021804d176630f426e8d3b10e3067c0ab88708a1701e40aa8d290a16137469d450b80f20554694850b0faf137c5d9450b81663444340821900f212fc0e481c5039600c4013805500e607c46348c3d032602043f49055244e46ec2bc89771aa102ce0aa8d2909ae01e603c80b300de303a0a9c68d06c63b32059c079016601cc63440b38a16344403c801302aa34a43eb80b3176600bc0158c8f17c61a8c0a947d78a16344403c805502aa34a43eb8be30132079c66b8087176632cc82d87e699af071c0c789ee996701e402a819300f5274e015917d01321fde06a87e68a17071c32880b309922eca17fc38d1f4d065e17a8191071a3e2487b8246816701a403cc403038a104417f8d3b13a62f8c03c80b31a22065c06c84cb17660104021827d187a323c67d837b039e0d74506419782aa34a42a181551a5207240e58541032e009a059c1551a5207240e580b3004e142c2a08197981e086c65984150816) (q (ReplayFast.packedGroup 6 0x2e4c1268bbf071e0f04862824881e72e8c5cb81c9080610440e5804f1faa009c5dd837d019b0d7c48840c18bf617a424781be816701bc0e581c7097e13640768ba700f202142fd85e904ea09fc19a8b971746151c5c881bf0153021403c804703d9022e5cd8b8d00be01e42f885fb0aa6022c04283350929022e03c86d70d7202142f8840b0e22022c25f84d9174e0d0c5cb80a9106202cc5d187850f1a14aa059cf1722122eec3be8bbe815300f482a882d0a92029427c82a902a9022e35c80790dae021438887ab0a163b9413f876d0b422e8c5df838f221247343af408580f217ec20a81c90be2102c0e58085011602a45cf8115171a02cc5d580c123b62e9c26080cd17360c7417a80f30266266c013850b0aa504ce042808b018201e408a80cd173e2e345cd82f5016603cc259840b082a0c740e481cb033103ce2fd85f101e6154a066c085011602cc5d580c1015201e48ed8ba709820332060c08b010a02cc5d58313173d02ce08a8415081641d408a8085011602a403c80b30266098c0a480c103d1052613680a9171a2e7c5db82f917862e8c89c8ba7080617a420885f71d82011c3c38b910b2e0dec59e8bba826702140458b9f175e150436140b38266021404580790152149c5cf8541176e1c6c5d786910f6e02cc3764133811602140548079002607a208ac06f1a62150c18d808b010a2edc0f58b9e819b3b04131826d008e2e5c5d185471721022e0a481c90396022c966808b1a62022c048814900f21fdc08a84bf221a14b406681cb082a0724205831d02664bc40cc4133822a12fc03c8149011602440f487f7221a13e429681cb038a031415480cd021213840998d0c8117022c08ac11509ff01a404841158292045403488b2822b01e40a487f7022a01a404a8ec107da0a1a084c68f021104560a4910d00f2072c0e280c50dd607a408a44e382fe06da08ac26f0bf610542f8840b00d212f4698831d0aa61c443b6852b0f8a1f1c08a43138e4a2eba0f5c71d17550526009803f012104ce3928d08821300f418940cd98f6332401e84e2814b00f43478af8810b021405280790bf610542f8840b1d820424048806f063a142c2a980851d8201e405280cd060204cc2648ca68267029409980cd010a3b04084809100de01e42058415063a142c1808733029209e41f490fd226d05262648d1525b643a2084c0851d82033425f80791b12042402d8057243e150c5fb4109819a12fc03c8d890212150c9724109819a12fc03c8d89021215049724109881602147608415063a033425f80791b1204cc0e481cb25c2052408480730333243c0134149800600c46538c0302923452084c0cd097e01e46c480851d8204cc2648ca71a2a1a2462e40cd814a071c06684dd0ca103360428ec1019a34c40428ec10212016c02b8bf68213102c0428ec1082a0c7409981cb0392033401380b30212029403c91db0332300c65382f50da6266a0ccc219014a01e48ed80851d8204cc018807f0fd21f9c82a8ffb03d613fc27c8549092e4bc40cc44ff814a477403c41eb838a072c63b84ff03d6391a066c109014a01e48ed80851d8204cc20a81c50816072c02a807300de0c7428592e10ec60b8c13c80cd09f221b4018807f0fd21f9c82a8ffb092e1f5c32b878704963302436cc5d194e345467786b121f11f5e01884970cae1a2c1258cba8a17007c35c86910a151d8e3b1871d1a1221b401892d48ec707140e58c931a2a00bc723807f05521fa406690551e0913fe63b8ca7005e1d8c2a44109810a04cc04887d7113a015403c80a50d22105420586b91d8201cc0378ecb063a4b2c03f87e9021213fc5e88bcb178e065c5eb44ff8822102c1d581c7129e329c6298bf70912141c04c891f145613fc537494f93ca253c62e898f17dd0426048801f00f22f9c08449e599de2ffc4c7c5071acd253e2058411076e0e340cb83ab1806141c53747d780aa3b04039806f0fad2276048801f0266021403c80a50d221054205889d0d723b04037831d149e4b84285c6d70e22142c33c489da1ba136405247f7838a072c17180c48e6700bc01881c503960c049658c830a4e2afa18dc1cb038e0c6c03680ec8a1717c420584110bee1d9429587870ccd138e03c81c50396031c06284f905520b8c63d868f0627125c8258af88603138c96b4133810a01e409984cf099233344038cc8826704cc0378bfb010a3b040398c571942016c10b81c703260c045ea8083005602643f484bb09662a24514891d06250c06099807318ae064c20580851d821054037831d003e328402d80a50d7201e434885f11766476c0408cc90fd21f9c82a8ffb2342142c6708cdb0dae1c4433c87330f0e14aa099c0851d82328402d80a500f207240e281cb0122009c0598bb323b608646648c7b0d1e0c04609813318ae064c04087e920aa20b42a48af903d713e45ef4133843201dc1428ccd0be217a42fb8133035a165c0f5864d0c8a2792099c1c90bd2071c0bb8133257e30a40f5819f129d0c0634884c5199a149c3764085802602440258085199213240098091008e0214614804918f6012c66480a5060209b42a38cc4860302140098029014a01e465080f319b63c1c6988bfa81e7004c0608090810b004c04880a500ee021412087b700b61ae40248047009600a400c80790d224b9418080f3183e) (ReplayFast.packedGroup 6 0x1dbc3364d118afa3de2686c6271721342605e82e499f733940bd4cf7a2021d1a455c63f08ce22aa672c34701ee0dea670c4250f49336e3bb87c299af1d543f74cd1880e0d1c666cc691fe533260b181b6998b18d44694cbb8ea20e02095c75102560e02601c70b0e0a300a65bc15918d132ce3a7823707010a8e1518c0a995f08d41bd4cab846a0e02650c40905d9325e031806b0369324e2488510991f087c603436d82c60db2645c12324ad32263cf829f08351b0e3618306801f057c0074bff8dca0a4c15f40c381862ffa11ec23d0e9e0e0263fc76f17bd31de0ac91fe98d3039c8a34c658e7e31862b6915c98bb3fac3d34c5781d2484a611c1c9068e4042072c0e51845314e11d8127070131068988013225930f631f9000987304740968026986b05841b64c31814e49da455c8ab00da3222616c291083530a611783809847037c0134c1f81260a3a609c251064d303e28b901902f5199e1a4866696771b9459d46f78eda1bda605c4f30751301e1a38026980710e48089025069219e25e4c619093a2f242ca4bff8c3a078a5fdc11d004d2fde7ed81e1008e03225f9c1e11fb6011c8964bef8836409414f867897cf00840bd4be39ffa08aa39cc7390cf12f7e31f84670f852f76385867890db186c4364bd78ede09525eac55f21812f4622f841a979720fc93b498f8876263a5e4c5f30a5d2f1e3719282977f04ac2cd4bbb849e0eb25dbc49d0b35096633c876904b20eb25d9c36905d91dce36987988ed31da43b98678974f10ec7ed4ba38c6a154a5cfc45124fd2e6e01c918e81b7017c06d419780b6065a051c1c501452e5e02d9192911b131c4464b93898e375212dc01504b51fde3a887f697231144927473789da1cda0a4cec102912e3633f928081b31a3406c4b8b88c24a3259ec575255d2cce2b692a495e300b45e44acd887648ca460c439245d14e62698538812f00f4460403b8076025a55fc05f23691fbe31587ee8f6f11343db47638c5e1d8a375c62f0dd5125631d8494882b185420a4549807a15224f2c60924b9274e26491ba83ef00ec0fb498f8c3646e24a7c4591561247e80f90d4911307144444883838e220a47dc43703bd0db631e875e81f30db407c41bf8d3e06fa469c07511a51ef602887bc913b11647be486d9fb6078404d906890af04bc0f147f7868a04c47eb47ef88a61ec23ebc24f22851ede313919e8ed718c4230852a8ec713b42b085528ebf118c07581fa8e6f417c2984733887a490a378c45f068a05841e5876f075d1bae30a85610c951b0e7f387b30f5e176c1c9885a8067154c2f2864a8023026401980108d1311747ff466d8c7e119c29546578ea249122fdc16108be0eaa2f8cff30ca114d620783ff045e0b9a285c43907c608bc8ec922e892b1c243b5858c882b13b42b08534878b0f142a943f38e0619e21e2c06f22610e9e3b591d28687119c813431b89da17f429085528627147429485fc83db0fcc40940f981f21cda0f5c05b1e0107a682a882d0fdd06fe0278e3482ab3eec31a84e10d2a43b48a286190ada482a0a4c69509b23b2c03a84ad214e04ce30c84ed1009045603280f7035605ea079c1fd040a286a06cc3630455022e06c86bd176e1b145cd866d0cca1a9c0458baf00f203cc5c6830300be092c4188ffb105a22dc08a90cb0de22e9c291813281e7036435e8bb701162ebc2a1813281b3022c5d780f301b2131c5d340d981162ebc06c8bb7026603cc25f807902922eec7ea869b0faa148c25384ab002612f42d08b971722036403c8bc30de60454414909b20fa15e42f8840b0ef61e243e18ba306ba06841e288570b95052607984bf00f21a6c06c8bb701162ebc2f485f70e7e052402787191756148c2cc84a6829301e40458baf01b22edc403813281e7022c5d780d9176e03cc099c719175503ce0458baf01b22edc354808500f206fc03c80d9176e022c5d780f320aa1bcc291814881e7022c5d786a900f222e48658b33174d03660458baf00f21b5c0798bbf0d56055406c81e9177619fc36688b920aa20b408a88fb174e04cc37941e9810a01e434c86ef0dda0aa416b84f90a462e5c0848ba681b305540458baf01e62efc35580790dae021406c86990dde06fe16b81151d7e2e5a06cc15501162ebc0798bbf0d5601e436b8bbb0cfe1b3445c882d022a036427481998d361bba06cc0d902ab022c5d78541099a2eaa079cbc301e612fc0458baf010a01e477f82f106220c545cd8b8d0ef61ab402f8bbb049619fc1d34149974e04ce27c852713a600dc5c5411581162ebc042807905520b7416b8b8b172e00d444540f3849a2e4c2a88b8d00ba2f0c0458baf010a01e477f87830ef60c442a08ba317762e6c5d584cd20c503061c688328167148c37640a980d605fa045c08504d21054205808b0a8602a42a083268153021404584dd04fe2e8c5cd8543171a017c2a08bb70d620c0c125883510be02a4039824d21522efc2d0838f0ec21cc45e18787177502a65cd808b0a862e342a08bb70606021413f8ba3081610440e38b9307560e340f38b0681172e6c35c8079010a072c0e3808b00de15445db86b1016612f413a827f0b422e5c5d180ed05e20cd40798ba7022a2e4405480c0822b22948f9882317263fec1268249071e2efa079cba3172e1ae425e85a101e62e441ae81a123e6)))) (q (q (ReplayFast.packedGroup 6 0x14ac09e86f9213a28c43aa8a1b0caa291419682930852070c224834107f61fec42881e70739051e31d907514ea299c1d381470143028470443a7925e18ec09e870308b614ac1dd8a030d860e9a0a3ca67143618ec83a8a7507d22c9c52b892f0c76116c2958755027a1c0c19283a7153a051c50186c38d8608e465b4147838211241a08147073a213c968905d148907ee1f481faa3732e447e2d031178d07ee0fd8484908740c43d341fb87d207ec518833b0672299c1948aa114ae114437f8a450dca46e495788f1251507ee1f4845906760ce45338329148a295c1498aa108a21bfc21386e523724abc4788843172234347e283070bb62a74068838903f629d2988c699256b4ad4376530f82ca095c1d84b338c362cca986c61b03c143068608678a6170f5c12780dd0d114c263508752a60f1a7411f53058d9e1e5a297c7bd047e1a7429740a9a60202a284ec43708b64a3273bc021069639da659c3e3196534261188d089a2b02f409081da81fb119c68a832502f5028633684371e02119c31f85170746375446c80cf038a1e6c07e841b01420b2c0ed832521391b0e336876507da18fc80080cf11b238bc2338cb71aa2023436153018042007407647398e7217f207ec0fd26014c0e1f08235011a0a12980c73b069d4bfe8fb921ca5fb0a4c42352fb8da2023411c828aa5f303a41905175885245d297bd119067945d63059174a5eb1a643a952f38e8a040c8ef52d98c3a048496c51d382b6474a437c86f0f6d4bc621283b913ca4bbe80690e2a5db1d4490a51ad852646b2975c14f237546e68dc92bf1f154b9e01f81b2818710f406148578c3610f405e885695f7116457d52e588b23b9a86ac44d21a94b8621a91e4855f18e48cd40d7884e0abc1af835301ad4b7e296859aa5bb0c0c7914365883e0d9296dc3ff03c14b6605f81dc916b085c45a8248a5af10943d352d5809644b2783cc691e0e009a875c6c121d54b4614984270fb1382621b8e08a59f10ac3d447d787ae1f5a886d10d17454b361dd8364a59702f40f14359a0a61f641ac82bea55f1b942178feb255e4b262eb87a6a57f40fc36b9220a55f0a4c21790530fb20d4c5ff528d87d2120259dc6e31675333631e81c5204a187444484ed20323332942c6f9206d4a0e127927f87aa17ea93cc3d70759498e11982869abf0b9436b8d5ea183008c00f80ec860b0fe419f90c106091f0e3b787c28cab10d432a503b886a0cec81d459d8c3217f428f859ca32f11248cb525d82ca0eaa1a6c34d0759225e2f08896a06f0cd4127845d206d496e26f8094a23f113486a875b028e447a88ec44d223a0e7a92cc46301d64b128f8d1f10509495e0108017018d49463a28609021e477a927c45524b5435631390d4a48b0f5c21a833b2509418e831830ea33f0c3c3aa919ea48710ac5e3523384620234147522f8eea1e5a912c03f018d48863328710a05b116481651158676116421a9114a43f051c8dd4c2d985a216a1d7c34b075d22163ad8884a39b0a1c8e6828ca4274a2c37c8326a3ef033c18a88d899b7118466d51f58d7219e2613cc270fb1476e8ed8688a3c711843b787c70a55477612080d10639476e20787d6a3b3023495951d386961f5a18bc3150679028618b80a0a35b112437f86272359473602192b2a37711343ad911f0f6d0c2e18580dca3731bfc7c651b58d2e0ba28cfc73f0f25464e0b482cca31f1d343a48bdca2fb1d343cc517b8c22044c93151798d6e1de28a3c457066e11fa8a2c74d0cf1450e0118019018d4506024804706f544fe21082be97bb1c145ee4d3ba20634ec064510d8962159a161c421058504d60098134a207006c00980c890cf144443385d4a1fb0a8405c84f0a1f31a5c34983808a4f149c37950f58d321bba879c071064143a61509286a1bb13cc40247a3a2aa1e8a162d1550589436634e86eea1ab1d6c3da4259868a1d3c3a58258a1a71e7c879470d8e0e1c3433c509782de05ac01342a78c32425a050c0a1054d43162ba85fc995f10ec0968cae999b18f466650c184820eaa5fdc98f0876071430e8ec91112096c5fd8ba6a143086410f837ca1331bfc6a750898aa613cc912505b8ea2186c82d507588c249e2833c37b0d420dfa831c73f0f31334631e8cd0a0bf10bc16191550f51348622f8d2097a30d145e8505b82623fc2825c60d24b132ae143828f00ce41c2361c6d10515174e2e987a68cc7114442086c2848b049c6554243848a090c33150278f8e3452808c44910b53ffe3e392949faf11447e2c6ff06113e9622c8ff28ba7174c3d941fb8c7205cc0fd4f658c7a4002799c0d111a13c3646f8fe71a193c2614d833505cd3c1e0af90148fbb05943ee4f05887208ec6844f0188b2120235fc6bf0e213bfe20384808bdb17b4776c0b721013bae63490149d9b1cfc1be4ecb8ae61d9c3a586669d7f033c3c18bde9d1b0d141d54e35831235f26fcc63d1bab145c0358ff29b8f10e409680bd03b536de46f8fe70f6d359e87787a0981701940ba43898712302a6acc03f0129355e2bb85fc802316040084d518c7612541f9849886d30da420d4c0b88920e3c17d8eec853f0a7c6054cb78c7a145c65b8ff29a9b10e411d812d06f534fe22d84809a77005c0bd4d3186763f8a696c4bf0d9934a6147828700ce44a2690c16f24a1300e2328c029a2b) (q (ReplayFast.packedGroup 6 0x306c2a08679262635a410c821b0a460bb464f8cc3064e357415d8303130d02d638a8543097e093489c80970f0a1df43c080b51ada31cc60c81950bbe052466085f717860a0427f45f7871a00ac0cb8fa719d609d464e45df98e606546b685e90bee2b6c02780450372312c2cc85de816b12fc39c80b487131bfc1c440b5829202d239cc4bf0a7e150c3be86b70026013c2a084bd0b4e0c6c85b934f0acd1c562a184bf049a44e404b877d0f022fb46fe8beb1b9e37140aa819500ba35cc38a8ddf04c605246ed804f1736372238ad1390f02025c25f824d1b9e06545f5877d1bfa2fb4120838d016a00a40288fa71bb502d629f824d0da21e143be86b70f0212b425583010a4214648a68ff12152007c2a080b48a5b0d7c78788292136382a28fcbcd1e1d126e0d481a11af912661ae835f1cf908a61148da7098236ba114c4cf09923e6a06ac02f1f4d02d630c91e11fe217ac2fa856f0e72421c2078409075612643bc4097816a12fc04b87850efa1e047c786d101aa013c02880451cce3bbc6cf80d91056460c1268af11d41035625f8d070936367c2678f8322d6201c2a1824d0292379c7c58e1f1d423c9401580570132064c03d87e90fce20b406a822905ea14b224dcd051a0e055205ac7810f0a341c04b8d05016a05546cf42b780c6025205ac7810f0a341c04b877d00ee126c750819309b221f40a48f251de613e402c86d10a3e3e0c8b588070a86379c7c58e1f0056026403e87e90fea02d415d82b70a5b3bbc13a8f468a3f1e043be87850da2025c24d84d900ee3a840c9887d1de6155444a84ad1a0a341c3ae852d0a3e3e2c8a6854d0e2a3e323aec0970da213643c0877d0f0a01dc24d8ea1032621f425686b71de622542c4861900b234146838de70eba00ac189807d0b5a1f9c25e920500de153470f8ef71f19225603b8ea1032606e44fd487d9f1e013c02883810372399c77783631595126e04b84d90499025e3c087851ef21df47c780971b3e274c43e87f10062126c03f80591d421b4c12647df912a169204bc7810f0a025c1408f46812f1e043c2849b0efa3e3c7bc8d110da23b147c5827b1dde00f48d0887310fa3fec3ef86d304de025c79282a9207e3e343f98061049a4d7a762c7810f0a3b143c0877d0f0a34447bc849b012e0acc762c27b1ddd126e3c2877d0f023e3c7bc868b1a22341468384bf099213046cf8f830a8609347dd8e1f1d4215042d385ad00ba14ec7c685fd05023d1c13d826f1dde3c9401e87f310624154416849b1d8a029406c84f91bce0aa473381d901954d8e7bc8fad1dfa3aac9b18f2aa6bf3ae4750935f1d1d4d8e0ca838d06be0f029b0c7470cbe3a2a9afc03d1e1d4406880822a9aff063c6bf535d88ce145a9adc8f11fd6209a688cd111f1d4c3621b930ca6b33c0432853578c3216529aac55b150904d600e8134a6a74d4c0d484c91ef14d4e6cf8195049a360a9a8c4332656120248fc41f06621b9448f41e38c2e078a9a7c6131fe14d3600a8013011e0fea90fc341243d4d2e2b190cea42b0d141e59214a6930cec21a8e7ea68f118c31f88d90a2e05640725345866211ba9a1d11915d54d061dc846ea2430a4c8908b90a54b114c0f751d38c364a9212dc1c504b520f6225883ca1d30f548e9424587c2091263bc11b18ed1fde21d87f681b300e406c470781c643a2151c70705454cfe017800aa05f18ac81740d580ba035256ac42515a93a0e0358e82a52701cc9494c8f887630e46478382a67b113459f4e8da14a09347464b49888e110c2208b4882570f9409548c98232232299dc69f095d4ce6311862514654cde234841aa66b01cc25e53338d8a19e2991c04b09552c169918b04854b0a941d4533190d611ba997c66509794cb62038ff2a657101c1fe837c8043008400b80c8a64f086499351078866441a079c64101e52f460e38bd0960b2c144fd532998723f6a993c21d05cd4c961268794a647171c2e089fea6431cfc3d0531f93f2170c53e48c98aea23226f9c2b3056237ca98ec5d5143d4c5684284a721761a7c1c05247a62a12a25bdc69509592b6e11a804f07010e7e2269247073d2b6656d8ad90b7a2dea56dc5c30b6a2b6a98dc1f905154c665238a5906562a0a079c0f313de082c50340f381e608044f65317946608145025315887604b402581da9c93086472453138956006433c4b218dd20a4c82f4b0396061ba459048c9868e2322076c015002603b296aca79041a284a961c63b17be119c126851697df10e45f74e4984360a12598c69b094d19862868b308123198404842ff836206bc7244035806a0bfa6ffc79b068a37fa957c127023231a28a2d2c31422082c4fc45358a6a0f84460406d80d601b47464aeb95d608341038a06a13b14ec4025075a5aa165a82ec43b038a301e8128c070835382650f832b14412f9e5f38205041e289a5f3c9ef040e27e2582c5c3150d2b0600d8be6907b18a40a781ee8e931d248a247fb8aa617f42b7870c8e0749b441e8b908d87110c3158331083e0a4c5c888f111f2414c96887e5227e0d4c237465588563f121fdd06503790e9e58281fd158107ee37380af0581051e0fd863b08b62c9c5338a5720ea29d41a08449028e28c40e183a70776280c9378a1b0caa2914149832d08521844372885b1076237c1af92ce874f41d453a8a6708b6) (ReplayFast.packedGroup 6 0x104c206826104ee0eb413d80430f3e1e7410c8115194a02a43fac5ef0bce024c26f8cad0c9a19140d38ad2822b09841398277006e003417b8413081a0eb43fa84db0962154408a8d17105e310a3fac27b04c209dc1788413081a0eb4021879f0f3a0864054c7950d4219e425c88bf196e02a2006cffb081a104c6518cc70d5a372c62c87f51172415440f83ad19ce0e3c884824900be2ff43cd800d1996136c2a88b730dfe3372006c001008620bc00691a1185615e46718379035644ca40fcffb198e1fd445c90551b9631643cf85f9083217bc2f382190d82093487584b509be1a743508ccb199e33642498ce2806f09cc130827b116e00dc66987f51945201e66e8719199d1fd635686cd234a1a0466c8ccb096a139466786858e321af466e4037916e21cc1308747006d12d63cf879d04321a8c33c44938d0a15f42828492806f09ec1308cb104ee09cc3cf84170bf210642f7840d0bce17d410c87f51a1e12d46a290eb0cf61a7435082330b2a34f46a1857d2342124c01b84f90a0a2f84693917f09be0c7460682f5169d12d613d826104e609dc3fa8d0f091232c467c879f0f3a103420982190eaa1acc1c783ad096a19e433d869d0d4234f46a181f70e6230ec4038d41103e214e17a85511819207e658838f0d6601a420b840d049220d442f87610b423b9408a85510126319c18e81951585201e17b86d5116912d6658838f082e103435e831f1a820bdc5a084b501262d1c56185a30342319c08a8c3a8feb32c467c879f082e17e43ce84190bde10342f3841304321a8c26d90eb0cf235141d686bd071e0c7c6a082f716811d1e021879f0f3a08643a386a30cf21af4390871b0e4a353c4038d2e8e8f1e7c3ce82190e8e19e435386bd11fa1d7638d8d168e8f1a7435087390d5a1cee3908cb48e731c848a98d528e2b1c94656465f8e4a34ba2fbccfd09ca33d22efc6810cfe346a2d6c69f269d169e21b81da8a5b15f4345874689df1e6c601449b8a2e1942116c4671ffd08a631984590a2d065e276908e81ab00c43439226816b00e4346822c8007025c3be8781097e02d400180d504f60a041378f2b1e6e3b3c791803d06be3c3c12688291d26426c0ca8e0a81ab02d425f87850f024d4c3c080b50452000c04b877d01aa065c13484c91b21065e3c0877d012e02d4001822901aa132439c8dbd1b2e363401e852c81ab3eb47958da704c6150c77e8e27005e3e244128f0e80071e043be8785012e02d425f849b1f5a000c140827526a6369c77e802f049a13bc7d3400381aa3e6c25f8f530a86389c02f82f50b4e369c1268eab071a065c123800323f5169e0d38fad04f63bf41af824d1d56150486486b11f5513be1c68eaa893712fc1268781012e02d43c284c9097e13bc24d827b04ea08a49a98d831b2e150c1c680611aea0bd4123883521360f0c2368d9689df1e043be8097016a1e1406a84c904823efc75c8dbd0a860e341408fbb1c663db42a0877505ea0c84525449b8f021df404b80b50f0a03542be868b0992126c01e835f1e1e16b441188291d5a360c7fd88cd0a860a043a38e031d3a197c55f449b8f021df404b80b50f0a03541208c9f1d1e32740058d8d071a150c29f82811f76384c77085410eea169c17a853b06422d142fe81330c26443206ac4bf0aaa08a413d826f1f7609342d080d509823eb477e93631d56214c1c68061032a47ac8e38fa681ab130479540b5812e1e143be8781016a177c06a8715097e133c2fb8739049a13bc0ca849a8e7309ec1318d908937126c1378cc102a9126e26784bf1b223634469814906be2b6c027849b1afa06e49a791168e2b12fc7df8f2f04de098c6d7933f001609340d48f0f09de20ac02c881e8b5b065427f40d58bbe02d43be87810bee03542d68d37193a133c13d8bc28b5b1e043be80b50bbe17dc06a84bf049a13bc04b86d10d6e065438a84cf001608648c6908504ea15e47ad84ff06c239bc2c485ad097a01bc77d854d1c523ef40cb86b1000643ea38ac5df02aa1e043be80b50bee035425f824d09de025c6d78d8d231a09d42bc8d9709fe0d846be85890e2916b63b385ad0e7219e238ac1551df6153438e8dba89ff0e341e0885309fe3fec44d45f79f7e35b426781551b79035604b8781016a177c25f824d09de0e34368835f0d1a035420181550e2a12b42bc84ff032a0f0227fc85510a6232c7fd936089df3ab463984cf02aa360a06ac7810d6e1df43c286d1097e177c1208221012e13fc277838d01a913be56d838126560df474684ad09561624208873b0c3219e427785fd0b5a35443bc40d5812e0d7c25f824d0bbe02d436887850f0217dc7dd8715095a12ac27686eb0eba03543fa849b229a104420583aa8937126c0dc855b159d1fd62ad863d16262d8c0a281bb159d03566d7819501a91d765ac85bb16b517de04b835f0bbe02d425f86d10efa1adc3c087670eea169c2d686790bee055438a84ad0956478439cc4ef22991c56014804f09363e9a2fbc5e91a6e192c2ad8b5a89ff0884126821f003e006425e84ad09561dd409984031ada31cc1be835f09fd177e05a84bf012e1b443c2877d0d6e1e04202879d0f3e35bc69c8679099e086410d90a1178a327c6618fbb049a0d7c3ba8c7509ff0e344d240b5897e1b4435b87812272150c38a80b5081a10143ce84170f3e))) (q (ReplayFast.packedGroup 6 0x1acc0068ba50912016c10b879f0f3a1e6c10c86790d3a1a8467e8d0106661cc445c88b711623fec36a824b19fe0bc438842d98f3e17e43ce84190bde179c3cd824d0b621b0487584bf0ef219ec3688387106633e201bc00d006e09d416c8ba5194a33e462d805b0d5a21546818ad3158633c447e88bd2306064c4294ad3899633c4561c6c10969215600682d9174a329402d8c5b006e09d467c9189106e3fec8c188b710aa134c5c68d011ac630bc016916690ab00dc13a82d919f20b5c42a871f19f9215601b827505b233e46528c5b231220c482a800d174a0b5c16a8cfd17b204143a385098e2633fa082c02b0cfa041216cc03704ea142416c88551962319c02d91c3032220dc8c18ac31a1e00c403d4ac384ea32c48e188372306064456187bd06a222b2561c2751962016c16a88cd17c1215601b850910aa21f45618acf8e2632d2561c87d05b2016c8e1883723061c4c6358191115a0d4456188531a252b0e43e87bd05aa2f94466c02b00f5232e6568ca912ee32d242ac509006e0b64355887d10aa32d462a8cb90cfa1c7c02c819111961b3445e918310a61d1a42ac87d0d56016c8848ffb116e21546368c6b234a1c7c465c4cb0e8d21f63cf887c90ab016c42a91088e8f1af425a874685b309d40068bb1173a2e5416c88bf912a1af45dc48958f3e1c4c5da887d85ae436216cc00d0f3e1e7410c84b517520b642618bad0cf21a745da871310e715045dc4509806e09d4006850917622e745ca8bc10d5a372c3608ffb096a22dc8658ba88a131e7c2fc84190bde179c10c85091962315465f805903221b0487584b50d4232a465e887310a5142628486c11a8a31c46e58855832220dc8c184d30105214e265916c8a13016c3cf879d043212d433c867b0d42214c28486ad00b603043668c5f18de215445c450990a6319c6878d43032200c428448738fd2215682a89d290a7134c08ac4c91a1d00de006828d0d9e0864006828d0d2e1e7c3ce8678801b1e7c2fc84190bde179c10c8273001a00dc08a86c121d612d434e84c719961d8e3908d12822b098413b8115006e003425f8273008617bc2fa80690b663b9425e86650ec51eee26384cd1a151d8e20684bf080a17bc23e851710a6150c3b184c70f751d8e20285e709563be43b181e10eb9214e2668c63199e32b47718cf48f77317c6548cf11dc6332a3aecaeb14622a040ff8a1a8e8f15046854115822a003425f824d006e09dc139827b0f3e1e7410c87950d4219e435e84c70eba332a08ac41704e612d435e800d097e010c35190ed04ee093401b827b080a13343a384e51df20bac08a4747999e173638d8d2e822b42ac11f40a98e3635a201bc27304f6334c1308cb104ee02a401b8cb119f2319c1c68413081a0eac20b85cd0aa20c7c08a45cd996233e4633838d082610341d584170e8d02a613d8261196209dc67c800d097e09cc20b840d082609346a283ad071e02a42e68747863a04566698cf9080a103408a45cd815209ec1308cb104ee33e400684bf049a35141c78413081a0eb41398cd3082e10142a8831f022b11f42368b3e815309cc13d8cd304c232c401bc2f701510036006827b006e3fec13b8cf904c232c41398cd3022a319c3ce879b0b9a303417a805f157e091c88486a7070e22546a245cd84f609841398277001a334c01b8ffb19f232c43cf85f9083217bc2f382190aa2350435882f7049217341c790eb1a8917366a08cd30d3a124e38b8d3c822b01841c687f3048e02a64298d40801b00dc7fd827704e6098400687471172415405481150d5a3c0c24980611d161fcc43e449398b62fc42e68c710f3e17e420c85ef0bce086436090eb096a1a743508c5f18d631bc249854318c517361c7824905ee154463641158152098462a8277194a104c20683ab04e600dc0068747117641f48e585ef0bea04543608cbf0b66168c1c887bb01262dba08ac5cd0f3e1e7410c84b50cf232a43508cbd022a32fc1c887310b461d8208ac79d0f3604543bc45cd8f3e1e743cd82190d4e1aac25a8679197e32a43508779197a04562d0857d032a1732054c26104e609dc01b800d0e8e22e482a80a90d4e1ab408a40a984c209cc13b8037001a3fec3ce879b015221547819223070e21cc44dc6c1112b16c43bc4873806e3fec3f9827710e621f6600855119fd21ce01b8ffb0fe6442460b85511ac92156130827704e600dc00687471172415408a87158d7a215208ac26100861e7c3ce85e70bea086425a867919521a8411b8cbd03ee30940d580f71c0902a6130827304ee00dc0068747117241547fd879f0bf21e7420c85ef0bce1e6c10c800101521b042d890eb096a1de43508233070e045465491a11979045612482f1080a103496940a984c209dc1398037001a02a438a811490ab1c6c65c47f58e7e1b7c3d047158a861c542a187f5103f1c9467a47f5871e1c9469a4115815209841398277006e00347fd81151e06305c1c78c00822b17bc2068725195a137c2f840a9882610341308277075a09cc01b800d1ff61e7c20b879d043202a418e8a4b022a3c0c17b8c150d7a12d433c8c050d3a15048228c110a0a302208ac79f0f3a08645fc82f919721af425a867919521a742a09045196a141465640a9882610341308277075a09cc01b8ffb082e02a41248ca517d21fd45a040a985e2) (q (ReplayFast.packedGroup 6 0x98c05486c5096a0354263821081ab2ea42698d0e815701640c888528153086401b818b0d3a02ac12e82630152334c66c8ccf0e26150466e40a9806e098c12f80a9015608640c5869d0d4203540828d2703a71c846954105820a1c8438d85411a9d04160188cf91a8606a40ab91a081ab035401b825d04c608646878ccb03161a743b140d5806e086406a40ab806e086405586a1031502ae054803704be098c006821901561b140c584b50cf6041438f8d0f18ce00c42828059189d04162aa84e9264902ae01b821901560356351818a8157035405580a9006e097c12e81d30d3a08e411b8cfd1a2633646a98739117222f482a9183020a07dc43b80830af230fc2e48c6a83a700dc10c818b8f3e1e7499940d5806e098c3cf879d043234f4362869d0cf102ae01b826304ba035401b825d0f3e17e420c85ef0bce086405587250d56339c66c869d21d502ae01b825d04c61e746698d3d0e3a1a740558d4081ab1c8c38f8cd2815300dc12e8263001a1e7c3ce821917622e8436286790d3a1c845da4037801a00dc13880d50152328c5ce818b19521e7c2fc84190bde179c10c81d3197e43ac34e873a83a7132c34080310f3a1aac940882f1172309482a836f020a46842bc93091979062e054803704e2328c06a8715096902a6054800d006e09c45d080d5031622dc7fd8f03171e1544054800d177200dc1388ba10e3603520c5c0a9001a062c5d486a3006e09c45d080d50d5a1e7c0e991a5176a1c9437685231759074e054800d03162ea401b82711742035425f81d2846b13345d641d38e4a1c845d687d51769062e006803704e202a45d080d50d5a1a0436684c30e3621cc5d640a983163fec45b8837230620c482a80d5006e09c405481d305b212d20e9c2d5015302a411a85df03a508d63ce83710d421d4c2bc87891a46041634084cb237d02a62aa848f020a02a411a4105891e155408280a9848e1e2405441058d5a041469687d4820b135c3518417080a179c2fa918d1df21664175810485b30b64392868485b3333c35e85cc85ab0b5426884cb1a150b5616c8ccb04f31c94685418b81aa134c0c540a98e8e02a211ac67d0cfe354c4bb8d328317035401b823503161e24691803104f1062e06a823505aa22f48c1818b05b300c43e7418b80b600dc13880d5046a062c3f98f031a2e154460242d58bbe02c20c5c6ad00b6332c018868104f2338c3668681117222f482a9183237e07dc429857918560604026836f027203dc0c58c5884f31a043ce83710d421d4c2bc9227208602c211ac0d5006e09c43cf85f9083217bc2f382190d4608d432c90eb19ce2e34671878919d9091e351879d06e21d4c2c98539185508d602d80d50fe608d432f86bd096908d606a872100b61fcc25a86bd12ee353a082c36f0f79035601b82791962003413883e3020a084406a8d0e842313245d8410587c609e40068bb100b609c4669879f0f3a086406a8d0f006201fc3f487e720aa3fec3f98d410d7a19e433d869d092e34f428285411a4d03563de84b519a61af46a080d517c20b8c24940d5896a1af46a08cd3082e101405382eb12ee1c746934037801a1034209803705b204141998235051a32c406a83ad1a8a143402882110d2e091c61d42119a8a470c41b918300b60b545f0802b0421143606a8d45071e1e7c2fc879d0bce1e6c10c8d0f0dea08cc16b82d5066a19e469e853717c21af42868b431a821bfc5ba46f5806235148e188372306016c34b8c3b033a132404046979ac61e52123c19d114222b46a18351256503562f780d50432179c3cf85f9083243aa06ac6650d3a1a8411c86a3046e34f46878d4300b61e7c3ce879b049a16c425f8779070e035491182470d620bc43888d4081ab00c4418883720aa460c0fb80d5010230ec2bc85c9830244ca11ac21904690cce082800d04322ec411ac69703471e7c3ce91f4820b0b6401b800d0d8e0a341998105173a2ea40d1805f171e22542a88bb88093012416a912c83470034356879d0f36172445b8ffb2212488c5e0838711350416199800d0d8e0a3416c803704320414654805b0346470c7fd88b70dea134468585411a2e1c4c11a46f58d5a469411ac87d1a25068e3ce879b1a3e21542d886c1049a19ec3bc84bf070e20ca082c00d0d8e0a3434084cb020a415445c86cd01621aa443e8cb9196a150438f8cac820b0b6408284cb0d02068c8c188bd016208d20d1c2d9020a08d402d81a310a508d64e98cbc820b132c34080310f3e1e7435088bf0d561b3445c88b7117a41547fd9183237e125c8e1857909f21d4c11a822f06f21bd46128cb5033a04140408bd300ae44b45fc48bf8d42132c340879f0bf21e7420c85ef0bce086433c90eb0d4e1b3445c88bd20aa460c8df88bf0af20de43a948bf997e312402d819d10a521563cf85f9083217bc2f390eb1a3d1b563898d52866712d400686c7051a22fc00686c7051a0b6443e84b50d461e7c2fc84190bde179c10c90eb0d7a0ccc32ecd650e260012199c4b50d7a0ccc6a78cb90cfa016c269865c86671a8c24787130e32232c69591c322d620dc5f291830056134c5cb42d9801a0b6467884b50d721af414686d519f10b663cf879d04320b6467c869723e90b666528219006e00345d2805b05b2340c363828d06661af436accff0e2621f467e43338d02) (ReplayFast.packedGroup 6 0x43d427c8d330a92415445c8b8d0f0634d2084c4cb001a002c01e879f0212222c27c882b0dda21ec34c89d31a6509c617f840d04f209c42a892c485ff003420b85f9080a179c29892e284e301a420b840d04f209c401f84130bea026c17f809486e70f5c83843118652003414442798f3e1e6c35e871084e309ac18e424783d2091c13c8d0e848f07a402a82470e421c8c69342479a5634f426187891a7a00343cf879d0d4a354c12386a70d5a19e410d8cb4848f0034648803d042107a63c68054835f150c2f84055848e35c42f7840d082617d40d78d2300aa31d42d985a311a6330c1da839716de131c2648d491f762f1202ac1af1a46091c6b8805503d2352413884c905062f12138c073048e35c40d781e91a921ae43cf879d0da20c4433c41e9801a327c691868f007a01543ce86ab098e084441790cb1ade313445c837301ee06b482a81e904e2011c2bc92f50a6d06be12384190d8a1ae46a4847f00e606bc12384190d8a1ae423f8cc30cc2124c5e241af80aa134c0d78bc488ff35c46a48cc318ea168c1cb87ff0d6e1e3a20cc2471ae2003464f85ef0bea10646a4868308fe4a0445b8ffb0d2631d42d9918911a6330a349c2471ae210646a4800d193e1a0c23f9281117220b402a8493178a00bc44586611986086c0c582650d362dd2330c00d193e35c46a48683250200bc45e91830f9d124e0398055035f01140d7809488ff10646a484d3099a2f1460c8d388833091c02a879f0f3a17bc2fa8695220a19e498984bd00321bac2d984ad062200942f3878b1fe206b420c83d702e9106620c85c704fe0fa46769259139e0cbc4d0441984fe0fa46769259128a0cbc49e4311804a015413f8ced07da0f5c1f48175138a4964197899a848f01541db8247012e3522123c247178a092426684c7185234e2124c24d08fd091e02a824d18ea064c0068c9f005e134c02c8081230622f434180b10d9a330c3548d6904ca15041248cec80ab003464f8d07048e2f1402a84190cc235243418693049a31d42698059092603048c18cc3117a44a4366828f0d520c446b446938d261984006824705151ade7ea8c4c8d2719843c88d490832091c006821b031607e434c828f0622305a330c6610f261a4c0d186611ae2091c5e28d07035210640068c9f0436330c1c788ad13760d742648c4d1faa348a330cd07001a327c3cf879d080a104c35b86d10efa000c33c8d6f06fa0d7c4d544198cc21064469840d0826470412687968cc3106410d818b1a0e003464f8247178a00bc34986951ade348c787882b10f6274a20cc40d08260eb412683aa80ab01d402a801f1a0e1e7c2fc84190bde179c66186611ae201cc8758c750da21e6434f838d1a922e4c691466180e6341c0068c9f048e2f140178cc300aa442441b918318ea064403d424780d2091a124c7251a71091e1248cc3048e1e5c10d86610315091e1248cc310be000c1248cc310be086c3cf8d49098e348c123879890bf10342f7849b0436062c12687970cc31a4c3c9447f8bde103424d42498cc2092463a8d07071a1034209824107561e7c3ce847f0d82217c00186d1137619e242fc241001a0a1a23fc241001a17bc2fa85b3119d09261208d070cc233b4202840d08fe104c124883510be09346b883ad0d660e3c3cb879f0f3a429c35c85a10ec21cc46b786930cf211b44db4249849a35c43598249157e35a42a88c1a8cc3198460282811a92131c614cd23183315042728c179ad21c4c6ae4c05980a305c1408d48982f341c0068c9f0d061ab436688b9116e20b47fd90cd1b96313463a8c15808230460328c09835602525f6c8b9016119866838661050235243cb8bed180b099c6614bed801a327c34186ad0d9a22dc7fd8dcb049a31d2330cd39050213346a445379a4635740068c9f082e17e420285e717da0bb429b82bb0cc1300e07d901907fa3f6a5fec56d0b290bae17582e7013641e25fcc431015e40d25f8c40f08020dea573c01722dd2a965528ae704162ab2552c201040a2a925f5c435067640b25f4c62317212f9670e92dd1ed52f6e21a903c97a70ce456d4bcd88a244825dfc4371cfd2e6e15d82b11ead2e5622b904c971f1b9c5cf4b759aba0acc6764b41882e2d025b1c44724352256219889496b310d48164b4f885e210e421928a968f1bb47844b41801a0b9a589c43720792b6e21b847c95a710945e34ac387ae48d247ec45b11f925de2ac935491fb1f1c93740fd81fa4d72465c467064922fe3a88bbe9143093c1eb828691370ac40ea4895878e394243ec4671ef921de5e386e311ce21d42884873884a495242ac42b203e27923f9c45924f51f561f18c288ec73fac4f247478c46497a39dc71121311ce630a8561219d1c561b886508deb151432946a388661d4a34bc45923291a16319865f8c2e193a32cc77b019d177e2f08fda8b9318bc2fe45939ffa3c3a25ac731096914b63089249104d1436219848284930e3c17b8248896b1a3401e91010a5901fe02b84d100fd124e02c802f032202021b8c6330c9d0cce21786e50c061e9a16cc1a107810b5636b92210dd909c601e9226848f1b048cc405180a21a8c84a42398c9a1f32108d1a12086432a0fbc79f0f360c4435f4105a30a23f206ac0f317b6280a054cbe714062a041018a30806f45145018a810412286a006c00d006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1043c08c110bde17d408ac5b31f7504262d18a72810300340408c8119320d846104081988e0d7c1b18c2e80ff0e4465f40678d9e480201dc00700aa00ec03f8067001a104c202837b19a633e4206847d00f711b452e406780fe01ec0068287191a33e466984050bde103423e846d00ce06ac24d808102120aa41598d3d1b12343c26085271a4d0426669846d030200346468a3b0212343c15680a48103334c0068c8d082e10145f082e5056228ea033c04100ce025203fc00d191a33e403d828700ce0d7461d835f1a8617bc2fa807f0356234c3bd85b280ff0034646835d23fa30ea03dc00d051d00ee006800700760a2c2f7840d00f6126c5d8807b022a086c0c58cf918ce064402c800d191a00bc34f851f1a8501ee10d8bb100e209340c5807b099201fa03dccf900f601fe687869f0f2901ee0d4800d191a17bc20685471e2e30ec6a180f70d3234f45958be1008e009c04d85f08077001c01d807b04ce00346468cf91962436c02080451876343c1ae88a51052426c1268d45071e0b6203dc00d191a001c67c8055080a104c633807b06a20df41bd8fd51a1e099c347803d1962018411588231ff644243bd8d4480f700ec0068c8d000e33e403d835d18760104893407b8076001c1338c6719f2103420983ab19620e340c68ac88077001c01d8d27001a323467c84050bde10342f3841300f606ac1bd8c3b0c9a0d74322824d1a8a099c65883ad071e2d6a03dc40d0bde126c003803b1a4e00346468cf9080a179c209807b1a1e19340db86451faa0df46a1835f14cd01ee2608d26807700346468cf9080a104c2a08d4100f600ec1be837b1faa06ac1338d0f18ce32c4347803d0d622f8c745407b8a8235040068c8d19f21e7c1af835d1a8630ec7ea81ab1a1e099c6338cb10d623a2c418882d014a0aa487a86e51a7900ee20285e70bea01ec0d58c3b1fb600ec68785970afe298a03dccf9081a104c6338267075632c41c68a5a807730ec0068c8d082e101402284e503a634f42928be105da073c15d8aee800f001c01d81e900aa01ec5d8827d007607a4003805500f62ec42a18c0d0a8235040f58cb1048e334c3588e8917c101ee0068c8d005e0204669847b0f121e0c6a18d45034a1a342a08d410d5e0994658805b00f61fa43f3882d1ff62be403f824a81030ca40f5800d00ee0ca4144403b8472020400381e905fa00ea17fcaa5074e2bca17ec541062209c638d87211a9e131c2728d16848f01a41f68d5884730204194800703d7105c2069077048d02ce2f7840d0be1020600381e900aa02040598ca30f06105c2f7840d0bea234c2d99077074207e2059c00d04820a2401d84c7199615042728cdd0e263362040c0070076134c13e879f098e2ea42a08bb90e262ed434d80b280ff0bc484f403b8bde10340d7400780aa1064003878904f1001e2498055007609c40f4823906e6106426184cb00b60edc0068007016222e445b88bd105a3fec8c181eb08921e0c64d8b89005e08ac445808106824b4442781930739001e20c8055007609c40f4823906e6132c5f6800705fa106402a803b04e207a411c84cb0d5a085c416807f1161001e02a803b04e207a411c83730832124c265805b0d5a001c8c386cc85fb015401d827103d208e41b984190926130c2658393072a1ab41db879b0e621d6436688b70f120fa47fd8b871ac22ddc0f582fd084a439c237407f80aa00ec13881e904720dcc20c84930986132c1c9839508fe0edc006879b00fe0a2423d8b77084a11bc434886b1fd60bfc59b833516a60a6437e8b8510b50bfe14a86e12592216a03fc6ad001a1b3445b88bd1ff6460c0f58701053234bc64a8b85005e08ac445807f05fd132e65687191971130e249841906e601540f4803b04e208e400684c3192a32e4341805b1065130e249841906e60154006853100b6132c2618783193514c620c82710e3232b2265c6a9001a016c9118ffb116e2e3426187891931130e3418832892711fc20c805503d200ec1388239175a1c645dc447f883201540f4803b04e208e413e8806883300ec0f48cd3083207a41b98d270bde179c3268645034a2b7a1b9c1e900760dcc6698d27099e106613e8bb086e700ec1b9827d04690dce2668cce847308e46698ccf099a08e46678cd3001a31f43418ca30d5a1be42f7840d0f121e0c3668ce319ce22e445b882d1ff603648c48c2b18b203dc0d6837300ca0f5c0ba85511fe50dce45e9183116e3fec45c882d19a6003463e868319462e0c5d0802f03d601fc4458dd304550bfe2178d5484f30034341867f193108d6269823484e300ec0f4827903ee17bc2068cd3199e154413885f084f300ec0f48279100e334a13cc23900a909c6268826b174108e62f785e70f3611ec11c41d38bce17d483f4199899a32b201dc1e9007606640e98d270e4634f20e9c1990e4a074a123c0750d8a0dca0ccc32902121e7c0cc4109801a105c20282e51b122d0201dc1e9001a04246468d271a1e091c154803b176213147238057181a154413c403b882e0ca4202800d05ca0aa4646868f007a2be4415887b04e206c461d84c1007509c601f9126848f07a40848d0f1a4e13040f4810904e2091a13cc71d1a8109c6693879b0ca21c746a09119257d0426123832900aa1c942e68d0b001a002c3cf8271175a132c08482a90de6) (ReplayFast.packedGroup 6 0x114254400780aa002410d802f0d8e001c0c5869f0f2a00ec124405580760024017800d00aa32140308c7d0e361c9464a854100150186006821b0316099c5cc8031001a07dc64a86a90e260844648869919310156004821b031600ec01780070bde103402a826700c207dc0328d170e3206bc68540658cf600f478b8065014a20ac41691831172432c94086a917723594055824d18d9019633d82a900ca1a643798d6109f21aa408240658166150c3728d4f0e3234aa030ccf1007a07dc67f86a90e26084467e86991a010156004802f000e1e7c3cd8055198e018438d86bf19fd01866638417081a41dc40f4055805e1b1c003800d051e00bc004821b031619ec46986c500761b1c003805500ce019401e8061045620b445c90cb0d5201fc3a7807480ff338c6b087250a8234ca030c02f0076001c004821b03161b1c033806511a61b1402a85ef081a0d4403080758a8e1a643cf85ef0bea1dec3a485b300ea01fc020913280ff30fc3908c2a80eb17d48af865080cb346c665872100c9019e2f7840d0e7e01863ca824d093500ee004802f00761eec2a084d3098e2ea41338271199500ee003802f00121334269821b0d8e062c34d80670076018411a82670e42333a030c07511a61b140068413082e10342a08061177100ee6a785410075019e10d818b0d3601d446986c509a6003420986c7082e10343898bb500760186022826720ee018465540658d3e1a6468940619f9e0252004c02f0d8e001c006828b005e1b1c003800d050e00bc00380550f360194004868300c230543bd8067197e329461286ab219a0684417882d0a6632a445c846b008a074c36687cd0ac20662033c061182a002435680670182011434f90db095a060403f84cd19ea17dc2a0850880ff15e434185ef081a02c42f888bb20fa1744322854319e9019e209840d00c23054006840506f61dec1d6800900ce01fc040804521b603342668c3709ca150461f87131885033620689bb196e1942040c6ad0f3a179c2fa8c330b2e131c5c990450ea61a643718c3e80ff0e3c3bd8c4880cf1ab434190cd03420d744178829105a426c45c83c101620e3c266877b1a6a347c27285410cb9018620680090bde01846528c55032a019c6128fd5010232a2033d0cd06ba20a484d83c10ef601fa030c40d08260eac004806118b6019c617877b10b2340a060cc2f105e33c2033c5ef081a3f540408cf080c317bc206806100ce30747ea8c5f0103131c24d4067a19a06841ae882921360f043bd838f18e1018634185ef0f3617d40ca838d00c2372c5c980c1106220d4266882d213643341e1846b0f9a1dec2d98067008a3f540e98561186d019e0848d1e8013003463c86ad19021e6c0408c51182a30840d0882f190a01140e984f90ef6326c1c78067106a1fe491180010012017c5fa8551192a1c4c6488d890fa62f3a033d09b00ce0f0a040c6ad001a0e340308b93190a3f5461091f30ef6168c64d4065805e001c006827900ca320463c80cd01023054628838d00c22e4c0608c85099a002c2a084e5192a1c4c64840cd801a320463c80cd18a206541c691a880cb001c0178065019b1b1c992406788d61ce43e64065800e00bc02a840d0bde126c03285550a82131c0338cff19e21c4c2fb406780ce32e465484e5159d019e0338c6d18be13943898c6a80cf1ab40ca838d1d1620d484d83c104720d7c27286d51ac10196034879f0bce1e6c03286bd0e223b9419c91610f9901963dd8069001a104c202837d0d8e1e7c2fc879d0bde10342f3879b0a2e19343e687950d8246045d1833b067244c486087370d3600ec02d8b3b0c8a091a01dc4cd1a5500be01d8065050200ba02dc6e50dc62ca2017c03b00aa0194003802f04d2016c3c38bbc80b72e740068b99174a1e7c3ce8405081a104c39f835f06fa016c3c08bc080b71d541c783ad134a019a017c03b00ca01540038269001a00bc066811500b63262066c00d18f2320420b840d0826133c264800b190a150c2a086950f02068c5fa8327192a0eb464d8303071e266202dc00d18f2016c640865b190a1a540068c7919021034209878103460eb464d838f137500be01d806500aa001c134802f019a04543c082b304ca340c0f58cbe84cb00bc3c082b3001a104c202837d04ca06a4156835f11590ace6808cbd1ad62e5c87b91c2855b32f41af8f17135632a434a81a284cb00bc6808ca500b60e94346879f105a2be41548e0f0dca33f20f5cf0f104a2e5a08ac03b0f0e0152066c03b00ca015400386b90f0e09a43cf879d081a104c3c086d124f2441485385a1022a068c00c800d082610143c3837d082e103426780cd19ea32948b585430a820c041768bd918020c9c67f8cfd05760c0c51a40cd835207ac0668cbc83d707ac6b5824b871e244a0f5c05b005e147a08ac1150992346c68f88a31951019601d806503d5091e67a835f1a6508e6678835f1a3507ae3ce80070f3e07a67248066822b33c42648ba480cb00ec0038055001a101420980650f0e0df2032c055000e00ec08a80650f0e179c2fa81e90d2a01142568c090b3107a63c0878703d217d42f385950472091c12581eb08da3402125c46d19e107ae2be89ad03d5091e0068c7d19c6339c25a8cca84731034202847d134e07ae36881a2822b01542f785f50f0204520f4c7870102)) (q (ReplayFast.packedGroup 6 0x3143bd85b30bc6150c88840c5818218b423586750cd6193c30a84cb06021bb4062833d1ecd030648180c106e707fc48340c1818205d63e280cf0dea2362060c0c11266240c0ba83b703fe184423583f70846087c48391ef122624ac3db88f11fd61e94413873f11821b944854175920607fc20c40c19206082447f40b3804a19ac10d8019043e08641f9818107da252472486d3018a03041a8812b095a05d4995838103560eac48980b30f02025c0018ee11eda3c5c7a94175843608643c3877d1e463b847a38f6f1ea60e3c347803d1e21030601283f307da252406286d30436087c1fb817501821e1c7918f47125e3dbc103838f0a92241a0bac0031235030601283f307da0314724821b018206ac1d880b31225030601283f707e60fb44a480c50da603043e6847306e624441dc817486e719d433586ef04323d0c72b8ed11e7e0d8c1b940c181821e4a2a4c5fb12250fce2a483e307e5152601283f70a8f23fc107892e89330d0492844738436087c23092788563180c670424b8c5a192a0f4c2930dfe198a0bac98b0cea19ac10c86ef0dca3d8c76c835f1e7d031648b8331121503060128219012e000c4d589c50932403c7704025843e086406283fd004a0f7c1be88d5049502ce0ba80c101663a52060c39701823c6a0bacf4501823a6a012c2b103d2070c01280c508ae115422d843f027205d43158473065a26244c9842b1722180c8db4473818a115c48742b183d2070c01280c508ae115422d843f0cea19c409c83e90e22252436386d302ea11cc4c389a11336180c158417593d626cc0ba899488e7252437f8f6b0f0e3da2158c55b0dca48a2012c547018a116c01281e9056248741028954856307a40128547018a0ac490e8457040a24f2158c54703d218941588b9085f31be45f282f905ee3852158c1e9004a151c158921d040a24fa158c0c508aa244c47881c3018a10fc1a092d1243a081449c41e98a8e031422b845508b611644b7898312e6188c4b6898312d219d4338866b0dde1c4415886ff0dca352a012c0c508ae116c22c86750ce219ac3dc86ef004a25a44c181e912d9009648586750cd61bbc33880c50f72151c22b845b004a26cc4cb81e98dca3d82012c42f0c4a070c39f80c508ae115422d843f0e8a05d4012899d137e0d045e64175885e270c4d1834106660a4c87240258cea19ac3778671018a1ee422b8455004a1b947b08998804b18940e180c508e6115c22a8459087e103420586750ce219ac00f80250cee0ac419988df1fce1ec43db8755133e15b4099863509621e542d9931302ea07a40d5859a8a8f04e4062845708aa116c22c899313d626044e089a11362070c31582b1868210ac5e640c587d20314202847c84970f6c4a440c592161b940429025086610dc20e83e90032008c24280c51206209c47487e30c22242c48886750cd6086c10f821912921bbc3c382b10a8e0d7c3c08ec724f2092c00242b19dd23cfc1588de48a8f3d8c78a835d1135149e7328e7506be392a159c3b9068246ea09cc2b311fe0acc1fb866b0cee149c3a98019004a04e43e583e9090a1e6414085328a6f158c89d4533833606940d38d788a630fa43b9452787ee147e317919c89cb066c0d2818f1aed132e33a866b043a08648a186ed05d90fde26184cb122e080c27242c391ce23ac41f87e505860fdc2374509892221da272c9110c2e49a41df84199266241c22384188997132c26140fd8f8a03f2265c9170412240a261c2b311fd12d630b934a81fb007c012863301f9126e09f91ba88ff19d43358fdd087a1bb499343a58c5e45ca159c6750ce219ac1d282b307da06f423f92691266245c3e58c87242e0ce448586ef121e1c4437286ff1fa10ace1d2866b0cee245c3e583eb190e44ec90b833905021554485890f0f321b94159861f0c622e7c499447f8032009423f44939caa15f4729447f8c26185c09d43a5874a241c8f78913088224441dc8419884a11fc2378329065e496448743a5884a07fc1d28493126624441dc891309361064478449b8c56086c10f87ef17221d54487845d24f1124e3e28075021225641dc895a874b1114212846b0cea19ac10c83a508fe11bc198832f1216243c7ee843d168d11fe212886b08333fac5e387391241104e309926887e7086c00c801f043247c44a443c38f8a232a1dac21b043e117c0b9877507690e9e309864a874b245c0ff8902873b05a42cf43958c5e158c325439386ba43340d0880286e71b944c44311811a08c414243018dca1b8c51f40c78036004c06342fd917e421409542d9868a0f2c1bf42b3a33a1d4a0c5c7c50eda062c2a08652855b118c0ab42798656438a138c45706723f8a123c457048d084621b86171fa608447ed42658c7a09267f98dd510d9091e1f48bd2847315d40b685b2842308a4040894e83ef0d6496740e3853602dc071928683d70f940db41d38c621f2422d852a835f1664622859483331244287418b8c6e16320abc63315623ad428b41158ac6194a084c6172511041638483f2819b3c3c398882323961d82060c391071a3c82059ce9b071e3a42058c63b217d02260478089004d02ae34384c502ae125a040c09b008e3ad203fcff307fa078203ac76f0ed5019e39a87db0ea5019602b88cc80c31dbc85840558ac21efa01dc3cd214900be8048a788013) (q (ReplayFast.packedGroup 6 0x72c0e484bb0832009c25185969137001c2fe483390661ce4491488ba5b221ee23384a490db12ac2fd486790ce17142df89e290cf25442db895290bf15548674859887a1b7405b8fdb017a0ab2427c4a9094e004c99747fb8912122c3fd4837822e19da419c7f90912122c371860d084a2f1c4738875105a143a418c48d0916189c8d987b6905b155c48e47e78912122c3f3452d8dc6122424585570a591fe62b187f88ff7109430687fa9057185c21e86dd01023f6a3fdc6e324922f1a3fcc7f912121efc48281c111de24d4319882b0aca1fec31384b1125920ae29b89188a2b175437488e710ea1452412c73f0f4e1b7c5e4481f891a1d6c2d247ff8c2e45823fdc48d09161fea3fcc7f90e721ffa403c7e912b91ffe2b1934b0ca617fc30b87ff0c5618a449a87c9096227323ffc1c3091a122c40488df0ffe1fa448247ffa27627223fdc9230c1a1b8c56a45658c2a15923fcc1ff0ac6070c246848b26961ce432985ff0c2e258c3e289670dc618ac56a47f38c2218344b147e98dc6209a3f3c6e30a591f4e309934a8f9f024c0dd47bb886643fa185c24f07ae1174985830b064d1ee61a283cd20ce11d480140c9859e0322279c345079232bc6908026803312e430d81c5096212ec003880509e613d400c4791891612343fe478b88ba4a8a396c72d11da4a2a3b5c06f214d1a3e6f9868e8d130cd434446798c6619e428b47698a462cc23a4c42126891cee22e8339079e4a8a39bc63d09da187423c8737081a101428b870d1fb51cde0e28c030bf91cd621e81e08e67101c81445d3918623147f38feb0ba51c8e88c86508e231c443918aab02262b72391c10b021e2bf2388caf7159604345af44d1807e018c88783f31ab10ed6268808284570d8c67b822a803300641da46c380321b0a132c01904c9020600c808081130064044410580320412156c0190559055e00c815684930064124421180320842175c01905d51c3600c8eb48e1300649a3470180324d320d1c0190345165600c85948dfb006464746ef80324aba1fdc01907f51b8600c8c388dab00643fd46cd80321d2233cc019212d19de00c8f06801f0064007467580323baa12cc01904b119c600c870c8cd700645ee459f8032463a2a3c01917f5149e00c859e898700646a844a5803232da23fc01918ad11e600c8c6881cb00640724477803221b223ac0190ed111c600c92c08833006483243f7803241a21f9c0190e650eae00c8e82874700648cc4373803219e2013c019004d0c5653d8a1503fe28aa10fc1db03ba0ff410ec5e10a2d06263c58edc82a706240d08e948183160401c8152804b1db45ef4019804a006406040258182009448b40b388a23fda00cc01908fe02ca012c01908fe0092060c0c1122e0fa406089170032009421a848508fa11643e5892f120e0804481421b85263f5a10ccfe7251d04e637491570ba903f621785d50dd247a2062cd73057636e204cc3ed0f2d008e1a087d8803f2394475884b0fca498200cc019003e245c23884770755007e00c83b70652007c2208443088e1114489890f1266241c46c91af0c7e0c541d190b8803f1094235846f10d63fac20c8425178e24847ee890b0dca0ccc96b892f0c1224944c7813880330ca410d8019122e087c10c8419003e0dec1be813102461cfc49283f711fe18241b980fd040624cc22388730b720ef404c401f8832007c489891706e604e40628546803f244420c891708820ee442a892503be04e41fb40198436245c19486750cd6006410e801f0432008c1fe840507e61bbc485833d0dca106482e891108ea244c22083b91dd2247c42a873f06c6249409c8527024a151a23ac917043e0dcc09c92830a8d0fce10d843d0831086e10d847908ea0eae33a86710cd60ce419d890f0dde242c372807907e6409439d8932843719d4338866b043619dc252843309020eac22a845b08b2115c4898933120e430448786ff03863cd47188f8d071210bc19d890a894b19d43358219122210ac19c833b121e1bbc48582930dca04e449783331f16356c78c88df06a63f9c42d8be9089e11244998907204e244a1b9c917120e0dcc10184c3252e23fa1dac7490769034e8a684a501a51b0e832906e84a3094497c43b58c3641a47f84099922624ac1da890680bb017404c901a8bbf177c28b415381e2054a35fc54306411af62b781968d6f1b448be46ab8dd2219a352c1c50c6e15b48eb8b3280071e4c0018798898b1314041417b802e004c0bd46938eea464a347cb9b1bc109661e682588d0f183c5fc467b88661fca330c3bb243d1636196858c8497184c125465d8c260e521cec3d9073908e631c82388cb710d48a345fb8c262ff205ac363016917e631592a480eb1f1403a45f7801a31f21acc42706b1035e15d80d68487085c12143f59baa303a182c3f5060917d60e186c28be3072473b45ef884e46b22e6cac11a75096622e82588b3f18d4844459588764ca22c6c42f17fd15264c7924689970f949764473843e3342192c45b0f8e0c9220cc0c1122d0fde2a389168183240c10680c1125d0be619482f91c620bd479a43f3843a087c3cd845b08350eae33a867108b6444a1b2c3b906820d921b9c907125e081c48b40c58436087c93f40c19206082447f890306e611ac1fb83e5018218b410c8f7d02c6494c1fe84632656) (ReplayFast.packedGroup 6 0x15645e387a10e4e10ac39f86c714ca0f6c11783cf1a521e521e7c455079e2b6a3b2c6230382082c1008a01145e11648158a6508521d945ac8a428ecb1bfc149832d179a02cc1a080d1257229ca295c63b0a561d9426148cf87ca08f2466c5550dfe1fe2461c7cb0dd522ee03a8a72915b2fa444948a38172003a449d11914a9219e3e28b2690931bac548483180ea2a7a3fdc7cb23c91fe6212832f21791fce4358feb178e1ade39c8a90891b18443068a1925b22a42245c48d06e508a634f84a681130224114820b041a080448c89011212227449686210d6e1f1c8d7866d027e122a35bc089038208a4302820d12320804484820b12022274496893510623d9448a448b8eaa122a058c0b10d6e130a3b3c7710ece0dca3efc4ed17a9199e057926c891b15cc333434397be15441a1448b811218440e0848d09161f7a37ac61911451a9608b86748a2b116431c88670d2d122604690e9010e009a08fc165013d04260eb812f117201bc23b40898212022449840a190920d92044c0891209027e05c80bf004d022604f80890142047c24485c30b7a279c19289e28913255c4a883250b6a254a08fc0a1023e255c4a389510b6a254c3fc863708ce4aec6ea894308821fec4a68fdd0a8e24ec4a083310772215208fc5c31125028628a8437131e1224322811f12ae0c943e38953014247942dd8651126e250c0bc814f1d56135c756411f8b8e16f4102811f12fe0c944c2411f8dea047a28ac9010b8e16f41078205138e27340338974823f276c03389e88113027c301848d0916190c04488df1012145449385b5125a047c43e89348a2b027c28a818103be4ab449a8923080a1a9449685bb11750226044833311a9022628a8089040e1fcc764892713ca26d42da89e5135e21f44b847f393c225ec4ee887d0b6a277a28ac6450c86230a0f6d0ef0b0902260f6808910fa1454312832512e9145643e8603091a122c19289cb139225d47ee8ec9038626344d48809085e1d1446f87a4811307b44f089d113ce187496c90510b8243c405c89db022e02241f592a1004d07b628a88fd13d216d44f3409f813e24b446688cf0b6a16f431186030c8a07b445687f291ab41ac48648ad8ff6248a0f6c1ed11591fce4e589c920d61fcc4c648cf8b7a188c301894d0c8a07b2466c92d0b7616f445dc8bb1202247424e88fb03be4b6495691d312320ff405c85eb0ae2081c0138dd5121123163a285849187180c0f6c6e309121234245850f10ea239c0f687a6917724b42da89268a2b27342da89ca813f027c3118603038a123424588bb03be41ac9568c6107fa107420280a70e7e3df43d288df1012070c09985149177249c2e084b11239127e04d81b5192e00fc013411f8386242204fc9010032170c49340678c72263c2b6861b038a047c7f88fdb0b2e07743a683fd080a127c0338517013e11c208fc6390ada047c09788b9014612de25b8026917318e42b6861b038a07d47f9807f08e2103490147f38dd21fca39bc0e10e6d224e10789ca90cf020428b48339b8e11e2416c0a307ed1fee2ac87fa903f058c09181ea9027175419592ee900f15d40b6811d16451456244848b12d614544bd41f3824a077c96c81f29003116425241f3a55a0ffc05c8c77001e009c1fe8c9703e51ff623180e503e51fe610389368deb18fc30f43f787ee1f0230fc43708b20922296c67b014108a649881098a5a08a4416861f0ff220042db89db02122582296c229105a204c30f85790a5a1fe437a89d913d218c422d88670c9e482494c8615135e10d44ef881513211bd637a81e50c3e1fe43c8c5b70ca11bd6114882d10261fe43fe89db12f2121c15cc6f5129d08a630f88010572070430588070b6e189c3c888931026187c3fc8979045204fc40f85b9137a47bc4a548078ff2079432888010ffb16dc30f42b9905a1bac400861f0ff20ae42db89d485732004409861f0ff20ae40e187fd042216dc4bc47fd8c3e1fe42db89608573200431387fd05712006296892c8ffb204c3e585550ca5187e3fe88330c3e274420989ca8ffb147c30f89e7241a25943e484870c62070429689e322761554327861513ba0ae4314897d0a8a253a3f3c7c90211187e30f88330ffa272c4ae88330fce25d431781c30a5a20cc4e6862722b2155415c856113911f9e419898f135218cc3df85551002251c0ef92ad0fce0ff48a4809b1392145c96c800e90031efc2aa86330a5a20cc4e686611372117c28b8ab11056263437287f311711ff630f862f0f96197c482461f8a5a201c3fe861f0c4e46744f147fd9186201c45d83eb0a3e25f422987cb0382123424586110ffa200447888e9233e1ec2461c8070c66467449348bb900e14b43fc851f10ce275a403c1cd038214b4419848d0916273431387391392183c40088e91066201a15cc489091a122c30682b891731ce44e447e78dc61f9c3f9895d20d6263245bc7cb0cbd22b64ee88fb129914b6316852d0c2e193c416c7cb102720cc48c47f38912122c30692490ba914b639c88330ff21fcc296895c8fe71fcc19289348fe71ce43f988330ff222b448288130a5b271c29689c89027204c3168909113a24043fc891d233a171449348138e721fe4244848d091618ac4098875124620b492042b98dc60ae2456c1c11209229646c85512585228e27688050ada)))) (q (q (ReplayFast.packedGroup 6 0x24c98d45f582721ce454e459d82722a742968a7f084a1fca17bc52d14fe111c09c8a9d084a0a5411182ad0652082450c843d1fba011c5488a73178e0ef480f41398a5a29fc14a822302722a7c17b88928a5b0a5419d82ac86cf188c8bb429584460ab497b8a4304460a5454e863304221f2c8ce8a190cf62a5c532881510910a56521842f04460ab41b38a190382082c500833311be3f9c14a8a9f187a1f1c1168a7323ee29941a08a55052640421b3ca4304460ccc46f8fe7052a2a7c15ec7c70a590a564568223857a28bc156832904462a7c14a836714fe081c0ff8445153a286494b906b14ca2a5c3c5885486cf0a541118a9f057a28bc21a859d153a08041b3459d88b64a6214ac223153e28bc14a8a7f040e07fc54e8a19091b185c93442959486088c54f845b057a28bc47e87c714324a54100829514c90d9e47e8a18852b2a74318919d24d22a5c30a88151521088e15e8a2f055a0ca4229859d044629fc1038a9d252e299414a906b07e62a5c42a83b707723fe45394295857a1674517822314fe081c54e929714ca109422982ad0652290c14a8a73077211bc4358feb0baa1ada14aca43057a1674517822314fe1094156833d0dca11741ea90e9049e0a541ff87d7075a04fc0b287550fde23c447b8feb10362f1c96b85f91522123406890fd004d0a5615e859d145e088c53f8207153a4a5c532845d0dca185c31582ad0652077c7e98fdb152e029c304874513ca21cc82f88df01020a447f392128447167415e8a2f055a23ec54b8679153a4a5c53289e511be3f9c1118a43066e17d2111c089145e0af42ce88fb152e19e454e929714ca279446f8fe725161fbc35788e5109623ac3a2842b2346040c0e6818108d6084c40e843708a6070c494929f14e60d043ac886506ce0a5411188b08cf3167451784530c560ab41948679066e3f7452a8a910e4f1bfc8bb467994860af42ce84370666237c7f38be9207a29522fad28f14a916765178a1903fe29fc156833b145e28640ff8a7f04022a7489d8555055a0ca452190330dfe0ce452a42bd945e28041018a7f03fa286421b8205153a1f2c8f28a7302f2050c15e83b707be29941a092510a3e2a5a15ec7cb034e3a82156c72714fe0af4156859d252e29942fa8a9f0cf21e2e1dc88ba8cf30ab415e859d252e299430b878b14e60d0447f82bd0bea2a7c3938a7f02ea28bc22286788f170af441885f58e4e29fc22382ad057a167494b8a650c2e17d48f78a73077224022fac2ad057a167494b8a650e4e29fc51788d5076e11b41dc8a730bea233452145f5855a0af42ce929714ca185c3938a7f084a1b942fa8a550e72433c5488555178e42f446f86f91fce335c3c548d58e4e29fc22382ad057a167494b8a650c2e23545398901868219e447fcfdd087a41ac5488fdb152e18349794679855a0fb433c48d5855a0af42ce83d90cf223367fc83f28cf30ab415e859d252e29943938a7f14860cc4372891f10aa3cfc39f8a970de64ab409292de8b3b0ab43938a7f057a28640ff8a2f23de29cc2ce8a6507721c9c53f82bd03fe19e45174765a02640343a4459d94321c9c53f82bd03fe28bc2ce8a430dca404c473883f22321ce452a8a91015e49da2cec2ad057a1c9c53f81ff145e05d454f83e5084a1d94236822f0b3a2a445e386e311ce1f8488c8a550dfe1fe439485570d8e307c5444765857a1c9c53f867982ea2a7c22384250b3a2a445e388eb0fca11bc19788928b3b1ce415e42ad8e4e29fc15e8a01040608245178a19038e18cc30b82ad0f36119c8d788d91baa20ac521867914e60fd40bd8ac108820ef42f981570b2a0cc44718a65123e2154896873f0b3a2a5a33cc2bd00ea0ab2023c6171fa63f6c0238678855b1c9c53f8a9f057a28041048a190c2e080c51786330eca29941df88d514863f7421e86dd15223f6c02380b70cf20ab45398a550682494454b88cd22b123563938a7f077e111c1048a19040628bc15e874910d63fac2ea805515211d963938a7f057a28041048a190c2e080c517842508762e9c7e9812d0cf229cc1de87651fba02dc54882ad14aa0cbc9778bc68ecb01543b2488b8dca1c0a3b2c43b1fa6185c5d3812d0cf22fcc2e690728cf3117c33c809b15611c9e89282bd953a0af43938a7f0273081c517820f140218fc8008a73223229541068a19084a1d945218293065604e453292f107722a5c87192ad111621ac0538a9120a61ba493b47658c7e4004539911914aa46bc46c906b152e1d94532832f25e11d966e3926b0136003a393c2bd08b61c9c50c843715691c9e15e8a9d041628043e3921c857b2a7415e8a550eca29fc103872690e7279446f8fe724be1d545614765857a295454e84570eca2b6c1f58a01040a1c9a3b2ca1904021c9e88c8a2e857b2a7454f84510e4e29fc103820d041e28bc50c8a010c06109417b8a4305260cac09c8a651eca29cc978834107722a5c8718873255a049443580a720a6309c1b182bc827349ac76480a702722a4217bc20f1402083450c8207145e1144311906b152e087453289e50e8a237c4728fe7109a212c3d98f6514e64bc41a083b906ca0bdc1cc8103027e0fb40db421d9b8e402c93581230bc602dc007821d080e040433b4727953e0bc454e876514321bfc5f488f111ea3fac3f086030666290c7ee8a910dc6) (q (ReplayFast.packedGroup 6 0x12ba49dcb91144124e63cf90dc85f30be45f243838d320e0a49bc691236924d62b68933224d0a7614e90809267011402085968d431e5c35087989263011499d492f8cca2ada496d16505d124ae1f493048a7b14f42fe46a18d421d9a494c4bb2261249e01383c9210114b614e852c924b0d0408592cc9247134c2638da092432dac5b4849116cd247621c90169237058c92986ef03d52416223844116311dc63689262855f0abc3b88904923301146eb44f18392431205dc4f10176009a438c871142e27fc0858a628d171b8c96b45839f6a3ecc7368f910b061a2c398822a922f28a42e08a2c922b28142e18a9a92270f2439a490f921e2cca488c5e31c01243e91d8c60921b103c5d944f189e2009a485c3830efe0dea1bfc77b0f060dfa484cc890dd90da60068368920f111c228933c920b15b4366876709424d5a278d10b09e124062f2908090b30a6c19a843d1a1120ce05b81708caf0a6c19a901d10663c1432b483387c20cd4117808725611fd63ba8169158505c60b38170879302dc1e44657816e009a300c06924b5142e5bc89e516b912de14d833505c911de2048dd52215039631c84631fe6145c0b680e482831d1458f40bd817a19040a0875d064a190405e81410eba03545ed8641017a05043ae80d508ee080425b8a0d07ba282c50e8603251e23c47f5833b1fc608bc204932b0fea3f7a25bc477040205045058a1d0c0602f432080d50eba10ac94788f11fd62f1c3d287a713ca285439f86df142e0fac30c856d0b3204a408d833b071602ec01383e782ce0f9a23bc0bd0c8205043ae8325017a28cc32081410eba035450383eb0e7a28845f488f11fd62044218830f104e2f1c39f86df145611dc42c833b0a1511de05e864102821d7450386030ada478408181d5014e0cec1c542398ada186432b4141817a08e40a0824717cd08e60a08bdb087a077c4568141106611dc1038a7d14ba279446f85c11fce29e411c92ab150508e611c87ee88ef02f451380bd1066288c21e81df145a05044f292ab11be3f9c21e81df017a28b44568141146617043a3865104731d540718b3d096d05c60ae8026828308e405e814111aa05c405e8fdd10ca180419283df26724c5c22885590dc62fa437f8b1b11e20ca47f5822f1fc61e8439f932a82e302f40a088d502e23f744328239064a11dc98b48d5944208144f9486593fa0814515417193ea081451141418472206c0b8823911f63f74192814110ca2a6a0a0c0bd0b82050245cc15d022e06da42cca2d1442288c42c8a329067371c0b84239817a2f9c4568171087a02f45f381df1fba08e431b8833040e28b45158a2114460cbc2ac87f925e21be466d8a24906702f421e8be703be29f42e084b114f108e605e8fdd0472081c5158a331442288c20f832f0ab2231a11cc0bd17ce10f40ef8a4d14fa29745138a8310924a3a0b8c123119249ac05b802702ce07aa05ec1c70c724aec46a843d1fba05c4231829b1fe6145c06f8471017a371c0ed8735009a179c176841b21263a120b8c8d502e2227431c861f047222e434b92bb064a2a6c53b8499106629a245cc2bd140908e611c86390d2e3f7430f88330b8621965298a8f14c611de2158fc517d108e634b86390c3e180c22c889d13fe20cc4fa8901076e21920b8c23911aa3f7423b820f13fa180448292bb13ee10f431c8ff303ea22e4204816d02e227fc2968027017a371c0ed89f50e8a040c1a083b923bd241641989f5120627fc7ee89fd0c024aec4fb83b91201240e21e861b0e6a04260848fda92034aec4fb8341087a18e43a291df02063f6c0ed85e3016e02f423c84710202101c28b447793f211dc95d8a6b0c723fcc0fa88b9081229f429684711b8e126452e4477a57629ac4fc843d01ce20cc23b8a5d14fa12661dd84989173215c45c48ff900e371c33a847902e211c4885852c9067201c419423991fe2352037c8ad24a608e48af806f0bc6009c04d873491ff22b4352c16307da1a9466448f7887a322a46ad115228a058c1f681bb0126023496a88bb119a08342e08a16919b170453e48bb9efa101c0b18c770ce90f2605e8026823b0f24117834517a22fc46908d4d053a047401345ed88c60a6c21e88ad0bbe1ff4072800f0bda3fca2efc159022e177a261c74d09860bde08282f68fa319a43e846638dfe0a4c33188de916b185c456843d07e63f6c00d883691631ff42f5811716e122b621e8d149147455445348938dfe02ca439c09f20a1219619d8ada90b32fa4424d03113c920c605b85e30cee003c08048258c7a4b6430e8737202a228c03f47b98872071c1a2816108be4ae464486ef0f710b4e1f58459187a1f1c455852b25f61292164c2c905a6106a40ec5e117e5206e09080bd0b4d1fce3ce90ac8113185c42c405d811201723ebc0891169090e044824280230224008478b887a011a3acc415247e41ea35bc6090e8a4b3a357d039209519e619d83ce8beb45a485d88e28baf10ec02343599fd64b5c1ac90e08ba710f413243598bae0d622cec0e521f914b627a8eec85ef1dec5ef42ad9bf2151a14ac8250f49088e22d87c724f504e61118139153a0a540ba8a9e852b04e454e852d14fe109414a8223055a0ca422382f7140247bc539859d08de0edc1dc8a65066a08bc52a86ff0bea2a4437187f90ba6155c3948a890d8e) (ReplayFast.packedGroup 6 0x1f3437983011ecd0916764891b0272083431e9001141e1edc4788feb05621cfc1228473094a0ff426585b5142d25ce23988c0927f1cfc3ea434987ca1d4426592150f321e4c1a491788a57119c29588cf024e21ea41dca9b0f6e29c21d7d17f037903de10783af13e6083c2359145131e27fc07b89f10f4702f4374c5b5027103de21d83330dca237c4738fe7107e2fa493b8a05014e46bc46c893f03b603dc23c43af841e27d21cfce5d06ba0d8476c92b31ec50d5e213844f057d0d56315814f0eb60e7a162c611084e02bc16285d511be23a442d87e306ad0b1637480af058a17521a9c15b075d07de2158feb03ed0afe14986e5057e0d4c06b8150857f20ec1aa87a3057d25c61ac886a82030ffc0804963819e1e045ef492392e2248c4b14971898213342678da292df013c255434b80e605da08dc34b023647fa433c3d910cd0546196815092db0d341b9496b8d9e0dca03ec4bf00f925861de886e8333155c0cc432388420c8a4a7c42507720d649984389908a0e2418343f98c5611440a7875b21aa447447a83f923cd21be223886e918b0d041dc92ea90cf05a40dd47c388c21f0a3a1cf6708da3e2a3a0c2990ca113ae053926a8533155c64942438232049c013410788620d04083874106c21d0c3ec83990532090a1c2ca0309d60e143abc94f0f96150c329438593fa0e144f7862b0ead0e161c2832514091f5e30b929c870b27f428f8139070a189c3abc7cb241a1b8c3ab91ab13da232c4f94385870a281415cc4870f960ae21c2c7cb0fae281422d863103a6478c11186e3070a27fc295813721ae27d44388e390e8a1a6471d47d78fce28123abc6f3019624b46fd46fb8862210a365c6ff09223e52364c42b08622a9a11dc23b004d143e374850f0ba91a2e6db85d48a971ba42ea80af0a1f2f2c47344eb93fa27e4501854b09d644644f984eb0a1e1bfc21291b90ff2189c4b08513896204e2287c175140913ae4fc89fd13de03d436e80a70c2e0714212860d0dc62f1c46f88e71fce21d49a58651000e2584287851313fe13ac40292690272281468687b7108627cc94289f68ccf32cc338454b9406199c4fc89fd13e21bcc2a5911913e516363e280ce8a9710945e388e7107e1b8c4b382f10886204c93b858d067a029c4968cd51fa6035c2a543f580ea0fd2191c32324d9199e50189fd13f21bcc4f7860d0d1623ac3f289670dc611144f887490cce27cc306868b11ce1f8446f8fe7084a03d430b934b0ca2258485e872f0df21b243658867140a1fbc37d87550eae143c4ff898f13ea0ee44fb85430615143e306868b11ce21d4472888f084a185c248850f10ee177405381e111c610ec08188c513e91d5e8b081390f6e1d5c4fb87d7049e3cb2333c6e305e2199c19e8a050f8a3d9a3ffc6ff1085199e30686e30dfe199c55e8b4f1565199e37f86e30c1a109434587f92372210c47385550c4e20fc55c87ff155a199c5514323864609e24b4c62b2371154e3b5855288eb18cc8ce434d88ba093c1eb847506990a8620082a117ed259e19889f092cb14ec18649639f2213246d449618aae27ea4afc9f3065e27e2496c9ed015e27c2011c42b00450e0e496840f0705206621e824887eb1f1406783c30c2e0fd22a5c43b13e912de21c84b685ff183417f881887eb18fc233879b11b2152c1fa468d8c7e119c8d78dd519f508ae346822a92bb40c4199495b8b722a3a4acc4372519255e21991e4823b1e6c08e4955887a119c31f82488c3f0a8430f44b7845e12da2e9c45f0ba5240622c833b1201254e1058a1c8b7b16f409c49518b7a019c09c48978df2225a48ac421083e28da033c067223224524a4c4b90d992456079801909622c12480c3e915b50a2e127828a8c3f117487f45c7940e02bc50f42ff9fd61a2a033c067064a0bfc30f85c714a1187e17f8a948b8f0bfc03388650d2e034431188a5052624042e1c32d01650bfe17f806711aa27cc31c894d0c3e170c52942ff80ce0bfc2e3869701a2281405e8be911ea211410d89f08b8f4c5c311894905ff019c17f85c712a218e430f891492a3114431186390c3e4aec22c80bd0602156437f8b9f1636252c1948fe28b8f4c5c10280bd0b8e287a17fc06705fe28143118949817a27c421791b885ff082c17f92bb141e02f45048a1d08920d9e37f832d06cd171e2ac86ff0b8d0bfe102820b0c822bb42ac86e30c4611445f486ff23720d9c2e388f1083a252419482ff1fd63f8c11783db21be101c766494d8416282a4a5ca39146e12645204949886210ac574494792be282a4a2ca1d015e291a493d10b124d047621e811c89a313448bf4837824220da492cfe520090dd6214892486d30dd41b4490d8872243247bc3e111ed250e1f68fd884370cb410d47bb88aa1eea35ec79d0d7924162228904844710cc111494189b644aa344c29b0d110b0e21082c2806718bc01948a5817a28fa033cbe700ce083c4f98067041e02f44f889fd0baa237c4528fe717d2281213cc42104f1204e212881280cf019c5f345c7885e0cb485e406793f245142e3931f00ce29e2465c4312371229645288ca927f10ec09681da92032a5437f8a5080ff3fcc204890100fd24f63c491cc89ef3b2c3a78372854b13dc15248a58c821f3425888a517cd1dde1808f5686871e0c2d9417382e61ddc1a144af808a))) (q (ReplayFast.packedGroup 6 0x298c0e088ce8c87190c10681c103ca16d409c92bb113a0db45358571147629745268341085a2f3246ad2bb0271233e44e813922323d9452985ef14e121ee50b887b114b21f4374487b942e21ec44e81391eca44640248a1d13ca237c7f38be90f6e2bd243dc87b027212c42e092d490f715c47b2887b0f6e23c47f5911913ca0122138c7b711e23fac28a423993fe081451641e586a209c40f28238912f0d4411cc5c322322f9a0f2c23903c9199e764926b2206008409183e50de21bdc271423986a2096a0f2c897131e07941a886670472228e2da8a2c8ccf225c37883e5024606dc37e926b1d9206f48bf900b0bca190476581230cce4432047c127011e06f244bc27106a2096c575487b94d608345074571943a083454144f392a62812138c35104b609c2259c42f1fdd09c60f282232672287c1a8833311be3f9c138806d172228ca12dd119009107960f28201040a081c12d84b3155213cc4c7806715b112ce12d82070966263c53e84b303ca048c2e089430ca112ce259825b8446096a06ec25d01b9096e2b8825b131e0794103847314f91c2e2da85128ae3096c259c1e515d5096e10281e50ae2263c38589ff0b82194440584b304b5202e03386e88e1715c409181e506a21c2c11c879b928616ec328470b848e15c610083510a5609c403644eb839215c4275470581961c1a378c123087607141a2845d0de20b6237bc3e51d961db437b870b0e0a19ac27b90f90f291d3e1be800d0e950a562af82948e970d143ee861f04851d0603590f28c3f072c30f46fda4d63b24010910302fd1a363a5868c8b2b0ddc405425b8c3a096c2ca468d8e9e1a3433580ce8de3434c12c468d8e9e1d2c3bd868c8dc315644fe468d8cd62f7a336c43324f9170e11c806d0092170c079898f0b6a27fa2e1cbe712a208140798fdd0cd9151e33486650ef113ae3cd863b24150d9e369828e847304e42a3806d009208e42758201089e13e403380bd064a0d9c47d812324d6029c05e84f90602019c2d38a4714822fa4478886112861d021b3ca0906ce2872275c0bd064a156499c8a1f171e28ca11cc54700da08e42e18201064a13ac7648201017a14aa275ca15114a13ac2d3452b8a5628722e1c2390a8e01b402480bd00ce190410280d50b8627c211cc0490d1a28ac11c84b1122d1a362a3806d0092019c32080bd01aa19b650f85c3a0a2029c2d3c293065a228c19943cd879a48ba2a3c13900da01242a384f3040e2bac03383e5065e416c09180bd067a12c437986410ace25dc98a8f571cb63d24371857f163d151e024854700ce02f45758a3b14f60c0419e91370de6416c93581230ab2397453e80a70afe1aaa2a3c04909e72f9c7648aea87bb1b9421787fe80db01b402483dd01ee23ec52984738b8216d4289865087bb28841038a4c8693034444b42cf824624fa09ed00b0bce048c0e283dd086611541a28bbf0592393207bca210402282a064d141013a0322036c8d5009301b402480f71492169c526406d8092292409e8049059e01b44a889f280db27cc0368a351fba2532036ca590666237c7f3894d08660fc4036813906131edc52542cf844604f602480f7149901b60368546823b1bfc14985c28093012408e813d01ee2fac52e4221886a1f1c57d413d823a012407b8a5d146e0a4c16782210c7e30f446c8a5b01a2112419988df10820c2437c87c70279088602482cf023a03dc52e889d0272188422c8a37052629a437f8f330165047602480f714ba0884116811c859f0cb451b422d8c7a10dc44487371f4908864a889f4823b27d41058a0c80930884024824502390886024811d045a0474024833d0de222ac2339303094904760248223009218fc233879b038e451446c91af1baa10ec66680e100ce1b840ed8221023a371c2398c07059e1a3437e890b0f1219b2110c5cd004213ca024c0490b4e012407b8a83044202f409c84390c821f341a487b98b6a29f2110c22114762d5c5f442218442169e1ee8801024e0ebe04681bc855b0f748058ec9024649ac10e85e1075e3e92110ca111d920874320891a809303dc110804913f20124156914512a22fa44788feb1fba0ccc51d42ad9506012621983df055a27b41f887b908b22b6c219863d1f4a145c6ea80e10dc2169c0248e4d19f50ab622c8951055a21ec22c8d310a5521ee4a88459055a28723dcc45905590fc617b806680db11641e3806d07e114ae504895d17d114561998a0885ef1874878851503c108860e6863d04164514502845917d23fcc47a80d1108a086c69889f0826704cc258800681fb154475f40f7841a03dc07e8a491416207c4c781390b6a294a07ec20d01ee03f405e81390442283445682f710f629a217bc4251fba298431091b88443083410e8221143a091646c846707ca14ac25286ef18a6233c3a582f6844308343dc8a0f07ca02f409c87b711e23fac158873f18a625ca07ec443041a03dc2358425048a28dc506832b052625e45348c3d11b203444128a611026175407e83b711be088442091510df22f7c4b1833d1a5125e6311882512eb46e4530424581ee11ac1f2824512ea3b24091926b2016180c2f08979075e3fca4bcd26b014e3b242038467159a291c98c8a950e7e2c824bac20d143a1bc4455846708d6129419e9302848b03dc23586410f56091448dc33d226e) (q (ReplayFast.packedGroup 6 0x122621c84ca889f241c5a6844916d9100e37183b924990fc61e5874a8333181c0cc434d8c12499201cc50500710a2e1eb828a85ef107c27542c98dc20e1212ac43707e1003600682c8845719a41a641298c662062058c43705ed02ae1a885c280c306044a84039806202aa00fc0390455005600a8061003e095447d92bc80c30184100801f04aa0fac094845b0f8e02c2094c255003e23ec28a88df1fce1b940f28a0d084e180c09480610a56287450588430fde1be43aa84b102721edc2444129825208040304129802a1944003801f04aa23ec320855b0b7604e4192852b14160ce409486f50de6032c2b3823f8d1e002a030c01f04aa00540f283eb047e0c943e38139243a0ce42dd86510e021b4c298806125661a9211fc0150666237c7f39339047e24ec519423f803e0fac19c8129089e04a400f903d080a100c19c825511f6005432086510c8a16ec09c823f00161bd437980cb0d1d08fe09985668253007c19c825507d600540f287bd0a5e04a46b1823f260e1b443ca855f01264b1c25885468abf1b9432086510c8a16ec09c856d26ae159c7d884c71f2514be3de81bd23b2166a12ac255148209542af852f003e23f43748a470c4a279446f8fe71722091c51a46e983ca28da2e0c401234d157e00a8a1f04ab005412a801f0a5e28b430188fd15360f741238a528a5f095400a8a2d0402285a271c0a70b4e288212ac70b04a9122639d8a0e84ab005429740b994460804506401f802a22c400f80b904aa12c432884731199095600a80b9116204e43748a7d024a1e6a0a0c32923b644da05cc141002a02e20a0c2070282095427188b1002a4c7447587e509120fb40db81bb024a024c48b452f8b821942244c16909122892271c01503ca288a244c44107721d22239c1250ada1c0c3e04255803e00541038a2a814302842754141840e12244588141024a00543e080a704aa143c51042559162050409287c108e6007c00a802122060954593876f0f06138a0a0c2070c8a079400a801f0a5e11cc0a088eb0fca239c3f0801516060794588842106621cac27586f910262c5a297c4730912108400f801503ca19142da8b0f0662050485e88eb0df21f942758813162913ae22093408913007c00a8a2a88e704e423988b1024a007c00a82071466077c3e08a2b263a0ffc1fe80a711be143c7f38a210f6e1d1c512875507b22eea239c139002a0ac610388a28283175415881411619113e3698c1e86cb027c3ef428b88ca1dbc5dd401f802a007c51d80b9840e287a00fc8b103ca007c1b281c314ba109c301833311be02e4526844f05260f742d3885b1506029c19f8341255a29ac53e83d517161ba205cc01f06ca0ccc46f8fe70dca180c0f28a5d084e22c496c861d038a0054244828b08e629f40ef813307fa100409c80b909d643a454187b714d502e605c809e89131be4387884315050d9600f8015144d0a2e96c861d216a0784383811707fa100401380b988fe304a00fc8b1002a0794103842114460cc400f833d1442110c149860306661b942d388e7249a029c41f82bf255a44fc66a835f256e337a00fc015040e0cc40f28a2311620ccc372801f145a049495680a701720b0c1db83b9144a12240de401f89da0ccc3728331002a07941038a23084222c496c861d0e8a1704328855f0a5e007c05382c3076e0ee451280930da60a2a00fc8e510964b6430e90b503c21c1c081811707fe007c1b28027076e1f74512411b82b6046a458c01515d5204e230876f239d033e3b780ce8cb304ec0e49230819f0f64987845d06a6009a00ac0cf22320b4c00a40cf9026033c32c8977002a236407380e10832250a3bbc39f1e7d0fee025859b0f120fea32cc0cf002a204c88c833d226e1bcc320877708ce129446c85670a8a3afc380459f8cb2167c5ef4813819e0054261c1c70c7e1af423384c308ce128c25246598b3e19623a6c4a30e11005606780150272058c25d925301c210640da808d1175126e1a083b909351c0e092861b22ba165c3a693228c873d9453543afa232282a08ec6e3165d005600a811d075e033c0ef841d0c42190c51f91b9223228d2321c0cf06024ab405381df083a23ec310870322323d940249137149a190c52547fda23229421d7c0cf255a029c52385a722322962138c945152904764128015802a188413884590c7a44647b28ff314ee034451c811d149509c613880150c7a40041068a6a84e3005431e9001141d005688c8049002a033c13883eb100204a41d74271841a09c2352c0930da64c6a138c1c10ae228ec2f78a4c802b033c31e827108b20fac4008dd5002a02341fd427184e215c22efc5eb1fe5128e09484a30b35167614981c10589127e20f8642819f033c2ce8c3d104a127c12d9119057a294c5478a71148229f41dc88128b3b233c88c8049093e2a6c5208a8f14a6188c21391b8893f16d409c80cf043f494c0b186a5002e048424f821e83bb40040b083d91162178409092e703b9040696c810102b21674007410188c61ff428b81170bbe17ac080490ba5e229da467c825019d22c68008161116122963e392fe90f70cac321c3b910dd033e0f2887b038208343218c3d114a29045318a7d14e210b41a08c3d14e2236406887c7243a033c19491f70df24bf452948a5914a190e43d820d0c86290453e8a9b03ca) (ReplayFast.packedGroup 6 0x29141978357123d03de08d811f036d039630487450a02140c07240f38c121d1407988391012223c46f85850a0a1ada079c6090e8a13f427d80e583da1ada06fcb7d0b6e12d45bb40b98dca0472012c0b9004a289c51088fb0fce02f651680bd146502fe4248b90804b02e40128a4d086e23ec3f38a5314b227943e588df07a23f9c18440258c5202e4906802480db2a6c8dc8a8e804b02e42158025237201b453d40bd9e1a279205cc01508562a0452b8a3111f618a447e8a9915421d14055c609236e2e42036c73900cf005454040619d0a4cda024c015028d00962468a82802b0054030820f040e11ac8a289ef009204e403392bb0c72225c4fb89f5077200944f980e501be220c05f90b507ee040c1a689fe804b0184107801508d6012409c889713ea081c4f792bb13ee0ee405e891513e20094502880d04f207a4434404980c20054107820713de44640308015041e009450282070a2a27cc20f804913e221ec4fb85b513fe01841078207002a27bc22f89f308d6451431e8ff31baa145c07083f70756029c05f850f13f90126030846b002a451421e820f040e14540128a0513de16d44ff88572236174c33a849b13ed005603080b9002a11ac9a1401580da01240308015017a04e4106846b015602e4505832f0b76127c96a8a0f02c20f643e740b98ace01b2055c06d002a018410680250a8e2872036c061002a02f409c820708d619043ae906b114501860368061039a03cc88c8061039a01b4079843104160704055853113e602e409c8067017a4aec4f889f70526465c46f89e5055e27fa05cc06100da082c0e685b513fe27cc055802509e6188c218860503ee2fa42dd88f1017227ea036c06d223201b400a8beb00c2005405e81390b6a18842188605039a00942b88a4d14fa2fa48dc85bb11e229ec96a80b99fd60a52036c01500c20734320875d00da2f6c07b406d80c200941008a33002a02f409c862108622fa48dc88f1145616ec3288061039a19043ae83eb1fd60c3c39f8201002a02f409c86050b6a28b45db833b020613aa030c06d00c202e488c80f2817327b450580250a5602f42de406180c2091c03091190171018609e806d00c20ac4030822d00c2095409c80490856116421b85b5040a08e41328ac68473095409c862108b210dc132823883ef07dc4fe4239a3722b82102c02504ca2b8a030c23900c208147ee905109c6287a11cc0ab004a27cc11c80bd1fba156c432824903ef46e421589f4827b293412d84510c4602e4024842b0c06009432087cd027a3f7489b833d19d228ec5c886e5052607dc478425b804a2a0a09ec62300da018456b91b9158902e65f3806d896601b412d801517b603dc0128a1d0172285400a80bd027218843018b9111e23fac2da85bb142e284c24e88bf141a10ac14a40b9802a10d405e8139004a287409e8e7f141e1edc2da88f1142e3fac00a843507d611f42039243091202e209ec451017a04e431083290e4d01b62b384b3066601b400a8fdd20d602f409c8559027901b600a8fdd20d602f409c806d027b16d4547406d802a41ac25980bd02721884012854500da157c54d8a2d14c61b8c8dc86ff08a204f490883ef14e20d5417a8fe88abf1e8c00a4545802a02f409c8621004a10ac2da8a9b2372294a259ca11002a41ac05e87b902710fc62b681af05990d96276912e81bf037c87e433397b60052164c3b90699095644e8254856308b4030425b97d60052124c061004a28120f2c68d18a50096012824903ca10e42af8641017a1d742a28139056219043ae81e5017a04e421c85450f7109261248025804a096a124c0250abe29741038a2284772b4c53740fd88720f2c30f83f1068a39343ee823a813f2b4c5304025804a157c8a280fd0abe027c61e8025041a283c1dc84410c0610ac9a18a0b065e4bc49268a170dc6130c50a40fd8abe027c43e8139004a16d453e846711b212942dd92d501fa1c020b9c59f0e99027e012855f15d50096012809f0c7e119c2b3820f235e375430185a713fe092421e89f112ce0ccc47587e505ee27dc63f817302d604e437c85bb096627ec1b282c88b4f279447587e50b6a04e405e92bb12ce0bdc4fb409f813e00542af8be6813f027c2af843d0a8b077c5f3409f8abe027c05e801517cd027e09c82b1004b157c2d38637017a019c00a861d17ce119c8d788d91baa00940b6809f216a15142b6882c8a8b00541a890a30a8a43422d3c55f027218ec2d384670ace23646ea80e10b820fdc2e180bf0e6d170e03089f88b83157c09c85a70ace2b622d3c55f17ce005483587b88acf151c00a4253866229020b2c3d506a60f240b2825280cf019c05e80148abf49cc2af83250b79157e81d855f057a00544f9855f009200540f286c913e2169c49685a7014e0ccc46f829313da27f40e0919713ee4aec09c85b50b7627fc3ef89fa847300544f885a7014e4144986880b0471157e3e3845b12b2005407945478abe045c41b854700360f222afc8ad094a101c21e81db10623f6a2a3c63d0242045c41b847900fd07ce1f681df024a07cc95683fd037a3f648bf85df0a8d156e310862315c90abe0e38619127212e42b682af0d9a06ba2a3c703255914c6055851504022a9a297c5c1249d14560558049155d13ae7f588110862209c0ea86df014e0e2a265cad31611))))) (q (q (q (ReplayFast.packedGroup 6 0x249a00ec41f0141000e0128003003a10ec81e401d804a446400a801d000600943789297148a29d40108aa10d163b24549402180060094333801d802a000c09180c3004a1bc494b8a81152629d4212860d003a2a84167811c803b00540019297004a17b45188a81088a1bc453a814f0c52048c0618a9305fe07bc06883e5047a071423284ef20d9000e01280032536000c39c801d0042033c0be801d019e016c001848d0c2e00945348a61146e111c306833115a61a2c92688e714b60edc3f084b5219e02ac52f8555014e1aac263872e819f000c00e86dd014e41ac5308a6315a61b8c4738875096a0a6452f402194ba007600180252536000c39c83ed0006007401285a1019e037488c8125027a037c010810303ad008601088e283af075c1dc849f069a094a0ebca710b6e29b206fc0df11be3f9c3db8b670b6e2daa092c125255a00868818020827b000c067801d091a0404541402191c606dc010817e820329dc54d8a47077211043a2891e819f000c1f98087019d03a63a2811c819f000c1f981bb00e201ac09f906b01ba185c36e80a7004a0a6c00e848d066a0c743a0843f0df2033c42f80e90c4e1ecc47888f31fd62144442823a81d3107c5468a950a122a6a067c00320d6123406786270f6623c47f580dfa486142a06ec4b50005033e83580de817f1834547401d80060f64012845d0b4212d4003801d024a077c0db83ff25250076012800307b202ac39c8617219e18bc2d0801d0de60a8c05f40ab91c63f4c3838121022e02aa05fc0030c2e009415083d908ba16840e28021017e06f409081d70a361fcc90740bf807e146c1158d56803b18bc22e8617038a10f414d83f30fe6106c00e825701d215dc29e87328157009c1ff87dc8007005453380251626000c033801514ea11041dc83410856009405f8a930202187451880ab029e2a842328fdd148a0cc4372891f0e9221544a7873f10d22a641488817109a049441e83990b3616640688241094215bc3358326817f005422080250c1a1b8c569924d11be0ca419888171fce213452287b7053617b45508a3108ca053c41e91dd0731000e03380bf002a0f6401281dd146218a47ee8a45019e1cfc3a28a99024a2edc2cd91e1151612842f5856f00061f3433587c2819f005437281dd1462438446f8fe721d24b640678aa12516497c37c875508fe0c2a067d2d90c3a033c14590fd01364b6a05fc067002a00940ee8a9314622b4c314844511be205c7f380bf15424a2c92f86f90eaa0c2c9538ac2817f2f5c01240ab802a28c44628a74804b02ac94b8025149202ac90680bf0c4e02ac94b802514ba109439c8974817f02ac2469297004a29a2055c0150156295a05ed00b0bce0f94091843b038a0d1472683cf0f760dfc06e40ab802a009405580bd11f623f405f82ad16b62d845b285470c121edc59688f1085e1b9462e40bf91fa11ac0e6818100da3b2400a8a3114ea2a84549862923720fbc10992eb1042415a05ec0bd017e3b24935821d0193029c064411d9b6e1e92064c01515022a4c2878a44817f009403640bd802a0094055806d0b4228c45408a75029e02f4522832b002a291419e86e51d921bf43798e98817b0054540812308763f7454981df24d62a64053801515a61b8c47388750532250c54540ab804a0f64055843723ca11545df806d02460d14726837f04ba49e2055cf65004a01b43fb843b02460b6439f80bd002a28c45408aa1153218a421280aa817b10ec09183d9068a39340e28dff24d63b24064406d802a299a012c025017a084445a8617226e0dc424680bf00da47bc412811d027a077c09292ad07fa4524881809b22fe0fec252413d96aa127c5a2411d823a19545a5411d967e1edc5a640bf817a0474036c0bd004a123405f813d104a07cc2158a9b0c4e01b20b2c6e50dc62ce209ec13d017e009405e848d042247bc25a913713ca4bc446f85b71fce34345b9413d817e009405e813d042207cc53e413d817a00944f288e5111e237c7f386090e8a15ac2bc848d042247bc41284b5027a040c2c285b712421edc5bb413d8c2e12d441288e31fb64524268904681ef0ff45f940bd802a295c00a802501ee04f405e8aa0828f279454c413d904a30f408fc015088610ac5498a75065e183420140f781ee00545408aa11a1a23ec4788763153103de00a88fd150102fe2a38024817b0054197849f1eca29d2012c0bf004a11ac1a880bd024a03cc24688e320d6029c704833d023e2c2c57f849f0dca2c1c1ec80f7037a132c379803f073e0b0a08fc12511c6029c246906b085628cc50f8627111502f605f8a21017e03cc24680bc81e7005451840bf804a11ac05f813d20d60cf489b812511c6123407985a114b2127c52580f7023d04f600a8a5701e702fc01280f320d611ac19e9137024a238c2d08739023d03de09280f711c5047e1a886f30602008462091031c36079c74c817f07b206f401f877681ef0f6407b40f3802a0cbc0e1906b255a291405383570dca0c8a05fc0bf01e6294c08ec4b50b6e293a079c0bf01e618a4215811d0e7201b208ec4b50f2102fe00a80f30c522a6452b80bf154103ce00a8025091a2a6452b856b0c520cbc00a848d0e8a0474549863b088a070c978885514ea11843b787c30df20d5c3fc8a4501e610f40b29270823b005422281c31fba) (ReplayFast.packedGroup 6 0x21b2150c6b1245508ee52682091415076e0c18e6682a7054c71b81951cad06be2fd804f269d05b61ed837a8267184c402412d9ab23bc208fc563000d00063598000821710f4965407f8216019c05581f700fe01b40e391192576087410f811f02661264103410b816207ec30880ab03ee01fc036810b038211642158639038e4aec10f8341077648f4050873f0ada0abc192821303e6113434b91190a2e08740b681af0bce167410084350dfe2f1c0968c2d11bd04b61298213069e19a433984b10a8615440f686ed0aae3ee203fc12d064a01fa0ecd119043904b603f91192576087410f80b103f607cc22c84310c223f8c194833b0402032637286630f4d01fe88c80ab006e01fc10e843b174e23fc0ed861d019101fe0558639038e00dc403812d0cea11e42388ff309ea01fc20681d92115039e85d84a9008a06e2055c3ed013f21f41b68163113a4aec9298f7d037606dc07080e7087e040c20c86ef008219dc59e84b10eaa150c2a880ab0e7242ec14a809f14a6292c1648a48813f0cbc15086ff0f5e23c447c8feb0fca08ec17b809e85432a6c4858a68852b29e453d8a83149a29f42ab86ca8157494c1f68163036e038437780e708324aec44e8103015509e6221829312e209e2148c43905d20e0c172428d8bc6153a145c3fd1941099616d890884bb179476a425b9222433a12bd119226d095621b87fa84930f8c3cb405385ae014a123c6e5085e110419883bd249908f694b83f4845b1f2c33d421b868a1d3c92542119fda209a05bc0b702e207aa0cec339043a064619c833b146a1f2c372833b0672067405886eb0321067628f87cb0dca0cec19c819d1fea185c83086eb0ac6037c3798fa90ca2294c2488a50833b1f2c19d83390dd61b940c8c6f3019637ec4a38a50815b199405641878c2a499a0c2c1851c723a7c0ce8d80830b061c73281851b39061e0c881871af5077e37186e51601070e05880f3043e112c0e1806d086e10ac10881f700de077c100820704361b9435b421b8682237c42d8293207a0872108c21f00da1264103804903e6198400c813880931f1c024416b87760d048e440b192020844100816b0162084c34b80d1057a091c0f9821d043623842ea416b8272000c0b592e5158224041248437045a18f42e6823d03b509260b581390006116421b817b1112401c40e851682df07dc10f806d0cc207ca0b5c4591dce04e4001816b02de235c33c824884a71b8c1094249842204e40b5816f10e60af40f982010426189c21791b901d6087211ec4591f4a1c3428b42399fba035211bc237091508ce578918b164908c6212924c816b160405a80cda106083a000c38f0e6203343b080012389005600a838484570054446421f802a29d210ec01514ad084e00a8a92841f00542e5420d802a173a105c0150ba1081e00a8a98840b00545bf4201802a29120fdc015143507de00a8a0283e7005455041ef802a2e020f6c0151515077600a8b5083af005459a4117822e3fc20d9c431085628320b3c167206e0cd40d986b5126e38fc0eb41b382ce40dc19a80d303660b8411983ff049e07741eb828c83bb093c22e8277075a1aec0ebc2a312d906ce19a88a082cf059c22e843d053607143f98335206e093c1eb87710ce1059e127816705be0cd4344817d07ae0a120bec09b2449059e19a90370d12093c14d809b018e495c887922505d608c48d886910511034e14d8d5f2045006e00d84f501a5055e85d804f0eb1028e3198ab10146055a0a3c79d0f3e0dca0a0c62b119504f600a8a8114ea0ee4533412587fa0ad2089c06f00060f8447b812302720d1c93588ad016e0f240b880870365040603788f7068e195a06bc6110382035a071c8e90fc6239c41f8331084202bc0fd81d506ba0b0a06bc1130ad6279446f88e910121f8c0729174817f000c09c811d0c2e433c2aa848d00de245439c84b5043e1b9437984730bea040405f890514c2298c5348a2314be1834248833107ba21dc9268a49014e0edc47187071172048402d40bf8de61b942aa891501c6111c19880bf077228940e180d6817f215405f924c81af0cc45378a7114da18343a2849110aa48a443b8f4d09a6035c6d282731de9040600181390e7212d423985f5043e185c86783d910ce05a41ce854304ce09bc0a08f4d19e63d72071ca95020228cc54d8a8d02d21244753854301c5047600a806f122a000c09c8a67148a087c51881c3088a005400181390662047442a891f18ca2a6208ec01506620ee415f8a750fea295a07bc0030272494c07b8f7c822f24e44a440e383ce388a06fc52522d1037600a8a81148a0cac52b406f800604e401083eb11722f6c192889d242e0cec1f387cb0792413c1c585ff0dbe00545338a57154228c421587fe8043000c09c88ad00420374316861707e6193c0b3806f0f0648da06ec021000604e406e876d087a077c2f68755002a299c5508a31153221243f740dd800604e401088ad00dd033e456843d1fb6076c4198910815700545338a8114ea0ee4050406f81c62cf402dc4bb004d0086001813900421dd47ee805b09760fca010c003027201bc01089290e6a24440b486dd1fba016a010c003027222b421e852d02e20b1c4888fdb09760082050c01514ce29d41a68a9880b700545338a57023e2a02012c015028e299a010c121022e)) (q (ReplayFast.packedGroup 6 0x1edc15e40ad80ce109410f80a100da07dc10180f3077a1134083846e80db10940368025006e048c06182132372040410e40a180ce087c10080a103ee00dc012812301120804372842507ca207c82d80f3040e182442186f91d9249ac80581bd0bca45fc88640a180ce0ef42108331040621bc15e80f280db18ac059402581ba01b4012803700ce04740fb80ad040e043c1df80a10b72235206ec025006e019c08e80a8815b00940338037023a02a406e80ad004a019c01b811d01fa05bc481813881fb02b42e9803681bb00dc4aa80ad804a019c01b811d01524464100802501ba0094033806d006e04740fb83bf015a087205dcb91251e02ce16180f2815b1b9413c4025806e02c407980b3086e01b492791e5033a1f1c0f9842b004a4a3c4b4930d11e2084c05390531fba0804372926c804b00dc05880f3016610dc927819d004a086446f4089806e01260018138808f308c07e402f805e29e40f680490f9605843288475008e04e42dc8a86808f1944024804714264aec53680890f9608b423a9191027a17fc30a8015150a2a1c52f84310dc605aa044c07f0ca10126328889d03da012490e8139008e0fac9ac84350e2a185497491ef14da17fc20e8a1322320b4c4008a8d011a0644228875b0c4e06f408181d5101e3f9c37f87b4809319443e58047142622740448a6d0092081480988df1fce1edc3e381ee809301240eb408981124aec32840898f9601240eb8047142608143e381ef2026237c7f38d0d03ba067473f83ff2506194202ac0ad0fa21de2023c04701621942023ca79005f194402380ab03da011c328846b005e1efc1e18089257602ec5368055077a1094237886b1fd62b4c90c405583da194402a8014808f070c044846b005e07b40a08a8d027219444fd842512c229b402385d7087a297c51e83bf0dca09e40b941c383da04e40a08a8d0ca247bc53687b711e23fac5698739150905ce3918a4e82c31bac00a408988d600bc32881ed20820224807414183da05d4328413d8206468c38840d58b8e28aa05bc4e50029008694b802080e30fb405b84b100e103261018209140d01c61d0807104d602dc13680d5124616a4064807f22e241bc760813d028212ac254869f0b32186c01b414186ca187401b413d846a349c2678bb0819309ac13680d5016e16a449183a100e203248b8906f1d8204ac00382ac825712ac2d684a881ab1944064c0710d8a0e8488c9070817711042238b72816f0e840fc83ed1c2102ce0e18036809300dc40d806f0006048c93580b7027100de05980c9006e2fac01b80d5043e032405981fb00ce01240f980bb00da01fc09c849f020f0cbc0ec40bb87ca019c0f980bb11e220447f5822f0256081c30580eb88463384413873f0dbe1f54460810323a22432024c21f00ce110421188d9009208743848611020e03ac1db81e50279041e19483ed24660c44717896281d70a6c926846f0dbe094c435891d02e603aa024c067043e0124122813c80930cbc22084230c224934237825310d63fac2618245004900de01b80c9016611640248d3100d901261a880490166035410f81f703e6198415e40d581663d9406a40eb9fd6009206ac037248a03260648201016607ec06a821d01d6409c0f982c316ae2e42075c32d05261b940fd861108be10b40e0806701d64b5c22180d111be493442d8841006e0edc0b0830481d74ae401b40d585e2032405980eb01aa1be4083819d0a5d041e0fd8067041230d40fb40d58166080406480eb0dca07ec30880d500ce236496b81f311be0b0c5b140d585e2409c0ce81f30586404c46f8fe70f5a1d5498540c983f6080405981c10192041c06a411185260cb4423410780da087c03f8049027207cc2f781d881ab032410f820103f6019c09e84410ec9032610f8201016607ec0648067006e03540f984672232129419e88ab2605035606a842d03820b0c0ec833105261bfc0f48b91112621a447a838921c50326216845904463f8c06481f281ab10fc2208449089a019c0ce81f30f8e1432064c611065203240ce40bb8f6e0b22059c1fb01aa02cc05d875d0222032c1098111040207cc30780f302820904083821c8483084c3078201015e1b9c0a0806d085a0fac22981c105e2115c0ce847d0de610041628de310860aac37c871b1bb20c7c1318df482830fac1ee82ce82230fac0f9821301e61cf40a0821c820f01b42148968816702cc05dc0bb04461d7205dc0490eb902ce07981f30c56114c06a81fb0eba0fac308843101660bc422b873d033a0804883847d00da0ffc200840520261b9446f8843102e3f9c37c87b1234e03442fc902f043e0d043db8391027245ec37a8206816707ec07980d50eba10c430883eb03e618ac22981c1043a0b6494786ff108623c447988f50dbe3fac4288845061e1cfc05982970176087c120806d067613ac0818111036e04fc0834241867614d205dc1fb01e603540f9875d26920b62059cfeb061e1cfc37f84310c220fac0e087d9067e2304036802506820d6c251821f09d6115408d832901660c1c068824124ba02ea16cc21d0c220f7410042cf843a067488340638c2e238c7ed8d5900c64522164c0ab02710b0e31382bd80fe04e211bc4f7046e0df20f5c12302d207aa15ad173026d0ac67278ed6855f04dc29942ad8c2a13b42e441af835e) (q (ReplayFast.packedGroup 6 0x52041c0711dae03bc6c280391d02064c0c8808109ae3b4c109877f1db90206005859101de36140388ed7032200e47408193163a079444f87f101de361476b8193076901c60778d850bee31ec03881b503ae081c0058ed30d2a013c28c84ad0a7e4532038c0ef1b0a00e4740819300cb13647698213031100e60778d85034a03bc6c280651da6075c0388ed709ba002c0418dd1019e1fac3f6885d20fa07642bf8e41010200e40f480251db213e471f88dc819f03bc6c280651da6075c0388ed709ba1314005408383ae141c067808280cb01c476b80ef1b0a17dc63d869502aa06d40058ef90a8601cc6e88e070a7e15040b990a91c8216842d4819f0636019485b87ed0af241f4107415580e2136476b40cf841a1faa038c1a902aa01c445e91830432082a038c1a900e203bc6c2819102aa127436385f718f634b433f867d1dba3b6429180cf0a3a14a4005922d0a9a04ba038c0ef1b0a064436386ad1d7a135c038421981de36140158dd10a4a002c0d283b48417460c0d480ef1b0a0644363820b00fa015c70384d70aa20862105c0ef034a36120d4c15509f203bc6c281911da6082c01886812196410c0ee415581de1b1c1208ed30152082c865882f117a39048c180ef1b0a055476881a910a6015c2a18e0682ab03bc0aa8d8484171b1c07780a90d52082a120c0ef1b0a06443638241037e39040cf84d70016094c75e82450cfa3b648de812e84a703bc6c2819109ae1b1c038c071051d090607786c71dba19fc120828e848b03bc6c281910d5a34b445e9183076909060778d850322135c0388ebd0d5a34b445e91830a7239040aac1ad034a0052077c0ef0a26055211cc8b9027108d6329802481df087c2d080ef001605542708551025d087e26f8154843b18b415341558bee31ec03481550016150476d80250ac2150c703821b1da6070c76b8fbb0b420a0c1378ed11d7a0c84181817f106a41f410e809503020e74107857d0afe00dc76e8e4116861df40d58924843b01040468e410343068400a421b808a12ac004866500d905562fb8c7b024602b476981551dad0866097800a842715f44e9904903b107de36b81f6841b21740f4420b8a823b6a103c19103ae3b5c0a08ed2840b109c6f182c11bf6075423d835d1bc9080631686130c9e15b49a785970d3e1e2405d84db09563f5449980ba82df1b941988447052609e41ac816f11e2176c5c841fb8142231a023c45d008d07de35d83a283e710d41e841ef9222464207dc0fb145907b601b8a2c83d7048c7cf41e9897e15720f2c4bf0419077625f849683b312fc1054083897e020a017c4d5005d075e264802e8387131c01741b5899e00ba0ccc5bf005d065e2db802e8323134c01740ad899a00ba044c089015904be46d82b0814704bc051416d886605b20c5c3cb043502fe23580be82ff017c15041799692113a0b9c04f095612b42c48007032d05be21782be82cf051c5f741438c2e238c02088ae82831a544b7413d95ce456a091c4c1005d04760c58024821f080c00a4107845e1bca080ce5d000a3c7c7ae8f4d0d6620ba07fc5c5005d03f6672837b1c9a4cb40bf40fb942e07fc53e40e5943a07fc541405b81fa00bc5138a33140e184406489ef0eba1ce418a8ad30dc6237c7f3805b027234343db8a21144a16dc51682fd1446038c0b38a1e80b72b4c47587e511ce21d437180c913de1ce40178a0708460394516819900b617648dc8a2081cb001c30982fd0d26288c51284bb05ee0ca40428805022e13d420c405b95a6239c43a86e3019227bc39c8a070af20a640cc8491014e073c06a85dd0e0e03ec072873f14460f9462988c900b503f65138a330eba18bc06489ef140e159418a851315a6237c7f3934b0c2628b42b184470c4e34343db80d724be1ecc5108a2514461d5437c845d07b2023c1a9847f11b9003689d800c81f728b4079c6091ace1612070c0b10fae09540bc40559fea029c8d1813900aa038409891f906521bfc7f490d50b720fe447882fb20a6229c19d8a4081c3038409c87cb0b720e9453140e180aa04e41a083bb0dfe447a02ac1390eb61f2c0588181070e05e40a187e701c203cc8d58661146e1b9475d80551d6d03ce09c87cb0b720e9452940e1833a47e206ec8c30029003e070800e819f16a42d78312818707140e380bd8192289c0fe8a10817706f42998014816f03ec07f80b3836a02da056cf871ef61c7479e40a9924613a401740a18aae00ba044c0a101123cea050c7250e363dfa044c7191e8101fe2f98575053a009a036c0690a7604cc25e40678e62007a01bc491005d0096012803700ce1fdc103806d03ee0034054807f0b7204e2036c067004a00dc0f58088801b00940338345006e10ec0e280b108aa0f1c079898f1fc212040508207015a07cc05e860901760f7447882011fd608e4006825326420df2033c067016604e2033c02500da00dc192876d00ce030c0fb81230dee087406e821304a62b4c473883f019e49ac618820081bb009406181f71d9200da061c07f00da0c940c080a8816700dc00181f7016616e410340b3806e263c01240ad84460092036c1f3004a00dc03680b101e60f7c4c782070c1202841ee80bb040223c47ee8feb04a61e8439f822f265634c2050c2cf004901b60f98067043e028403681f7040603cc05688691fce) (ReplayFast.packedGroup 6 0x10a401186af06e903a60fe8a2280ab008c111805501d203ac51188152076287a075c2b9004903a602a8025017e0ae451640bf8826009202ac055016307f400a4055844607340d980550896116c01286310382008c6439299233a10d45318a4106020d0405781510339015608e8139004a1f2c02a40a3804a015608a81968047028c53080b114f6008c1118a948047028c53080b114f6015450a8433004628ac012862b07be1f2c8fc84810652115c89d8a510aaa2e4437f88f10e5a3fac3639062816311ac0518a61004628ac012831504064a5c00a40a3814600540588a7b004628ac01280e9147e02fc0ff8a1481d3008c0128021062902c60588a95004a1f2c90e9217004a48e450a8611004628ac51f83dd033902c62158023145600943188075023a12345378139142a053c314861103fe29ec22d81d3253246743aa8435151e0c043a2856b0f52237c44885a48147008c515802501462a540fe8a1502161f9c53d40a3804628ac051820314f5028e0118a2b004a028c09c87d703fa2852051c0231456009433081fd14de095450a4023804a18cc0118a7b014600540588a6f257604e48ce895a816302c453080a3002a008c53d80250c66467424c8a8e81630094011822d14f5028e012802314f6028c1168a60814700948f78a6f004629ec0888a95113a04e40588a150c2210c4319919d01d22a3a011c0eb14c2043c54a802500460054051820914de28543c58a3f02de1ff2011c10f152a042409c80eb14c2111c012863323de000c5378a1507720d043ad87b70566127c0e088f111e604fc01188510a2e0e6c23182f314a104260758a61257629bc051812081d700940848015252e2854308810f152a47bc53783e5025204e43db88f110223fac41380eb060104a6084812181560052084c025041228542eb898f14de2a3c30485b90272091c47f8a3e8147043c54a80250412126450a8661151e185c09c856d01460ff40848fd28147185c0948ab1014641d4471410f82ea0092085c025142a043c51591af047a23644158a61021628fa087ca15023a012408741118222088451f4111804a119c7be8049142a070421891ef14de2ac4068812114f6121c90486f914c20d04452811114a10486154802508ce3df40248a1523de29bc558846b08821b943798765076e16343e283170e85042e0908025021628541048765002a0ee48f78a6e82430094220807514dd042e2468024817f4a5c05f410196660122022c683044d00fe0228265020200fc09088e2820301bc37980452246001c08585410201042e00186170c5e193c3c6823900d2009a080c0490c2e18bc0e284f5054a17f4368857312d50116080804902160024022890e8217040403786170c5e193c3798049252e2ccc0a980bf060228fc0858a4082a70124599806f0de61f2c1808a7b14fa042e01b8f4c8203185c0e2801501fe066409c8935001201a48fe80951ab2042c0f1840504f2423429d86f302a60c341358165020109e613c812303863d5213ccf49015a3d2a037d29700dd09960348fbb002a47f403180951ab20a0c13781e302a60ffc1fe91710b620eb2131c7c91a7d0916122802504c609941c089310175098e122802504c609960df87cb26a1098e65d8245a10a00943e986da8313062401241318b16161a070c2ed0d32099202ac245004a4a5c00a91a3026202c421980e10fae1f2c8f28a7100aa28b2070c433004a4a5c00a824504c6094c0704263804a02c451587d70f96479402a8a6e84a712d401240e1804a4a5c00a8549006e1f2c1ef80e11d5606347bc4245804a4a5c00a91a302623fd43f380b10c2e28cc54a8a9b0fae47e4070934b0272152401b81450dc62aec75342418a32013c8a68b7a832b37340ca8de4846711b4513422b831e005210cc1a503ae005467781bb0427423499a420f8dc60c52106cf7103ae366a103c2071f2d082e1fe91d4807b367c6dd8dbd1b4e36340bf803d0b25020e0418b94840f075c6d641f78c92226a0f4c02d0502361a0f2c78d015107760ee8da5038636c20eec1d703223e720ecc00b267e00f46d041a983523e6c0da8da68353048c0eb8dae81934aec06441898f96255a0aac5e10bc60c6201dc7750075037606e8024825f18541b840ef940a00943e2816081070ff48f640819b66070c6d3407d9b82070c6e140659bd2070c6f8405986d204ea01cc78d0dd500c601881b50246364a018cd9503ae3d22016c0ef005a0a3c0778d8500723a0402c819300ca2c7404081e509b2227c76987f1006201f2040c0ef1b0a00e4032802d036a075c0058ed3050a44e466288d323361da485b8071882a0092032c02d01de361414280711c8202040328206810303bc016836680e303bc01682851b0a00e47408193020606e400a836700cb03bc6c285f718f606d40eb800b1da6148428c830d11a500b60778d85005a064476b878501de361401681911dae01c472080391d023b7c58e826d04660e5c75e402d80723a040778d85032601940778d8500e2390401680391d0201640c98ed704563b4c26b800b01022c7403e87ed20fa07642c0871f025e3b740fb8ed8810303bc6c280711c8200b401c8e8100b2064c0f2889f0fe201f2038c0ef1b0a00e4740819300e23b5c0c8808109ae3b4c018868101062c740f2889920aa077427c80cf87da)))) (q (q (ReplayFast.packedGroup 6 0x28401b800b021601947b88f27006a3a8a026c0ab047a03cc122804f006202a40d5815503821a748d8826104e606c4006804c80b30394519404d847a070412282b30046022407d84b104f2028401b846d1d463c9c1c68a6a806308f40e082350de60ab400680f30bd2091414682b30d221e04376825b22be1b640ae8169006201341718059031205c2018c2350f02096c0ae80f303560a3411e915f001a091402782b3021a04ec0e086910dda19cc71f86f3046a1e1c3c686d30a4e03b419a8031004602840058207041a0d7c03d410d846a1e0412d816902ba03cc0d5828d00e608f40e086910dda19cc8af8e3f0f1a1bcc154892f001a091402782b303020d44093802309620284293847f03b2002c83882251052426c0f88107806e03ea079c235020e1e1c0b38235048a041c3bd869901e606f41f6823d038204340068ecb0de646c40f241f19ee23e64793838f078107961598245199203ec11e81c1004612c429380a1006e05f40058f911ee239a47cc829107260e3c1338f2682cf041c34c80f3037a0fb40db8cc903e208f40e085e900860dac0b8800d055a3b2c379892f02ce0b8c0c4c70708d1041e07983ed047a0704083838081e706f41f681b702ba332411e81c1048a043411a82b30b4200341569311031209bc3488e3f04f61e04376867309c2149c046828108fe07940798023052a02842368f80858303ec01b831483cb03ec2c0857d092639ac73080011c8906261f681b7047a070412285b10f2a062495a41bd847a070412281bd09622cc20dec1bd03ca08d2027c04f2121009670c81c31c2d0086010802481d303a40124187830e009201fc03f004907de0fb80248403080401242bfa47200920f7c1ef004900e601c80248437086c01242bd90f2009210ec21d0049045608a8024825f04bc012416182c200920a1c143004901b603680248573416401242b59c860092095c12b00490ace8918024835f06bc01242b1856a0092099c1330049018e0318024855b23bc012425b84b60092155c3a700490a9e23a8024845b08b4012428d851a009212ec25d00490a868ac802482af055c012429d916e009214dc65f0049092e125802485331974012407580ea0092019c03300490a5e3428024852717ec012428fa69e0092142c6eb004909ae94b802484cb46440124263a4ea009212cd17300490956934802484a3321c012424791ba0092122d163004908f68678024847318b401242278c5e0092111c613004908863198024843f158c01242058ac200920fdc7c5004907ce3e5802483c7193c01241e18c9a00920e9c64b004907463248024839f191c01241cd8c2e00920e0c615004906ce01284ed0c5e185425086d483171ce4012411f823e00920c4c6910d321e520a7c14f002905d60128617038a25920b7c16f1c6a360a0b7c19f032638f205bc5410d7d01be0128617219e00942b1806f016d034e06986be816f009419a843d0c2e3f740f0816f016e0f242a0825082df009430b81c5240e18bc29d81f680df009442c806f0c2e1804867416b833204e20b2c0a10045053e0d3814e82a70e540124151a69600920a7c1a51afd046e85380131d0d043634d84ae808f10e4023818b0f3e0962085cfb303863e5a079cf5902463d3a073c02501ce046c2b6919322c6184c25d853b000e0c340e58027083224cc81040e7804a0f540f8810310ce02340b4873901ce02ac31a8181070e0e743ba8b3d02aa464408584b91586098413782c704b616cc3e587950a82150c2b4873f004204ec857835109ee10241d486df0de60aa4079821f021a0114414909b0782070c79c410d9e7a04347a540f381e603ec0948037004504a67b98ea51c4204860f3823281e7070c07980fa821b200c0524021804244dc01f410b84ce0e72084c19103ae3e82075c0eb1a4a06445d540eb836a02b45d740b1804a147c05840e987a61f2c2198751068a22543cc827506f902c602a80b101d2296c2148a71004a1f2c01180eb002a16e440a81fd027228e4512811d086a46ac22c8a770ca6292c24185550652231a075c055016203a452d8a71004a1f2c0118c8707d6009437188150d6e28e446f8435066e3f9c1318f01149629dc9478a2481d302c401287cb01d203ac0f992b7060204240e680cb039e37ea084c0e908aa009494c83ff226a04e43e581f3083a03ac39f8c8700ea008c090862723720672074c0b1039a04dc43880250f96479421a83010de639e2058c189004a08b402a87cb0046289421880b1004a482494a8a7708ae25a45254055804a1f2c1d280e900aa2a6c0848a2d004a1f2c011810b08660f7c2408457086225a4529410b81d2298c2148109145a015454d80250f96008c30781cd12d21b8c0fe8a53178e00548d588e711d2321c0758a4101964adc41f87e3065202bc10241098eae0092074c0250f9603a4085801481d30094074822d00aa1f2c0e68579030204dc08680230c1e06cc371816b14d239e449791192296292437f8e7a81d303a41ef8055004a008c8fc824506520cec0ce83010de614dc01b810882431a1c52341118a6e0092074c0e9004a1f2c085c11501d600943e58c870af2015401180370452485c19483010de60674084c1cd0196008c6f581d103f62512075c3eb004a321c3e587990f260a040dd8537049903a600a80e90e8a) (q (ReplayFast.packedGroup 6 0x1946ce401f80f206446d28bb5015a36ac00f8db5040a015611482270a761f6a00fc0ad1b562ed403c801f000a14fc1268d81040a42146c5853b009a213c8a681391af60664060404d840a14ec1268133217602ca00fc0ad1b561cc410280ad1b562ed403c90851b1601342bc801f1af6014e113853b229901368428d8b217635ec2c0801e805314ec014404580a601140264053808a3f1a026cfd10e363d9a022c0450e261c847b540459f921c5c7af4035894e25bc25580b3017608041eb817a80630424040402983ee078a00bd35b0fdd002e3008d59002e050a004cae721b5000600581d1039e000448c892f0de61b7c003854300d20ecc29d800909e2244c010824d0426071c208840b010a302c13e8267075900860e781f303ea0082005c00102ca24bc03483b3006200548fe800b0f06398a005c00100d224bc1d98031012a47f400a8165123200a400587891cc500a60b2800100d224bc1d9803123fa00543c68e62800300a405d914f000202a471f80bb229e00d412e80a9044e154c018802d834e0052000c1d1005207cc003802d009a1bcc05d914f008a044c011892f0dbe093403993350426168443381cb010a022c361824305ae086419a80fb26224c6c1348037194e347468c8001190501164978044809b00a449781d1005a001c0e38212807f066400a402d8376053a014d093125e1bcc0f981fb0dbe001c3c68029039e07440168543007e01340fa805305ae0b8417182d106de021412f80d307ae0182029c78d0052073c497802d0a86001c0f981d10de600fc02681f500aa234c029873505ba0a2202ac53b03a2073c0f98007097613c4489805387da0082026c1ad008b084c0618014807f1b7c05993350426071c0e581c5010a00840b8857b00a500b63c680290f121da434d81af027206640674029815200b4598400b809a00a40218041011a002c00a80ff0b06070c7cc80671cd100be1118934805b088c11e402583be080c05c4021817a03d200ec6e30045006e1978a20801b0024049808d031604ac25481bf00350026055818b0012003400e81130126008402f83ed023a008c01281d10f2e03ec01b85430b62389c75581e700b500960118009001a017c0498007003a044c02a8107045e023404388c9004e072c885843906a20aa4004800d00be0fb42aa809301ce01dc01f82e51fbe0a1c053809b0dbe1444443802510c600bc38d908d0a8238947bb81211d5100960168f4b03f20114846802505e2208c74b920515a100fe04680871192009c0e5910b0012003402f83ed023a024c073833508d201b43ca8595007d01b627a81cb0619015611c8093000e007408983ed011a01543ca806d036e14ec32c406d847205c42d581cb05dd015611c81e30126001c00e811307da021c046877b167a009c09d81cb007f42340db401d8126017c1f680e70de601540e281cd04d604040038023060205d400285410a8642343ca81b70e7e040c01f832904ce00747948e231eea3a9c1c7858e803b00dc03d8a7d003a298a01fc03f00da04a494881ec80db070c38d8fa280ab1bcc049805f07da039c0658055039613d4383833d0a82150c25c81f9054a4a1c655840f0802105c35081d1061a1e5411b893c80ab08e40498087011a009c0e485750a7607dc379830100a9017e1f6811d012608e414e81f304a20cec0ce82650f2e099c0e085430a8216c4379805f06023cc471583031f81017e06586f300be035413886ff060238b40f38eb280bf01f402f83030e26377202fc1c31bd900860498087047215b415e81ab0832001c8cd81cb0d8201b2006c28101260944006805f0156062c0108023006e03ec13187870525017e140826f016e0022006c28104a20474137828304f61b1c0048555012601dc0c0802f10fe3f9c006877d0f0e07bc15f81ab02c6150c05b8f7900fe07a470b8e591e3a3d441ae805f218d01fe236823301ca4a3c526400d80120a041288283001a01fc3c980ab0a8616c47558e271ea6079c1198f7880ff08e414086df010a002404980870a7607dc04680770d8e1554017888110c2062c37980230a22029c2a1807e801b1b4436780090126021c046800d0502094414186d100121e4c3b382a30a820a7c89b8f52801b051c11c81d10a7613c401381cb03ee15cc1b9854105490026004800d012602ac12e8031056a0acc0b2820f1f250026049825d00620ad40b2825d00620ad41228009004502260f9879680f729c401b8205004501961b084fe80ab3f1c0e18fa8809f0cd43824009812613e400482b30b42060401b804f050209cc0058055055203340524055942e13e40658a41015e0192027c2b3012600dc50b84f9001200c402780cb148208fc057827b00c9013e04980e714e20acc50b803100aa0ba4027922480ab09dc13d822f14c601ec1dc805514f901ee0e18f7a809f0274159803104160b9c7be843501f5006e1478293047212ec2588419000e006c0d7404d821602b40f54035841a048c0da8d9880630914079823d009e00c405480ab0362070437982ad001a1b7c01a823d038217fc12282b309620cd407d8023014200dc7c88f711e921c6c2368a2714221bec541403585660914079823d009e00c405482350356096c3bd804d015608e403481550362070449782ad001a09740c0907105aa12c41e280fb0046) (ReplayFast.packedGroup 6 0x4e4379802b032a00340ef402b81aa003409c4021844e11540f9829b00960084153822d09020ac421a86f310e2007473c4009801207cc10f829902a600d401985e70056012c1a5845500ea07cc7dd92e1005e1dcc70685f1227a1a8a01ac1f3009601ac0bb93010cb6002419c866d0da6093c8e687728013012c004802a805f0ce412780828057007c299822700962b9c0f9829b027a03a48614029805206ea006c1450019009600590b704521e62010c1f3025d00660fd8495266a00aa005c3ed0316001c01f8138800f0fb41f183d700160064003827d128200bc13b80691ab20ae411a80151ab202540008165025a08fc4a54007801600e400c823900fe03ac054800716620182003c223000e201200cc25d0017002c00c824d0055006600c803900161e3c10283ed00621a7c01a40198072002c3c783ed040a15041f1827d005e4c44022400b8a8612ec10283e307da0fa43c1878903a200040038019004a09f40058091211a0082012c0250021006600c83f0804b08e429d84f1040a00542a184bb018642340599015026e244c012403987da00e201ec223211900e63c6816102d61e341f482350506030c36886cf028e09fc136808700c238fc036802b8072004e0158235002600340c0803d04fa01042a081831ce6397c38d8e7a807b060411a8013007a01060208600807b00f4006402b802600340158039050600f60c681da807308d40098029007100ae00980590082180411a4013802606a4015803d1f6e06d46d9403d832202b46d7402b805608e412581d3038242da015c2850235004e0158013001a00f40288031000e08140268055210a014c02e81911b1a36f40608d7c80bb3f2c78980c11ce501465e181911a8d0136102804d109d00f601580130062003402e85a3027208e48cd80510ed2037c008803d040a08a201ec05d0b4600c40ab803c80bb36fc0c88fcc807b00f40c88dbd1b1a35f406280b4807b3f2c7898df71ce60aec05a402b802600c4003800d02de3f540cc819302722f0c026878e803f012c06e4013801a063c0158013040a007c854402b801a01740c7802b03ae01dc2a18d75001a234c8538d91040a15046dd86b10272168c6df82bf0f0a1df4063803d1ae63a2413a8d9680bb0814743402b801a369c2a18e27040a150415f8fab0126234c85381391e56031c2d18217060637bc7d7802b012e01741c6814b01b5024e0068da7032601de102801f80ee0052006c0931d5a08140498ead043e003475880931d5a31cc63a81c303223aac10d8d82801b024c756809909ce089c00f800d1f7502660498ead043e360c6398c7503ae3aac85b811b04464272049c5550469007e00f8601128201047558e3d03863ac4141820503423a8200fcc7318ea360c0eb81911d563ac400f816f0071022e018800100c1021e0e08264810304d48fe403b912a11541e68269007501660d58028809f00a40dd8239051a0d0a014c0930051005e0258059041e016c00b8a108053021c040800700d2003402488d30766429c8c0866f0cca089c0c590b303f60fb43ca81b7008222cc098804f0ea6088c01482a0809f03e4025811906f20ddc1218287009e0cf4234910b05960382043c18b202a088428b83fd010e07340898bf2810f40540be80930102012c110875f0a2e00040558139010e0cf4139828a810f020400083ed036e08843af85171eca04940fc85a11f760fb41438d6323021e52040c00d0126460411a800d010e42a404c407f8382078203ec3ff1dfd012e0f9804b02720124113818b022a09640588197142d012e03e825103e6099414081c10222485c025407d801a0fac0dd85b1011101ee2f3811f047901ce111815103160bf2038c4551d8501b62a18213016e0be40e6823a80c7018c0208c15056e4052033c1c103c5019650e875b141d018600e801080af1b8c008404b8de60c040084039840a005200fc24102810046008801f091e077200fc6b90022123c03c801f0096015c01c8bb5042601846c0878d037608aa030c0391b71017e1018a2c80af00440eb804b03a236e2025c0390022048c6d5403983ae004200fc1c1040a499a008c079003e017c02b80110382089c10284ed00e2061c025828500ca1a5435c8b7b029205cc40286bd0ed6154c99a8139007206cc37c8105030a06e43c080dd01de0ec44af872902f2189c47687b28023007c00880579a7a344c34a81a28023017c00f807900c214ec036805500ae12e40998011216e013410981d10f1d015e03c8055210a150c2a088d3109e046c0298066802301e402a90850a8614ec09980df217642dc6fa8e711e1638ac7e18eaf01e2067c10a805706c60042036c0610a86150400f8f9d1c461ae4036801500e63a9c00f8f9d1f46017c03b88d3214e04e40248f29018e085c1818deb005601740a5814d01b501de0dd87850f1a07ba039c079042607447d4406d834a017a030c06100be06d47c9406180be007c03c806100da04cc85b806480c3017c00f806100db046c03240679e1638ac7e08f311f8639c40bf8ffd01b101862f2805f003e01e40308065836a3ec2030d0b70282045a02fc01f00f236946d88bb50d2a017c25384ab0446004c85388050a7608f202fc6b90d2a2ed403c822709da01c40b9804b1af612b40a48579043a1f6c6c78139266a36d40cc80391b02))) (q (ReplayFast.packedGroup 5 0x20ec0a88196800b062c00d8015003a008c569801f1eca001412a8011004200ac507801314b500ae0c5802315a623ac3f288df1fce1834371801b002a007422082f7046229a41db87b7013e04e2010c18b00462b4c47587e5146e0bdc51c4011803a11ac12b4005844e078c0fd82270316006c00a801d03c215540f1802315a623a43f188df1fce183421286e3003e3d9405581510272002c00080290022056402c808d0cee003c23b9287014e21dc24780371076166c3c3877b000a0ecc03286a703aa20bc108846d1f09007e0e6811301ed00760c5801b002a001c00f801d023a07ec09c80bf0146285a00ec18b0046007c56988df1fce205c503860d0dc6109400d801508d62874421928f0fde1be450587550042019409c84b100f6002c014813f0bf20344123802b065211b4042908d003a074416080251ef100ae00f8a1d08d6062c0118ad311be3f9c50384450fde006c00a86e3102e239c3f084250c1a210c37c928f1416008403281390962002c0b28a0f0eaa23ac3f2823105ee1cbc1c78a0d0d8e01cc98a82490582022c0008f4d04ce3ca2010c7ef0eaa18ac22283d92551007e23581ff00b600660fd811d022a006200dc209003e006c1018a0680370084212818b00462b4c47587e5003e017c111846b040609544c78a23001a0efc3a4846f143e01bc00d401f8316008c3718021030200ac1048a17039a007a015c209005a263c0c5802315a623ac3f288df1fce1094015402d805a0604104802f141900b60c0802d041200bc05f8a1c805f088c0c580230dc6007e00f8296805b0efc0c5802315a623ac3f284250dc60604223820908de0cbc1d78227044609640c5801e804308240c580230042109456988df11d63f9c3f28203140e00ae0158a0f08820ef4237832f075d00ae03a80c9143a04e468683ae804307340a880fe803f054400080630021004e3738012803b00f41664007839a0acc08f81c5000e42340244007809200a425880068027183c071400d801a114c2228a82801b289c2238a3280130024088800a8013089c0f982590222089c00f81f30536012c0068137026a08b40f98009009641bc009400d83e6003400f853305021212006c22703e60a6c025800d004202040348095008607cc7068799003e012c03e816d0336007401692f51cc900860f980250061003611381f300cd00260f9804b02c2089c0f980090eea1e4c970892b001a088c15586cd0ada14ec14285410de622a2006c00d03e600243ba8089050209bc038400d844e012c0f9829b001200ec157400983e60a14004822703e60a6c97080ca801307cc97082270042002400f81f30536) (q (ReplayFast.packedGroup 4 0x15a003c005000e2844129818b000600fa003c00f0c4e062c0018015000a008c21891b9149a07f488c8a268007003c002818b0046004400386270006284400687e90862237c8dc821f102e3f9c52687b10f661edc88c87550df229ac513800b2551003600787ab000a1134321800c800f04e4113800f000a02ac513818b0046001c5088011043e1eac08f85550dc61fa421888e712d2005c43a8a4d0eaa002c014801304b21e4c01282c11f521444379909325ea029c25b4013843e0744000807921190046113800f000a062c011823503c20acc3068a110dc61fa421888df102e004409c804f015604fc5138843069217e2008c227000a0acc508818b0046003c3f488df1fce0a8453e86271a1a1edc06b8a4d14d629741ec8047068a00a406587dd02b61c1c013808f032d003e002800900322a0a002c18b0036005400e80ab0316008c56988df1fce006c00a801d1eca04e488c8013000a29dc6868a4a800b089c0c5801b002a007488c8139000a17940118ad311d61f9447487e311be3f9c3068425003e1edc50e8a59065e152c871802b148e0edc21c802902be08bc00788d101fa1024081824323a24202007c0290022003a009c10f00390046377808d017500160c5802315a6237c7f3801b002a00747b2800500e609541f2809f0272) (ReplayFast.packedGroup 1 0x1200140c58003002a000453e80ff000e144a000c0070272062c00180230446098c0a88001126a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38583 : (runProg 6 (evenMask 217) (s38583,get4 s38583 0) p38583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h64 h72 h80 h84 h99 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z781 16),(R (R Z4745 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1486 93),Z6128,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z7054,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3653,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1034 84),(R (R Z4854 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1655 u80 80),Z6360,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z7308,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,(R (R Z3975 u8 8) u72 72),Z455,Z455⟩,⟨Z1166,Z5213,Z1166,Z1166⟩,⟨Z1931,Z6524,Z1931,Z1931⟩,⟨Z2802,Z7541,Z2802,Z2802⟩⟩,⟨⟨Z565,Z4234,Z565,Z565⟩,⟨Z1357,Z5782,Z1357,Z1357⟩,⟨(R u44 Z2152 44),Z6774,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3083 124),Z7709,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3473,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R (R Z4770 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1502 29),Z6180,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z7131,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,Z6402,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z7352 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z496,(R (R Z4014 u8 8) u72 72),Z496,Z496⟩,⟨Z1197,Z5279,Z1197,Z1197⟩,⟨Z1961,(R Z6566 u64 64),Z1961,Z1961⟩,⟨(R u56 Z2853 56),Z7576,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u44 Z581 44),Z4402,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1394,Z5984,Z1394,Z1394⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7758 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z4806 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1554 29),Z6218,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z7203,Z2435,Z2435⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1118,Z4961,Z1118,Z1118⟩,⟨(R u44 Z1829 44),(R Z6446 u64 64),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7491,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z513,Z4071,Z513,Z513⟩,⟨(R u29 Z1255 29),Z5522,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6660,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u62 Z2953 62),Z7639,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4494,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6024,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2253 44),Z6891,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3261,Z7833,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1018 84),(R (R Z4829 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1592 93),Z6262,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2497 49),Z7238,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3874,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1139,Z5022,Z1139,Z1139⟩,⟨(R u99 Z1854 99),Z6482,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u62 Z2743 62),(R Z7511 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z544,Z4151,Z544,Z544⟩,⟨Z1323,Z5633,Z1323,Z1323⟩,⟨(R u103 Z2058 103),Z6692,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3023 u60 60),Z7678,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4619,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u84 Z1453 84),Z6080,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2313 109),Z6974,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z789 16),(R (R Z4753 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1490 93),Z6140,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7084,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z176,Z3675,Z176,Z176⟩,⟨(R u84 Z1038 84),(R (R Z4862 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6372,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z7314,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z466,(R (R Z3983 u8 8) u72 72),Z466,Z466⟩,⟨Z1172,Z5226,Z1172,Z1172⟩,⟨Z1939,Z6538,Z1939,Z1939⟩,⟨(R u103 Z2830 103),(R Z7545 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u44 Z569 44),Z4318,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1362,Z5946,Z1362,Z1362⟩,⟨Z2171,Z6798,Z2171,Z2171⟩,⟨(R u124 Z3091 124),Z7725,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨(R Z906 u20 20),(R (R Z4774 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1506 29),Z6186,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R Z7151 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z255,Z3739,Z255,Z255⟩,⟨Z1095,Z4910,Z1095,Z1095⟩,⟨(R Z1760 u97 97),Z6412,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2576 49),Z7358,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,(R (R Z4025 u8 8) u72 72),Z500,Z500⟩,⟨Z1201,Z5434,Z1201,Z1201⟩,⟨Z1967,Z6610,Z1967,Z1967⟩,⟨(R (R u56 Z2862 56) u64 64),Z7592,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u44 Z585 44),Z4427,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1406,Z5992,Z1406,Z1406⟩,⟨(R u99 Z2230 99),Z6857,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7762 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z958 u20 20),(R (R Z4813 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1564 29),Z6228,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2475,Z7209,Z2475,Z2475⟩⟩,⟨⟨(R Z296 u72 72),Z3830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1122,Z4979,Z1122,Z1122⟩,⟨(R u44 Z1833 44),Z6454,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2634 56),Z7497,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z524,Z4082,Z524,Z524⟩,⟨(R u93 Z1287 93),Z5531,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6672 u64 64),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u124 Z2975 124),Z7644,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4519,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1441 84),Z6034,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2264 44),(R Z6916 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3300,(R Z7839 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3614,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1022 84),(R (R Z4837 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1604,Z6274,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z7249,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3878,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1144,Z5060,Z1144,Z1144⟩,⟨(R Z1870 u108 108),(R Z6489 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2754 62),Z7517,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z548,Z4194,Z548,Z548⟩,⟨Z1341,Z5654,Z1341,Z1341⟩,⟨Z2083,(R Z6700 u64 64),Z2083,Z2083⟩,⟨(R u124 Z3029 124),Z7682,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z733 16),Z4691,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6090,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2317 109),Z6993,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4757 u8 8) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1494 93),Z6152,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7093,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u84 Z183 84),Z3716,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1042,(R (R Z4870 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1723,Z6384,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z7320,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z476,(R (R Z3998 u8 8) u72 72),Z476,Z476⟩,⟨Z1181,Z5241,Z1181,Z1181⟩,⟨Z1947,Z6550,Z1947,Z1947⟩,⟨(R Z2835 u120 120),Z7555,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z573,Z4347,Z573,Z573⟩,⟨Z1370,Z5962,Z1370,Z1370⟩,⟨Z2181,(R Z6817 u64 64),Z2181,Z2181⟩,⟨(R u124 Z3100 124),Z7742,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z921 84),(R (R Z4779 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6194,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2411 109),(R Z7169 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3767,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1107,Z4925,Z1107,Z1107⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6428,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2588 49),(R Z7387 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z504,(R (R Z4031 u8 8) u72 72),Z504,Z504⟩,⟨(R u56 Z1216 56),Z5464,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1972,Z6618,Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z7618,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z605,Z4450,Z605,Z605⟩,⟨Z1410,Z6008,Z1410,Z1410⟩,⟨(R u99 Z2235 99),Z6869,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7803,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z968 84),(R (R Z4817 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1568 29),Z6240,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2485 u80 80),(R Z7214 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1128,Z4996,Z1128,Z1128⟩,⟨Z1837,Z6470,Z1837,Z1837⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7501,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z533,Z4095,Z533,Z533⟩,⟨Z1307,Z5546,Z1307,Z1307⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6678,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u124 Z2988 124),Z7650,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z685 16),Z4551,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1445,Z6050,Z1445,Z1445⟩,⟨(R (R u44 Z2268 44) u60 60),Z6947,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3318,(R Z7845 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1026 84),(R (R Z4842 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1637,Z6288,Z1637,Z1637⟩,⟨(R u113 Z2514 113),Z7278,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6496,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),Z7523,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z556,Z4203,Z556,Z556⟩,⟨Z1348,Z5667,Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z6712 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3033 124),Z7689,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z767,(R (R Z4736 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1470 29),Z6108,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z7010,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4762 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),(R Z6166 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z7112,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3726,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1736,Z6392,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z7338,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z488,(R (R Z4007 u8 8) u72 72),Z488,Z488⟩,⟨Z1192,Z5257,Z1192,Z1192⟩,⟨Z1951,Z6558,Z1951,Z1951⟩,⟨(R u56 Z2846 56),(R Z7560 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z577 16),Z4374,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1381,Z5976,Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z6829,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7746,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z925 84),(R (R Z4801 u8 8) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1531 93),Z6210,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z7183,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3794,Z282,Z282⟩,⟨Z1112,Z4931,Z1112,Z1112⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6436,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7396 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z509,Z4062,Z509,Z509⟩,⟨(R u84 Z1232 84),Z5474,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1976,(R Z6628 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2933 113),Z7633,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z615 u108 108),Z4471,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1414,Z6016,Z1414,Z1414⟩,⟨(R u44 Z2246 44),(R Z6877 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3246,Z7808,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3586,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,(R (R Z4825 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1582 93),Z6248,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z7228,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3861,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1135,Z5005,Z1135,Z1135⟩,⟨(R u99 Z1847 99),Z6476,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2714 113),Z7507,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z539,Z4138,Z539,Z539⟩,⟨Z1316,Z5592,Z1316,Z1316⟩,⟨(R u56 Z2044 56),Z6684,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3012,Z7664,Z3012,Z3012⟩⟩,⟨⟨Z715,Z4567,Z715,Z715⟩,⟨(R u124 Z1449 124),Z6060,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),Z6954,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3323⟩⟩,⟨⟨⟨Z150,Z3637,Z150,Z150⟩,⟨(R u84 Z1030 84),(R (R Z4849 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1647,Z6352,Z1647,Z1647⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7286 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1158,Z5138,Z1158,Z1158⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,⟨Z2787,Z7528,Z2787,Z2787⟩⟩,⟨⟨Z561,Z4215,Z561,Z561⟩,⟨Z1353,Z5718,Z1353,Z1353⟩,⟨Z2136,Z6753,Z2136,Z2136⟩,⟨Z3051,(R Z7696 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4740 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1477 29),Z6120,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z7029,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z783 16),(R (R Z4746 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1487 93),Z6130,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7067 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3654,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z4858 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1656 u80 80),Z6362,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z7309,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,(R (R Z3978 u8 8) u72 72),Z459,Z459⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨Z1934,Z6528,Z1934,Z1934⟩,⟨(R u103 Z2827 103),Z7542,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z566 16),Z4250,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1358,Z5906,Z1358,Z1358⟩,⟨Z2156,(R Z6778 u64 64),Z2156,Z2156⟩,⟨(R u124 Z3085 124),(R Z7711 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,(R (R Z4771 u8 8) u72 72),Z901,Z901⟩,⟨(R u29 Z1503 29),Z6182,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z7132,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4904,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,Z6404,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z7354,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z497,(R (R Z4015 u8 8) u72 72),Z497,Z497⟩,⟨Z1198,Z5298,Z1198,Z1198⟩,⟨Z1962,(R Z6568 u64 64),Z1962,Z1962⟩,⟨(R u56 Z2856 56),(R Z7577 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4418,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1396,Z5986,Z1396,Z1396⟩,⟨(R u44 Z2199 44),Z6842,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7759,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z953,(R (R Z4807 u8 8) u72 72),Z953,Z953⟩,⟨(R u29 Z1555 29),Z6220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7204,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨Z1119,Z4967,Z1119,Z1119⟩,⟨Z1830,(R Z6448 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z7493,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z518,Z4075,Z518,Z518⟩,⟨(R u29 Z1260 29),Z5523,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6664,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u62 Z2964 62),Z7640,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4510,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z6026 u64 64),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2255 44),Z6895,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3263,Z7834,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),(R (R Z4831 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1593 93),Z6264,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z7240,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1140,Z5041,Z1140,Z1140⟩,⟨Z1856,Z6484,Z1856,Z1856⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7512,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z545,Z4155,Z545,Z545⟩,⟨Z1327,Z5638,Z1327,Z1327⟩,⟨(R u103 Z2061 103),Z6694,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3024 u60 60),Z7679,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z722,Z4651,Z722,Z722⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6082,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2314 109),Z6977,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3428,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z790 16),(R (R Z4754 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1491 93),Z6146,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z7085,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3677,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1039 84),(R (R Z4863 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6378,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z7316,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z471,(R (R Z3990 u8 8) u72 72),Z471,Z471⟩,⟨Z1175,Z5234,Z1175,Z1175⟩,⟨Z1940,Z6540,Z1940,Z1940⟩,⟨Z2831,Z7552,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z570 16),Z4322,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1363,Z5954,Z1363,Z1363⟩,⟨Z2172,Z6801,Z2172,Z2172⟩,⟨(R u124 Z3093 124),(R Z7726 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),(R (R Z4775 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6188,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2398 45),Z7158,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z256,Z3741,Z256,Z256⟩,⟨Z1096,Z4911,Z1096,Z1096⟩,⟨(R Z1761 u97 97),Z6418,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2577 49),(R Z7361 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z501,(R (R Z4026 u8 8) u72 72),Z501,Z501⟩,⟨Z1203,Z5436,Z1203,Z1203⟩,⟨Z1968,Z6612,Z1968,Z1968⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7596 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z593,Z4430,Z593,Z593⟩,⟨Z1407,Z5998,Z1407,Z1407⟩,⟨Z2231,Z6858,Z2231,Z2231⟩,⟨Z3211,(R Z7765 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z959 u20 20),(R (R Z4814 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1565 29),(R Z6230 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u108 108),Z7210,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z297 u72 72),Z3843,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1124,Z4981,Z1124,Z1124⟩,⟨Z1834,Z6456,Z1834,Z1834⟩,⟨(R u56 Z2640 56),Z7498,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,⟨(R u93 Z1292 93),Z5533,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),Z6673,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z2976 124),Z7646,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,Z6038,Z1442,Z1442⟩,⟨(R (R u44 Z2265 44) u60 60),Z6918,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3309 124),(R Z7841 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1023 84),(R (R Z4838 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1606,Z6276,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z7255,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3879,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1145,Z5063,Z1145,Z1145⟩,⟨Z1871,(R Z6490 u64 64),Z1871,Z1871⟩,⟨Z2770,Z7518,Z2770,Z2770⟩⟩,⟨⟨Z550,Z4195,Z550,Z550⟩,⟨Z1342,Z5656,Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z6704,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),(R Z7684 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z741,Z4706,Z741,Z741⟩,⟨(R u124 Z1458 124),(R Z6098 u64 64),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6996,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4758 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1495 93),Z6154,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R Z7094 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3718,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),(R (R Z4871 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1733,Z6386,Z1733,Z1733⟩,⟨(R u113 Z2550 113),(R Z7331 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z478,(R (R Z4002 u8 8) u72 72),Z478,Z478⟩,⟨Z1183,Z5242,Z1183,Z1183⟩,⟨Z1948,Z6552,Z1948,Z1948⟩,⟨(R u56 Z2841 56),(R Z7556 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u44 Z574 44),Z4350,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1375,Z5966,Z1375,Z1375⟩,⟨Z2182,Z6819,Z2182,Z2182⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7743,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z922 84),(R (R Z4783 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1527 93),Z6196,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R Z7171 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3773,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1108,Z4926,Z1108,Z1108⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6430,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2590 49),Z7388,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z506,(R (R Z4046 u8 8) u72 72),Z506,Z506⟩,⟨(R (R Z1222 u8 8) u20 20),Z5466,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1973,Z6620,Z1973,Z1973⟩,⟨(R u113 Z2921 113),Z7625,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4466,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1411,Z6010,Z1411,Z1411⟩,⟨(R Z2238 u108 108),(R Z6873 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7805,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3581,Z87,Z87⟩,⟨(R u84 Z970 84),(R (R Z4819 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1569 29),Z6242,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7217,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨Z1132,Z4997,Z1132,Z1132⟩,⟨(R u44 Z1838 44),Z6472,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7502,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z534,Z4099,Z534,Z534⟩,⟨Z1309,Z5550,Z1309,Z1309⟩,⟨(R u103 Z2027 103),Z6680,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2997 u126 126),(R Z7651 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z688,Z4554,Z688,Z688⟩,⟨(R u124 Z1446 124),Z6052,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2297 45),Z6948,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,Z7846,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3632,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1027 84),(R (R Z4843 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1639,(R Z6290 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R Z7282 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1149,Z5097,Z1149,Z1149⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6502,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7525,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z557,Z4206,Z557,Z557⟩,⟨Z1349,Z5671,Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R Z6730 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3034 124),Z7691,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4737 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1471 29),Z6114,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z7011,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4763 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),(R Z6168 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z7113,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1737,Z6396,Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z7341,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z489,(R (R Z4010 u8 8) u72 72),Z489,Z489⟩,⟨Z1193,Z5258,Z1193,Z1193⟩,⟨Z1954,Z6560,Z1954,Z1954⟩,⟨(R u56 Z2847 56),Z7567,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4382,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1382,Z5978,Z1382,Z1382⟩,⟨(R Z2186 u108 108),Z6831,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R (R Z4802 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1532 93),Z6212,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7185,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z283,Z3797,Z283,Z283⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6438,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2612 113),(R Z7397 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z510,Z4063,Z510,Z510⟩,⟨(R u84 Z1238 84),Z5476,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6654,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u113 Z2934 113),Z7635,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4474,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1416,Z6018,Z1416,Z1416⟩,⟨(R u44 Z2247 44),(R Z6880 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3255,Z7810,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,(R (R Z4826 u8 8) u72 72),Z988,Z988⟩,⟨(R u93 Z1583 93),Z6252,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),Z7230,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3866,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1136,Z5006,Z1136,Z1136⟩,⟨(R u99 Z1848 99),Z6478,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2720 113),Z7508,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,⟨Z1317,Z5593,Z1317,Z1317⟩,⟨(R u56 Z2047 56),(R Z6685 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,(R Z7666 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z718 u80 80),Z4587,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u84 Z1450 84),Z6062,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2305 45),(R Z6958 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3324⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3639,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z4850 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1650,Z6354,Z1650,Z1650⟩,⟨Z2522,(R Z7289 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z441 65),Z3935,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1160,Z5148,Z1160,Z1160⟩,⟨Z1925,Z6514,Z1925,Z1925⟩,⟨(R u56 Z2789 56),Z7529,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z562,Z4219,Z562,Z562⟩,⟨Z1354,Z5732,Z1354,Z1354⟩,⟨(R u44 Z2138 44),Z6759,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3079 124),Z7706,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z776,(R (R Z4741 u8 8) u72 72),Z776,Z776⟩,⟨(R (R u29 Z1483 29) u61 61),Z6122,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2326 109),(R Z7030 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z784 16),(R (R Z4750 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1488 93),Z6132,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z7082,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3672,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1036 84),(R (R Z4859 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1657 u80 80),Z6364,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2527 49),Z7310,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z460,(R (R Z3979 u8 8) u72 72),Z460,Z460⟩,⟨Z1169,Z5217,Z1169,Z1169⟩,⟨Z1936,(R Z6530 u64 64),Z1936,Z1936⟩,⟨Z2828,Z7543,Z2828,Z2828⟩⟩,⟨⟨Z567,Z4251,Z567,Z567⟩,⟨Z1359,Z5938,Z1359,Z1359⟩,⟨Z2161,Z6794,Z2161,Z2161⟩,⟨(R u124 Z3087 124),Z7718,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z904 u20 20),(R (R Z4772 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6184,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2386 45),Z7133,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3737,Z244,Z244⟩,⟨(R u93 Z1088 93),Z4906,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1758,Z6408,Z1758,Z1758⟩,⟨Z2574,Z7356,Z2574,Z2574⟩⟩,⟨⟨Z498,(R (R Z4022 u8 8) u72 72),Z498,Z498⟩,⟨Z1199,Z5422,Z1199,Z1199⟩,⟨Z1963,Z6606,Z1963,Z1963⟩,⟨(R u56 Z2859 56),(R Z7587 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4422,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1400,Z5988,Z1400,Z1400⟩,⟨(R Z2215 u35 35),Z6843,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7760,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,(R (R Z4808 u8 8) u72 72),Z954,Z954⟩,⟨(R u29 Z1556 29),Z6222,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7205,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R Z294 u72 72),Z3827,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1120,Z4968,Z1120,Z1120⟩,⟨Z1831,Z6450,Z1831,Z1831⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7495,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,⟨(R u93 Z1281 93),Z5525,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),Z6668,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2965 62),Z7641,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4514,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6028 u64 64),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2257 44),(R Z6900 u64 64),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3296 124),Z7835,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1020 84),(R (R Z4832 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1594 93),Z6270,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z7243,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨Z1142,Z5046,Z1142,Z1142⟩,⟨Z1857,Z6486,Z1857,Z1857⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7514,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,⟨Z1330,Z5646,Z1330,Z1330⟩,⟨Z2067,Z6696,Z2067,Z2067⟩,⟨(R u124 Z3026 124),Z7680,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z724,Z4654,Z724,Z724⟩,⟨(R u124 Z1455 124),Z6084,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6987,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z793 16),(R (R Z4755 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1492 93),Z6148,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7087,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u84 Z181 84),Z3691,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1040 84),(R (R Z4867 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6380,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z7318,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z472,(R (R Z3991 u8 8) u72 72),Z472,Z472⟩,⟨Z1177,Z5238,Z1177,Z1177⟩,⟨Z1943,Z6546,Z1943,Z1943⟩,⟨(R u103 Z2832 103),Z7553,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4327,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1368,Z5958,Z1368,Z1368⟩,⟨Z2179,(R Z6805 u64 64),Z2179,Z2179⟩,⟨(R u124 Z3096 124),(R Z7729 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R (R Z4777 u8 8) u72 72),Z908,Z908⟩,⟨(R u29 Z1508 29),Z6190,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z7163,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z257,Z3756,Z257,Z257⟩,⟨Z1098,Z4922,Z1098,Z1098⟩,⟨(R Z1762 u97 97),Z6420,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2579 49),(R Z7376 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z502,(R (R Z4027 u8 8) u72 72),Z502,Z502⟩,⟨(R u56 Z1205 56),Z5438,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1969,Z6614,Z1969,Z1969⟩,⟨(R (R u56 Z2865 56) u64 64),Z7607,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z594,Z4442,Z594,Z594⟩,⟨Z1408,Z6000,Z1408,Z1408⟩,⟨(R u99 Z2232 99),Z6860,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7767 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z960 u20 20),(R (R Z4815 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1566 29),(R Z6232 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7212,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z298,Z3847,Z298,Z298⟩,⟨Z1125,Z4984,Z1125,Z1125⟩,⟨(R u44 Z1835 44),Z6462,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7499,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z528,Z4087,Z528,Z528⟩,⟨(R u93 Z1293 93),Z5541,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6674,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u124 Z2986 124),Z7647,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z671,Z4531,Z671,Z671⟩,⟨(R u124 Z1443 124),Z6046,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6927,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7842 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1024 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u16 Z1623 16),Z6280,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z7266,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3880,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1146,Z5072,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6492 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7520,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z551,Z4198,Z551,Z551⟩,⟨Z1343,Z5662,Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R Z6706 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3031 124),(R Z7686 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z742,(R (R Z4733 u8 8) u72 72),Z742,Z742⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z6100 u64 64),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2319 109),Z6997,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4759 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z6156,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R Z7106 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3719,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1051 29),(R (R Z4875 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1734,Z6388,Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z7332,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z483,(R (R Z4003 u8 8) u72 72),Z483,Z483⟩,⟨Z1184,Z5251,Z1184,Z1184⟩,⟨Z1949,Z6554,Z1949,Z1949⟩,⟨(R u56 Z2843 56),Z7558,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u44 Z575 44),Z4366,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1378,Z5968,Z1378,Z1378⟩,⟨(R Z2183 u108 108),Z6821,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7744,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z923 84),(R (R Z4799 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1528 93),Z6202,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7174,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3774,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1109,Z4927,Z1109,Z1109⟩,⟨(R u99 Z1799 99),Z6432,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2602 113),Z7390,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z507,(R (R Z4047 u8 8) u72 72),Z507,Z507⟩,⟨(R u84 Z1228 84),Z5468,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1974,Z6624,Z1974,Z1974⟩,⟨(R u113 Z2927 113),(R Z7629 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4467,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1412,Z6012,Z1412,Z1412⟩,⟨(R u44 Z2243 44),Z6875,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3237 u61 61),Z7806,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z3582,Z88,Z88⟩,⟨(R u84 Z971 84),(R (R Z4820 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1580 93),Z6244,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7224,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3856,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1133,Z5002,Z1133,Z1133⟩,⟨(R Z1841 u35 35),Z6473,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u49 Z2682 49),Z7504,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z536,Z4118,Z536,Z536⟩,⟨Z1311,Z5571,Z1311,Z1311⟩,⟨Z2030,Z6681,Z2030,Z2030⟩,⟨Z2999,Z7661,Z2999,Z2999⟩⟩,⟨⟨Z696,Z4555,Z696,Z696⟩,⟨(R u84 Z1447 84),Z6054,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2299 45),Z6949,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R Z7848 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3633,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1028 84),(R (R Z4844 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1641,(R Z6292 u64 64),Z1641,Z1641⟩,⟨(R u113 Z2517 113),Z7284,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z429,Z3884,Z429,Z429⟩,⟨Z1154,Z5103,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6504,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2785 u126 126),Z7526,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,Z4211,Z559,Z559⟩,⟨Z1350,Z5679,Z1350,Z1350⟩,⟨(R u109 Z2122 109),(R Z6747 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3035 124),Z7692,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4738 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1473 29),Z6116,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z7022,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4767 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z6172,Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R Z7117 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3730,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1749,(R Z6398 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R Z7342 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z491,(R (R Z4011 u8 8) u72 72),Z491,Z491⟩,⟨Z1195,Z5272,Z1195,Z1195⟩,⟨Z1956,Z6562,Z1956,Z1956⟩,⟨(R u56 Z2850 56),Z7568,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z579,Z4394,Z579,Z579⟩,⟨Z1383,Z5980,Z1383,Z1383⟩,⟨Z2187,Z6834,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7754,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R (R Z4803 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1534 93),Z6214,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7187 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z290,Z3799,Z290,Z290⟩,⟨Z1116,Z4955,Z1116,Z1116⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6440,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7489,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z511,Z4066,Z511,Z511⟩,⟨(R (R Z1251 u72 72) u120 120),Z5514,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 Z2006 103),Z6656,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2942,Z7637,Z2942,Z2942⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4475,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1419,Z6020,Z1419,Z1419⟩,⟨(R u44 Z2249 44),(R Z6882 u64 64),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3258,(R Z7814 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1016 84),(R (R Z4827 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1590 93),Z6254,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z7233,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3868,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1137,Z5014,Z1137,Z1137⟩,⟨(R u99 Z1850 99),Z6480,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2731,Z7509,Z2731,Z2731⟩⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,⟨Z1321,Z5599,Z1321,Z1321⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6688 u64 64),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z3021 u60 60),Z7673,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4595,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1451,Z6070,Z1451,Z1451⟩,⟨(R u45 Z2306 45),Z6966,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3641,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1032 84),(R (R Z4852 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1653 u80 80),Z6356,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),(R Z7291 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3973 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1161,Z5150,Z1161,Z1161⟩,⟨Z1927,Z6516,Z1927,Z1927⟩,⟨(R u56 Z2791 56),(R Z7530 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z563,Z4227,Z563,Z563⟩,⟨Z1355,Z5737,Z1355,Z1355⟩,⟨(R u44 Z2150 44),(R Z6763 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3080 124),Z7707,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4742 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1484 93),Z6124,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R Z7035 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z787 16),(R (R Z4751 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1489 93),Z6138,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z7083,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3674,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1037 84),(R (R Z4861 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1658 u80 80),Z6370,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),Z7312,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z465,(R (R Z3982 u8 8) u72 72),Z465,Z465⟩,⟨Z1170,Z5223,Z1170,Z1170⟩,⟨Z1937,(R Z6532 u64 64),Z1937,Z1937⟩,⟨(R u103 Z2829 103),Z7544,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z568,Z4314,Z568,Z568⟩,⟨Z1360,Z5942,Z1360,Z1360⟩,⟨Z2170,Z6796,Z2170,Z2170⟩,⟨(R u124 Z3089 124),Z7719,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3491,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z905 u20 20),(R (R Z4773 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1505 29),Z6185,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R Z7136 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z247,Z3738,Z247,Z247⟩,⟨Z1091,Z4908,Z1091,Z1091⟩,⟨(R Z1759 u97 97),Z6410,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2575,Z7357,Z2575,Z2575⟩⟩,⟨⟨Z499,(R (R Z4023 u8 8) u72 72),Z499,Z499⟩,⟨Z1200,Z5432,Z1200,Z1200⟩,⟨Z1966,Z6608,Z1966,Z1966⟩,⟨(R (R u56 Z2861 56) u64 64),Z7589,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4426,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1403,Z5990,Z1403,Z1403⟩,⟨(R u99 Z2229 99),(R Z6847 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7761,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z957 u20 20),(R (R Z4812 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1557 29),Z6224,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2469,Z7207,Z2469,Z2469⟩⟩,⟨⟨(R Z295 u72 72),Z3829,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1121,Z4972,Z1121,Z1121⟩,⟨(R u44 Z1832 44),Z6452,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2628,Z7496,Z2628,Z2628⟩⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,⟨(R u93 Z1286 93),Z5526,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6670 u64 64),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R Z2970 u60 60),(R Z7642 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4515,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,Z6030,Z1440,Z1440⟩,⟨(R u44 Z2260 44),Z6903,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3297 124),(R Z7836 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1021 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1595 93),Z6272,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),(R Z7247 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3877,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1143,Z5058,Z1143,Z1143⟩,⟨Z1863,Z6488,Z1863,Z1863⟩,⟨(R u56 Z2750 56),Z7516,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z547,Z4187,Z547,Z547⟩,⟨Z1332,Z5653,Z1332,Z1332⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6698 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3028 124),(R Z7681 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4671,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u84 Z1456 84),Z6086,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2316 109),(R Z6991 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z796 16),(R (R Z4756 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1493 93),Z6150,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z7089,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3710,Z182,Z182⟩,⟨(R u84 Z1041 84),(R (R Z4869 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1712,Z6382,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z7319 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z475,(R (R Z3994 u8 8) u72 72),Z475,Z475⟩,⟨Z1180,Z5240,Z1180,Z1180⟩,⟨Z1945,Z6548,Z1945,Z1945⟩,⟨(R u103 Z2833 103),Z7554,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4330,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1369,Z5960,Z1369,Z1369⟩,⟨Z2180,Z6813,Z2180,Z2180⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7731 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z920 84),(R (R Z4778 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6192,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7165,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z267,Z3763,Z267,Z267⟩,⟨Z1101,Z4924,Z1101,Z1101⟩,⟨(R Z1763 u97 97),Z6426,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2586 49),Z7383,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z503,(R (R Z4030 u8 8) u72 72),Z503,Z503⟩,⟨(R u56 Z1210 56),Z5455,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1971,Z6616,Z1971,Z1971⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7611 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z599,Z4447,Z599,Z599⟩,⟨Z1409,Z6006,Z1409,Z1409⟩,⟨(R u99 Z2233 99),(R Z6862 u64 64),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7768 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z967 84),(R (R Z4816 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1567 29),Z6238,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7213,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z299 u72 72),Z3850,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1127,Z4986,Z1127,Z1127⟩,⟨(R u44 Z1836 44),Z6464,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7500 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z531,Z4094,Z531,Z531⟩,⟨Z1304,Z5544,Z1304,Z1304⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6676,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u124 Z2987 124),Z7649,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4534,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1444 84),Z6048,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6931 u64 64),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3317,Z7844,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3619,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1025 84),(R (R Z4840 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1628 u64 64),Z6284,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),(R Z7271 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1147,Z5089,Z1147,Z1147⟩,⟨(R u109 Z1905 109),Z6494,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7521 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z555,Z4202,Z555,Z555⟩,⟨Z1347,Z5666,Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R Z6708 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3032 124),(R Z7687 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z750,(R (R Z4734 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1469 29),Z6106,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),(R Z7000 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4761 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),Z6164,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z7108,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,Z3725,Z194,Z194⟩,⟨(R u29 Z1056 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1735,Z6390,Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z7333,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z486,(R (R Z4006 u8 8) u72 72),Z486,Z486⟩,⟨Z1190,Z5252,Z1190,Z1190⟩,⟨Z1950,Z6556,Z1950,Z1950⟩,⟨(R u56 Z2844 56),Z7559,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4370,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1380,Z5974,Z1380,Z1380⟩,⟨(R Z2184 u108 108),(R Z6828 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7745,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z924 84),(R (R Z4800 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1529 93),Z6204,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z7176,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z3793,Z281,Z281⟩,⟨Z1111,Z4930,Z1111,Z1111⟩,⟨(R u99 Z1800 99),Z6434,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2603 113),(R Z7391 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z508,Z4055,Z508,Z508⟩,⟨Z1229,Z5472,Z1229,Z1229⟩,⟨Z1975,(R Z6626 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2928 113),(R Z7631 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4470,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1413,Z6014,Z1413,Z1413⟩,⟨(R u44 Z2244 44),Z6876,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3242,(R Z7807 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R (R Z4821 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1581 93),Z6246,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z7227,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3857,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1134,Z5003,Z1134,Z1134⟩,⟨(R u99 Z1845 99),Z6474,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2708 113),Z7506,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z537,Z4119,Z537,Z537⟩,⟨Z1315,Z5591,Z1315,Z1315⟩,⟨(R u56 Z2042 56),Z6682,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3011,Z7662,Z3011,Z3011⟩⟩,⟨⟨Z714,Z4563,Z714,Z714⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6058,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2301 45),Z6951,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R u84 Z1029 84),(R (R Z4848 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1643,Z6350,Z1643,Z1643⟩,⟨(R u113 Z2519 113),Z7285,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1155,Z5117,Z1155,Z1155⟩,⟨(R u109 Z1917 109),Z6510,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7527,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z560,Z4214,Z560,Z560⟩,⟨Z1352,Z5716,Z1352,Z1352⟩,⟨(R Z2133 u97 97),Z6748,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3044,Z7693,Z3044,Z3044⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4739 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1474 29),Z6118,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R Z7026 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3471,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4769 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),Z6178,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R Z7127 u64 64),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z227 65),Z3732,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1753,(R Z6400 u64 64),Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z7348,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z492,(R (R Z4013 u8 8) u72 72),Z492,Z492⟩,⟨Z1196,Z5278,Z1196,Z1196⟩,⟨Z1957,Z6564,Z1957,Z1957⟩,⟨(R u56 Z2852 56),Z7573,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u44 Z580 44),Z4398,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1386,Z5982,Z1386,Z1386⟩,⟨(R Z2188 u108 108),(R Z6838 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7756,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,(R (R Z4804 u8 8) u72 72),Z934,Z934⟩,⟨Z1553,Z6216,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z7202,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z291,Z3800,Z291,Z291⟩,⟨Z1117,Z4957,Z1117,Z1117⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7490,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1254,Z5521,Z1254,Z1254⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6658,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2946,Z7638,Z2946,Z2946⟩⟩,⟨⟨Z618,Z4486,Z618,Z618⟩,⟨Z1425,Z6022,Z1425,Z1425⟩,⟨(R u44 Z2251 44),(R Z6883 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3260,(R Z7816 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),(R (R Z4828 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1591 93),Z6256,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R Z7237 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z340,Z3873,Z340,Z340⟩,⟨Z1138,Z5016,Z1138,Z1138⟩,⟨(R u99 Z1851 99),Z6481,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2734,Z7510,Z2734,Z2734⟩⟩,⟨⟨Z543,Z4150,Z543,Z543⟩,⟨Z1322,Z5610,Z1322,Z1322⟩,⟨(R u103 Z2057 103),Z6690,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z3022 u60 60),(R Z7677 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4599,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1452 124),Z6078,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6970 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3652,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1033 84),(R (R Z4853 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1654,Z6358,Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z7307,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3974 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1165,Z5208,Z1165,Z1165⟩,⟨Z1928,Z6520,Z1928,Z1928⟩,⟨(R u56 Z2796 56),Z7540,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z564,Z4231,Z564,Z564⟩,⟨Z1356,Z5774,Z1356,Z1356⟩,⟨(R u44 Z2151 44),Z6768,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3082 124),Z7708,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4744 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1485 93),Z6126,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z7039,Z2329,Z2329⟩,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38583 ok38583)
