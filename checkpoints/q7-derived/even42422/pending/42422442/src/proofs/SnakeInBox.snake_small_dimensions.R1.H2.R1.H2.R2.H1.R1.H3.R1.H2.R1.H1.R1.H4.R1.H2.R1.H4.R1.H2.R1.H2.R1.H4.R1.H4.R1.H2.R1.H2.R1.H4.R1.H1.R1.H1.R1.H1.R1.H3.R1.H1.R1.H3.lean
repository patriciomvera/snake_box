import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s40080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 819749701120606252) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377215173) (lf 6715371534432717832222) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1130533258238197772) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152082650513412) (lf 3359031) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90673421238057828838834188) (lf 112159850332176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629957) (lf 819747499211669544) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110232232) (lf 91268592222216) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10671480971) (lf 3228003) (lf 10671480971) (lf 10671480971)) (node (lf 1098979476296319140) (lf 1008885489690476560) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134704470204565) (lf 954858786836348974) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762366017710) (lf 9002983963562884136974) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386419851410) (lf 1080943082922860560) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516139) (lf 117659824472116) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1080969471739166784) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 2097232) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1204363) (lf 3178765) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 954862082686738484) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761415) (lf 783713204634501150) (lf 1761415) (lf 1761415)) (node (lf 15638241445) (lf 16845684774) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033287691) (lf 3547567) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594852390) (lf 711647914283483152) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395977) (lf 963862687556223016) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930661) (lf 7969876220142187741192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79724190736521) (lf 3342703) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730988573316399126) (lf 131951999451166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967054551) (lf 7527172400960118521908) (lf 14967054551) (lf 14967054551)) (node (lf 140753663541484) (lf 118757322850326) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12819095703) (lf 12214255651) (lf 12819095703) (lf 12819095703)) (node (lf 8389107765) (lf 109964048269376) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 1080973869785677896) (lf 14832804045) (lf 14832804045)) (node (lf 66528440295481) (lf 17181868148) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074084997) (lf 3293463) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 105564056027200) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012101) (lf 7822338308443889827870) (lf 15638012101) (lf 15638012101)) (node (lf 16577798375) (lf 2097403) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940491) (lf 3211601) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 8265060173910305767468) (lf 5704933395) (lf 5704933395)) (node (lf 132507057627309) (lf 101164465455116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 945853788350218387) (lf 3424633) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 7010591510958326464662) (lf 11275305000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 1080962874937835572) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329415221) (lf 134151425392676) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 15033720928) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 139651399532616) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 963886876543598676) (lf 2089183) (lf 2089183)) (node (lf 2056435) (lf 9003056044246666379320) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 117655797940291) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 7379472340983537303592) (lf 1663115) (lf 1663115)) (node (lf 108807751488355205487820872) (lf 138004682096720) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7527046280383705464964) (lf 3293529) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 7896071233846752313360) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 8264961095818015064110) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503521126143666995246) (lf 90169483231246) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371475) (lf 3441023) (lf 47830836371475) (lf 47830836371475)) (node (lf 94300641436780481776877608) (lf 100067235512366) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 123159866671304) (lf 1008906380411404342) (lf 123159866671304) (lf 123159866671304)) (node (lf 134705476960436) (lf 118759604551736) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 99517145063557) (lf 819744752982736926) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559295) (lf 14362280022) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 1144037459111116896) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 1098997064119550032) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 94568939749420) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 756691606870229022) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 9932333076) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499207) (lf 3277113) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125901) (lf 131951059927056) (lf 130303739125901) (lf 130303739125901)) (node (lf 990904631520952460) (lf 864783495485456424) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960491) (lf 9127460872) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222791) (lf 3178857) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1143993478646005776) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1008901982096457774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 101165002326036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 221203) (lf 79173159247888) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 12080611380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1144019866925105216) (lf 2056395) (lf 2056395)) (node (lf 140204310192311) (lf 134154915053656) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 900819985864613942) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 7527091324072197799966) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 12348489755) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3260741) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 7084306408210998558736) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 1144006672785539112) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722466349) (lf 972852292208951304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724123619464) (lf 3482023) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091751) (lf 94569274638376) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650899) (lf 7822338320538517733428) (lf 16577650899) (lf 16577650899)) (node (lf 111830139851395719213236274) (lf 9002839852772854530070) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302673) (lf 12886237248) (lf 1302673) (lf 1302673)) (node (lf 4362592303) (lf 123158187999296) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1144024264971616328) (lf 6510338135) (lf 6510338135)) (node (lf 66528305946681) (lf 1153029269094957112) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 1144024267454660680) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012041) (lf 954849990743326750) (lf 15638012041) (lf 15638012041)) (node (lf 1958119) (lf 1130522266074546232) (lf 1958119) (lf 1958119))) (node (node (lf 13758472331) (lf 3342673) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 783705508053106704) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 963864886579478572) (lf 16309215443) (lf 16309215443)) (node (lf 8855504637150434525356) (lf 129751768203276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645083369476) (lf 3187075) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 8265006136212335362102) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528305913909) (lf 9076680879959936892964) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1400995) (lf 16107044931) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 131955086458956) (lf 12819226783) (lf 12819226783)) (node (lf 53332690018385) (lf 1008922873085821012) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050675216444) (lf 1153055657374416952) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 131949449314371) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 774711502937882664) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487591464) (lf 1130534362850115672) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 25840603766799) (lf 3440987) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 7527172381168909221904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 8265006131814288850990) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194343) (lf 9076536752677232869390) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256632915856606773254) (lf 10939924496) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719529) (lf 116559910174766) (lf 106115288719529) (lf 106115288719529)) (node (lf 761883) (lf 8855355995265201438784) (lf 761883) (lf 761883)) (node (lf 69827109511271) (lf 134152767569976) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 125906229436549) (lf 918821190502998046) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 15033368672) (lf 614467) (lf 614467)) (node (lf 843843) (lf 9127813128) (lf 843843) (lf 843843)) (node (lf 141304358904001) (lf 1108013059601662032) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 918829992434565166) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276696404100) (lf 7379472335485979164702) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852630117) (lf 16845553686) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261177481) (lf 3522875) (lf 110512261177481) (lf 110512261177481)) (node (lf 129753983303820) (lf 6198817656675055681552) (lf 129753983303820) (lf 129753983303820)) (node (lf 1062970472097415308) (lf 7896107275837910876200) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943819) (lf 130851011411976) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 98966650126366) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 8264961099116549947444) (lf 48934106587159) (lf 48934106587159)) (node (lf 1657386792527921232) (lf 828743700665794580) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14832279693) (lf 11543085091) (lf 14832279693) (lf 14832279693)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 918844283200045128) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280234678) (lf 130857453863016) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630585349) (lf 3490065) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 1080963977066709046) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 7822284265248361283614) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 2056272) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 8264898028930557345808) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843385361) (lf 9371729710346070769708) (lf 62127843385361) (lf 62127843385361)) (node (lf 110016824881924623630630988) (lf 8560262102494514708488) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570224147) (lf 3228021) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 105564391079976) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038103) (lf 8265096207105371308084) (lf 14967038103) (lf 14967038103)) (node (lf 16577880275) (lf 9076545771971115532324) (lf 16577880275) (lf 16577880275))) (node (node (lf 15101075615) (lf 13690830883) (lf 15101075615) (lf 15101075615)) (node (lf 4228309023) (lf 139650862661696) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 8265105227498765598796) (lf 6376054815) (lf 6376054815)) (node (lf 13872496543863466033208) (lf 1071957873766563896) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118005452542083208) (lf 112161125761100) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874296242312) (lf 963857189998084126) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1892519) (lf 140749836845083) (lf 1892519) (lf 1892519))) (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308920467) (lf 7822230214356251344912) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1008900882853265452) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 116559775957036) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987481672) (lf 900819989085880374) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 112434528969722038816768052) (lf 127554489745446) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29140078338053) (lf 1015843) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 117661971955796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 8855446079352376918102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 1062957271447371844) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1237127) (lf 3522861) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 86871082516496) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 7822203205952626606120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 1130533264412213352) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96216999387275) (lf 3375457) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 9371846788543219826704) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 900815591039369262) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194287) (lf 9530114062) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 810727102260609040) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857256) (lf 11677925422) (lf 101717040857256) (lf 101717040857256)) (node (lf 778267) (lf 954868682440998976) (lf 778267) (lf 778267)) (node (lf 69826975260759) (lf 118760409858116) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526037914533249156) (lf 1080950779504255006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 16107143280) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 1130522262853320712) (lf 1892581) (lf 1892581)) (node (lf 141304291786944) (lf 9003056061838852423768) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 819754092724666420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646727) (lf 774706005379743774) (lf 1646727) (lf 1646727)) (node (lf 6778560549) (lf 16845668388) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812293645844612) (lf 3440961) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 25841409253391) (lf 7084261372214724771856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958111) (lf 9371864816135868874792) (lf 1958111) (lf 1958111)) (node (lf 1941613) (lf 828737103596027912) (lf 1941613) (lf 1941613))) (node (node (lf 1224988445433233416) (lf 3211631) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855654) (lf 112160789856286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12617996333166656897046) (lf 8855301945472603127860) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303419347177) (lf 91269531746326) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960965571011592206) (lf 11678277678) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 131953610063926) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 954873080487510088) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393833) (lf 134156257230956) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 900825489529700416) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 7527172388865490616350) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 16846258284) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 3391821) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 6420241635954756255760) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716465226405969936) (lf 8264961094718503436332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057873069) (lf 78074720927756) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 3277175) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 117659019165736) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 8855446060660679245876) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 118758262374436) (lf 2007157) (lf 2007157))) (node (node (lf 15101075601) (lf 14362001443) (lf 15101075601) (lf 15101075601)) (node (lf 8523341855) (lf 123158724870216) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 1008918475039309900) (lf 17114603743) (lf 17114603743)) (node (lf 1024123) (lf 8560262128882793775160) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 116559172304980) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 1008893186271871006) (lf 1679563) (lf 1679563)) (node (lf 66528037642313) (lf 1130537660042870852) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11610988677) (lf 3539287) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864371) (lf 8264961079325340647440) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 7084360467899201519662) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856897071) (lf 6051198666989325418510) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283269) (lf 3539325) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 11543707692) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622493385) (lf 8265096208204882935862) (lf 123709622493385) (lf 123709622493385)) (node (lf 134706416615604) (lf 828753596270444582) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 88255274414894044026257412) (lf 17046683715) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028280) (lf 14228095060) (lf 175926223028280) (lf 175926223028280)) (node (lf 17248821471) (lf 1080987063925211232) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953151) (lf 1153040265016705092) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 40134926016521) (lf 3506479) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 98965710602256) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114897932) (lf 9371729708147047514152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461640) (lf 140754334695542) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938927759) (lf 3490145) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 9371864802941729341456) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 918829989548884014) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718439) (lf 134149948997646) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782210711) (lf 918813493921603600) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 9371909865326282195008) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 15838576720) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 56628003282983) (lf 1008898686447255592) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115943859833552900) (lf 17046683772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 16845471756) (lf 1925351) (lf 1925351)) (node (lf 141303352131776) (lf 1153055659521900632) (lf 141303352131776) (lf 141303352131776)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 864785697394393132) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111478853765) (lf 7084306415907579953182) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1130538755796418572) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152083120300038) (lf 3424567) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11068532865973856010252) (lf 116557896908816) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121509793800333) (lf 819747499480105000) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992018976014504) (lf 6789149491433807593480) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11745222795) (lf 3309923) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319124) (lf 9371954874934276915216) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406084) (lf 8265105211006091182126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 9003056021156922195982) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 89619862323216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516123) (lf 123157382692916) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 1080969472007602240) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 127557845188696) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335435) (lf 3244301) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 963869282075697204) (lf 57727112241189) (lf 57727112241189)) (node (lf 1892487) (lf 8264952079822667284510) (lf 1892487) (lf 1892487)) (node (lf 16443613413) (lf 137999850012710) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 9371657637358869921808) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843418185) (lf 1008898683561574440) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722662989) (lf 8560172030501967134728) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731956877) (lf 3375473) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 10604183582) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667287) (lf 7822320306140008218676) (lf 16577667287) (lf 16577667287)) (node (lf 140753663541480) (lf 129752439291926) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14966579351) (lf 12215148598) (lf 14966579351) (lf 14966579351)) (node (lf 8389107757) (lf 112163071557696) (lf 8389107757) (lf 8389107757)) (node (lf 1810645) (lf 1080973870054113352) (lf 1810645) (lf 1810645)) (node (lf 66528440164409) (lf 17181884534) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 954873083104755784) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 918821193455861790) (lf 13490495625) (lf 13490495625)) (node (lf 1908967) (lf 1130511270958104632) (lf 1908967) (lf 1908967))) (node (node (lf 95117487743115) (lf 3244369) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 6715398548333900709904) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 8265096202707324796972) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 9395896332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 139649252048936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 98964368982068) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867093) (lf 135250937036836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 417827) (lf 15033172035) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 116561923440716) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 963886876812034132) (lf 1826975) (lf 1826975)) (node (lf 2056427) (lf 9076843020541638803512) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 117658683932758) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 7527046293573482151976) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487820840) (lf 138005219033168) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171471) (lf 3342681) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 864770301345923088) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 9371765740242601426990) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13503584176538450182190) (lf 7231862345302922264590) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 30238650327047) (lf 3473791) (lf 30238650327047) (lf 30238650327047)) (node (lf 11511308765289750364200) (lf 105564793733166) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778333) (lf 9371954895824997842998) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 125906229469349) (lf 819741998096760862) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559289) (lf 14362312790) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 1144037459111149664) (lf 876645) (lf 876645)) (node (lf 9445881521099197104318) (lf 1108004263508508752) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 100617059360903) (lf 1144008874291871788) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964864197) (lf 756691607138664478) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852597349) (lf 16845537300) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111943) (lf 3359035) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739076749) (lf 9664659472) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 864783495753891880) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960235) (lf 118756383326216) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353871) (lf 3211625) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 92369580261406) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1008901982364893230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 9932767252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220749) (lf 10940039198) (lf 1220749) (lf 1220749)) (node (lf 1564851) (lf 139650057355316) (lf 1564851) (lf 1564851)) (node (lf 1126021967398977738) (lf 7822338331533634011208) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 135805189939383) (lf 135254426697816) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 872488965) (lf 3375377) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 918834390481076278) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 8264961087021922041886) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 12349038648) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3293509) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 7379454313390888255504) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418129) (lf 1144006672785571880) (lf 62127843418129) (lf 62127843418129)) (node (lf 68726792429645) (lf 1044909887320621064) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 95668786282536) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 8265060178308352278580) (lf 14430134423) (lf 14430134423)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691))) (node (node (lf 1581215) (lf 12885450816) (lf 1581215) (lf 1581215)) (node (lf 4362592287) (lf 131954281152576) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 8265096220299510841420) (lf 8523620447) (lf 8523620447)) (node (lf 66527500640313) (lf 972878680488017976) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 1008918473160097827) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906181) (lf 8265105202209998159902) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1130533261190987832) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 3375445) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 783705508321542160) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 9371909854331165917228) (lf 14430134419) (lf 14430134419)) (node (lf 1080994218401956012) (lf 130851279847436) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1243039680132456452) (lf 3219847) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048137830297584173128) (lf 864791192335286326) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68727329300565) (lf 101166210285606) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1466531) (lf 983075) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 13691191372) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 1080980467123880020) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 1153056756886061112) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 131949717749827) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 9371720700947792756776) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 1130537661385048152) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 25840603750411) (lf 3490139) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 7822320286348798918672) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 864786794288775214) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192058031) (lf 91268994875406) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777031044682629126) (lf 9664225296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288703145) (lf 117659421818926) (lf 106115288703145) (lf 106115288703145)) (node (lf 778323) (lf 918839885421969472) (lf 778323) (lf 778323)) (node (lf 69827109511255) (lf 135252279214136) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6641602578041397330052) (lf 954849988058832926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 15033401440) (lf 680003) (lf 680003)) (node (lf 843811) (lf 16845438984) (lf 843811) (lf 843811)) (node (lf 141304358772929) (lf 140753058463824) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 963865983540813870) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276964839556) (lf 7822194193255813709854) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315693605) (lf 137998776270870) (lf 7315693605) (lf 7315693605))) (node (node (lf 756683911430455428) (lf 3350935) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062944631225090188) (lf 6420178585559972954128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1958091) (lf 8855337967672552390696) (lf 1958091) (lf 1958091)) (node (lf 16040943787) (lf 134149546344456) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 3195245) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 100066161770526) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 7527136372163099492404) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 6125057705276382412822) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765162636) (lf 11544059948) (lf 14765162636) (lf 14765162636)) (node (lf 2056371) (lf 116560447045686) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 918844283468480584) (lf 8389402717) (lf 8389402717)) (node (lf 1112522164304265398) (lf 135255500439656) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 1080963973643788342) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259970569) (lf 7896071241543333707806) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 16846094424) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740152582155) (lf 3244363) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384938639) (lf 756683910288834576) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 7084360466799689891884) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824881924623630630956) (lf 1153040260990173192) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669463) (lf 109962437656616) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650839) (lf 954862085102796852) (lf 16577650839) (lf 16577650839)) (node (lf 16577880243) (lf 101166076067876) (lf 16577880243) (lf 16577880243))) (node (node (lf 1581201) (lf 13690830915) (lf 1581201) (lf 1581201)) (node (lf 8523341879) (lf 112163608428616) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 963882478765523020) (lf 8523603999) (lf 8523603999)) (node (lf 13872496543862660726840) (lf 1098979471933440056) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1105927) (lf 3195173) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 1144026466477916236) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 9371909846634584522782) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 138001863278660) (lf 1908841) (lf 1908841))) (node (node (lf 11611021453) (lf 3408215) (lf 11611021453) (lf 11611021453)) (node (lf 8929043885775664726162) (lf 810727105817378832) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 9371954890327439704108) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574827) (lf 8560262104693537964044) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147925125) (lf 3441021) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558569) (lf 117659287601196) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509781) (lf 900819989354315830) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706483601589) (lf 134151559610406) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88253503491431971867082756) (lf 1335420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047702584) (lf 123159530176596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 1008923972597448790) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 1107993268392165444) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1368199) (lf 3359023) (lf 1368199) (lf 1368199)) (node (lf 59926403964965) (lf 92368640737296) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 8264925063722461151272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 1130538761970434152) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956875) (lf 3408225) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573477) (lf 8855355968876922372112) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007239381) (lf 900815591307804718) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718443) (lf 118756785979406) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145171) (lf 819744752043212816) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897448) (lf 11677958190) (lf 105565532897448) (lf 105565532897448)) (node (lf 680011) (lf 8855401031261475225664) (lf 680011) (lf 680011)) (node (lf 69826975260727) (lf 17181474884) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526040113556504708) (lf 86869472206878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 139654083887216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 1130531058946473992) (lf 1925349) (lf 1925349)) (node (lf 141304291655872) (lf 9076843038133824847960) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 918833290969448500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909065) (lf 6715398556030482104350) (lf 15503909065) (lf 15503909065)) (node (lf 15906709733) (lf 1130534359360454692) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294115631238) (lf 3473729) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 61026049810471) (lf 7526983229984559317008) (lf 61026049810471) (lf 61026049810471)) (node (lf 1826959) (lf 8265096200508301541416) (lf 1826959) (lf 1826959)) (node (lf 68727060930667) (lf 8560117987306438590472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225023080250851340) (lf 3244399) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 116558836432926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 864790092555223092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011731837160) (lf 6789149499130388987926) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551960982613777399830) (lf 11677491246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 12214796342) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 963880279742267464) (lf 15101305045) (lf 15101305045)) (node (lf 66528440393817) (lf 135255768875116) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 78582687194285503361908741) (lf 3162391) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 128104447402149) (lf 918839888039215168) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 900806794946347038) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 16846274670) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797105876965343236) (lf 3457357) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260750) (lf 7084324422609508073488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755344) (lf 819749698234925100) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 130307900154029) (lf 8707538819708075819020) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 3309943) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 123156577386536) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1008905280631341108) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159701) (lf 127554355527716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 123158188507280) (lf 14362632278) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575607) (lf 131954818023496) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 9371954907919625748556) (lf 1827031) (lf 1827031)) (node (lf 1040507) (lf 9002983986652628320312) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 1543626759) (lf 1543626759)) (node (lf 3020251147) (lf 116556554731587) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 9371954882630858309662) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 140754334285892) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758472325) (lf 3178841) (lf 13758472325) (lf 13758472325)) (node (lf 64324987412517) (lf 819734305072136208) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 8264952088618760306734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574767) (lf 81373390077966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087049461892) (lf 3359103) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 11543740460) (lf 66524816023605) (lf 66524816023605)) (node (lf 123159866687700) (lf 8265105215404137693238) (lf 123159866687700) (lf 123159866687700)) (node (lf 134706416484532) (lf 1153022670817132582) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 99517413531813) (lf 774708756708950046) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223011896) (lf 139652204838996) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305049) (lf 1080987064193646688) (lf 15101305049) (lf 15101305049)) (node (lf 140204310388927) (lf 9076843027138708570180) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9740061023700435124228) (lf 3375413) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865973856059428) (lf 100065222246416) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871749) (lf 7379508369780556333096) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110461608) (lf 76974940848136) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671497359) (lf 3514795) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 8855391997673941401616) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 918829989817319470) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 17181032462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145159) (lf 954852740864573456) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 109963242962996) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 8855446067257749012544) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519593014) (lf 15972810832) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 56628540203047) (lf 92369916461096) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 6346436652957855711262) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 1130504670935449612) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1153056759033544792) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 963864884029186092) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907571875973) (lf 7379454321087469649950) (lf 125907571875973) (lf 125907571875973)) (node (lf 1089999768121016482) (lf 16845488142) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 9740205152083120300036) (lf 3506487) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 95119232770189) (lf 117657408552976) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 7822284270745919422504) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 101164197019656) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 1080943083460100112) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8117540287063797563540) (lf 963865986091106350) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 90169885884436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851398) (lf 79172890812432) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007679) (lf 131953475846196) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 105561438748736) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 129756868477016) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 98966986227764) (lf 31338833174537) (lf 31338833174537)) (node (lf 126458200129670) (lf 7084369466302363254814) (lf 126458200129670) (lf 126458200129670)) (node (lf 15906676933) (lf 1130533259983028262) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3195205) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 6346436645261274316816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388905489) (lf 9371954888128416448552) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727060930637) (lf 9076680864566774104072) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956873) (lf 3408241) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957911) (lf 10604216350) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 900818889574252596) (lf 14564384919) (lf 14564384919)) (node (lf 140753663525096) (lf 135249997512726) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12819095695) (lf 12214362166) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 109959485259848) (lf 1810637) (lf 1810637)) (node (lf 66528306077785) (lf 882806687403638840) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 1080973869248479299) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638143177) (lf 7896161313535881281566) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 138001057972280) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 3260753) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717969971) (lf 7527055287578597376016) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 8265105209906579554348) (lf 16309199059) (lf 16309199059)) (node (lf 1080994218402152652) (lf 118756651761676) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1243022085866012676) (lf 3506553) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651925142) (lf 95669054717996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 7527136373262611120182) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867061) (lf 17181212708) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351843) (lf 16107044899) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 117661435084876) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 8855446078252865290324) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050675347548) (lf 1153049060304551992) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 7822194198753371848744) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 1130531064315183192) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 17043571204107) (lf 3359067) (lf 17043571204107) (lf 17043571204107)) (node (lf 93089501971846011145191444) (lf 864770301614358544) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 7527136368864564609070) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194347) (lf 7969732108252646506510) (lf 16175194347) (lf 16175194347))) (node (node (lf 47830836371463) (lf 3506559) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288719541) (lf 109962840309806) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 7527172407557188288576) (lf 761939) (lf 761939)) (node (lf 69827109511283) (lf 129754720993336) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 99517413499013) (lf 864777994370547742) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 139652339056726) (lf 140750441922744) (lf 140750441922744)) (node (lf 876647) (lf 138004682096667) (lf 876647) (lf 876647)) (node (lf 9408965512754617893054) (lf 140751984590928) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 810743594935025710) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284611965060) (lf 9371702681051725103134) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258181) (lf 1130533258775068692) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3391803) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119165653132) (lf 9664692240) (lf 95119165653132) (lf 95119165653132)) (node (lf 1062970472097464460) (lf 9371810772940340330536) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726091) (lf 127552476479496) (lf 15906726091) (lf 15906726091))) (node (node (lf 6420178585566483398790) (lf 3228009) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 94568603549726) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 9371954891426951331886) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792662171728) (lf 118757188632596) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1810581) (lf 10603749406) (lf 1810581) (lf 1810581)) (node (lf 1564843) (lf 105565330604086) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 8265060189303468556360) (lf 1810525) (lf 1810525)) (node (lf 1144050111280365782) (lf 17181638744) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1409359877) (lf 3408145) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 954863187500105782) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 819742001653530654) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 16845832248) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 7527028265980833103888) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192777) (lf 8264925065921484406828) (lf 62128917192777) (lf 62128917192777)) (node (lf 68726792429613) (lf 1107960283043332104) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 3539313) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 98967321215016) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 918833288083767348) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 7969741127546529169444) (lf 16443662547) (lf 16443662547))) (node (node (lf 1843359) (lf 13423108168) (lf 1843359) (lf 1843359)) (node (lf 8523358271) (lf 12885884992) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 8855392030659290234956) (lf 6510338079) (lf 6510338079)) (node (lf 13872496543863466164312) (lf 1044936275599687736) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468516) (lf 1008918477656555596) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502109321) (lf 8855401012569777553438) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023655) (lf 1130537659237564472) (lf 2023655) (lf 2023655))) (node (node (lf 9731940485) (lf 3391829) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 9371729694952907980816) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 8855446056262632734764) (lf 16309182611) (lf 16309182611)) (node (lf 1067481769849749676) (lf 134149814779916) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147925139) (lf 3375485) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 109962706092076) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 9371810780636921724982) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329300533) (lf 11140726822) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351717) (lf 1335416) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 13691224140) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 1144030862041350228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 114852565098911132447113276) (lf 972885277557784644) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3457325) (lf 1171591) (lf 1171591)) (node (lf 8633859947400709554314) (lf 10939760760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 6641611585233067819048) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 1130538760896692312) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448974183116652550) (lf 3539291) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 8855337954478412857360) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 9371810776238875213870) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114734831) (lf 6789149494732342476814) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256777044238822162438) (lf 711647910458277904) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864792845495992488) (lf 123156980039726) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778315) (lf 7896161332227578953792) (lf 778315) (lf 778315)) (node (lf 69827109511223) (lf 17181376568) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8412526040113757855906) (lf 963857187447791646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1130511267736879112) (lf 942147) (lf 942147)) (node (lf 141303419248833) (lf 1099008059235991632) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 1008901984982138926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1761481) (lf 7895981169550786134046) (lf 1761481) (lf 1761481)) (node (lf 7852564549) (lf 1130533258909286422) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 3375425) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129753983254668) (lf 6641539514444890226704) (lf 129753983254668) (lf 129753983254668)) (node (lf 1663119) (lf 9371846801737359360040) (lf 1663119) (lf 1663119)) (node (lf 15772246187) (lf 17180983304) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 3244397) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258007) (lf 105563719991326) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 7822284277342989189172) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363565) (lf 90170020102166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302559) (lf 11543273516) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 117659958689846) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 9371864833728054919240) (lf 6241820749) (lf 6241820749)) (node (lf 1144050110474928310) (lf 17181769832) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483200005) (lf 3424531) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378424328) (lf 100066497888310) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333810761) (lf 864777997927317534) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 16846225512) (lf 7047274535) (lf 7047274535))) (node (node (lf 42332338626571) (lf 3293515) (lf 42332338626571) (lf 42332338626571)) (node (lf 855780147877691534) (lf 756683910557270032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078755400) (lf 8264952087519248678956) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110016382146554406048989228) (lf 9076842994153359736840) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 3211639) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 112161460944936) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 954862085371232308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 107763145932836) (lf 16309182643) (lf 16309182643))) (node (node (lf 1843345) (lf 14228414548) (lf 1843345) (lf 1843345)) (node (lf 4228243487) (lf 116561655005256) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 8855446073854818779212) (lf 15101321431) (lf 15101321431)) (node (lf 13872496542763149099064) (lf 1107986671322398776) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 1080980466318344259) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5167996939) (lf 8855446048566051340318) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 1130522266879852612) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13758505101) (lf 3424599) (lf 13758505101) (lf 13758505101)) (node (lf 1482805) (lf 810727106085814288) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1144008871808794668) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856929839) (lf 9002983962463372509196) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408773) (lf 3473789) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 123156845821996) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441764553) (lf 9371846809433940754486) (lf 119311441764553) (lf 119311441764553)) (node (lf 134705544077493) (lf 135251071254566) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274378863047984037892) (lf 1015875) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 131955623329876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 1080981566367072342) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 115457101795695841518534718) (lf 140750642348100) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3408175) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 94567664025616) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827885064449117683724) (lf 783718702192640040) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 1130537662727225452) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 3440993) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573461) (lf 918813496874467344) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510599237781) (lf 9371846805035894243374) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773485231) (lf 127552879132686) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488007) (lf 864770297789153296) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532881064) (lf 139649654702126) (lf 105565532881064) (lf 105565532881064)) (node (lf 104576584825608356753915930) (lf 963875881427320896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162455) (lf 14496235600) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1368103) (lf 89620801880094) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1015928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1130484879725854732) (lf 1990885) (lf 1990885)) (node (lf 1157564758318907584) (lf 1153049062452035672) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 918833285130903604) (lf 1384489) (lf 1384489)) (node (lf 14430052487) (lf 7895990176750040891422) (lf 14430052487) (lf 14430052487)) (node (lf 16443580645) (lf 1130538757407031332) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294115631236) (lf 3506497) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026049777679) (lf 7822131135164449013776) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 9371900844932887904296) (lf 1958031) (lf 1958031)) (node (lf 68726792478797) (lf 1153022668803866632) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1225023080250851336) (lf 3285391) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104703966975552176150) (lf 117658348077086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384979) (lf 864790092823658548) (lf 14564384979) (lf 14564384979)) (node (lf 1153054011731837160) (lf 101165136543766) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551960982613777399822) (lf 12080930868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 12214829110) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1008916275747618888) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393785) (lf 17181802604) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 9463472261) (lf 3211543) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 963875879145463872) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532535098593321028) (lf 900806795214782494) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13208400242012188368934) (lf 16846323828) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 9887797121270329483274) (lf 3490125) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1071961176664227982) (lf 774698308798349328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 7896071249239915102252) (lf 1728595) (lf 1728595)) (node (lf 132507057823949) (lf 90169349013516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 3342711) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 131952670539816) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 1008905280899776564) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306159669) (lf 129753378816036) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 13422755912) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 1080976068808933452) (lf 17114587351) (lf 17114587351)) (node (lf 1007731) (lf 9076770962947600744504) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 2617368583) (lf 2617368583)) (node (lf 7181017131) (lf 1008923970718318659) (lf 7181017131) (lf 7181017131)) (node (lf 13758980235) (lf 86869741076510) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 138003205521488) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552835717) (lf 3211609) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412501) (lf 819734305340571664) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 7084369475098456277038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438324271) (lf 6051207674188580175886) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 139649520484396) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311374647496) (lf 8855446061760190873654) (lf 119311374647496) (lf 119311374647496)) (node (lf 1103514964915290292) (lf 107764488110136) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95119098552453) (lf 810737553727979550) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575609) (lf 123159664394326) (lf 12953575609) (lf 12953575609)) (node (lf 17248821465) (lf 9372026976508780085344) (lf 17248821465) (lf 17248821465)) (node (lf 9445881521099734106334) (lf 1153049061109858372) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205138888510980100) (lf 3391797) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 105562780467216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 8264952085320225423400) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 78074452492296) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745239183) (lf 3539297) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 954842293893496848) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 9371864819434403758126) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040911023) (lf 1153029266276384782) (lf 16040911023) (lf 16040911023))) (node (node (lf 819742003734659206) (lf 954842291477438480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499739) (lf 112162266251316) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 1008911877701107776) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 16375513168) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88859811084653856798556166) (lf 1144006675268616232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 6420223629252828135454) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 137998105182220) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 9076897090125446414440) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548869) (lf 3375365) (lf 548869) (lf 548869)) (node (lf 100616656707719) (lf 1008900885470511148) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 8264898036627138740254) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 137998239399950) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3178809) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125925) (lf 123154966773776) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 8265006128515753967656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960523) (lf 107761266884616) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671480967) (lf 3424615) (lf 10671480967) (lf 10671480967)) (node (lf 1098979476296204436) (lf 79173159682064) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002018649834406036) (lf 8855446057362144362542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946257) (lf 91269397528596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 253979) (lf 89619862355984) (lf 253979) (lf 253979)) (node (lf 417835) (lf 12080578612) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1144019866925072448) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 130856380121176) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 729663413244969092) (lf 3326221) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 57728185999399) (lf 98966986260532) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 7379517371482252951582) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1130538757541249062) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3227973) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 6715371526736136437776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192781) (lf 92367299215400) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930605) (lf 1153029265873731592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940489) (lf 3457393) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669491) (lf 139648580960286) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 900818889842688052) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 17181098006) (lf 7986913395) (lf 7986913395))) (node (node (lf 999903581552427150) (lf 12885426211) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592311) (lf 117660629778496) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1144024264971583560) (lf 1826911) (lf 1826911)) (node (lf 66528306077753) (lf 8560172056890246201400) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 109962102505544) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270217) (lf 954849990474891294) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 972878680487821339) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 3293521) (lf 11610988683) (lf 11610988683)) (node (lf 12282405043) (lf 7895990169053459496976) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 963864886311043116) (lf 14295916691) (lf 14295916691)) (node (lf 1080994218402152620) (lf 127552744914956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1243039680132456466) (lf 3539321) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 9076626847213796245654) (lf 98967589650476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 7822284278442500816950) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306044981) (lf 9002893903664964468772) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1368227) (lf 16107462768) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 123158993305676) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1008922872817385556) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 9076897063737167347768) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 11745452171) (lf 123156242071648) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710789) (lf 8264916056523206393896) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 1130533263338471512) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 17043571204103) (lf 3391835) (lf 17043571204103) (lf 17043571204103)) (node (lf 93091568025198314593337380) (lf 9371810759746200797200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 7822284274044454305838) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192090799) (lf 9002749776382260445198) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447049751) (lf 3539327) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 112161863598126) (lf 101717107974313) (lf 101717107974313)) (node (lf 761931) (lf 8265060184905422045248) (lf 761931) (lf 761931)) (node (lf 66528440377399) (lf 130854232637496) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 125906229502117) (lf 918823944785068062) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 131956428636256) (lf 565315) (lf 565315)) (node (lf 942183) (lf 9127026696) (lf 942183) (lf 942183)) (node (lf 141304358904033) (lf 1099005860212703312) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 127005338427527) (lf 864786796906020910) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878649892996) (lf 7084324430306089467934) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258149) (lf 140754333892628) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111941) (lf 3473723) (lf 110512261111941) (lf 110512261111941)) (node (lf 129753983303844) (lf 139647641436176) (lf 129753983303844) (lf 129753983303844)) (node (lf 8707854107422429315212) (lf 7527172394363048755240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 129751499767816) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 95668115193886) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 7084369478396991160372) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 129752305074196) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1810573) (lf 11275624488) (lf 1810573) (lf 1810573)) (node (lf 2056383) (lf 109963377180726) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 8855355999663247949896) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365750) (lf 129757942218856) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 1008906383028650038) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 7527136360068471586846) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 16845930564) (lf 1892455) (lf 1892455))) (node (node (lf 909820592747806859) (lf 3457353) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015105872015) (lf 7822176171160722800656) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750363153) (lf 783720901484331052) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792233005) (lf 140746615816200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422740499) (lf 3391859) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 100066832859176) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716439) (lf 9371864822732938641460) (lf 16577716439) (lf 16577716439)) (node (lf 16443662515) (lf 9002758795676143108132) (lf 16443662515) (lf 16443662515))) (node (node (lf 15100797073) (lf 13422362691) (lf 15100797073) (lf 15100797073)) (node (lf 4228309039) (lf 12885917760) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 954875279510765644) (lf 8523604055) (lf 8523604055)) (node (lf 13872496543863466164280) (lf 1062950674377605176) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 1080976068271767619) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 963857189729648670) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1130538758749208632) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308953267) (lf 6715425569931664982032) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771796639890) (lf 1008900882584829996) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1080994217999302828) (lf 17181016076) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14295408787) (lf 3391869) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558581) (lf 112161729380396) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987498056) (lf 7527172402059630149686) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727329169461) (lf 118758396592166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078370853) (lf 983107) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 139651667968076) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 1144030862041382996) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 1044942872669454404) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3506477) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 139648916504700) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7084333443002902364200) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 140754334449752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961448981879698046982) (lf 3318163) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 900799098364952592) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319253) (lf 7527172397661583638574) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203907735727) (lf 101164599672846) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488019) (lf 756694357259911184) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 131953073193006) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007711) (lf 954868682172563520) (lf 1007711) (lf 1007711)) (node (lf 66528440148023) (lf 13153992772) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8412490009117514285188) (lf 1008895937332641822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 16107110512) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 137997836746760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291786976) (lf 140753326932048) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 95668451377198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1892553) (lf 8264916051025648255006) (lf 1892553) (lf 1892553)) (node (lf 7852564517) (lf 1130538756467507222) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 6715326490739862650896) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 918826691282436136) (lf 16040681615) (lf 16040681615)) (node (lf 9224444023324234301610) (lf 7231952413996934955016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361882121) (lf 3162479) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 109961766567966) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856315822162) (lf 8265006135112823734324) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 141303419363561) (lf 7231862349700968775702) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551816850382935736334) (lf 11677319203) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 137451705614506) (lf 123157516910646) (lf 137451705614506) (lf 137451705614506)) (node (lf 8389369941) (lf 8265096218100487585864) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 130857722298476) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335525) (lf 1144014371850010678) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852041) (lf 864777998195752990) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 15838576667) (lf 7986864231) (lf 7986864231))) (node (node (lf 42332338626565) (lf 3342667) (lf 42332338626565) (lf 42332338626565)) (node (lf 1071961176664260774) (lf 9371702673355143708688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396644407632368042000) (lf 810742499248603180) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057873101) (lf 1153049057083326472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 116559507521576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 8265105214304626065460) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 11006509092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843393) (lf 14227767363) (lf 1843393) (lf 1843393)) (node (lf 8523341871) (lf 117661166649416) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1008918474770874444) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 140749837041720) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 116559172272212) (lf 1400875) (lf 1400875)) (node (lf 12175328511995280900106) (lf 1008893186003435550) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 66528037642341) (lf 1130531062973005892) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552868493) (lf 3490135) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 7084369458605781860368) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 1144008871808827436) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574823) (lf 9003056020057410568204) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295670933) (lf 3506557) (lf 14295670933) (lf 14295670933)) (node (lf 66524279136297) (lf 131952938975276) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509769) (lf 8265060179407863906358) (lf 123709622509769) (lf 123709622509769)) (node (lf 134706416615636) (lf 17181229094) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88255274414891845003001860) (lf 17046986878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 14228062292) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321433) (lf 1080981566635507798) (lf 15101321433) (lf 15101321433)) (node (lf 141304358953199) (lf 8560262135479863541828) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 40133315338245) (lf 3457327) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926403915789) (lf 95667175669776) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 783718702461075496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 1130538762775740532) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731956871) (lf 3473761) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 918813497142902800) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 8265060175009817395246) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040943791) (lf 129751902421006) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 900799095143686160) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 963875881695756352) (lf 1827037) (lf 1827037)) (node (lf 69826975162423) (lf 15570108496) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30239724216359) (lf 819747502097350696) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 17046683768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1130494775330652172) (lf 1876131) (lf 1876131)) (node (lf 1157564758318907584) (lf 9076897081329353392216) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 954862087988478004) (lf 31338833174565) (lf 31338833174565)) (node (lf 1892567) (lf 8264925058224903012382) (lf 1892567) (lf 1892567)) (node (lf 15638241477) (lf 140754334023716) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 711647914015047696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130856783528078) (lf 963862687287787560) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792478765) (lf 882780299124572168) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080250834952) (lf 3309935) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407757334) (lf 123155906297886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 9371810779537410097204) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 10066984982) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671546511) (lf 12080144436) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 139650191573046) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 9371954905720602493000) (lf 1843421) (lf 1843421)) (node (lf 66528440295513) (lf 17181818990) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 1008911880586788928) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564270277) (lf 9371846796239801221150) (lf 14564270277) (lf 14564270277)) (node (lf 16040927463) (lf 16846340214) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270329483268) (lf 3539277) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 774698309066784784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 8265006130714777223212) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823917) (lf 91268860657676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161436819) (lf 3408249) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 11275272232) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 9371954894725486215220) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329415253) (lf 130852890460196) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 15033172003) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 13422788680) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 8855401042256591503444) (lf 14967038111) (lf 14967038111)) (node (lf 2089211) (lf 1153040264211398712) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 2617434119) (lf 2617434119)) (node (lf 7181033515) (lf 1080981565829988419) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 1144001175227400222) (lf 1925323) (lf 1925323)) (node (lf 66527500509225) (lf 138004279394384) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13758734477) (lf 3277145) (lf 13758734477) (lf 13758734477)) (node (lf 31339638464533) (lf 7527136352371890192400) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 7379517380278345973806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541573222) (lf 6125057700878335901710) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 30238650327059) (lf 3408255) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023593) (lf 98967723868206) (lf 66524816023593) (lf 66524816023593)) (node (lf 123159866687688) (lf 1008906380142968886) (lf 123159866687688) (lf 123159866687688)) (node (lf 1103514964915290292) (lf 12348686392) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 125905692598437) (lf 810734798842003486) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744825) (lf 131955757547606) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 123153624793184) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099734106302) (lf 1044953867785797712) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 79791760605864921497911300) (lf 3424565) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865973856059404) (lf 109960827043856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871693) (lf 7379517376979811090472) (lf 130305886871693) (lf 130305886871693)) (node (lf 1049465172316979368) (lf 90169080578056) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 3195235) (lf 96217938911371) (lf 96217938911371)) (node (lf 828761849185206420) (lf 954842294161932304) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510330671253) (lf 8265096203806836424750) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718383) (lf 8560262105793049591822) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 963849490866397200) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516147) (lf 116560312827956) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1008911877969543232) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 16509747280) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811120682653817520134) (lf 783720904101576748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 6641584558137745408030) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1130531059214909452) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1153056760107286632) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p40080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8940fe9101010144de31a805f03fd44d60df812d061607fc0b68861107f247441f5133830e1eec2d583b90fa2401c0cd506380e6418a837c5c10dda1f7265bc3cb20dd32ce0c28d1d074632ca0c2c39d07320e6c65b4181830a00740c0513186b21d82765c1c5008e07aa763c3ab0b5a159a3b0cb8706be2de23adcec71d861c2476546cf8ec217d43ad46cb8d9e17cc365512f8b3a1242896c7b90b3202e486886af04fe44ae4aa886d925221b26b8c7450e9235c2438c8a110e144a612c82a4a24f18b40f9512589da162a891c72b0eb1448639586290eb13f9e0b7813b060a0dba7d5c62d03e605340ab80270192104a780c3c306813b5e7d58f011dae3f7a781c13502fd3c067d58fac9dff3bfc3d587a71e013bfe77f87a91e053b5e3d48fe692c70a943dd89629dab18948254ed39dae3b543d38ed29daf1eac3d48ed69f5744847f087a71f5544863d587a51f65447e09a815aa23b055c181511b8146043288cc0a301c1445e3df87f28f2b40f41cb873305a51e463c885fb0f291c167bc8f7b0e0a3dda88ac1c70437193c10d5113877a41da888c59b0b3a104a887c96711230e2445088909107250c441510d8ede1dac5cf510b8bea133420985a3029e141a884c7bf072d430e26287369f27430c7c94ff78392098c0134fc7861a07fa2f5c01f0c0907562f085eb03a93ef67e387a70f4a3ef27e3cfc70f563fda499c91d1265441e16383969f731e743cd8fb8a20b071c3258604a20707fc880d01d10292b5603090da95a3440456a874315a144063a2874915fd43fe4a58816a1fb407448448c791de231a87dc261056943e626d90f792a6233e4a188cea0271ee4809444d889a43d60218410a1e718143e087310b1543c62258678a1df18fc33d50ed837a41540ec494f87520f4a404c94f101223cc2e7494192a61ec4405c80b128143ae1ce87c6a1d3164c3e243f587ce0fd2873c1bd03a91f1e3dc87c6a1cb018c04a50e3849a095410180948f8b1ee43e250e1950a29ec0b38a70a1bb1f0486e50df87ce183421583f4a1bb1cb42c548878c1a10bc333436386c6216c4a48886a1b70984054810ca1b317141e687e2a1af12a408d45678ace173a86ac5a107f61222869c7bf0b7a1e243f04fe387523f8a868c3a30d5e1f2a867c39d0b2616a4866c5d10acf0f5c23cc8f911f6227223ac4750ace11e2865c5990d4a404a28dc3c10fc5027628d905b1091026e04e801301354326026840c8fff205c3fec0110ffe1ff2053c021014e060c296858aa18f17443e990c5a00a23c285bc533216d3e4e7c18f630f463e4a861d0c31ec21e847c550c38f561e7c7b550c187961f9285fc61f081519f6310823b0cf942f60e3832f047e086285dc60f03a9014e029811700ae3c7a85cc523084913f627584fd0b1542de19f9098a16b02a4154810c80a7045c02c80531e9942ce2cf81baa0bb002c000905ca1630b3c1cb50af8b421232856c2c706854286026815a9fc70e741eb4fb59fc63eac7d6879f1f693f8e7f18fdf0f463fa27f1c7ab0f423f8a029c11700aa3bc40cf8e31021e014c850906d021a0cd619d833501520e5a850c11700aa3bc471882a9055e4284855c335072d428608b805500a64282854c13503051f963df87e49113247444450a78986162a852c6250902104a851c5a10b1542867188ef1033e0aa41579089072d427e130828c906f252c41b49179292245a84ec62d009e103a455c8ef1155426e0cf817d00420432429c94b10a542663958792a12f04dc1cb485980960bf40ad4805900a216282ec60d0cce413c1fb48df923a237a422d05d108942562ce9072a0ff41fc42250938da20aea409c8451026424647885d0a11f1efc10d864b0c9e1f92846c64f0431422e0e3821aa11304ec0be5087826a05f2842c1ad1629420e37f908182160aea83fc95d11e141f60aa814f004d41ee2ff8758a0f3042c83bc261057541d62d08504a0e711642445071a0c21742837c7bf0b821bfc3f1506d838e194410d506b8d3209ea411c937104520e648e8838922b24dc48a50698e561d5a833c59d091141964a588a4a0c7194410c48d191e22574468486b92a221aa830d00f11e5417e468905d92ba253246bc8fb11ad416e40588d4a0b32c9c82bc1ab1761415645588ef10ad414e452894b11b9414613090328fbf1efc3ef504f914a252c485504d8e8a0e843e4504b8d161b1a493c9270e19412643f894312a5411e13082b6a08b190433c495b84c21b0c0ef828e8d0717c43c746818d0217c4341492792b62574491480d901a249a821d005129941061a5903f87220afa81ec1c903960e5a81dc261052140e622e858aa06f2034417811aa06b409c1e94831913a046c407c80f106140ce0ed828c90fb254443e5031897e146a808d0110e2140be353827ea05b0b1c815c261072d40a63dc835b0e8a0f4c3e39027a01e225a812c7d71ed5408e30e8678a04318a4208501f90a240764a4885aa037259c44fc3d31023204444f49638fa6258c43bc92910ed4066152892310e725744395017826a009a80ac4c30a0d404e38687cb20232494807c951129d40360c383ab07ae0674805c89520132574422500792ca213647d884ca00b25744ad500387ae0f6e4ad895d11290f661ed837707b140060c385ad0756066a2eac45b090d174e2ea85630ba5) (ReplayFast.packedGroup 6 0x26409380eca26314fc5db40ed843a043c2128fe7220618bc7708f2b1e7e3af402e80eca25b118424f510b8c1a1992881c649084943c63cc8662a1a33cec2158f34a1973ce421a8f3aa177186c33c509b88d6437a847d1651e894216060802681db027c14e80ed228207f2826cf3b044e3caa817c64b042d3f9e32884249f73190c2124fab826a3f9a053c01b014d2576034914492a318d48a14949844a440a4a1c1c51f5524e63dc90ca86c701641b14937874644b2497c017221524a6034909a923b071c84749078f86162a482c3a3205d240e03791e092030f3c89848fb8f323ee247cc1bd217523be3dc90d091db187c87848eb836e42120cbc187032d06760c3819c8f9b1ee43e641d9837a07620e9c1bd03a5075e0de81d687e30f9c1f843f387ce0fca1fcc3e707f1066e0c3819a8333061c0cc41fd837e07f23eac7bb0fa91f463dd87d091d31ee482647c98f721f223e5c7b90f951f4e3dd87d2914310bc8ab484f9142213a419c8a1106522c647d88b0917b23ec47c489391f622f2401c8931005209e4498826903f224c40f480791de201a400c8ef1001238647788e0908323bc420482591de209245dc929117522be49488ae90cf24a4433482f925220ba31ec9430c7904ce4a1813290ff250c43f472992a21ca2447c951111d1fee4a887fa9173254445c48b392ba22ca440c95d1101239e48e8938911b24dc44648c3926e230a41ac949106900464a480108e5324bc394463d920e18f22f7c9050bdd239648185ee916f24042f7457591da15d245ac8e90ae922ce4728574916323ac2ba488f91ce15d222bc8b708ad22364598456906b22c422b4807916a115a1c4c88f07111fee4468388826720d4099403b900e00ea008c7fb0021200640080109007200c008515f8c46457a8fdc5ff0d8d449e0e29126a1871f04861506f8f7e41ba28dc7bf0a3519f6322867ca16b01ac85a47378f821cda136c1c904d91f763df87dc8fc31efc3f047e38f7e1f8a10bc1c7042d08560e3821483e707140f941f1838a07c20f6c1c503d907be0e281ee8427071c10946978f861a5a169c1cb05a507ae0e281eaa11b01bc84651b18b8246c28d6c64d235942f603790bca1a70f1c86950d98f7e4362836c07320d947e61c8838d0685475621791d4a3ef08f489b51f58a6647ce32691d3866642620ffc635037e474c0ff51f18af6127a8f7c6f10e3d47b60218443013147ae3788722a2af00dc8ab51e98c66474c8a751e7888e148c8a651878c4a461a816c3c32059478609a91e0a3cb019411e917290cb224c43251e38fae1e428c9c2272325478619f8182a3bf16948eec45d0919476e1918396a3b30f8c0dd51d788b212328e2c647238943f687e8664a24b191c3eb9124a3ab00dc443904f22ad474e87e8666a11b071c19f908ca2e7071c8b948cd92a223328abc3e70c1a455a8e8c64f066242628e7d0dd0b16473609e84cea24b45843c644ff89fe44928e5c1bf053a07f21fbc3e707ed4726249858aa38f06fc0ff5193837e18d48c951c58fae1e328e1c11100fd086e03781c7067e086a8e0c62320d144de0e39136a37f00b404051bd8206009a8ddc4f90ab9418e0e3833120c5235628b857511aa250c47451b985f646de1f18374a26f0cbc831485b9292216c89b51778e5618a48bb51738c9e45ca8dac68d0b1546ce1448396a3631bfc8605183a1fe0202297c52f230544fe038913e89d313a42c551af8936162a8d6c0710a6610924a5c68511ff1b842f78919129623fa89ac05f226946ae2d08506a18f16ac86351a98a862f5a006c6370019244e4a58912a34f11642c54363844a0c341b18084923724dc48d51a5824a06ea8b3c03f0131222e30f888a927b067c0bf4935824a0252445c4f922cd210e4ae888b07110036342877d126a24f44a5889311fe210c2f7800d02d945d63219174a3471c9c3cd877ca34316dc2ef519f8e561e328cec03f0129466e0e39062a2fb1df48be88648a1b00fc04945098a1215e428651998c8219ea8cbc03d024e024a8cac03d024e025241dc9491075464e18581fea30f01248c3519186660dca8c7c459093d02160df8084a273016431d9138914b229426a894b11ba15428c6c6850d69462e096816ca27f190c89f45db8bb613d42b0513f888a44fa8c4c4c70b15461e242840ea30b120c23e858aa2eb187c8ba51838a52162a8c0c5bb0b1545fe2eb855ea173190422290b8866f0cdc19e8396a2fb224c49e517b929623fc2f74219838e08628bcc6430882187c33f51778a020bec3ae4fc7837e0164042c63b1f8d020e0418001010945d62208678a2e70cc410c517187ce00c41fb516fa2ba1b128b6c269072d43fe87f88a4a2d700c48ad5169837e18ec18b81fea2cf01348b350bd8c8a42f28b3c44b0821440e0df830b2206020a8b2c5dd0abd458e1288b32a2c317fc380515f8d8e45762ff8756a2b70f9c30a84d307ed43d622190f4a2b31cac3148604a2af13541fb51558ac210542ad51538c5213dc2265151806202028a7c317226d2076477881ca29b19341a4c06708490d1e1a3838b0691452e30e867ea2931d5c16586cea26f06fc89b51478082019c04c51458306060400b80fb0129450e0df830d044e07fc87e8668a283217c414c937105144fe2928424a27b005c009817ca277004c0bf5139837e)) (q (ReplayFast.packedGroup 6 0xf2c15d53158db61f4a989c0c3004d4c460ed824aa61f0b1c181530d8c4a1042985c8b112ad4c2681a87c8a60f1d8c0ae8346a60b081c1a053038b664ac2980c3d325ff409c3e54471a55611c297ec2c305d14bee0fa831885d30e8417487c8a5f3220c42452f78c96085297ac6ef07960adc03582baa5e740143e952f1859a4bbe2638140a5db08847a849479022251a975c76b0fa14ba6146862703e14b9e32d8710a5cb40443e252e38d321f2a970c1db06014b7e406870ea5bb1d243d852db883e181296cc1f706314b5e0358026a5ab1b6c49352d3895624e2968c957117a172a967d2b10e86257c80790e8a59b1b0406b8290924f249c3e952cb8a7e174a964c3b90fa24126803819c85d3412417452c792be403c47452c5860a4b0e1c8828ea5830e3414752bf8b2e1d0c3e452bd8ada11da95dd0430f914ae64058960a56f233c26d52b589ce162a959c7790fa14ac61d992af8eda1f42956c2c31085235e46b8964a557224c4ab52a992a6202c3da52a792aa22ec23b52a5851a4a8e13286c4a543188c3ac85ff0d8907ae02581eaa53f05743b18344a53b080415a529b905e212a8b2c44922c9405e0349016a53304dc169529781be07ca916c06b24594a5631a80590922471c16183af07130a9443b8388a527460c8ad461589b21852817c06b205d4a4631a87ab110d4a3e421886904fd4a360248483081d491e0168431248d4a2e02381eea51322541eb52738c5a49ca943c72f05a54906316804f24814a16025862b05fa07c2847c43f211d4a0e316804f08254a068aa8450a4ff09b41cb527d8d2609b293dc02f010149e609c84cea38700ac02a91c2a4ef08dc89b52758a4a10fc7f35273809e1042938c5210a3a162a919d23303ad40860269020a48708ec921525b8c3e496a8d7c495235d49be4618818a4db0bdc0f8526985c249a2935c61907e949a630b81d6a4cf116c34b5265858e0d12919d2330291498e31c8059022a0a7403f910103f94986321925f888a19fa92ec06f2485496e220840ea4b3194410b5257824a026a827c3f5209e199292ac62b03e1494e16383c3068949462bb8534a49f18840f7524d89864602925c5a123ad4926456880503ad491e26a83f6a48b00f404a52018c7e480282ac61921ce41541fb52438c8a1884920c219042e07c481681eea47f18b40f8523d8c5a07ba91dc5bb231d48e642981d6a46f0104049523580c20252919c83910a948ae197906d2456466a248c635045207f2245c48b0af61242918c65101fa085a917c6c10e3d48b6159864b211540be159902ea45708040858180a4531334399814089d313d427440ed835a2c8a05dcee1017611240765227851248963478f48a4470eec1f252218b9e223c479521f8e123cfa908c2c705fd3cc6327821683ff062c18340bb81da111c79c80ed088607fc08781271e763cdc79a8ebd013e426c019846b017507fe79880ed088607fa8a0c2690c0907fe0ff80650a1a03b479b919722823cdc79a8f051d7a135423592111505487615d839104ce009c0a092138afe161424f4f3183fe484c79c8f311e75484e07680910886109c79c821d1e6e2a2c8a08f3b1e6a484c411521b83163af28f9c501082547a62fc86c4a327170c0d3510b8d263d26052826c9e8f2a0c29d8a8a9e631eac3cf8f3323ca3d0a797d04f0cc107fe0ff8ee09e5b2fbc29f8bde9047062c78241ff83fe03b479b844900ce110c8cb91411e6a3af4235809f00663cec84d80bb914e208c05d4f178c7e186c389867a9e27186c33d4ee988d2437a335c66b09713b9e30e91989dcb11642434ee3878e0e5a76ec06301253b66304870b0cc1229602f919290b7229445041ff81da112479d8f3701da3b640ff8427088e110c7958f39043a1e7c3d28ee30c6a3cd47a18f412216193484c89090612216a0ffc21d084e111c2218ee11e56016c31a8f391e6a183444391e903fe24247a18309203a07f414e8f3f23c63d1276ccf3701da093476e8ed89dbf14fc5424edd81160874213844708863c4c76f8edd1dca1e7c3d28ee923e63b9a789cf131e5a1e7c3d28f3123e63cba76fcf390c6a01743cf87a51dbe1834771866512162424832901d1142486c8e34ee38e123cfc7a18f41242e3d1276fcf171e9247cc7a34ed9849a022c047821d084e111c221921d1dba3b7c7728ee30c6a18348ea8ed9026a42a4184836703fe056c268905ca43b08747958f391e6a18d402e860d23aa07fc90dc3091e2a42a47825219861e144c5ca52178e56471290ac59d090d484e45084d51152419446f890b0aa212cc33452119502483e22c90d4a29b05440a050cb8c161e9c333509b8066426a30ac61507ed423e27c841081db432c076914d1e2a2edc847920d9e72144c7a1520b8b860f140d352098086481e30f840ea197423c8658f36a40b190433f50cb80ce3ee486552038592050241ec8371079480638b8678a3ff19048cf51fd859a0502826d04d1e6519ae46188a68cd319ac2f08668a3c318948eb50218a024082602cc05184e0d5c61d49518f4225428b2c0671f71455e2e281a6a28b11740575041878641028a1c39106954346400886281db018c7dc8f3701da005c021803d21a2018c7f3910302fe060c1e285c3093e0af422c8ee11e563cfc79a8ebd053a11ac677514182263af2076c063012a) (q (ReplayFast.packedGroup 6 0x516aa46d4130375522e1329266a9130e9c81a54878dde521633b871ea90716c40ce5481a01251fe1d5819ca8fb037c148547b873a4cdc49b8959070251e640883d6a8ef0f141cb547590da4e22a39c3fb1dc951c60b385b1033551be0ed940f0609404635284ab20224d72a36c585090d51ae0ab80df03254d76352935ca8d3078c12a546784ce4a72a32c1e30c09518e16392e0a8c30e44149545f8d4e3e72a2ec68f072d516e05c827ea8b3062c17f54578dca1ba4302545583b60952a29c5bb093d4f9e0f393e584c20a3a9edc6e70dd6181296ac3b725a9431e3dd90c6a79f18d49ed53b3873a4eca967c5ab259d497611d925c90b710bc42d494980b225224a1c04d12854e76314939ca62b0edc98a51e188b24782818c5a920614d1630593e68c2f185c9f252918c8a4f3a03dc02d00f548c61ae93448897187c2255131844e4a4282ac073246124f6034893c8f7b00e482a41898a9244c2099c18902651ca63de8728911b0fa4446445787d2115a403c3e9100d20d61f48834a87716cca1d52b387664acaa28c5b7231d513e2db941ea89b16748eb526b807249aa0f6c62b03d94c762cb931ca2d710c48b54615806e1852a25c0631e054ce61d19338a11f0134847527580e249d2814c39d20513ef67de87990f421e7c7dd54338b8650ca9fac62727e904de17a8136a3e718a48f9523d809e48f2904c44f24113f9e0398fe6a24f013c89354498c8e1e4aa23c3b9201240142d9943b03361d8c0ae8534a88b164425385d0a88742748c3828ca88305540c9543f92b250f64088fe2a8770ee43e8543984023c02959c5af256550de1cd83d0a73b102c2d2939ca86b16cc804900503360c3c3e854338792042c0d354318b1650be3268529084950b62d585cea3c34784244542b85924b5aa14c2050dd6411aa13c7e90a3550963fc8cb6a847034c816857d032550860bc920aa83f16742ef409d813a066aa0ec35307b14a6e0ce929b0239506e24f857b0bbd50662d687bb0ba2431c47886d12012444c071819ca82f173ca0ad0c50fa140c629c9030a53b0f0c94e54138b8a0f343f054118dda4362a07c391281b076c14752d7856e0aec05192d6a8174b0c1805409873a4afaa03c06b222950161e08ba0a8074fec24f5401809a13fc98653ff8b8e06ea9fec81303394fee036911aa7f30f2c37787dea7ef05347fb5157879a455a9fac047051607ca9f9c47b0902162a943c23722e50c7e31193ca863b0c7c1bf831c826f04dc943449180b212428f9c04d23e54fc68b285bb0892187c87a92090b42130c8d353ef807218641fb53ed8b424fae22c924ca7d3148c3c8516f8c4645ba9f3c6330f32199a9f2c2e303ad43f687e81fca7c7019c04a53e1893a0ad29efc60d07e941c683887caa467011c91953d58c364f52919c627051607ba873c61705c648ca80fd01f21cd478e19891e280fb109c03e53dd8b6606729edc609045219929ecd00b07a949660399258a7af21b444d53d58e3219ea9e9c23b0cf54b262d992c8a7a30714013507ba0f61b1a9e7c23f0cf50af602582bca79b17fc36653cb8d1644129e4c6330f3e199a59acb35011e2eca9e3c1e505194f162fc86cc8897112c33f407b80ae01ea9e1c42701054f062c993bf8b5a4e5a8c5c05723154ef62918344a7770eac1ea53b98886110412752418ca201cc92041ed85f207b2577c5430a8a2bba9dbc6b70d7a18129dac6250c46140a9d9c59326011a463e186910b154ec60e481c705694ebe0b88177004d4eb626185550a090af617e82bca757099c15d53a98b564abc86285cea74f16a42d58d78a74b0804780825307221c5c15b52af87664aba9d1c459273a121a419c5d3023620cc47e53a180f2047a9cfc1932042122a9cec629204210449cdc0db03254e662c285810a694e5e0ce8283a0fe173a13ec28306f609f29cac42d08563ada9c9cfd51d4e10e47ee539184020ae29c7c5f10bf24e36366871ea20344048e3538ba2920bfa9c4c39b26751d7e31186c70bfe1d7a15ec62b03e50ae615e838d05714e1e07e86f105754e16036842491df164496888eea6f74dec125538384020d1a9c0c7e726ef1bbc9bb537f8d9e3e829bed1f9056d4dee31081f2a5731f4495c92dd86b64b729bcc6530f594dde1e587e2a68b1d141d186a70f8e254c4aa887f10da4d129bac3db0fa14dce3a287491b314dc6439829ea6df193c10a536d8b2623a29b5c259126d4da62658140a6cf01ac1095365a35a3f9c1a1532da65a254a9b1c3b90b661f4a9b0c65b1f294d7e23080aea2c317ec8b0535d8b321f2a947c259251d443e3dd876d0586443c3e8535b8406082c1b8535982724d5e39884cea6ab1ccc94c535381c6424a9a8c84310d209ea9a7d34905494d362e0851aa697189c0f65349909a21e29a3c4770ada172a9a2c1cf04f60e1c17353438fae0d0a9a0c58f0a8a172a99fc14309bd4cf634c933aa55f16ac957533b84b209fa99cc6af0b321f3299bc59911dd4cd63a782e8a667080c01353318de203f424f532f8a761d0c3d8532d919e137a995c46101e602ba994c20b1e014c9e40088e4a64b1b3c7fc53238f021e1c990c6bf0d721812975c5af25d54c7e1d687d0a5fb1d1497e531d87421d3c3e4531b917a2512989c1db05920bfa067c0cf26254c5e13080fd0dfe4c5a98cc261262f) (ReplayFast.packedGroup 6 0x544ca68953985362db2a69c5f50bfe1caca58911d29a554de2838e298e721f2214dcf671c523d2c14d8842aa670a14a2c537187523f8c12c9371112954c637681bb078e0b1c3df85c5293a1e1c3c095312a6554d63388450aa6740f45aa94ff08b2463c2d293b7090e041c080858b07fa0fec1ff80270eae04e41815531878e0b1c3df903d072e4c8c132950b08fd54be3ab830283d305340a98026814f52345c18bed0f7e0f2c37781e90b82029c8d850798b8211642d294da814f06eca969079082a042ca19918f093e534c2bd841902ae060c0c98017014d54b65f48355172d54ae1c882b683d352345f682ed17061bbc0f481baa95f1684a575529a0160f5a0f4c5c123620b1c1e5810b2866127c19f817502de118415f94d90392009c0a981e905fd549e3aa847eaa470fec245550b8ce21c7aa7fd47b178d53f639c911ca9f3402c0ce549186be2ceaa46c2ed17062fb4a8587f929221fe41ce948d29a20f5c44b900f29fe4d74a9194f929f954966db94091b55548e1ce94d1294f529c1eb55218d160a3aa8dc39105e20a32a7fcdd91aba0d547b6548da91a1f6c3fc87bf0f022f9ca8d94ff12b220447f18cad28f61a9ca7c8f9ca9ff0e749ae94ff29f3109c365904b0c0e189c1fe861b29f1546e163903d072e09943238427073a5474a8d951f92b220447f18b6caa3b0c040f38604aa374d7439c91590f8e1a8430281e70c3a53e2a8cc0e918a952363fc948caa2f053426755158202009aa89c21b123a01ac8ab522da45a247403781a6aa2316948eb550f878e54362e087e0aa1750945f6550987224502a83cbdd02ce2c7aa82c3910601540e07f8026aa03165c3e550398f7e069c0c69038a9ff3e743538b54a0734ebc2969038a9fb3e747b686a719720d5466754fb86020c0c02581eea9f33d147b68f731f2a49ac01c822d249153de3538cc0a9eb36d4a3d8ccca9e71bfc0dd94f1879641e2a77c45f0d2d53b61309047057640ec14781c7014601ac0f2902b29d30b2401352dfa5be226aa6ac2610b4a037c815829305e2064aa47d02b207a0b2c30254878b32165c6d542ed85da2ea29a7c5a107f651b42815115876a4d3a188c29f0622065a6acd00903390bb65f68b831ab24454a4382ed291e1adc35e86ed03761efc2e283cd293a1934a5854cf8b4a064aa58c5a5207a18141658731072e53842c5548f85da1a641ce834d07b2225c435900f29aa1f2ca04858d0b3253a467b8cc102ae4e24058819285db533c37786bd05d911fe3c3948e85db0f2c3df85a529620d9c0dd85c529ce0bb40c9847f29b50bb681e82ed02a605341cb8267004d539e1018105057152c61b994d929624302a67c6ef07960d343df94e706ce19dca6981570b4606ec0c985c52182029c04781e1299d539e1e586ef069a1a641ce83d9112e21ac80787cb0f8e16342cc85970e723304a748157032602c4919827f060a095c163919b056d537e407889ca90f2fb45c18d59222a1bb4a4394df08b2539aa75c5c108b2105c20a87bf23ae162ca0183cd0fca1cc43c954e7a9ce1c7aa6fc6ed0b820e741a6871f07b2225c44c886b201e202ca6a940929d2055ca75876329be1f92a75c6530f661ebc29b873908821422a74cdab266e330aa73c44129cb16942435487a90e46c48f7867129b20dcaa71c2b7299a0aeaa6cc2c729b1538622d845d04d9537e1e681baa99f012422894cf29bd029e0709119014e069aa6fd3ad29bb19343c954db8f7e43042c5864d0e6214a43c954d987961efc3c38781228340f48a08396a9af0b041c8831903ea0afa056d10b04da02b424654d59a12333c6db825928b553461d494d0a9a7534ca3d83d91b6e36ac44b900f2811534e1ce8ccf1972330c1d39035281153360358218a97f48f418253238dda17041e393230fc9445688a8ba8a367062c14a5115a97e06ec37685c10d821efc1e694110fca1c6488a91930666464420a841923ea076ca665115a07a0404083810b033e46cc1b381db222a093c0478027059205341828141098e47028d9c699073a0d341ec8897201e1f2c2c685990b2e36ac0ab837303260b1c8d954d1874e3382a67c2cb0e561dfc18281570ab553367d58182a9970b2c1cb54c981d20672a63cd0901d2315aa62c5f50be21e4aa30d4610609530e2d18192a97f1bb438f86710cee19b4a5f81baa9830e5c81e82650c0952fe2e087bf079a40f4a5087e504ca18143c08372a97b055ca3754bb8092104aa5cc021030552de3988604a96b01848ab54b18b8a06ea6accd59175152a60fb8f56a89301941094d59869a0e74a5886990ff252a436583d9112a225c439886b201e1f1c3e587390b1a165ca568367196e3e040dd944921b2330c6ac8cff0da20e9c12c938902260a92a24c3fb02ae4eb428581bb098a504ca2490d8a967037c6da54b1873a0d343fc94a907b2225c8078f9d29624d743538ccf19824afc2d28459295e330aa58c39d199a3764a3d92bf1b6a51cc6e254af87f6121aa56ccb70f7e0dcc0dd82c7078e1714a0990d9072e464434981a7295702a413654a9873a0d341ec94a7912e403c5f49497257e52965e994a38b4251aaa50c28f293f0bac1cb549d8b8a0f343f2549b8b2e1a9c3e5549982ae064aa4bcbe7292b4d745e354938df61812a48d0d90375523e3c08604a8e71684a39545b8d5e)))) (q (q (ReplayFast.packedGroup 6 0x576686d911b0521575e9f68790aba7574c59d55d581d22c7aae9c1f72b723d2aae8c391051952660ed803f007a5262ae7c757060957361cb8589015d43be1db9007a00e2c7a3efc67b21de19043ef55cb8c821e3aae4c0150219571e6ae8b6d075e57126aecd5d19c157165f38b1f200e2fb2ae1c4cf0b1557062d883b92566059cab44d5d9aba30ac6b195bf876a401aadec3b725d556ee1788396ab730d5c5f455b783ca0c1aacfc06301260794acf421384264d9c0379192ab6b07940a982feab671b443f1548781b2521a8b0c64722c21e3aad8c0a7175156be417811cab5b220c18e55ab807a0a32ad4c10b0569569e77790b5072d5696777839700d2436aac2c261056a411c07186d10cbe4f72a8fc645056d53568038ddaa94f4bdc9b787dea94b005c0c15497841a0ada373d3e70dce1bac9ed948f8f82523aa43c18b018e53a417f547985fe4e7e0c59032a60b3b1474581111de5438e2138666a00f1b6ca64865fa00e4d8a32ec1752609029e1e780a717d508d61e59584846751e44ac40a7873a029c1d68235294d029e119826105aa043c053865f069a19740ed828f2b46510ca43465d8cbe0d3408782d5014e08cc1ce823507b2225c44d900f0cb9197e08782d5014e08cc13082350cbe076c147903301be0364871861b0d8a17e433c465f8cbe2564408949107b1197e11a865e8cbb20345f38b3b17da525c5dc87bf0796535432e84b10d321c42119c233046a0e741d694a69b8b16bc98a48679bb250246e2423385aa043c053823303b6219c163836725c20bfc0ab839d2a3e1ce43e487c70b1a16642cb86991b56037c9cf48678466076c11a839d29a252941a683d7112e403c43354a5a9a208d41ce83d1112e403c32f546b821e06ea433d49701be1694a358bd30b2e1f2c3e486990e725414148465f873a2fa4a4b9409294908cea48810f05aa029c04d823507b2225c80782330ff2197c74a8079167508ce11a83d91136219c08782d5014e2db45f38b3b172e2ee40fb80790cba08caad1d4cf01be0bdc14655a184c242029f3c6bf27cd521e1478699073a0f6444b900f290e1f1c2d181570e72142c28484c30abd08d6087823504c255d684081baa90f0a3414780df0d32521c3e5508187924202a93c0d9051908d611a8beaa93340cc6cec39105fd08d611a8d9d073a547c1b381db058e0bfc0ab92e10e721f243e385990b2e1a646d58e8381be561a6ced52d29a208d41ce83d5112e403c1ce8be928122f4c2d1946b02ae2f1c2cc87cb0f921a6439c946e846b08d43e78b3b021e1fcc6ce809b177201e474a4d9d873a0eb41eb8895200a3672714c5a32931367e03091929b3b0eb45f492eb082a2f7211ad49107b2524408782d5014e2cec11a8e829b2f16ec1e387892b1d363638b8e8c8cbf0b1c1ce8d9f1b3a1efc1e39409072e365c2d1946b02ae064c6c682850b3238a418242359136219c44b900f058e27045f68bb917d21efc1e380790cbe50241cb823517a6099437685c1039a055c3f2952706093f2e7fb935e9d070dcc7414f5b81be5442741ce832b3a2cec5b68b9703ee1f3c5f487f30eda3d6c9b78fca9d070dccace810f05aa029c0dd810f01362db45cb8b3b17da2ee40fb957500f23a0aacfc03f05fd56765cb83531675566e03c8bb8ab3317141e6922cab2f0b2409a82feab2b0e441825593873a1f22ac8c7890fc9563e37687e4a92352445f4558daa660e5a840c6f1210155b6368956cab173b3c0888efaaa7354e413c47d58ec61b443ea5589aa525322ac3c1db0529561637d86f5291d560e3548db8aacb4e241cd886b2ac956069eb827899730f5c65c839b199d32e61ec83d706aa0e6c65c557f84d253ba9d0c4a5274155f622f86f30d2d55ee80480e9062215bc0ce557983c20bfaabbc1e1060d544e1e586fb056e193ca4e522daa2648b4a4e5575879a171497b9513293955ce12f86d5054955c6376954eaadf17048c7556d81c6463aa15c5c10dda500a0a5cc7301d2301a0a3c38b072250aa002c14b000a051aab5d43b2ad3401c0cd529fa8764a7c0cd55638b861bc4ab15567a4e615e42c2848eaacb225c1eb55638216463aab0c1cb29d155561d69554a6a74d8c9a993dca9e31bfca78555f87160bfaaaec7c304ca0e5a188c187201221cc1888842aab71b44aacc0e32475555e2d285a32a4953262d994c8a9bf537c08e5555929a2564aa9d435113d5546353825904f55466a8c8d06a99f037ca67554f8b821f8a81bd0371095553608d880f10dd54560839514aa971a6439c940aa9a7220443981f706a6534aaa4c061049550c68c78459020e50c2aa3c3b50339551680787caa37b04248de5543859240aaa81c1052a0555063c48344aa7f029c5d45229859205340a08303245254f62638756a737054c9cd553b9dde4d9c7a55539839a0bfaa98c0e9076a520aa69d2d9070e0a7a053c0a70375523688d80132231029e0538bed17060bb4a4695312a5a1bb4a4e83cd0b8a1efca9d95390c9a1054a698792aa7354b41e694d1073a0f5444a85c50dda5274a8987b9058254e2a9dd4d1073a54b41ea8895079a1bb4a4e87b92a76105c3df8397207a53441ce83d5112e403c13286ed2a7a1cac181911d06020a1c1428f5f1eca3b04236818d29d65492a9ed3212a161812a9dc2c1079a54b42e286ed293a) (q (ReplayFast.packedGroup 6 0x545a51fd5f3147d33a60538a3f29fe2d5265fc2ff0c560c0a51fce51014e56e467495252b8a352486c9413079a171465f8a3f0f7e16946bd904b0bea188c3138459060e162c0a98157029a133ca8a90389af735fca2f8d7a9a9332fc6bf8d7b0d4e0e8c12c87b90d96359c71b80b92c1a516c764873910d2062c6a48302aa4b56e4728941128d541ae2e086ed08b2500a728cbed16da54f40538b552c6a2fac1cd8259076e1eecb0f947b112a225c435900f20d60b0416388432a5a3942835c39b223a54942d283012a72073483591d6ac6b56e45d4563388be1b32b13c071030554f65f68beb014e56e4ae28b6d2c6654f45f386a72c6a188c7ce553d8e720964b0683a3076e1eec053953d2c3e225444b886b201e1f243e395570ad21a6442182c12c4e475ca9cc0b1031654e2a9eca3f1ace16942e1845921ba57e4a9e8e2923c21d5aa9ec19f0b4a170c22c90dd0316036ca8a82c905fe0504315953cabf3116424f86e52bf158d635386db1f3a412c7cf56338e7232fc6688a0719a60ea41ce8fe3112a225c802900f0f921f1c2c685630b32165c34c85c30fa6330466186d108b238a40ab849f090e036c0cf951509d6480a32ec3c50cb958c6163911ca8ef0b1ca3b55c5a8d656e6adc95c4ac530c041cb81cd04ae09eaa32c157223a0c1c1659464ab8b58a40d58b6d18b6571260bcc17195958be1d192beac5b02e4357827c8f9b158c3e6562b849a0954032908aac03316c0538b5517da2c7cb128259299203a41dd884b28f221dcb00562996da06acaff83e507765892b13cbeb16aa2f1c12c960cac4b2fb45f48b97163e1db407492c8a44b48941cb562383ea0d0ab10c6272095583eb0787caac3f0eb41eb561d80d205f2b0dc25904f158666e293ed1989585e2df81a69a930b041638843075e3522b0ac46924d5584e2d08486ac231964388560f8ac61f4ab06c3a3267244aca2d560b8b7e05e40d356098c9a1e3ab03c0a716a9358e1d783b71ac556ce1da900910e6067415285a72b6558161e09570ac07193c3c7560183ea0a7a3ffc7ff010153566f194d518b1305e6698c172b7e33329a4d479299207d49a455ff87821fa41f255fd83ee0d5ca9d55fb845a3d4262dc3b5076e316aafac3c12be949fe2c480ab08be49fa9a4d349053d57e624f86e90c0a4edc3148486abef161c2be8504abeb1fa4ab855f3aa5a3db2aedc63f2bb5577e3b784bf013b16c404e52edabbe3cec9768e8cabbf577c114822f1e5557c60ba816f1fed57be0308065056957b61c882f3051d57ae14a82fd03255246a488ba8ab8b57145b655e98516064aaf3c1db281e0a3ca998294a5834b041f255e5a32e578a6cfcedd1b3e024aaf1ce951eae08847a255e185d60a1aaefce7f04463a02aeec1e52a4d574e0f295aaab730f041f255b1ab722e5aad1cd0d28f2307aacfc64b0e0155ae2e087e30fc21bcc23f55698c8a19eaa3cc5b307720b1c1a189f9042b1d8c0ae956a814f029c10a83bd28930f24a355367818e02ba7ffc6d126c53afe3b592c8842b56c405383dd014e0e341c58fff014e0eeca3c81f5042a4d9ca24864507760efc59d8ebf16d951e6053838d07163ffc05383bb28f22e5aa76d321291f53bc30254799676029c1f0959e9fff076ca3c46e7877216ccab4936284270b2c3c740a7ab62029c13082132ba6568caee86e70be217e432586450e461b1472094ec8dcf0dac1b281c704c2538c3738cb70dee2ceca4785f503ce1e3c1478f1717d22f9c5cb865b1ffe1db45f655dd87c6574e10981c7014e0984ae981db2066080ca4355d3814e0f9410981c72ba6083481687bf0fde4f9caee55d3814e06ac10983e504c256a43f786f12226538c071864f2ba62e5c5f683b127ba21344b2930317d1574eae98c5aabbb40b4aeac7c10f861812ae9cc071856315c1ab876d1ed556a637f91b10c9e538aacbc18b0519523ea4791048427084cad48365014e411c37f9596ab53029c1f290470dfe1bc43f75597ab2e2fb2ac2c3b92b09565e5cb8b1f076256124fcc2c70681084e05382612b51029e05389f92b2e2ea41b5836526ce084c5b683e32baa3beaacbc0a72b2e2ea2a5ac063296951be0c5946eab2f565c4fc55a5a1b60e5aacbc3e306ca0dacacb559fa9522db2acbcb3b16da52a45cb4287850e0e5aac6d58b1d29547601e809293f3029c4fc8ba89d7354548c949f993f23ae40ed906d058e081c17f95b5031605347fb9032a1ef43dc3e24eb9a4b227e273ece7d1d72045c7784ebfabaa3afaa4ccdeb1c5a08c471a4e7b9cfa39ec0898e88a24b1d5c1804eebab362cea75fce7d2a7608c477a49f987ca27e40ed824b049a52640ed8eeb25c20bfc30e818b02ae053481982950eae072413187190bf63afa775d49903960e44164940f2066186c38c80df018e1b142fc8ebf804e022c33c4d8d8cde18124fccb6d021e574c16383412b3e0d0c1f281ab13f2565cac6951d00d205ec75f8d8d1d0a56940888ec09b1b57846c691249d7f3a0477581111d7d363611282271b1a5782acbd5df1c59547616395b52b1a0e5c714951d02e63fdaa8ec17f1e06565c18181e720d127e6163955d0ec627e40a58c07259232943df847f0f0e1e04ac681e72bba5472af0c2251cfa0a7474855df9c4208946f555dd8c460a52ae9cb6d2ba62e5aaedc6410fc9) (ReplayFast.packedGroup 6 0x3e3c4aa87092b5d3aeeb038739000a0ef41f282bd0fde1efc81e81ab014e45b41cb825704ce538475d86c71e4638a40588be707461a9c482912ba2561f1a791c7571e461cacaa0c5bd0fc93c8e0c08b97163e2f9c5ee86a702ce3c8aa70ced122be41247b286a717cd4126ad88b3a9da338a40ab8c5a9d774b6c65f862b029a552401342bd800a0af43788005077a3b440e583910596538415b8b3b29c656c4322864f1d753b46aff8005077a45b4181830102a605340e28ed103c655dc1338027040646f415c4ed18602029ca7d8b3b249e17d42f895b10f1e3aee7b48f6b1ec61e645f442bd800a1bc415e42f5a6c60ee42d99048857b06acaff80a716aa00141de83e5057a072c1c882cb05920bd417982bb056e566c03590892b4e08143c795b92b8a38a48a486231da23aecaa08f9aab8b4b5c01e82550e3219ccabf957aab730e4415d82b700d60b240e586990d5e2f1c2d2807724ce051cadc55a785760adc0358b3b29c656c43228ec11e663d8c8cb9485845e3a1215ec0a716aa00141de95a725b652140ab814d031a062c15e95492b8a580430185f70ead58068b6802704ce0e5cabb86231c71571634c86af23ae2f1aadcc02704ce1174abb8629091d552610195490571569e05381ab16aa00141de83e5021e2cecad88e2d072e095c49b8bc700ee568c0c582bd1d823ccc13b8f650e323d7c7b181130446569c7a555a385fe32fc0f75485814e2d54acd82ff039a071465f8005077a45b439c83a32aee5214140c2570f8e44ac140559b816202e40c985a5178d521600283bd22da32fc17f81c52aee099c96d80a716aa043c34c86af178e16940c9957b0ea6063c0709485274555ee30295798cde1c7aabbceeb056e08143025333a37a0ad49af9332aa830c3c5cb54e1a9c20e4416482bb237a054cabb54e1a5b645b41818301029a078c8de860529a3081415c516d8f8645b2a65c7ef0f7e1f5c1cb94b585560d0aa18c6f70dfa18129cdc4c30aaa4a7e2d083fb0a0549f630d867b1fff17e43634315a00a3ffc3dd83b1030e402480293dd062a038c42182570575429e0ba816f82de009a78bc2b92756082c0134315876616cca1d831503353bae3e094ca9d870114023830684330aec15a864b043139f60878beb05da3baa73dc0a924f934361e685c51a071f94669c53322ad044673d8e7d022204547614cc597d24bac5ee4a1581c6582a3d7c7af0ca61c7a002cbeb021e029c78b81ab142a00141b3834d05aa33143e785c5295a0bb43fc8cd307b2225c44d900f105e581ca3d8be916762f1ca04959b253e55e267fc0b11c51334e9c48f16998b029c78b81ab142a00141e282c7069a1fcc720839727120f6444a8897200a403c67f8cc528f62fb45f495bd2a8133161e28cd3199e56f4a048cc51986170cb0584c30b4649fc2c54cff995a3434684947b075a4baca048cf72aae340c67f94e10b7e429a9c4c1ab175100160028bea9973455c7d584152c4d001650a8f17035632e43e782d5021e0bb40024f0783f6054c42ac03d032520e69f6856083f752d404a40778b4a4e6a002c0a7142a0d345b687b906e60874acc85c505aa2ea45aa89bf13862fa45cb8bb9073a53441e88259112a225c44d893710d6403c4178bc728122f4c7148157016224149c4827917ce1a7c356957900ee075c42a8805107200140fd4e09a93a17143df943083f73c1c70481fb10860b142f755798232038c22c86ed093d32e665c8bea9ac719dc3914cb997da2e5c78b81ab16da581c12c89371ac61fcc0538e41175232e444a8897200a403c95995409ba34fb46e8554197d22f1c5ee940927da2f4aa9ec1411d715496286951d032552a6087809b1f023bec08984192a3a3b3aa53c1151f013c5e50a80a7021e06ec1b583dd07c6549478b8a15021e06ec1b28b97142a043c0dd83dd07c60dac1b294a71676043c0dd83e329513c5e6858cad1a1231ccab885c11a0e146c353865b1f3a3c5c7ca5525942a043c0dd83651afd1a0e39586830ead545e1e681792a8153fe261850b0a0e15548c354d58ed64bac25f94b191ae145a9a4c4cb0b154b6e0a99578a0730f6c728c39b07ad28fe8048873032e0a7c0ae81f50681285651f8e51142a1fe23d6c7630f5928565f581ab142a0f047288b6d2c0e0e8c12c87b9163e2f9c5f486a7207221a44a6933b257e4a7e05892259c522f4a81cc3b501d2061c804957b108654c40cb8b9705822f740ae95409ca32fac5b68a3f142a1fa43e782d5021e54fc728960704b224dc2e287bf0dda52745e385a52861394651f87e928d538de0e281cb0601352624f845f25b5285651f8a1503561fca526ca4d004d316e65f928b05fd285651f8a150fdd307e62d94d48627061c07494c92592211c42587fb10ee0c4c14f4a15821e06ec0538d7f077628546688d0b1bc6316412c8c5b183d28566bf96011429307e0749348942b0eec16380a7195a307c68695a31a120e8c674894d257e33fc50a8e2899d316cc1dc8ce8942b32b450a810f031632fc17f81cd008e07bc6a48cf7266e44acb164d7fac4a2db26bdc94d257d35260c58cbf05fe08ec6a4945722161f041cb4d4988b2500c38f8583244933a68049005253d28fe5f58ce90b4a3944adc80a728d64364a098647079a17143df86f3296211642fa858b147e0b1c8698cbf02ae))) (q (ReplayFast.packedGroup 6 0x4a729c1cfe3201a225c2b19544833306640ae938328721f5ca95562587022412b07c3912871581e3789390ac030d6c5f44e7b874e50da156c2ad1cf53da67b4907b1ec90a860fa82a0912322444ac87c6abaf0f8c7208fa11f46575c341507b8c4641ea0f8c0470c4207c2af9c6ff263157367678ecb1e89571680493dcab7308bc7b155af8fd232da6cfd009200a33a41c89352854f00fc6cf42a3854e0e0415147df8c3a1f7aad3c621052928fe1da8a3eab3b50cc8469074ab370e9c1ea52f9877a4be29a9c3b926a54be613092f8a8e30ec4a38558b8be21d62abdc94d11d14be6ad486ff208d48fe027923e8637059c2d8831b25f2066aabac0051705552630e8758aa7f095c421552d802e007404954e1800a34fcadf8d38a4ab011c92a54cb9a1603a462c54bf808e011417f54b5873609ea841c3c92105524e37a9492a94b512ca5280e0a95b0f248409075040a5422a54c18b24660c1aa53c18b18b5517e1de83e4a897006c00980e0a89316cc1dc819aa86b0ee4a1a53dd87724f72935c42724d54aae5f48bd30a8e2ee2912d52d1751424e23a92ab266d41e637f90789cfb1bc48c74cc582ae52fc285485f8d5e36d2414c257212509ce2e2810b03fb116437f849e82df099c064914481ff09cc3e340efab3a2ea2053c6210c3a0c1a002c005014e0b54087816f069a03bc1b283c306ce06ec0fe8b5517d639f45d487cf075a0f648f8947b112a40f480280fe83fb029c0b780ef06ca0d9c08781bb000a07f4a5687f90dde5274198907483fb043c0b780ef06ca0d9c0dd80050fe607f474a40ff978e33140bc80fe83fb042ca5440ef97d605bc912810f03760b5407787f90fe61f3c0fe40ef800a32dc07742698d321b44b0740efa44a05bc1a6810f037603bc5f680a717520f6444a9005075a00141e491f1207a0dcc08594332b16062c1348b5528f60bb403b80c9275e3312176c6cb28be36d2134d56321021bc483a839104d208fc11b871d060a188c36640ef97d6043c91281bb01de1fcc3fc87cf02de0b540fec2ed000a1bbca4e91ad286503be0b7922506e6087408781bb000a0b5474a823d048609247ab8f451f2a18d43078195052e042c77d805d03fa217442f88531052075c00180eea0eb042c83a536182161bc47cc4f079df63b3c0898f8081ff0f242df81a7020a03fc03b8f07004e4d0e0a69368a44b05bc00283e3196e48945f553338da2038c15c522582de0f8c0d59225163e2e5c5f68be90eda529c9645225814e05bc5aa836b16760f8c5f4922517ce1a9c9b0927d1f3948960b7836b07c62fa49a18fa10e86489474a933300094d0e002816f06d60f8c0538b5505f6566c7678e952667465c030806520eb1bc415c4f99a3360ae264dc5ff0bf21e4a140c555098605d61fd907482df0a0464d8005014e043c0dd816f021e06eca1283c302ea1bbc7cc4175a6660b1c0ba83c30606054c0a6818b004e540c13395cc82df4ccc163817507861fcc8f88f6d072e5244133943925b605ba999c3c3038e4ec40cf89f8a3e31fcc720417582ea4ca2824c7f51ed9326e64d828117521fe4af94c9b99360e441408005021e55d2783c2c9039601dca814d7b8c9e1e4a64dcbeb19360a04002810f20921efc377903d072e099c0dd8d7b0606054c0a69503004e455c03782b89af70014377949d0b8a1efc1cb8267207a043c16a87cf2a7e029c3958d7b0be232fc3c98153029a4ebca8181a69af71cac2e2810f0eae168c7688f071af6576c3278252a0930a043f995f317513b7680d87d29af745b44e0860499370a04a248004980f1f5ca5a428185022faa15ec26726bd0a0600283bd057a0b1c1f2828106060c040a9814d038a301c3f787bf072e099c013820b26863c5a603c2c706020714181818b029a054c88e8005077a0f940d595ff2c0e326c38b8c07040250e40f1834304a64f6c3c1944a980f0e8c0878c071af6143476e93289af70444a4c82ad072d326e1638301038a3aea140c2bd058e00141de83e50502532c00283bd057a0a0464d82c722da0f940d580a72bfe1c5c6bd93db0eae44140e2824d1da135eeb0382c7000a32fc315875502a6062c6bd8201049935ee1d182c7000a043c6038d7b04160acc04981109af727e476e92ec99370b1c39594b51dd5301e6518c9b180e35ea140c2bd000a0ef41f280a705021fbc7cccca5058e46c4a6c8cbf0eaa054c7cc4281800a0ef41408ca58392071c15b4281800a0af41de87392c0e0e8c00282c722da029c6528e2902ae1d543a98ed101620bfcabd9577039a1a641404ca5858e00140538f9902a632fc17f8757008e1cac775819306860aa42bbc57723e1301e6528ce9180d3e661638ebb029a32fcad1875704021cac1a14f238c4e38e278bc20b265201a415c4ebba37a3c5a15ecbeb000a0ef41f282bd0fde1bfc75d8005077a0f9415e87ef0f7e40f47918e29223a3b0c0a34f23857a00141de83e50fde3aecb0387bf17d20e8c81e8005014e2f9c5e986a70e864afc7b48f9912aa4124365886d00ee58a40a3839105924cca75dc005077a0f9415e87ef0dfe00141de83e5057a1fbc3df903d2c0e3aec1c882cb056e3c8c2d18755236256a432795770f26457e22f924c9e4700141c882bb01c60bcc053915f229217c430e94e304aa01d41d18be917ce2f4c35392bf1f2e) (q (ReplayFast.packedGroup 6 0x252688c62703e5342e0878325037533de66d961c985730ac6ad8ce1222a54c23cac3c10f7e336c2e0851b0fc20ab43ca4325800a06ac192825b035600141928cf69a0f0774a934cf781de4364a098f6d066612748ab487b86660dba19cc33910f5336e010801d021932b6a5b858a98ab0d641ae8d7c9847308c0748cda90f704ec3efc73305a50db61a88fc886370b0c176c3b106350b963a2865b1f421f7c7ca42a7873a0d3c98e9027129d03be5f6957505ca043c07781ba84d308a47ab418586ea3db2077cbe705ca03bc5d48beb075a0e641eb8897201e5252077c0ef05ca0bb45d48beb075a0e641eb8895112e401480785c3021611647ad8269093d03be5f3818505ca0bb400282a7078a0db40779048854f0a9c5d48beb16da0e6436d92d3178d0a9e08780df299e3b3c15396491d29138e2d180d928810b965f382ed09c60ef41f281ab069a2fac1308e41072e0b041d08b1f2c8a21ec4a682e52929138e0d58be716da0edc2714a15876e5322448c3c31b3d0bb6176957490cf1d0c698485f839e3d12414cfa120f63e72176c82916aa061400281cf2b9a02c405c885f05da36e242fc5a5032607ac7a24829830a2cea138c39f04e20b8416b8890830b06145f647cd8d4e3582189c29d1ead06161898185000a0f3c192d2fb1705096e1b78f6c8167096c059827e830b35fc1e78005021e06141ec91f12092225444b9005201e1f340dd8261079e0f241cb836f064a50ca3e6c3cf10ce47c400295c7079e0dbc1e287cd1a161b6cb1e8f9f093a582a3e6c39d26ba555c3e68cdb1a7634ac6e2940908b234dc9268d308f9b0e749ae955710be20a434c87cc90cf001469c8ddb1bb20e64b1b8745112e403c43388e90f8e168c2cc86991b6a52cca3e903b072a1f3462a485f87320eb43e590290ac64c5468448299b6e33dcb1488e88f9b037ca6785c308b2162c247813909fe42820c2cd7f079e001408783d9112a225c802900f23e241246e887cd06de0f3c1d68185037620a469d92eb286605e469b47cd875a00143e68cdb1a22377465a8259078a28523e6c3cf23e2401408787cd1f3a217c0dd47cda0f61f347d0963b1f3e1d1436d8d0a90bf1a6442f90ef0d4e341c65650ef94ce342c877963c9ba30f6444b900f112a40141d68ddb1bb253d443392eb1ba1374e353902890530f0c1d6900f0f76374c4148b549ba7377c9758dd2ab07012c14648758b76511a172c0df299e0a340a181cd05c9217e42f958319a120a6353810b0f961f1c2b1856910ea20a43e955c7821e0f3c0dd4dd39ba656260bc94329a0f1a9c98e9619198531561d680051a72341c62a83992b1155461ce87caa9ef012488c54e18992162a877c5bb0b4a11648eb80db01924ebc877838f0b16132c2108026a713168c92650f3a8964912877c5bf1d72062c26581410726162a825c64d21e5401e3b58ffa9aff2ea40028d7f17061cf40d583bd163e2fb45f58b9717d20e848874de384b20e7c3fd4de18b3223a26bfc73d035635fa6b0c7450f8d357e360947c98b317c4313962a982f0054010815a86274e24189946a842b0f0c10083b90b6650e410a834286270c4c5f58005182e0ef41f28be717062fb41d08261163e5614b228237129a0a349ae8c1f81be2f1a60bc73d2b8d138e5f6900716d90c4e002831319a2378c60f8d3d18b2342c1cf952b077a35848878dde8627001418983bd07ca1cf45aa8be70d4e3e7436585a517062d545f380050d4e3e7483d8fa10e8a37845aa8be70d4e3e7436583a3077a001460b84e3221e2fa2271c6cb1c82357c3a28fa12bae1d7c3b584e2982f315c61587450eda575a189cc170f720e8c1898b6d21de2fb26eec0051846538466d4d5da01e1f1c43ac86b0ff60b6c13d47cda0961a2cb1f43139bba341ca8c8c55077253249648259030e1d8c1898d5d07760da4a7b43898d4e09641d187b9030e0e24152887510f221ac807884d2aa2067416d87cca9ef211c42587fb10ee0b04b11829e999b217c6dc8cd10d52376a42fc85f0d4a53da42fc85f199903760ee80dca04b04f42c54e2b83be09326c6c6731b190a6e71590250535599e31386c4accb008c00f810cacc70f1c2e096590de61f92b30c6d90caa1c3ab2fc4c50f2559762d0858b08fa142a6e4c7491b91596e34c8294a55b0ebc956472f8e5e1d62b2cc5c10c0a11fc37c87e481bb037414656578e6a132c1695655859e0d0ab29c20107865612b28c2c305cd593e10083c3208d3b761d68edcac9b133439b564b9d2a3b3cb24c1171f01591e3e082d1072d5916804900526a5590e1cc9636a7d7500c8eb44e3a7d6356a1f7c54707de138ab20c3a126b945863a0917a9a7f07140e3824c9a2334ec69f8d110eda336c69c86db22c158fe2f88700ac7b376c6e28dd2ac7734246ec96398db63e7a8b0cf9f22c23e8aae2d5c5112958de1d6963586b60f52b00c895200a4baa887c76d221d20c641883d8ab2319dc39252fbac022ea2887c3b306a20b0c0c385b328764b24887896101c6095c44192fb05691d1e1e395908e7b0eec1b483e48bdf1cf43a385eeac5b190c30256298ac64c5250ac6db200a21cc6e282a5142a34da820c2012081583e100929d0572301e1c88c06aa570f0c10083692a5621344b2943b26c61d8c368937caa570da41dc85b327ba066c071815d2c1e) (ReplayFast.packedGroup 6 0x2cd465c8d390dda52748ab85331ba20534b134dd19b3e0b24b134db583122f8429e8bbc9b3f0c0c3958d9e9a7305ac3d78b3519720f34376949d0f7e40f40cf9031298a48a4a8a4cb98b820f34376949d0f7e40f4a78922d03521fa41b98d3903b6055c6e491570a6636d412781fb1972105c8e94dc9833e545416492ee9a7317041e694f1245a1bb4a4e81a90fd20dcc0ed8d3922ae36d412781fb1972470438f4db58cee46b269cc1db0f7e0f3481e86ed293a1fa42e08d39049e576c38c8f09281e1cc4a8a814d0e563eac0a04d398f7e0f3481e86ed293a092438f951523820b2469c4b358f5e05ac3df83cd207a1bb4a4e82c70f021e1c6ed83972aba041c6118b3527ee367e65f952e966b365c3df83cd207a05ac16386ed293a1e043c383972aba308c3d78ddb020e53c43b181a90fd20d349fb94cf166a29f45d78bad17462e9c5d284a90a7e367c9974b359b6a2a2c5408a8d14ee2a1476f8591073a2cd26dac3d91132227440588bd05de164425485d30ba216a45e8854517c1308e0ab8e29050a0c143aa8604920722f42e947af82d61bb4a4e815303ca138c06c828d07220c148e0829485df2f145e68bcb265e2f0a0b5c7bf079a40f4376949d0fd205ac085943305de14cc6ed94c50f5e1bb40859433293a0f343df90752b3a0aec48194ad07221cac18147afa8664644a56907529ce0b2c395928712060c12177c6ed02d650cca4e8dd1058e1e041998dc882d7308c3df83cd207a1bb4a4e816b058e0e5c3d78ddb1b6a37741774ddb8dda17046ed4db5820252ac2f99515214e48a2177c7bf079a0b1c1cb8781207a06a41999157295644642f98e2905de3ae43ab8d39829a0c123d7c7bf079a0b1c1cb86ed293a1e046cb8763035200546e4826d069a0ccc347915701c601dc3d78abf15162a045468a77150a3b7c2cc8b35875216a42b347af80ee054c6da8e2907b22cd40238899060a202c39c87ae82d71bb4a4e83cd0b821efc0b580770b4a463c82184151c1105ae61181a902d634e480dca8b06aa29ea69ccb3506aa2e745a48b9126d62d820b5c3cd0dda52740b591570a66326c6bf826d203505ae61186ed293a1d8c0d480e302d644647148d38a08740f464d94ab072e0b24a8a4d399b6a34e2818d51505924d0a784c7bf079a40f4a8a814d1df136d61ec88971136403c4178b351b6a2f3482f90d69b6b164c8244b3597962d64a3d8bf485df40f417582f70326067c2bc953c82d70f3461186ed293a1d8c3df903d03520bbc81887850efe36d40b58d38957f0e6c1ce8abe82d71efc1e6903d05de1bb4a4e85c1245a40c43c2877f1b6a143c0a9802901c60b540b581531846078459a416b81c60654a9d8f09033e3c7402f812d02d620f40a250318dda1704a628c9b0d9a52ac77587932bb61c7a177c7bf079a054c3f485c106e60784376949d20620bbc0d48763184648b40718b351a713be637686730e3218143ab845f2b2a1a5a59ac21d1df201d47e484af09522cd277ccef900a2410c127505f96b602e45e65049873a50243e58b510d5e2f0a821c677217d3be605884151df140c61e686ed293a326ca55901b9dd653727e4d4df07b13be61ec889b105e046c615c4af09522eca611c7bf079a40f4376949d18460b1c3c08397185650cc13383331b92429a615cc231bba30aa6edcddb22ad37763df83cd058e0e5c376949d0f0e1e0481e85c10b4a463c70494ab276e1754220871e9bb744b48534dc982a64b6c65f83031da21d5a685c5a90a2d308e376949d0ec61efc1e6903d03521fa46e48273286637442998d7f294a38a4611905f1a153746a1986ed293a005c0098533030537263df83cd207a1bb4a4e81a90b8230ac22c85a50b16382420b8731276e53aa615c1a90fd230aa6dace290b463b0c926875508be1812177c1531c52168c2618049249a142c177927e9b3f4c6c2e94d7f803652e269cca7b151a2a0c54594090e8615141aa89409a1705745d293af20622e9a615cb4b16c62ebc53e936b1745308e5a58baf266e2e8a60fd005201209841e193529053168c0c9814f09c63f2c83e451b894658421c4c3ad20364baa193c1b3150d0c9691e934b1d96122a172c20d0dfa0ae20a5d0430f9503be685800501de0f041c4814b06e20f920a5c0ef0f7e0f042e087e10a361bcc1c48cb7064a0f94193839717ce2fa44148beb183e3bec0a582e51845307e0878ad51f023a542558117183e3b3a414c10f04da52ac88580150036024cac647bd8e8a2e0a1c4cd0b01de0f041c4950c8f2b541c5cb4389864a03bc1e083e506d632dc5f4838904de08743ca95192996308c3a28fa10e561b3c89095491ab613447b98f951e8a19643de47958e7a03bc1e083e506d632dc5f485c10a36191c36887bf0f2a20a46158867093a3be2615c0ef0b82146c3df85a3249a125c77d4829864a03bc3df81810f261ccc1cb82571856541c79347959a721b3c26185a323910e2607783c107ca0dac39e80ef064a043c65b85c10f2a146c368838910521b3c4338fa09053191c0778cb7064a1efc77d94cb18461d147d0882921324fb46664d61873a40326adc62b0eb134e639587590be24262433c8671b9234f2433c74510cd34de1e3954e9a1342d419b4389a98e0e2262bd6650c090e266ec8d3b199e315c6848ddf076a0e22698c0612b92))))) (q (q (q (ReplayFast.packedGroup 6 0x46c465282b90406487429981809e131bb42e081e11826127c2bd8193024e03343f482791bba08742e39155231e05ac8368c11081a3c24786c46f1bd13c2620685c1093e117c230826d20da171c8aa87bf1bd230dc48e8db50b5a0eac77c87d9273205740cd9009112a0f6277cd03d29d20e5a6f4cef305d63c347c38e8b1e9e3dd401692629bbb0dcc2e0849f08c215ec2368de70326034c6ee4de783d2019c0c581289bbb17040c98c5b019a0e2c16482cb0fca009c32684210f2524be1e591b1125e0aea6edc8bd0ba1374681383d895df2bbc57e854915d534e68c7849f0af611840c98cdd01c133ce3da87b30e721d8c182838b0fc93376a5f8ec32292188c30e871e997717ec2f88756923b10642108db488db07140e5846c83c3078448e8c618d823d6a620c1f71eb130de5918545163508ce1ce82332b25308e77594ec923b07840b587e90b8e247498b81ba923b310c0f0827902d61fa437685c10b8e304c06980f701e6049448e837318460e2c1c683a50fb256d4148828d0d321c640e281e91ba20c0c0ae873922aa30da61cccfb094233ca61bcf93164616b40cd8847201e1f145fa4c238f7e40f43f281e91b3e0e4416495dd004d24760ed958720661c641c6891d049d24be1c88d9e8ae30ed41d88cdc88db180c2fb912485d73dd4745842d1ee107860f087d907960e941c580e304f205ac3f486ed0b821efc609812301ee03cc09282eb00ee11642d2848d0912162c0c9930d029a07a420a8603099d0bae497846f05d607a40e286030bee18043ab86cd06021c7c1a683730cee11b2175c1930af214dc17584150a6a15c40ae8197201222541eb8e51073a2d6a175c2eb1ca20bba497cc43277e171c8369155184624ba612d409073a40d2497cf751d8a3a2c497913d081a3dc4216846b1871308e20a8181125d304633b824f25061142497cf4f1f163c8418b8b128ae330442b890271ca10bae44a88972012403c17585ad03390bae4978c2305d64cdc29f8c5c8b9316b41d593fc8b1b17fca558eea88db0f6444a88972012403c2368571925e304499b8c4085d73114627940918a10a6e1d3831883c31bb42e087e50ec61efc81e80e304f205ac3f48c1301fa048c07b80f3024a501c0f481930b1a309432682eb1b3e0b0416482cb004e376c23781e105362d142b885c90b5a0eac0ce8c05a012225472845c997fa0d4c60d457187362c3c2d683ab0adf4f640ce429b87520a6c2b8839b0ade09641eb85c9112a402469c819d086e301214dc29b18c23d2c0fb8b4885370ea41cd829b2511309637685c10fca09e4a0387bf207a038c0b587e90b8e19348aa82eb1b3e0b240138c2503c307841254c25986e2d8c7b08c25186b0ed49df4c25980630d41ab8c24986f1ebc7b08f4f1d16089458542eb8dda17043f294070f7e40f43f48373186e0b2c1758ef9049d30de1cb94ab0bfe17cc34787570e3e09141824c1382d61fa49ff4c119822304c2a38c18985f30dc54c8c2f26d6303a2b8cc6106a60d7c65d456f875209641cd8e51219a22542b78571108533be25784a919dd376e20a94dc9b5f12a46474d399bd2379c4214cc5875e4b62630cc6118ca151c6344c438b2616442c78dae988331742a48c3c9847305429f8c18966b14fc29c8d6e925f31042a28c4284f305ac3f486ed0b821efc2e382c7078e0e5c81e87e50f021e1c13c8e29080a24bcaae8c22925f1704376849f0b821efc2d183c7058e0e5c71480a50dda1f9481e858508be11fc136875527223312202c123037509e659a84050b821bb41e387e504f21e1c3c087bf207a0b1c1cb816b0fd224bc0a68ebb1a7209b423f932103ce46ca69ccb3504f20f1c2e086ed0fd205ac497814d0fca1e046cb84cf08be34e2497c4050b821bb42e383c70fca1e1c3c087bf207a0b1c1cb8d9f06ce0cc415c892f2aba4c8423f81e7052a32e606981ba880b1184202492f84da17cc4974b358f7e0f1c163839704f205ac3f485c719722cd40dd80f727ed32e63df83c7058e0e5c05485c70dda17043f28781207a367c65c83330376374606980f71b93064c013857902812cd60b587e90b8e2cd437685c1078e1f943c08d970b8e1fa40b587bf058e0e5c13c8cb9029a133c054826d24fe34e60c6890699730b1c6cf8367125e17cc59a94aa925f07bcae7427982d61fa42e3815304f210142bd8193019a06ea202c6ed0b82127a13cc6ed0b820f1c3f287870f021efc81e82792642079406c829484f305ac3f485c7234a365c2e386ed0b820f1c3f282c702a6367c2ad8367069a1e1c3c087630f7e0e5c0b587e9125e36d4237827922821014a9a427981c601dc0a9801504ae09b42f9868f0eae1c7c1829179039a09e2237cba50a8a2eb2177cb590a7e2d4a13cc3d9112a225c44c900910d6202c1778279161a11b62d6947e84f30e6c13d827908de11b47b7492f9b2e171c37685c1078e1f94163855b0f02005c26780770f7e0e5c0b587e9166a038c00a826d24fe1a3c483858d19722e9c5b1892f162932e63d78b19164a2c343578f84966b03f40dd492f8b620ed49cb47af8b5a0eac9cb416b8dda17043df85c7079a527481e816b0f5e2cd465c81570b46533c6e491570a6634e48d685a302ae105c24f87930b0a589c3a9892f0a0934e62af8417093e1e4c2c2843f0ea6142a65cc16b0f5e) (q (ReplayFast.packedGroup 6 0x78403690db1dd600a4aee810327ce1d5c4b740298b8e44e41f081e1288200a41f1806d21b63bac2b090c908da576488d932105d6107c6da5441835644e267ac049082133c60e4828e99bf33c466f93a919e92be61ce961e8d9b189c3664af195f212845784ec39d8644626e4c1e92ac237229d2c2530e3e48a4845538ba8f22a426d7c4af0952362c2a28d90955b2ab46d78aaaa193427420590c90c520c1a66ecf5f1d1208947a641e1805233746da92cf288241ec2e3816b0fe60f840d581e100ee11642d2938b0e3e094c20f93b7216a3baa0f0ccdd0b8e05ac3f981ab186e16b41f0802915de510496780e31856310c2e888f111e6402480793dd033a2fe41bb83b10f961a640f08b9e99bb4b3ca20907b0b8e00a40b58cdd00ee11642d2938b0e3e094c35e86b7261a01ac3f9907307c206ac88d90b52aed1636337908a83c31c7c339866f058e07842c693a5040249fe8d683428b1b163462b927f021a02a434b5441a59e00a4071816b214a33745778c2b0b8e1fcc62181ab186e16b42e888f111e6402480793dd033a2fe41bb83b10f961a6438f9441058e2e7a852c07708b216949c5871f0d7a4c34852818b20e533762e392cf0052158466e946120ea0baa8aec62322ba1b32a30c71f217e0baa66eccdd223151067b8867f29f617ec3ab4f718c3a188418042eb9eea3dc41758e8b1d8a11ac08b8ae8a82f3dd47c28f7105d611a45d952cf87c644e2553cab3155e2adc55392cf15694e2e38c84872503187c208402982d6171c01486772502076c9c55407875a08ca9e8cbd90a722f8a9e6c593278b163c5ec5397a0c21f22940c0290cee1c7c2e3841722720dac83d825325021adc9db93971dd60aa4a55539787760ef4836528186d609549419280a71b05ac3f9538b84aa0dac3f94de9809e37a2623cc470a7e15146224c47988e14e4627535398f230d4606534b87c61fca96ccab3156e4ea4553524f8b56505a8a4c30d0f423202852c1ef2291308e1648c229f0f43847904f518bea4f32611c3930596570a4a4cf751d8a3e1c7a78f211d163d8431c8117129100a62e39155005125beab08303060207140f440298052105420b806d0b8e308c38f8451214a1894209922f0d6e12147a88193029a24f44b781ab07c60f84477846d237a16324b7c1bb034a042c75c9259207a4bb46fc8deb1c62045c4b74c238052105c036816b0b8e19c43f9871903560f8c1f0846d249e436c611524f88da493c8a4814d03d246f4054858d25b14526ad19149060d00a62e3915500ee054c014871f08a24a0c312913907c64e2c183513982d610162e387f28053171c0b587f3082a379c338871902a600a420b842703560f8c1f090ef052e55fc20282cb1dd6367c1549138a6874efc997c3b907622e7a89cce8b1f163d3c89c8f6084a307140e38250a6371d4c38c866f0ce655fc477507b838a41ea97dd09d060d4bbe2a48a8aa5b353bc47752b58ea61812944c0d1004d48b69148424a29b0b248a64151a45a1b34013875502a2142a943c3b518dd48b62fb86010d9948a62f893c4a3670eac1eb51a5a11a0ae28c8c0250c09430e3a990c29e6301ac7984af78b26164457b512d967214fc59f5125a47a141417e8502a22b11441fd84010d9943be00a801302193b7e76f8a8a89e713cc95a4d658952359286bc5391d8d290e86b85490a8a290a86bca470a86295a83fc02502f941ee0e3824a982319dc608845120da4a0c1b382549e6317048368f31078e1f9283ac6250815417e31294baa0930f1c3c09654812f019c0208096a08741fc0cd42838b5a0a0c0cd5035875653e26f3cde70a7e15145e84ee38f7e0b1c77150318b52173a7d5cb2f167e0d545984f51a47a48dc2284f0d833e0502556c4af09422ab2784cb330a922cfa740c6290ead37a6024804d28c1379e5f0853917ad377631886649ad70dcc1804cf399e63d2c7a882311d0133ce6798e8d044e3a12679c229044a3d8a59acb351aea15146b64c13884a17ec26748ef8c0a329462b44058c0a1d5c0e2830684f314a48d741e180d201ac4fc416b8b8207842d18e2902ae09e40b587e90dda171c202918f1826033409380d30182127c2c2845f1bba23bc51c855f0842148c2928d6b0fc928e621f84451bcd23be3768ddd0a6e17042e3834d06e637a42af84210a46149486087e520da0e2c1d28141004e07144c5824f0b5a194c67988ef07aa280e1cd839d141123be5018a3b148228e425088ee99e7071444c889d101622f467985d314a212845234de9887e19dc6f3c50b0e3e1d543664ddd8a0a141c92d86292719364e2c995929ad70e2c17f814127a110160f08e2902d61fa42e384049873164c2c88d6a925f161422c94f70a091f662578d9283c307842e086ed1826127c2bd84610fd209e46ee8f09043a171c8aa845f231e05ac3ec834d08da379c0c9892f019a049c836826d1822094c206866f0ce618141658eeb074a3c341a683030e72367c2bd8193188637a461b8db50b5a4e640ae819b108e4024435900f11e2564c2e88b5b18720e6c12c95389e13034c0c990330392379a3ecc6ed0fd209e40f08c131bba171c2e0849f22aa118422f918f02d61efc7848de7003e17dc81e90870d9a1f6438f93990cee3ee2784c6ed0fd209e40f08c131bba170424f857b02d6064c0668f090796) (ReplayFast.packedGroup 6 0xbcc2e788f1200a33c4547415191de16b42e788f1200a4d8c0a8935286c703a461a42f38b5616b4551425181d2551a0a8c0e918f100a62e39441015a47641b1802903760f840a8825104aa51a4129857724261c7c0f091550ca238a40ab82f329fe142c21f855e85e71d4c179945d0c090546a2085c703760f8405691d906c600a438f81e122aa40f47148157246652a417f87390c461d4c1c882c7057641b467981511112157a0a8c6990a6e05ac20b855526424edc0a8892f0b4e173c479900f21d2320c6058cab2b823282414d07b0cfd0d8e0568029088a190ca2085c723b2078490985770ac2157c0dd945327da055c1f0845f014e4ad497d41e18b06162424f40ad83c202b4014931b10521bc446483e328aa49646798362919302b4414871503c24c6c1f1845108321b943748f5b11924b140ab8de89193325caf686292b6a18143a98412905302b498d83e303c248bc46494550052444c92c8cf30e3e0f8441483639e120d8a414c41708a2106441448c9838a072ca2c914c90531afc99082cb1dd656d414488290825078605694410052171c38b87190aee325c32181bb07c60f84464891d0316078248ed587052a079c33f41e1814e064ca4681e12a663baa464c5c7288202b401487170aee190c0dd83e107c61c6464b84190ce252340f08eeb04c656d4a9995eb12dd22262dd8d48897301c4212436399e62aaa135d0430ba1085e328860483c3072ca4740ad9d8605ac2e380ad03c21fcc37887170e2a0f842d181571c52442c775826b042e1164a72840728ae0bae0e281cb05fd085e10b944b0986440a135c45107f6100c20080e10046515a10bc5070a0a1d540ffc049081d07860f080ad1c52055c2d180292426141c2828755230e0124207871f08b207fca298db483ff00a40f094410b8e06ec0568e2902ae168c1f0816b1d86194c38c8643014e19fc83d948f223a0bfca5f87530476181415c87c308be1a5c135924d093e038421291ff0b4e584c038834307da3e1c0ff8593042e12bc7ba4217987a366c6d495c11aa507fe2e788f7115e07fc257843c83ff309c66f80e926850786a2085c7037602b471483e102d63b0c0148417082a10640ff871f03c2114488a8485014a4eac2ff87c3072e1e3416393a520da085c679912c842f0b541b141ff82ae1c6405384410cee57dc768903d291d02b617587150da23b0ca20816b015a07fc6218217186e2314a0583b9218d07fe22c85a52746121c8eb927303fd085e8649416815b3b0ca2085c7037611b41f082eb0dca1ba437887170e2a00a40b5841908a2126424984151bce52b410b85a5015a0ff47759456842f310c608821727f64c1425c42eb9d86222417548c597ee15245e048898052379c2dd9453123a10542308a4303d234e225cd2d927162ada1b0d45308490bae98d83cf129200a4761944102d61c0c1f0871f06c20bac12994691fce16eca29918f2c650bae38f8ec3214a43248ae94a905d50d8634c94ad08da15dc16a8427082a1064228862520be064c982815303d2104c9d58465154e094c12a906d05fa0c241b084b91ee90d86a5688c51192222440f8f6106c23bfc76991c31d152a9ea598aa6a0bf121482f49498052190c38c85771d8651042e381bb07c211b44a494a70ce6523c96d8411296e062c1818d39274616eca258fb8a96f475c17554a78c863b0c8bc90a50cfe029c0c582ea929311b43218577084e105420c86710cee52cc8cd8181291e529c4a4548f87220b2ca4754b3858e53eca53906903263c0c1a2540b985629fc2a184a117854c6ea2093fe9d87510476152c5992e502c18181e7263537a66f49283051e4fdc96254ad9f063a2c1188f60a957055c96254959bd21032a46c60504ca53b2a43c2f72bd14bee97d850a947317c421241598b0a15ec2834151a31e127c2c2857b08be11842228419087e28e438f815902a14ad681e92b49bb7376c4b25415a82a1742979d2f311e123462e788d10a3151fe22c94e4a8c316ac98f4aab9eea3e0c7458ef30872045455553fb831e308ca53531b8596515a7c9d06d28423f9a7c5c5ab075a0e6c8664f4f80b225421b1cf611d163d3c7c983631f154b3e2d583ad219948b62e9911988f20f62761c5c723b133c69b187d315260ebc54b4c97838a33c2014c49d005130fe976949f1c6a37ac61dc2291c4130061d690c691df302460093a9181900a601492cf0b8e23bc0b587f3263604241de8ca504c20adc9f38e291dd630ec145948698771c7c32294ec984f30ec61393a9187d24be2c98591192d23bea2092cf005205ac2e38ec3263638a408181090e3e1fcc1f08ca5125e446435e86b711de01dc22c841709364edc4b787c109e544669149119297e011c12a9478925f38a42d18157125e07848c395f70a0a4934263802700ee48b298dc02928824fec7144ec38b8e05ac0149441259e1c643f983e11d8611642d091d72c26028c2049461021255844b7931b1da1518624d94029d87171c0b580290e321fcc1f092cf28c255fc65281571c52029c76191190ea652fc30283912a3d51e61c882c729c551860149441291a38a2977d06d04a545360e281c9051923be2af93ed0f82107c4775139a5de29fa861c4c722993f3616590c28d1f10cc7e641e188a2445420187c30d1e3be2014c1e118c2510489c83e307c2))) (q (ReplayFast.packedGroup 6 0x15f40e28e3f1c72189c82545e58bca1c2c71a45e58c5e08743e187c11c5e1794a3486048bcb16242be8699090e17842f2803108d20fd445388a920ca2454499890b0d6238d431986690bce393473b8e590f56148c73545e78e861d142f385e10afa1efc2c387511a5e34a469087690a06155472c8e730f4e393a3cbc5270f2d447e3848e3a8f2f1f043df864f067e1e5a72cc7c10f7e193c3c642f785ee3882452c7c10f7e22926f8c7c10f7e582217bc00105ee37aa6f7cdef086a37c26adc42b1bdd229632685230f191ad6306843322e10bde17b901d1212447c31a88a5043a356c35a87fda6ea1ff43058e3c8ffb38c421c93a30cc91ad64528d5b05ee40744848863103a2174832911f043a396435a84390866394a35ace2f0c6a199402c803127be01fc2558e3085ef447c17b8615887238c217bc21d114a447c35a863500b2471c18481bf0f7e38bc3068d5b1c7a0bdc33393450f4a38fc9f48e3285ef183401883e712162444832881d27be45c430a807f09a2382c02582f702b604ac3fe80b5031637e26adc7c11ab51ad688f88a5043a1f0c2c487c10b0615f40e2862d0d6a412c71f93451c7a356e17c8d5a8d6b4dd49c58e310e12244440e890b122618b402c8635037e1f0c2c485830afa07148ad912704de460c03f8007005600b46fc8e0b27ea38e430486850d6a45ec232904b23e638fc3938e3ca307449c1379375022e37e49fa8e390c121a1435a8465082e42728adc2f7237e382a898c3e3222d447e45282451c6943462168e5e9c4f07143108e169c4700046f54e178f861f04b164e13a30645c26fac02b005a37d2703c64304a537f627b875692bb10cc8a849358a461e5a452c00104a6190c0e2800104a61884aea42fd8f7e17743f742438ef2393c713830b1c2d027e3e087bf2b950006000895d013e479c32693751ca9078627d8756813f0bf400084270082160c2c38067013e14d4881893503c1027e17e895d0002090c11c8067084e01041ca85890726161c0e29195012a049405780270256050488f8e2f07ce10ac7098e231c8a37f4703805f114a06fc019809f21a1447e316908e85fb0004213824304720e3c1c98063235a0d0c88f852505fa440c0f04e55a26239542158e5ca26310bc21a8e52a23f38cc000895d086a38c2865c79f0f56393a82ec061126925761238e348003091c71a90cb048608e410e80008f43049449440858f421e7c7244001a03a0e3c1c98e211c5a18d44528e112262242c83293a5068638fc186808500ba381400082fd888e14944ae40019c5a38fc3d08e33000238bc2218d508003000402091d520ba456c70584d11c7a0bf488f53a59c5a44c448590650f8616242c1857d038a479c719864d20964dd4313862b1c5e38c471c93651c7944c60e293a51c7e44c48f38e32a197090c11c8247043a071445189091c6a38847168635219638f431593a51c7e44c471991531c5e41a430684d107ee13ec01b8e0aa26318d48658e3d0f8644c43d58e2f0cd24564323940b9c764fee3848e30a74b18d43d086690cce183471793751c624e8e384938b8c9238ea9bac7c30f8207143168604a6cb1844269846907e13966306860b1cb14d4e3149014a533129c3528c8285e30bc494c53438c6a199a87ec63521f94cb623c959aa14b0eb42c990a4a6370ea41eb837b05494c1636d90c6a5b312cc07492d8a5ef0eac2d690cca5e70e8c3538c82846b1efc11a52d98b5a164c9fe52d78b5a320a962c3552b35428e22c90a2a1db1864876525585f2495295cc06322cd3c4606a848a85c70b8c78852b5875a16bc9ba8af89bb716ac6ed931ea52b16b42e890c528754a4603c8eae95e716142bd850295db4a4457684a115e54a4625784a91b1d48765ea8be70a862eea8ecc1270915470e45583f8a36b16aca0a51a98b42140a876d0ed07f12ba625684b315d145761c683e4a25b167c0c950158b36154c80a5115a76a1b143e191b4a19357141ec50a5873a50b492788f311fa403c4089071ab261e741ea44679282564a165c5450e8616643dc84bf0b524d0447888f3119a403c26d87c90f8a0df423388b2828f0b2ca188146a0870e7435392ff1ca13e1e386880d11ed3bfe1ad8ea09da7240c44e4ec3a18a174a758c3551d4344649654e3787724baa6f4c3992c6936a62d4853f0b9d366e98e874f2659354e1db924e9a9357842be94868c2f00d430b4d398c3a4a4215ec103057933d6168964c8def1bdcabf4cf1805e3cda671c2292529337e9d8921c99570ee4a0c4ca1994a4b5a641c59320e1314e0389364987b0eb495c4c3583d255841824c278806430c0134c119742150c5d24c0da87e4cda55bc5ab25e6173a555c52509712a9e1d683a9074e338a551d3a916e9290e2e180fb231d2526750842b1d6124be591853f163924762a491a891df0e8c3e440298b8e05ac3f981b3005123262d585ad181907be1ce954482a3187c67a40ad8b5616b42d48c52805351042e381bb00521b9437486f10e2e1c54056944102d6171c0a8845900ee53947ad915502ae13dc20391d91c6e0c1ca3281ee82a30f8c29b85c702a20b1c8aa8157223a232465f8753192e1812464c1571da2447465f82530ea644120a8c6d102a22bdc46441518da20f840a892f7211651a400d85eb1dd65154136415199e6094c49781509193) (q (ReplayFast.packedGroup 6 0xd641ec540f86f20f529f4c3ab05054f7e29f924ea79f0d7c1ec5327837a186401c9326987b1dac61e522d896648b29e0c58f0acd4ef61d685ab1e9f164c7a753a58966174a9d1c5b90fb91ff630687fca72b0f1c3f152d187764b429c5c36521594dd62d59314a6cb12cc982c3b726093e7e77d83131f3d4d161de9046a65b15149d4530981a60a3296cc5ab1b794b461b29264a52b1d0c47752858ed64a52936c59311dd456e1f18f3b1d1a08ac7b1504d87c6095210fd04d22b6087cafd5255a18a4d02920c0e9278148fe474853f25a1488e1548328a3b716ac2c983a3230720243e55171872a0004146515b9e96088c7b1514782b6064a0f0c1e105fd052e0a59362a2630eac72850ff87520f5a7c3cf870ba543ee1dc8ab6a1db4e549c950d180020e5414750cba06e06727cdc39d26b93d3e1ce85669e5f164c1ce92f695db164c1ce8ec695d32bb42538ae89db30d34b184e678796399a73bc35b0e8a1d8c233447988f20f5273ac16b2ae139c61b295fe9cd70f741cb489faabe0f921bfc0d320750ba61ad8745073a23a4174895906fe227a734c0d51c51399e37782ba9ca7409c9dd4e4da776409c99c4e4b8b4a03540c94e2781a640ca706c3ad1c1938961b292229c1b0e64b0096369c071fdc07742ed85860d443b782ec9c030e749844dffa81e4b82181c2c706ca0c0a6fdc3b7156d37de1d6924e9beb23cc6eed00f263936f625485d09b5b16dc2cf85de9b1f0ef487d4d5b8b6a177a697c3c72c1d240e48189569a5316f42c54c99807243b2135c5ad076209aa647d32d0ba530fe184878e956307040e187fa92a30ed496c493589b20fe2499c4390c1a00c41fa90ff00fd1ff684d842b1e5d0ca619491da8f2f01948b3407f80aa045421c807e8ed3183c332462f87461a9c2c987ca8c57188c89145e580720fda198d241000300047184229800a2ac204bc7a71c2a39aa042c085219639b2000c0010452110c694400192660714114862d042e388411493750c92447c000923f1bd6071431682170ca6179431585830afa1f0c2c4904b0ed20be404b862f126a0164198807f103a24443fe47699bd608a49ba8651126608a49ba862d126a1f0c2c485830afa07148258649223e38b4710805912a238fa366c5dd22611ac62e387ee8c57025c00081171ca50cc632982290c5a24d4000802d066248cc7cd8e0d12a2388c7254331845218b449a8001005637d4711862a812f0cc46f58001045248f434c839505220004114923d0886025c06b909c8bcf12a46de43318d32179c198462b9bfe37dc7018f4f1bf5179e11493751c4e192438f433192660cc403a869904524dd4329870b082e08a43168935000216242be8587213a49cc649848d2932495471191aa8bcb01d41ca838f187e5262198c229087e08a49398001247e4274a51923c8453389c71a81c50bca085c31586070002466c1148e270d9a01d47188d2f126a1c2c71784690d6241944858e3d0bce52641988e3f0c661e6433045e7991e4d1422888a51c7d17967178e31045224d43668e271c6a1c2c358906512164f3c71042299c7208a47188001246638bc2358df8845338bc7138e350d9a00c403a8e271c621da42288d2f126a00043df860d21be228c4569065203a207c4858229193217947388d5b0e0637722f2c60d04521b3449a85e71c4a18d402c9343238e0c243b685e51f35179e11486cd126a071410b862b1cea4d147cd87970bcd1da669789350002323c114ce270d9a071471a8e390452189c3b446cd9c4e363c71a8deb0d9a38e46adc7c30f820714313938b0c091b3671789350c6238c4384860d1b5a1b34330890b20ca426c03380011c0248cc6fc46cd9a5e1f040e28d5b1c9a1e943cf8e751cee39c4366864d264139363e185890b0615f40e28e671cd6189c3cc904b1cd936b6033804100023c8a6c7cd8f1bd638d4717804100023f1c0e28ed9042e18ac71e81c51db2085c31585870afa140c71884690e161a646978dad0e3e39347344dad9b5a134c7194dad800249643788dac9db338c4020893500021f0c3e081c51c761924302862b1c42019c31a8e3d1db23c8c7194ed9a6ca1e94832890b1db13f1e0338f23888e02626c7cdeb1c6234bc49a8fc70c561c1c36886990afa161c717871f1c7a11a46c784471e4638ca7e3ce310e0e1b4434c8d2f126a1f0c3e081c50c0a38bc38f8469082e363a791c5031c9b134c6d64e158f4a1eac72645e78bce3852366c7c30d993ba6090951c9ce31f0cb334e57876e164c9274e539bf248cc71c4e01a32e38026adc62b1ab5089e71082271c59193e3e087bf0c9e0cc43c74e4f8f3238f2711c04b24d937b61128fc69ab700043e092852bee1d5a697c0010b1215f42449233090d24d621389351bd634a60009146926b1854499ce271c691da610b8e208bcb1f043df864d12690bde8cd93bd1fcd000600082f70476179432893750ed224cc8688df2926710cc6ad47699bda395c21c8e528bcf015c4ae45e59c620bdc0e285e50c56085a2f2ce2305ee08ec10e81c50bca179c328821726ea181c71a870b0cca242c8328e2f0d6300c477445e79e460bdc0e282178f861f0410b45e59c460bdc11b823b00021f0c3e081c50c5e4dd42f285e71ce2189c30245e785ee08ec11b8e230c5e4dd400081c50bca18cc3e185890b06) (ReplayFast.packedGroup 6 0x4126807f013e06e412f41e18b2616ac8c141d78b2e366a0dcc09f00fe025c72081b90ca23f9c0398393071e2aac17b8523068a41b43298001072a0e3c2be8255057603f48ce8855012906e61c98fe70a460e3c3288aab068a41b437882fc812f027c03f81d703c2071c10b8629012e00041c98301048634940e382170c5206e20ebce330002386403f8e2d013e08b43d581e1038e085c30382431c821efc717803907ee075c429890b0cd21c0c248c7f1036e1fba1fbc09f048601fc0f081c7042e12447178fe71c820b5471e8039045a1eac28786070f7e1b3c26883f71152419446f890b0a9619a42e387030fdd124600083930e720b841808b7a84871d9404f41e1813e07842f2824286c3408417f9120812f025c70a8e4884bf089c599424380fe027c11386530002458c0f0c07f0002027c329824d044e078403180990086395459941e180fe027c1c7839306820004329824d044e160c3df85871be2021429a81e11952320464f87791cda10d473141e18f7e32541c78393068231fc2c185870a6a090c648409f9c6a01fc72087c30f82027c12f954903c20bf424880011c5a38640dc8deb1c6208ac1b04491a0f636321b0cc7b085a45e471741e180fe161c3e0825f2a9215f40f0861f0a0638cc71e8e31037238bc6f584d3086e348a12fc3931ee2078670b85fd105106e60008e2d1c320b8471e41af800238646fc82771c71027e71a857d290e027c0d782412572064a0d7ce41013e01fc0d78393071e49fa0d7c3950b12160c1c787bf035e1fbc38b82b70f42127a0d7c7c30f821efc0dc8019227a06bc0d8809b29661fc20dcc063013202540dc81af0fe205f433786732321027e720807f290e16242be8587013e177417e81e10ac21c5c38c848d2412142c3218067233a04941b0409f80fe16242c1838f0726097c04f83410482496404d93310d01097e2c185870a6a459211ec0011c3101fe00086cd00fe183c70c407f9452390411e86130d6a185c3668c3b0ed2388402c8309000201fc12f8911103a37c493d8e1c84bf18d4a05866480ff1b3411e86130c2e28a461d87691c4224d400087bf00fe242c9a1876d04bd01fe33384910d9a08f47108635037e214c03f917a8ccf185c4d74491847a185c3668a2918761da43df87670ee6369a03fce41047a184c35a86170d9a28a461d87691c4224d400087bf00fe097e1278c9480ff18d400087b70eda199c4848911203a207424886dd04be398470d8de5005e075c47c807f073e338a3b4ce410c2608f435a8e3b14521b3430b80010ed208f4710476980b2386431891c7203a24249fd8768945337ac49ac6cd0c2e3904309823d0d6a24d40008e211c62386471d8e05223e183c111829d00ba43f249ac12500c200047108e311c3218d488f82230ed202544858043007a4194717909b1bf11b363098e348c2f184c71a86170d9a1d9671884351c651b36718842b114a38bc71f86631c9d185e11e86130c2e3902331c7c10c5237f230bc6b5000238847188e190c6a088c88f8439086a10ac30786631bd638cc717890b121222948a98853203a38fc71e8617229e382c708852523751ad671a8e310d6a10d436646b59c6a1ad45de46cd8d9a38ca35ac0011c32388411186350f860e543e0838f0f7e127432482b51c0a1c0402e87030d9a1da471989090f3e407471f8c3f238d193e0d4817c8bcb37bc21c843b1cb908f63098e410bca38d436687c10f864414303849d1c6238cc7028765086a000470c821d047a37ac017807f103a24449e4864f1c7d179630985e5281638d22f2ce410c26000470c81bd1c7638d4318860f1c6224d40e382170eca087411e87691bd6242c42985e5005e075c71786290c4a38f471c871f0d0a368c52291608bcb000470c87691216214c832860f0072413c2348e390d6a075c31184d11c7a4dcc2f28da48ecb01cc7f385830b0e44dc8b98764926b24d471a8e31085638ba49ace351c6210e421a8deb1c661e5e021823d1f8d1d9636685348c2739043e187c10c26071c322823f0c9e181434093d52296181c30f8717000238c470c8e3b1c7238bc71e8e3f037a00e4342846907ce18dc39388e51156585449a842d1c161e5c6f546139c821f0c1ca838f0f7e184c321849d0e2e0ad438046138c8616242be85870d9a184c8bc93d52296140c2438e331c6238e47178e3d08d210a42698d8a8c271b343df94a70492087400087bf1c6638847188e191c7637ac71c863900b210dc01786850c261c1c9318e0500da3ee42879101235a38fc8d1876514521e6c3b68e3d1492187470b4a29948e52cc6d04765837e471c5148d551aa221743b2917aa34709246f58059043a1f041848367238e55244308e3d11ce468a880c0011c3200bc02c85830b0e14d404f830922020202a59c6731c2d52a60008e211c3208846f554a78e32523e1f187f08bcb00e483288530bca1d3c0eb548780ce46520f0c0010f820e4c30e81e12a9151a601f90e4a8cb17c43c6545d8b6e1bfc860907928a21e1c3c48109084951660c985050a0e0124314847d081d38263768e08a8973f8c8058a14a88312cc866541987825502a0bc6cb0c4a1222944c1cf04f942160629288819b03348424b2d96622cfc1ad8b2ca2772cd45d44dbb8c4e4f2a6d8c0172275359e6b38dbb1a5636c47068db6a82b)))) (q (q (ReplayFast.packedGroup 6 0x1a644e3876d0ca627044eb87e70e4913ae4ce84eb13bb17dc30181cb038a573a275c537128e267408780850032072c0e2802309d606ec00285a31c520c14070873913ba36d403f85bf0986461428249dd8a6e0fecafb903d13a60e944d6c593046513ae4ce81cb038a0c142cd85370bee006427589ad0986141420789bb80fe4fb24d6c9bb139a15044d644eb933a0c3439c859b0a6e251c087834d0c0217dc00c8023132627741cd857f0b0a161c275903d074a50dc44a8897201e38a407081ad0bbe539434c86c70f8e1f9c63c89f493bb071c0e293b90a09276e3df83cd207926763a4830d010a0dba4ccc7bf27d91d263a48947810a26a23a4c30d06ce27343a4894703920f140e59108928f0c341b389cd0e9202144a381ad0fe5251e2fb86030eb22fec7d04749928e264c042810f0bee180c3ac899903760064011899d0316038481e85871c8238f42ee91ab0e9126764ce83ab038a274c3a28a1f205126660e481cb13ba27d43a28e3d072d251e1a683a5078e0f0c4ed9437112a40244c589d7142a2662186c30d20f634fc22489ac8c9f251c1ea430da0f6109c69f8653010a26a44e68993073645944fb89c10a92193c18687631436268c1aa92c5128f251c3d94a1b8ec6071c0e583410f120e944eb903928c1193e83d8019003e109c04a864f0a66286a327c01f004a193a50dc15d038e072c0bc834313160e94602900093ef41ec00c801f036a0252186c1c7068e0c344d143bf8b5a0e8c94c4085810a0f044eb8603010a0f041dd85fd0f1e286c4fb83bd077e0dac4c78a570eda273252bc1c71eaa07dc4cc43bf8c0602141e083bb0bfa1e3c50d83bf038e295c186ca5906160c3478e430b862e0c2c7a54a599ed60c2c7924a57803e41fa50dc0850776268a4fbc085077e262c4fb80850782275a4fbc085143602141dd8a5713460e944ce87bb030e27da52bc5b3010a0e940e3895f108e067407183a50fa60f844fd4a27939a4abc4e04a1b877a26624fdc6d11f3d27de1618de3132513ee5138a1a88db15648d04085810a2fec04285f70c0640f43ac8e3c810b072c0e2808506d611b2042c9f7010a40f44fd84fa93fb1db451a49fba07a17f42fb867f038e1124a5444fb86ca295c4fd4085a07a294427d89f706ca02124fbc1cb038a11b617f815708d913ee1b58d3e810b27ec3df89fd0bfa180c0e581c50f1e27dc3b68a571ce60c0417f846d09f6021252bc9f70c061efc2fe878f13fa1db41f18e7894a3071c0e28e351c32088c7104a318fa61c1c2e84a278e8a2942512ca350d4e28c250fcecd04ee3d023a4ca1f14da289c3a48a58943f295c50f8743144908867a08f5304423a4a648c1c51e8932067998e8504423d2a52bc7450e9e295a63fc6c5192d31ee1a783d898f30d845374c738d321da2635c07f214531a60c590d498cf0d347804c658b36356a631d0e5068d30fe2c98da8987716cc5224bfb939a26743a289d2941740d41ec448f89fe123a4ffc7892361276e1e383c50786282c4ed89ff01d243224e3c9c70d4e274a18dc34f06352cce3c2866695570f0c13082bb072e0b3416786dd018e03640134aa58dde1f920d7c2012159051e55583bd035e40ac81e8261154a0a3c0f38047028d2a9655580df154a2aac14583070c462fec1de81af04c2550c362868b16652fee55583bd04c23bac0d7903d2a864f9c9ed8b3381b23282555c1af205a0ef4815826120660a340f28aab2ac2040c10c4aab84c20a341de81af2076189c775903d2862444c0359344954b09840d783bd0316546c1cb4589a2b6162411694848b1339fc1188f32835f0e4c1ca800105fe565c0db839300020bfc0c5839300020bfc0a9839300020bfc0a6839300020c043e081af1c521d5a2bec2bb194a540a0d7c3bd03660e4c0008301072a16242be85f70c523dc43aa8623035e123c0d58aa52bde009c08180ae954b00041ca87bf293209545528c6918d6318c6328c6717f616ac25493412c8a23c2524c53b2bbd291e9ec819a948b0eaca94825094530654a3549358a7a12bc2e949098b2212a497b48f98b220eac357876890ab4c74830934090a7187483448298dfe444a404c5a907ed1ede26581710a691e863c2877f0c091e362d682508ed30e7497f83d68ecb16ac2c7880926391b7613082b5207636ec14646cd84c2031c081935e8d6b16e43f583c10fc1199e2de87dc8c2f1d141ad84668c2b1be43798604805f00bc1108059203e471a185c30f06163d52186cf25061a3c62309c0a3008a405a090c06102424672307c68b0c9218122c1c39d23650fde2c785ce86c316cc12f42f787fe036c244425f8772402480293dd0fa6038c36894508487170422f86f3093d089e3c98ee30f1906e63f780ee813f010c0338443084a43d49f6840e812f18cc30590f080ff025c121807f013e06e43298001049a495c30a8dea812f06e404b809f0ca601fc7208001072a0e3c12682b504be089c71087c11c0a0a7471d85232389089e3b1807f013e06e411380970a6e390400087bf072631e463b8c7505ee0d841808c6d0e8a0fda17bc07f013e06e41138c770f7e31e43b18243012e14dc72082f70f4e0fde17e85dd18e50bf62c985ab249e173c1bb939685ef390c2158e4484bf0e3c0008653049a089c1c983431c4238b48a48e3e848706e404f865300fe) (q (ReplayFast.packedGroup 6 0xf7e1118085004a08740e483dd06ea0bac0da8ee30fe50bae04283dd05d502160e38025038a087c11185fd043a17dc33d8719039227341ef835f010a26a21efc019003e009410e8c810126043c0e381c5043e17f42fb867f089e109c111867b0e2e1c647998f651ebe3d9c3358f5c810b0a3c042430d838a07241478019004638a418680e087bb088c012821d0bfa02141ee8c9727aa29421eec22307be40f2186d4af0b0a05d2175c025043a0dca111c025038e0714af18223043a17f42fb8e14825b00d409641a187324b3a012c1c50392263c186828d192e4c241758601004a1c6469f83e30376276c3f94025931e0c340e281c9051a037c98482eb0bfa071c301802513b639047ab903d078a06843c78f271f460c5c7c08a2f12e612a45154025838a07244c7830d26120bac2fe81c7003e009430181bb192a1cf4720817d0f1e40f47938fa307ba0c2c4d142eb836e26a41758987131e0c344f38c970d321f744e984fb204e275a27dd55121d6166427d42eb931e0c340e481cb038a0a3c34c82eb069a0d9c62b83050e7206b463f8a5907b2262c44a8897200a403c87589fc94b329644c74c7f931e261c175836b0fbb1f9c3ee4c57931e0c340e4939e85d7263c0e4830d2066062c1754987931e0c34300898694b30dac4d446018c0217dc06f8c7e930f263c8a6830c8fbb16e44c7830d039207140da859f192e0a342ef818b14b227d42dc85fd0bee071c0e4860303960714125824f06de1c4c18287dd0eae154c1134963876e258a4c1c4e90ab925ee4c189870e8625ea537c16b282129064088af894774e4c8768feb08663aba50bc0d52a2128463578a0f8b321da2501c5ad1d75275e57c89d693eb1efc1e3903c93cf037c3608e728e93166c2ac85de8bb3180c2fb86010bfa315c2cf87e70bb21d245078a1728f6463c50847498e9229044fa8a6f140630ea3a4d36b14761d249b5944b23ae279a51dd18f14753c9625492ce9e3b1bb4ab74f198b5a2912780c7450465398e80290090b66398c0cd4ebb89664bca73dc5390acd39e695d8e369ce707240e282929cdb164c3b44e63a60e50ea730c4c30aa614d2640c1c7038a320272ec20302120ae272ac33b2155394e16a93f49c9f0b349b44e15889219fa42cc0731c2919ae23496150e0e19aa280c50110b13936287918a92634fb47f34915922a24c2096c12d21cd392626290a29c8b1abc84949418b261d144a088e89c8716e42cd867f0cf615643f385de9c2700c47094e3f806210c49494e3d802e004c0c14e3b825a0c3c0b64e39874637443e54e2f87864ec413082b5041638bc5554e3384c24a745854e2f84c238b600093089c43429ca194e1f86b611e270ec5370a0d301e1e38c06994b0f0c6524e1b875e534a143c001050d0bde2d282f693ef0ec44fb4e198002497270ac001248511b62cd846c8f6f16fc3db4aa587962a92708c3bb2715382e30e91229abf0e346af4217838e085a702c6bb291537f60008e1e84e309dc1384df9843a57f2188c3af062137c61c594d6994b329475d4d7f9afe52926f7c3cb2b5137961d495649bc741d4a4a4dbba8ae52326d3c38b28f11f361cf87cc9b4b0f1cb2c4c598c3631626d1c3a328b5368605c93a09b370004a4f4d8d878e55aa6afc3952a11356e2de87a10fc135561678736992712bc2598c929aa316ec73e4d25a596431471b4d238b262d02671c2611abd11e623c85ce993f0eac9434c958392072c3df83c1072d32460f7889698f30f2c1cb4a25944a4eea111c1c719223d5c1118f9498cb17f42fb867a980b16ac96a4bfb87325102536c0290009299e1cd8a4494c70bec1b74a598032007c223809494af19643274a5381d2282a526c49d293929266e88d9293fb29bc4fe943a835f0d9c0d749fd93fa29b251bd1af146b105403f49478b72251a516c7e72821289e2dc9380944b2254804900513c1287e48c86e094370d3c503c39d29121f22233c5970e8614ec23349ef8b2626761ce835b1ca623a24a3c7e7283d1d662c98d9309d741846d4430d861a13ac2fb86030eb10c3604289a9133a0c3427582fb1c960d9c0da81a90e720d3400c801f004a008c501894713de281c5338e4d1499251e4a383d5112e403c6c989d293ef059c52449e1a7ba4ccc9b149c786c22252275c9c709d527069c687f8936b15141fb4969a01e4db24a3c3ab074e2782275c94709d60c341a6896913260e6c4c589cd07564eec44b900f036a27044e98593184a564c4da89f717f528262a98c649403164c2e749f7839607140ab830493bb0a747a649c78352267627589688e93475c52944eb861a1d244ce894709d6271c0ab834d139a27744da83a7184a274a4eeca2d13c20eac6128a34938f06b408780850376276c1a683d9112a40144d18a2713ad1ed620a84ce89d70c341a689470e92271c51a8a091cf62264405899d14da2774275810f010a071c00c801f039607140118e29060a038439c87b10f6a1dbc3b6865314c629bc12784c313b602540ba85590375271e4e68947073a13ac4ce8749061a0d340e581c5138e28041ec8895112e2264802900f10160c1439c95930f8e1ed42c98699144a194c00281ad0e3e1c944f086d10fce4d8c51b49c7928e0e74186834d133a13ac0e581c5258a225c44c900f1016264c18287392b261f1c3d887b50b26) (ReplayFast.packedGroup 6 0xfac1f488b3112a25349dd87a92b252016071900c8807100c20a89bc8f630f9c1f587430b2e43e4a04427593560eac4ea839d0b6a09d426187b113b21efc3f389c907ae225c807935d27da26ca3d8c9d51356511c44a8af88d6b1ee41f583e90d2b29042ba466b938e2be2201c403139d198e0b3851911b2213ca3845178ede0ec40b3809c880716c44ea84030b3226cc0db81b5135625ac1ce8a451336145c4ec8d610c33038c2f9c6ff28a1145e61a88d71c6d100e0c385b10f720fac1f4888f1162225c46989570a2e1d8c3b589d90d6a26ac172c39d075641c213ac1870a6e155c2ac89bd139e26dc2d889d50b2e0f9c1f583e90f721d0c95b88b48453062cac1815a84231704ac741d983be19cc12a4047861a069a01ac2e5035a1a54002859304520b1c0ab81ab09a20b540238ee328ee1fcc000807f1bfa383c1828427006a1ce41088e6f0cc6155472d93a70c324fbc2e788ad11e6201480788ef03b108460ab804728ee01fc1e285372bee100c17c8db90ead011e0d68695000a08a41728ac71c5206ac0ab85a3058e095c0238739050a0d343358537042209d40bc8a4905de58345d142758b46055c7148ac7008e02941e282f92866012491382750a0908462d181571c522b1c02382c70ea61d540528395078a0364af894c121860094108864d06950a1671481571da20a1417f4047814a0f141638305008e0a1491e8757195a142c86185f30afe00941368105034d19ae17281ad0d2a00142c983c5058e1ce43aa87530f6224fc4a2900f117a23bc2e78d5b15c2557433547b18ea61d5439c82e5035a1a540028593045206ac714890715c223bc4ab88bd0b9e16a46ad8c5b0ec61e243d88d749ab706b434a80050b5608a482b4c5ba93a18048854ae1845206ac5a549078ea61d5439c8e29014a0e540d68695000a08a417281ab078a0b1c06c95f12982430c012821106961d8c3c382fd0f62361a34ac229035206ac53e422985ca06b40d48ac70d2a08a40ab8e291a460e740d583c5120e1ce43aa940704662d0c1d485c5165653645529424920f02c4163930f060a0d340e68d9b050a0f6412b958116511a561728e29035206b40ab890706be0f6444b889d201e22f41e282c70d2a2a1c2c98d931b521ce4542930f060a16fca1084c30002366c02380a32cba0a140704695878a0b1c34a8004920f0b940d68e2902ae0b1c5f4890707b22be47f1834d17ee2dc465f8d8d29b2494a483c3c5058e225c80786959b261ce498783051b36011c052875705f10b9671483c505ca241c7148157158e0b1c62d834d160206b40d4869505ca2b8405883c507b2226c4178dbb1ab6046c2548da51799356e07181152842356a6ddc11901c6482a6d2c07705f12c060d48a8c920f036417c4695800a2c02172c3c5033e38a46dc8757058e055c02383050eaa1d4c34a916d05ca009a34ac2c702ae38a46dc8757008e0c1406c81a3035606b42d18da5244e09b434a8275120d36e671481ab035a02946d2cee323e251da6c6cac71c520b1c76894bf018e1d5a524c0771491356e5f18ea117e92b860d58bae958f38a40ab82c706ce4b6c17f800128ee029469f875721852926064875685f3430c27d42758e7238a40d481ab035a055c16384c3098e139c69f8c5b069a0be413a800515c229245fa8005158e14fc5f14ae1975a0014563853f174d2b1e00289c11f1909d65438edf1f0a2b1c79c8abb15c22b9413a85a90b264e5c2e74d3f858e0d9c96d865d00492b1e54685931b2608cc4ab83a9117a2b1c6d48ac8995b0b1c987830506ce4a2a64bc261059a0a3c81d804700491f663ec8db8920324045964c95884600924e6d3ed08b2170c08594330b1605bc26389cd2c4d3206a37958698ff0ebc0fb829e98cb166496c4c5787d20fac4474c358aca158c3b58516984f0d541a88b7895572e1c1a78bac94b301b47dc486790ce34ec6e3874f1bbd29462c992c7255d008e01c802294630eb41ce90a50b260f543d187a925765182517c59125b128ae05c82592a9a368a507c5931b6a173a4fec2c3266927d61c5903e93cf227445e8895200a0eb42d58593146239b24edc0f90571275e3bc8df693a71a9450740198032356a4e6c0191c41184e00c86128c2b006430a47a180321e82307c0190c1d26a600c8aaa819b006406649a3803242124c9c019202d263e00c8e16931700646134987803230d24bdc0191b7525ce00c8dc89113006465641e9803207a23eec01920951d5e00c90a68cd700646d246058032598a301c0192861180600c94928bfb0064afc45f7803222222ecc01928ad13ee00c8eb888ff00646c643df803246f21eec0192a290c3600c950285d7006423f422380324c8a0e5c0192641072600c93da838f00649d741c580324eda067c01920f9021600c80ce80bf00648ac402780321812012c019004d008e9f786192491007e02f916880330214012821d07ba088c0e281c70032007c1ef809325da0dd42fe85f70cfe4f5430181cb09f6008c0c58305061a1d5a011c019003e009410e83df012618042fe8223010a07140e392ed27aa07241ee8375051e319438b94a905d617dc3018023035a3be471483c30eae264c11085d912f518060428025043a0f740e38019003e0f7c049837529520bac0e49477037513ee04283dd04460bac2ee89f50fe5))) (q (ReplayFast.packedGroup 6 0x2e0e384fa800f001c00589c288e329348ab43eba732514a1c1c0c901b600921becaf30911002e00589d4828b1a9c71c400b86fa002c1c189d9131a06ac0d489ab12d6051429f89ce828b05144db8545139d05164de839d0f7e164c9f689b311a62724a08816b1b2e273c4cf8145134a0fa63a28a068707164c3dc83eb07d2061c2d688b3112a160c2d687b90b26061c1f483eb116623c40ca80070ba20e0c0dd896b09662764afa89c8870706cc4d5437d8706002c23889bd035206ac29c853d06fa25ac4d589b7135e12a41d685a313660fec22c84870d3239b2238c00b08e214640c3898c8a3316ac2c987b907d60fa4447895f131a0ee42ba4471937a0e0e2d585930f720fac1f4837d070625ac0d481b3131a1a544d54383895e10544d7437d8b56164c3dc83eb07d2174447888fd116620440c3898d03562be44d5400b801625b44ea859307d60fa43dd85ab24420df4457898d03560e0c4d5400fa7da11643e0807f295e106c0e2400b8016003c4ea414586b6267a007c007001e29745308145147a146446a4145800e297428c893b14ca001c52e851913da0f34468897d14be39d4511400f93b225b428c87bf12da164c0078145079a06a44c288d712ea16549f6897908e226041088e750bd105162c989f311ae27941ce814513e2365c4f18355074e4b1450393b311321d1434c880b0f66277a0a2c9f313ca1ec44f587bf08e24fb44f4400f828a003c4c64145939e25b44be8145069a0d544d28789078e2624932899e931305e44c641458f621efc2c9922d1312225c44c889d201e202c45e95510ba61a64254899b0f6605149f68a4e8f672654376816b0ec61c6c32987b2933728849f68a1c932b1bb4837949d02d6277a4c4c39d079e16f496283d5074a26243c48a331cea28624c4c00712ff1f843f286ed0ff125f62c9835b1ba223a24b8caa50ff125b600389c288e3129c238493b93da06a44bf48d18a3227b49d288f311fa403c408862f1fc62814a788a12915f0fac1f481870b5a48823bdc4cb02e2053490145198b5a14622f6c39d258917a673b89708707164c3dc83eb07d248841c185668a33061c1f483eb0f72164c44788f314010e160ab81699c9606ea005c0071386002c2c989d4801f06ac4d5400b800e270c1f5800b1a16416c47a90308017275400589a5000e270c2d483eb12da14640b3830f131a06ac1c289aa801722bc3dc8007138616a41f583e9061223444be87b9000e270c2f6800f00160fac2f483e9032a05a40d588410b9e48844d5893b11e60df41c2877b201e1e743e4496d800e25b44e148d1800e23444e148af915e273a4bec98d030e48821c2c593073a0e12275c59309d623a24bbc97721450e161f583e908f20e0c1c2922092ef131c1ee48d187d616a4468496da0b623d42e74945892e46241ee490780864c3246cc067147243d246bc1ab036625b2003c1b7000d22be457838311ad23560d589ec915f1eec1f583e90b5e1dac46a483d88420252003c007135510f622d802684bf1a64058903a800f097c4d781ad000e26321f3c5b51cc1001e00389b307ce20f43f383ab18c22654728843d112920f61f384590b3a16dc12f941f107a01fc2c58e49098e139484a8ee501b6032464a81c4907b20f42db941f08b2167412f807f24e120f612f85b70aba507a2f9c4590b3a32dc78e942b21de42548f0841087cf0f9c4e4443d86c227621f3c007136617cc12f89cf00fe19641d583e70962236444d88af087a151c41e93ed136d23661eb839d13a9198e2d88662916b165c3b445758aea1bf6289943a8c2f11642ce85b72866042ca2886fd097214ac03f858a800f241c4e488b50fce001c5048616800f22d4003825f11971f9c2dc86ed20de506c3269384916b06b44ec89d5116a16cc4c648b58b3226343dd83eb07d21a560c38694907b26f42a089ce8c2f20f44db825f135e151c4e744dd8e8a0ea47004007800e27644e789d508ca22d446584dd035a06d42dc87e726ee167c29b825f07ce166437693a30fc61d8c1e38617298a326c4a2864d0fba1e4c24a92130e563bf4285815711b1251627c840f009244b246cc971141a03a44ef48cb916a097c2ae48b58a6e154c41ec9cf136e1ec44ea4595930a25f43d8898889bb241c4e4440b881a102c0098a38828b29a452a87b114d5001e45a85b3030e0eb43dd853707ce0fac1f489450b2a22cc62b8575112a232c4af943b136e137429b800f0016001c46c89cf0a1e590c3b68145107a05b22cac5950b32296a4a2c5370aa6236646c89ce927f010c9f14907920e2754238c3e707d211c2483c25f036a128c255897688e30e742cc847091b30eb44de88d787d616bc3b594b125d5234e1f383e9095611c6352847126b9097e0d6825e916b06b44c6484f8e721f2c35ac699269d097e12f898c8bab175401345f3836a25aa2bac18707d60fa42ba884f0335100e0ab901484eb0e749dd425f93aa234c1e788d7136e097c2d889bd04ea11b212fc9d50806234c1d5839d04be54a446983ab073a067407189cf116a16644d981b512d629142f9899a84bf27544ec88d3030e1ad457c8599112a097c4d948d78f72061c1f583e90b2e235c459894d2812273a46bc3ab0b6616c44ec89bd139e5024612895906aa20444d289ff1fc6266a469c1b7135522d61ce87b9030e) (q (ReplayFast.packedGroup 6 0x109209dc13b056917f622c90dd0bf929967028026857b0af40124a6181b2009252fc0530ffd22fe30a940282eb131c0ba4871873612cc2c880b90d522984a22856d08ee22fc408887114bd29861cd88f311fa21ac4088a5f94ba0e047284a5d81721aa413f4a5b8e62473252acde70d47156c7c6465d86ce076c1638ee31b3a1974ada93f68caf195c3518710949f0cdc3998d7a949b16cc5334a4989524952520d5ad12c128f63c6900911e216b42c88dbc947317d48fd4a338b161cd42674a23a0162be2447c7bf0b8a39244474a218fd24dda50ec7bf08b246c42e093570b1527c61e58e7493d3164c2e89061266d278e1d18988902716b4409878c8c9f193c5f149d9827242824eac6f10e42271e4f487228d571aa46f2464f950a07b44f8864f178a1aac5f281ad0cd62c72355ca850c9e2f141ce86ab138e2c741d583d7112a225c804900f0dfe27644f18b52938f193c1398bc48d571efc542864f178a16741ce8b6b075206b458e8a450ac6271c4ea8b5320862f7a327c1ad163a0eac4dc864f16d6274c5ef8a2717ca1a762d983ab13a616641ce876904660f5c355869d112a401498f93630c6e2866393891a8c9f06b458e83ab0b320e74522944b0ed2169c5f286990d4a167c5ef86ed0fce41bc38d954f0bbe1d8c32983c717c214dc5ca83550c9d284e71482c7072e02c412b890493c7289c2dc87bf0b3a0e7422c86ff093e162ca2e80e305ee270c4f18dd5257e36fa4f1c39d0d4e278caa892bf0ac64034622491b8dc2246c45b4a0f8f8242c24ecc1ad299e3d6c366945102121a6407180cf2aa2158c2cb819d18890bc6130947c8527037ca67839705e20a4a4eac9d513b126564ca8410938f3f8c44b900f08b216dc2ce839d1eb6162c34c89c72aa2158c2cb8a451889001e00393268fff001c3ff45ef800e17ba401c007100500460038010801b001c00648b7800e22da472c00711c92836003917a9003001c4004a0587a2386c44a49f3873a03a49c143a5873a166435292d30ed21b441d287e293e32e9c0db81ec93db139485149eba89a4c3484a49e98c36517c1309113268a1ae411f8645299a009c3e0832893cf1b6c49cc6a5095624e4386837b06ee40624f2c2591b45278e6638dc10746526a4efd03727b9276622c85b70f7e162c22c89470fce17cca1584e52129275622c85b70f7e251c3f3906f1e3a162c2ac873119b6133a4e7c3c713931f9cab849c781be533c27690949387484c26383de937b1ce43e249b781d2046c415882d201222e495e825083db07b45ee49a58d82037ca9141ed934a07b45428be3174e26dc5ef89c316d6558cad089bc938726dc5ef859307523f8c1198895200a270c5f285ab277a1f443cd8be09387164c1e68e7517c23c045c049b792da2f944db8b6b29e209cc4decb5328f62f124dbc593075239b482186990d4a2d4c7ad8bc4936709841e487bf0b8a2a943779513072e411c39983370f2515f61e289b323250b2613083c927ce3bacaee81c9057615f40a695430592161c78649b38eae57c44d7c46126cd11ce05883ed08e526b606f920e93571164634859482b30fec2af8158844f3bac11349a5835607b248ac3a1253107b60f681ba8ea3463448a8750909f213c3e448ff800e0e8c1dc85930ba2431c47888f3200a403ca1d88ef0f961c9c31b86110d3e23fa4cfc0e31e3925ae1ce8f1883db2f7454281ed133e2f8c58e85ad0b2625ac5ef8b3909663aec2e88b5311ee09844068be125ce1a64352947d178925ae2d6859317be2f842598ebb0ba22d4c479900f11d225ac5c04199840234bc0718198933f07b45428be3163a2dac4a88bde83db07b4afa8be483db07b45ee46b58de24d120f6c1ed150a16ac4cf86b504c20ef45f18593163a591447885d109662f7a35ac6b50b2626945b595bf17bd269660e93651899267e0f68a85133e09841de8ce313562c74b2288f1134926ae67183bd04c231446d9964511e228ba4cfc1ed150a267c58e8b6b142a40244788c61134b31945e2499f950a31446828a15201223c45178c611b65227e0ed90330316227a0f6c1ed17b91ad66288d052b7e375a0f6ca85133e0ef45f08be3163a2d4c1d186b520124014b22831513c20e445ca820119d20f8c0f646b58b562f841d1898917a2164c478894d145e283c2e7926d0f961ad45e241ed96722d4c71283e517021d140e78fa103da3d1235ac5370d69267e5b58a85076e267c5f08be3163a164c50a80e9277e211c964879b201e49b24cfccc905de490460a499b8396325a4cac017099d2636771836505d6079ca824183875a400c98a413b8276060a4c4d2bf20c226d24c2c3a92199060e037818293032254478894d07aa28043d48d928d6b1ce435a4215858e0d9c10a497f873a4ac41ed92c492fb09841e1902d2b0a3bac4bcd0d1041a072a4bad6451129252e00385b307720e641eb8895200a1f4c3e88637135a39b44f387410e9a252a0bac14f02e925b64f38af892d70dac0a3493b908e257ca1d94490ec6057496848d7898e589a46ac3c70f1217a2469c53707d52346338872490eb130c43a47e5878e1e043f248af8f122a92447c407081218544bb918e8f671e6c3e447b18756309234ac7f901dd17a62e0897e8b2b168c22c817507f6131c244858388320e0a2bac0d3032514662df81c7034d) (ReplayFast.packedGroup 6 0xf342e385e90efe39d43fc90d90c2a079c3bd800b15a605e49168b99074e0a5434c93b317e105e61e685bd0e8e1e24a10865d02f240bc69342938d760a4a569c051079a171c5698d150bd21e2468d8d1d95562e3268dc3cd0bd21e241b786cf22aa3eea68acd151a3636143a78d6e9a2b35c468e87431a292b4e02883cd0b8e2b4c73a87f921b21b4468f85d311ee20345d78ba31a7e2eaa005c0c701b2002a69fc6a50e19347e25984a91ad131a61e686b90d7e1e8400c871529392b4e3bd8051079a037c54ec07718d213ea0f2c76d151506361d688f12aa623f2028c41500a2171c0c681e515a644e457b8a9c95cf2b447fc4ad78af24942569d42103752a7654785ab0b9e23f44088a8b27522b5c5188adc95331a5c013405180a228de26185a3146d01462e387f3031a2bf420a8561153a06340f28af701c62bf454c85c7082a15840cf806d0ef62984569801502a60142569caf701c62bf41ee8a98953b1b3c5478ad31ff12a6617985cf11e223cc804900f15321ebc9ee8ae695332a7454c8a9f28122a8257ecd1f15052b4e5688b0715a61d9457e4aab984e2aaa693c2c7069507962e381e503751aee36186bb004d3196632802483cb16fca6780df0b4a105403f81e49a3f15145454aff8b26163c57f4d138a3a46ba2f5c78b0f0617aa42ac0df0b4a079622c8682831b171c0dd85bf031a1dec0f280df299e01dc6348855034e0e348a28d4090ab06340f280770b8e06ec3bd83dc8d071224a00848c83cb171c0dd818d0ef60794109c0c701b2344a0f2c8551a3e171c0dd818d0ef635146a383dd02024554028c1e5032615e43bd85bf0a6a105420f8d2700a2026c69f82130d05351e2df9421034e0e2c1c6935f22aa1a0e0c985790a6a1084341897303ca0c1226fc74309bd35162e381bb031a1dec0a983dd0b8e06ec2df8855031a069c1c6935f1a8310840f44d27a73a378a68cc0012b75215629285c70fe6347c42a8ce71f1921562e387f31a3e21542378f8c90ab06342e381bb0ef6067c4f38855032615ec69381e51a3e05e41d695dd1b3a0d341b98d350d324ecc68c48558b8e06340dd819f10a9349e0bb81c71fee02ba42ac15310a9279e06389e69a3f171c0dd818d0ef6138c71480c71a2710840124cc5882a15820c6c18d299e037c2d285c719ca06ea647cb9f069e2e2a553c0df198906360c685c7037606546479433154e41645fb8bf917162f6c5ba835b07523092553cc8f2866130c2d184e31a1e14dc2aa807f1a0e49342e9846111e623f480788111a262a9ca10810707ba033c8fe4d139a3e361c9b68d889a1f168c2618415084201fc9268461019e5162647c179033e21542718195191e416242ac17702e22152683c4af0952365260ac5790996451a553caa717ee37a45c540478792011a0c6c5c7037616fc0c685a501be533c22c8c1499cb11642df8c15982a132c51a858a982b3054662d3ed241e01fa64ac407235131a60bb819f038e31967fb9144935f164c2c88bcc831b063427185c7037631940b889ae98cb063427185a30986171c0dd85bf18ca069c1c5838f0b1611842108025019e0502632c18d09c6168c26185c70376040408383dd019e05041c991ae831b310c0c649e781b2071a3dbcae91f010db62578d64834b0984683418d8b8e06ec0c6846f06da05e40d28375286631a46a9876324b20d1a0d2c36d2842038c0bc86cf0b8e1fcc66288f3201e23c4802846f286631a49ba8d530ec6279c3db81a507b9279e4f38d8311d236023dbcd071a6a0e4413286bf1a890db6237836f06da343c68941a5a2aa1eda0c6c5ab0b8e06ec69387f318ca50840c681a512020f6444e88bd0ba214be20a8c2a831b50840bc85c709960b340a09155082a12540c687b700fe14ba632cc651929069636785ab034a067c1ee8d4719ca1d8ca308965117a28bc2e884b3179133963678d47075a16ac6838d350722099434c86c51a960d141a693b31a8210546728daf0341350623c922d073235026a5c36f18b1351e6838d350722099434c86bf1a8a1d8ca30895f12ca403c45e9551145e2f326a2cd45004e176433787229a8b132439b4d3581b2077414a4d278b56349c48083d9113a22f4a1685d1082a36ba693c2611a0e349c1e4830d0d9a1462693c171286533ae9af802494c3031c5304ce797ee15145ed4cd985ca3362672cd350a8610546934cd9a00a50ec80490011b26554413a87270c2250d40064c69988633ac66c8ce718d23392647cbcf17b62e7c5c58bf7095215141a78399191d34666218bd9173a4cb45fa436d8b8e1fcc1b78d1b0d9e0db2689cd8518864ea46a54d0f85aa171c3b287f30d9e0db46b74c9596fa32545c44d0b873a4b3a632cc4318ca342c5e14c659a162f346328b909a170e647924cc5945e2e8a64ac39d1e4931a698e906125b131961a7874f140d316e1ab8cc492f325e41944a51952a2a5c5288a9e95eb2bd42538b0498af0d7432d92a8989b0a3414a861b254530463a2874f17ad292620a8c10935f0f740bb8855838e3fdc4d7436d90aa35341b68d1e90ab16ac5248d451a8e343c6a584a910a929262d5836d255e344c5248d1486db35c41b649e79a26346468e89e719b130d62e38a54983b4abc5ca4c15a14241ca570c14f1f96033a563cde717b929ae0e4872094d319b43914a67803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44448c84a9095e28dc55387170c8607c491d92590cfe1f646908d910c3a1d141104aa787c636ba51bc5bb00fe0144556491980160f8c0d389191377496466e4919834e348c6998d708fbf069c340800b07c61f7c6d78c928fbf069c340800b07c63ddc7af87df04623a223efc1a71b0e002c1f091931e1214947ba472f98ea204c604453583ba56aa0d3c1a70a6a34cc20a8d308d73077401e828d0722545c3f7406983b201fc03485048a6b069c51b85348a0b14141a2841f1b01163620a89ba85a310541684535882a01fc0d38d890016171c2b086b903b214d4034872f035616ec536858d0b0a13246728c148e5f0774826858d0cde2462034c069033e436caec8e550e32094a29ac00b0d72171c2b0807f034e0f846c489290356076466d8a6d0a6a352c2c3866f1b4a436a29ac5bb0a6a10843ef95a48d73171c0d38d8905a30b443f785eb8b7612743a343418f121fba109c4c307c2084c2d184e3012a081c4fc83411a3a0d1c1c8840f0bd61cbc35c850b03160a42109cd4528d2530a0d3c1a704262a9c0478d4c954f138c9f14213834e2a9c10981111b7310846dd458d8b7614d4282c41f0f0625ea109c415001604446c48d7503b2163420781a70986171c28285a30316142c536872f26d2084a282c00b1b1235d42c681d9081e069c08885050aee41b46dc45058316130c29285048b1b004c0ee904d0b1a092a6bacd8905a12b4e1c88265068a1e0c01342d1a0da2b4a14ac347068a08ec96141a7834e171c8aa41a785a2069c06f86c1052a122c20a9272834f069c00582d107c236246ba8dbb040e05ec1a3878b1b7935d60d3800b05a236246ba803d1a9935d66ba867725dd35d66218c2b1eea35d440981ab186d36f668e83411b030b3c4bd41a7882a002c08882d118860f846c48c2b1eea35d44098c37034e1c646c04dbb94c2062c0b9c1731c9d368e0ee8da321760a52569ce0715a50b462dd84151aca36f42dd800b07c236242e384211b76491416887470fdd0b46210841f20da36042dd849f08c2316433c85f7049a368c14382d1004936062108d809b7710846de8d891b7e50845748dbb1ee936fe6df92451b0136fe62c868b0d8936066c082949b7b10546c48ae91eea107c6de8ad384a62b4c1254dbd9f2636ee6ba8c3701d23bc26dcc253049618849004db38d7652ba6d7d25919e53696035806104a5368e0ee824c9b370984974903a9b2b591c0134d8d8be247a26c4c3e30015361e6918d709b0b0f841cb4d83a54a0a522dfc1db2a0a40ca0d3c5bf034e05dc7c98253049a36060ee80949af701e47444d7596d2150c5b24d5ba61a41ca231c265004a118c6ad4d719656204c5854d6f851a189c7114d6b99b643bc0ad46278522189c1464d69941e1aea6b2c07f00a135062dd84151a8201fc1cb45878b0e595c1cb4d5b804a29840574cfb8b26164467d4d4d882a20f26a5c4c92cae55740134d4782e63fdc72a4d4582f605cc5304d41acae14d421090889a6706ac0054d1d8ce638aa68dc43b085e3a7a687c4a7260915e62bc946c8f4305ec0b986b28ccf1e843334c958eaa3252599c5bb0dda05ac73a8b330e8e05e4333838b0efe25ec0f387551ad530162598c0499cb1764a014c798e8608ca634c789068d22be2de88ae98cb559c14a4ad38c4219e254ec52308e1279e7c08efb022a3a524a2c6730e3d25062548812923313244bd4913a012401442ad3dd2ada4d8a36fc49324e11ace63280cb0049149e1cc8984892f1efc1308c7885f30eac6f4405190aa533a005c5c7037601443df85bd0016130c2d1858b08c2138c1e691af0a31002e2e381bb05f201446cb800b15fa171c1e68e75037e346c22fcad115150be62e382f903750e9680d8a7c85f3171c662805100162bf454e84150b8e1fe45748fe483f716b49fe41c7896612a45e4400b8b8e002c0dd41bf8a4e3472005c00b037e14dc68741bf80a20f3400581bf0f7e16f426185a30b16138c2e394f127da117c23085e9038e14643b187890f42343c27d80e3128a0dbc2aa814f028243640fd819305821fe40ec80b105f2149c41984af09521f6469089411b210be61b685d311e22eb45b18b8d1662220462d41bf80a2138c2e38e290376279c1e682f88017171c0dd8ce5001611bc1d28051037e365c29341bf80a20e9463483cd19ca1b3c56987030f9e171c13794f10dda365c2f4959906de1dfc3c2897b0c0e14bc7d98faf1f623d643428639037e1b7c48c8913141a1acc3a0873f092e34ca672c3a500a2171c53781ba95a731841d2c5c70376002c23780510b8e1fe42de8a9d074a3e042f3c4b30bcd0e962a28bd917860e945ea4a9d879a169406f94cf153a3392293caab0a4d025e487809682f31bb48378b330efe072c4bd86730e39002e2e381bb00a2171c1e68ad3001605e455585e90f12149e5cd835b16ed05e60058ad300a20f342e3922d0bd2346c0bc8c610a4e0f6444e88bd0ba6347e2548bca8a4f31a437687850efe25ec2e384972232174c254950b0fb1125e3a2874316fd05e61e685c70bd21e241b785bd0f7e1fe486c8fbf0a3e149c8ab84971f6e162c25485a51791002e5698051079a16f42e3877b02f2347ca7885e91cea1dfc3fc90d90c2a002c0f38a9d1a822dc45fa83a92cb639b254ec77b153935061aa8b9d17320e945c84d1f80a2) (q (ReplayFast.packedGroup 6 0x10040bd81d907724efc0f280e30e7a49644fd402980ca002c0208029082a026c0ed836b05a220f2032c08b008201a420a806480d3318457b406581160104005913900ca1fa46998a8f05fa0bcc2e788f111e6403c034817a83b32b24565936d158101a61dc83e300d24964731417b953e2a549b68aa080d30f8c1dd817b1a6201a20bdc4e30b4601fc9f683e30776084c0ec8db90a0a064c0bd8ae085fb34cc00580410fd2022c53b8a8d0b260794144c4152271079617985cf151e23cc6a9900f03ca2b6c567936d15b9019603282890016022c17e8e2515fa34cc57f8a77151e091c129906d06274efc1898ab684a70ecc12945358ac23e32123ca9f27522a5a032c065048e0bf4014804085fb022c57e85c70d9e2a2c56891551f110196005804107c60bf403287192bcd01960ed9455049a019429a8cbb2c560b1c6dd82ff2066098c0f4453583b65154168824d00ca25bc06385be85fb171c045804115fa1b3c5458ad105fa19dc2b08f8885fb022c0058aff15fa0a245478a8b15a20bf43b186cf0b8e0f8c8aa834088032adc9b183b715250d067de8ff085fb354c17e8aca85a300fc6ce95d28513002cafa8040843f08bc7a241df80ce5492020c21f0082077a10fc5c7008245540458afd1f19010602092590512171c020821f0fdd0a562c88d0e843f16ec00583e107c60a541688cf300ce087a168c5bb0d02576c33d85550442100430e818b0a110a560458a72843f48dc8cb872f043d0a2620a808b15fa171c00583e300821a0404d8561295a29ca129c3b71585082636d8dfa83bf105403f93ed0f6d010620a804083bb1f0c8af404180820774045807f0016227c9f691390b8e158454586cf15cd077657480411f01069e2bb850a812b29840c5936880831054020800b0b8e1ad404a90ef246a0da4168409586d20b4403086b90129010620a80410b8e069c0ee82090fde266406f84590b4a1f7c26486bb18c9077683681a78082002c2e381a706d20a24125825303be077482287a1068d010600585c71a661ad41dd836900820a5403590b52bb2446c3138a0f279607c43f742958682018456a911b0c4e0a521a0c24b03be0a5623187ee85130d041444041882a0102144d1f9068e14d487240418b8e1fbc14480410d6a1e24120820715d2002c1b483bb052a0d141c8853501290a5604585251f6a2a2a020c5c70512002c35a836907760a540ef80410e0217dc33e878b18c51c063c196548cfb1ad400583690b8e0a540ef846305121c043458265052210848ca44638b761d1c8248614852b16ec1b4824d0fde0eecaed8294851310542e386b50e66082400582890cfa1fbc14ac36907761e2433c8c4d0c36351414a428980fe1ad439982070412002c1b483bb209a077c0ee8d4715a60a241cb8027059a118a399c00b0d6a0da4125825303be077420a800b077641141a191f9068e0b346a2817b19d51ad68368415034d0a4e84e9443051d069e0d38d890842107c04a80d91b45069e20a8d748117002c04581a7077a517c399829304c22ffc4e3837112f2002c04586b50525271e1de826127ce28dc0e489c69857444c37583bd04c22ffc36e81cb06e24344a504bff941e3bac1b847338016069c045945f077a0a4c35a82e3a852098411b8203213e4f94530964703950a4e00581a70116517c13082e30526192ea6780df1add0a4e171800b034e022ca2f80dd877a098406e8293299e037c84f8001212e0f7a149c36b04c203744ad83bd2226363c149864b046e591c39980268653098414483bd072e0ca45ff93450c4e180a60ac109020616eca2f83bd04c228dc6a495dd051a261c1ef818f22de132c2aa911497ff03645308ef9059a0dc2556cef3022a3a2a045c08b082a01fc2dd80508117105455681a701162ffc3db489f86d6457444f4bff8e461c8430d86430cfd2ab60d382e30116358c0d38c2b1f012a9e39187210c36105420f867e94db19cc013408b893a022a51bd0d129420f92399c2652a410a261dd8a0e8117022c0d389e7048f105404d408b85c6069c005808b0e26279c12482472581022e51b82e3034e022c1458724811728dc00581a70e7a0b8c374962b06d61c940e582890f823e044f3808b0e6639aa045c7c10116124c9c4408b8d9e30ac67a808b14c128de0d38f0685c7069c0e38f8085c30b8417149bb84c2256c06e82051b2a0f7a464c20b11920e5a4d4c9ff0fdd1b761de91131b1e1b741058dba9337363c10589a89233164465542939b1e4d6c35941a78526002c0d385c71a661e3e20a86cd07c6051c1de826100fe0e5c3f786f122264d1408488c90f1e158424a938891930b3c106899a8f1f3504399841f0f1d0a4e0d3800b0fd208ee1f184150016051c4ff91b10f7e0ef413088292106161c97c87850efe0a4c37f8ae90a46051c9a28495235e4e240c786cf2076427c34c823b1dae2fd45918b8707424b5a3efc7bf1a511cbeaed867b0443186cad341f18b7a1d1a0d3c415034e171c0f887ef18c230aa0d3c5c70016069c04d81f10fde29b41f181ab137608820f8c1a70136069c0f8872f00161fa434087df19260f8c67947df834e07c4397800b07c606ac66e8d868e5f40bc79841f1834e026c0f842219192348c39785d111e6403c110936d18ee204c605422198da204c5ff41f18b8e1f7c536800b034e) (ReplayFast.packedGroup 6 0x111c09442f38786168c80490052c8a2784133820b019e0bcc0c94aa181fa581a449c3c311252a7640692e6952f1bc45534a958b22173c20a88c4944316f45104a5186ca051a515d6452af524061de889384c24e1a437c4a70b7e21bc99d45bf8b2222f44499346801724045b389af120216fc540800b179628ac2a48415176528ae1b189fb83562c62481c4b3120618ba480c9fb0b7e240420a8ae8920316fc4fd800b145657d420a8900945716fc51589fb051312a454683a30d5e0a240f04a478b220e8c99b86af201e078435a8a37882a271a515c9fb095216fc51549fb93f6291c51b80b916e614162c88504946f291c4fd85bf001628dc5654a4793f616fc0148b4493f7002c2df8a4713f62942549c1ab164927ee2c88813035627ea528ca470052164440981ab1619291e5158a8d146f27a42d681ab14e128ae0148a7493f74dac59249ddabea2dd24eacb25266e2c324e3cb230a922c5a4cccf7b12f32774778494fa66e2d02046c08d025125165ab933717e124fe38889298d4a1aa45ad491d96ca15245b8467d8b8e48722dfc1b3001514be48e8bbd0a8a2ed2032c4a709522a22005c4150cfa01940058bcd179e2f2c5d98549214901062978a80801719f40328b670752002c58c85ad179a0e744d785c7179623544f7898917222df45e18355140e055c2d184c308f21ce470e400b80ca2d9c4d78bcd0cfa06a400585bf00822f22480cd0715e1236622c8db291a7309c5c645e78bce2bd2185c763061516261f1858880cb119403248c98d7e251244fc7ed13a9202629c8808907b0f3c480428587220a12416c3bb220d1f7e3e08e488fb300a432747b7888623623d0c443127d1e3e0308ee88f17098494e41af878606ba138c7b904e11d1e14b8df88e670eac5234701976612b45e440fb87520eac610406580ca129c25085bb0cfa03ec36e841516ca2ef458b83a90b5a2efc1ce82fd13de26044c48b4d16f62ed459984c31782511c29b90a48dbb10545dd40fb80ca12a4250867d0dba010438085ab0e6603ec20a9421177a2efc4bf8b8e8e6700a45468a7505fa29da397c04902511c060d48a8e8dbb019425384a903522a2235cc593073a11e235ac5ad12be211c479943b26c651249ee85cf0ec61b440ae80e311a519f65d18065082a12845d04555a66e2d2a1f4cba3095229f2020c5c711aa1004020941086e31a94aa8436d81a638a2179c1730199019603285c70aa903761cc92f680cb019406e82f30b5a33ec2e888fd102223cc8078b6716e60e744f487c9168a1ce45b88275069a0e744f792c506be2d7c5b0946316550bce06e806505e63cbc5e642f38b22019406e85ad0b920bcc6cb837085e7174447e88110b8e1fe486982f31fc62e72179cfe307b20d545fa40dd81ba2c6406e8b0f00ca037417983a9164a0bf41b68b0c85fb0ea417e436d96462c942c885c711aa2c4c1b683551666309458d436d96462aac1f48b10862723f440882e285e70ea45928b2105a31a94736406596c630e406e8065005230bc2d6881305a22b7a032c5c711aa30e4179806517460db418983718dda3dec83689dc86db16b41f24313987216b42e888f3201e2ebc5d586a5122a43a45bc80d31c522e943a18bac85e72c5406ec371035200a406e8cfb16e60db418982f319fa51ec658431395722b141898acc81bb06a4014837101ba0db433e8fe303b2225c5ae8bcf10d6279233ec1d9151d0db62e388d506d903760d4802906e226bc5468b5b179a03747c5887117f2365c5f84401879a03ec20045bf875215c68218e6d0d4a2d3a2aac7f31f010dc61b88b628a0b27a499b86af0ada4a9a200ccd304210f965d18baf13d22d2a1b8c1a900520374a1080e317462ebc53e8a2b16950db60d480dc8653094c8da43138b5627a217ec6af1cd90bce7c58b4485c70ea472842d195ca27a455d42a786aa4abc1ed839b129d096e07981e884a72e343b68bac848f1644416882f117223dc9a3423b837e096a109cb59255e2d220f2d47b17f107662c98d0a81bb01047c0408b86aa2d82032c1fb0b9215c2020c4150b8e06ec03285c7271a019406e808b0b8e445c3f983cd04220dbc0df8279153a168c7b0913900823d7a06ec08b0b8e455c3f9408b9252171c03287f30b761bb41e68d0280cb171c3fc40418b8e12a4257836d19de1f646908d8b054e353a014c00b00520ef402083e500ca098406e864a80cb002c0148041077a0f94032808b0e7a30ac0818109082a01fc194408b80ca010400580290de24d1413083bd07ca0b8ca7186450e4501960058029008201941de8261141e1b741f2873d02060424720832880cb002c0148041077a098403281030212022caee8ef9182a01fa045c00b0052010408580e3196e0ef41f2826101160dc40d283df15ee2a3c546964714a256141dc9603277e14dc6a04065808200a40058d8f00ca227c8cd4065811601040148cb700160ef41f28d8f06e208dc9f2909f1a66063c0c58af725422a3ca7f806482f7098446440418016010401487e90b8e56843c740658052022c00591130da20194034c41515dd019687d8246808300a42e3800b04761fba014c00b008234cc03280291c4a022cb02906d14ee2a342c98289151e094c189824680cb022c144808b0082002c01496051a662a3c03482f30b9e23c44799005201e))) (q (ReplayFast.packedGroup 6 0x172665c8e288ae7129c4c24473879a04ec8ab415382a656da179c57305e51076005864e855b0ab420e419987820664a2f40858f7e0f2caa182611cce4bd40788085278e3be220ecc9b293910061e38e7487d30f1c3df82c7072e098caae83652b6a26344b792d100de42b21bbc647044d0bce2d1819308e6142a043c0d306ce076c8198d9d04c607a40438207262106762d180d3033905ee10082be820b0b1c1b392db0eae50e2063c0c7141e1afc0e581c9292d031e13083c520764344063817b072e0ad40828c96846b138c2be819f020e04041ee80cf25e108669688e111b6201bc78195a28407080c9ae4213841a4d12101c37725d507469598c1b2b7a30b20cec4e30326053c0b580cf1fee4caa0b5c0f70113022409440418ed6354a005c9af03a201045d1819d00522d3c1cd8a810e02002c0b58bc909664bdc179416b83a201045d187010b7a002c457937717962e445e683a71e0205ac5be419d935e1c040ce83e903a201045d1800b03522c642d683ab0b92174407188fd102239445a78acb1c5e4c645c8823518f62df20cec00b0e020f2c0e88041174622bc377840117962e444d78bcd1632084c1aa839d0b5a27bc3998c2508f226045be815d1786152480490c31766067420e80e30432080c15c470183a22f3c0e88041174626bc5e68bcb0dbb0e741d685ab214a28c44c08897200a403c3d994608bdb12b42e945058b26410a22ad0d3115e1fe2109c3a7075630a2020c04103a22f240058213179e06cc0148a81169e2f3475d85ad05e70bcc58c43e983a21054380421383a201045e485ab036600a45408b4f1d762f32020c1d1042606cc020432992d223ca109c1ab001628840e88bcf03a206cc014870300160a5c2d589b116322f3447f8b4e83a30fa40e884a10952105453f41d183a2002c179800b03a256241f48591082a084c0d583291f162e7c1d38e51118a3b4a194c59117622e341d98328842756240148a7516ba28bc478900504250fa60d481d084330984042826b04310f961d389d285e71bfc0858d0c84d7024409441d183a20f9458a826b005229c4586947b164909ae13582f303a22c841f28b1500162c8c98b8b0d073628dc4ff91b1082a2c4c3b18b17074e0d5452b42f384d607440058b2307ca2c544578b1306aa0e9c59282f327661abc586426b83a20f945938b25162a09ac0ec43e583a2002c1f28a2107d200a45388b0d164a2c8405c84a70a090fa60e88b2503a2002c1f28a2116420fa458684a70c5e255c45e8a370ba50fa6005931707cb074459385ab036600a45388b0d15a62c92135c4a10473105458b41d187ca171c0dd83e907ca08e42c880650b5a174447b880d105e23cc80788b910d600a40058945125227fc2f681d10dba27a49738a8d13a22e7405c826b02c6057c13e847708ea047c28d845500721ffa36ec5ad0ba223dc40688f3201e00a45ad92e721d22ca439c874306d62b3c5a841d1925216442d685d111ee203441788f310d61b744f492e7151a27445ce8b89017209ac0b1815f073e09f408f851b016607443ff46dd96b624545a345ed97ea4bcc5ac43e587d206cc36e85ed07c91e165ac8de9168d0f962c885ad0ba223f440888f3201e0f944a2913106e22d6a2f6c239262e002a1f4c00b04720f2c2d68a21115e1e1401485ed07d212a45468a8b1cea27bc53c47858472002c4578a21079616b417985ed09422b5454b86af0f0a0eac9d98e75037d1e160058a210eff10545d045ed8b2217441f288fd102217b44f4839b17ea4b145ce45ed96b62d642f68b4885e7002c2de8aa50f0a1dfc55542398b8e291c0dd8a47047216b42c882f317622fcca2288f3201e0dc45fc42f384720bcc36ec4a1094e1b72484c34d11222d22179ca95047224244789005287623f44088a470016171c17982132262094a54ac239121223c452385910016307c2878ad6948f08e40d980650b8e08e40d980290b2216b42e888f3201e1b2c4a289290fde3fba484c5ad0b221744a2284a10db90a261cd890884730a249ff82890b5a002c11c8bb1152a2fdc5fc83ab11e223cc47e839d2012403c40892c5033a4cdc5cf80e31c5e2d7211cc00b0512164411c8a470b5a143c2e385d115ae0bcc47842398512164456d84a104722a5e20a8b4c84730a242e387f30016034c56280fd0de22a5c15c823902512b6e1dc85ad0016143c2e890c7236a07ec47888f311fa402480788112892016c56b8c1f07ca33645ad4ad7877207ec2d685d111e24024a24805b11fa2044479900f236a431c1298cd917ea1db45ce4289836600a42d68289151e2fe45ae8ad3895227a2144c029001616b42c883b915a60a242e890c7236a07ec4f488f70da2038c5468bf5105e0ae43b68b9d040210545a08da1177d2b4e1dc859114ea2d6c5ac84a9145e46d447888f30eda403c5a488e915a62242523c4a1148e2b5620a8bbe95a70d945a34ad186d6517a375c6eb29a12b3e26185a302ae105497d4acd8786441a534c6eb14d12b2e13080d30c4d2b16130930895870eb462f4ac18402450c94e4abb800205ea107c94d266d080e71490c3019a080c10783731b4e3b4255cc39b19ad2aae0e5837e954f508c68c930885e74014a1d876326c61b44804944902ba4f7407189e107860bcc448820b04024eac1ba81e902e603340c98ad70ac2) (q (ReplayFast.packedGroup 6 0x6cc0034011836e001e0038011175e2fac02980e717e206d45468bcd09562fd41e3802f16b624a41cd80b92262379444b889b16e621ac417880d0dfe297408d92e704ae038c0bd8b40805f06d45468bcd17e20eac2558bf5061209bc0af8b7301d2058c32785b12a62291494d8a0b10960dec1cc835f10ee203414f8b891682598432b802f03b63cda0b1cbf5078e1efc0f887890da2058c87f93cf07b20e645a0834d17120b1c856926525b6081c6a3416391362034387865915a9057e1e387bf04c240b437f91b113fe2e2419b864f07320afc0a9c5b11009014e5f88baf036a014a099cbaf173a2fd41aa8b73168241b41b98c4080a7039c5468bcd09562e741d3805316b624a41cd80b91ca2379444a889711362dcc440886b105e1bfc8d883cb14ba046c3b18bf504ae0e1c0718355057e07d414d4053973a0e9c5e68a8d095627440998b7301d22fd41aa83d910623f245058895112e226c05880b7016a014c2b5900910e620340cb95730cae59840af8801100623943b382c50e521cec2f78bd91c522e22099c59f173a0e9c24b884111021bfc8d886cd0ec62fd41aa83d91be2226c0718109105e046c058819303d24d52008c007002204cc5e38a3112b220447f1942516d904ce0038011036a0e740998a8102a62f2c0b18b671fc60ea444a88972012403c95f8bc30e9603a4a988197178a05743c483e682c704cc0a98bcb078e2f243df8163169e1d2c1d591312086374c44b859716fa21ac5098bc282c71d2c4ff8bc50b62358407195f282a704cc5e48a810e960e745c883a707ae225c807889511024024a388bc502a62d9c522856304661ce45e592bf1e022f0c2018b7c82a7403c5c883a7073a1efc37f91b117960d5495f8bc30b36054c24b8b4f0d4e374c3e38b7d0e72100a0a9c76304f237c2099c7bf02662a240b18b99078e2fbc565947b16ae16641ce83ab133a2e14163902b16de29141198c790b621ce40a98bd482c72b2c5f783a70b320e741aa92c5184a281c44a8bd50e721d148048b8528e2054e2018bde82670e749ae895910223f8c099815307ca058c260c1ad161d0f96569947b03a706b458641638266058ca788a7082c709841ce935d12b2204496983d90da2593c771883c82a706b41f28b1282670eac4e94011800e2ea40da8bab17461a942cc8a7d095604cc5a58011035a2c545d6815316c603a44db893901621b440f8864f2a62211c80796410f8a2de43a18e291749054e25586a50f7e098424b8acd059a2de4b208955101a4b9c598878b034a0f7a099cba314fa12ac35285990f9e02e41d1933726d6391449b9011202625545d686890caa196c32c86e3105e248408d811f103e01548a8401191d62e345d58a7d09561a942cc89a70762054c5b180e9136e24e405880b7016a1b5436c912d028604cc804819702be058c0088851175a13040e98b7911a64bf20e9c21d04de0b540ed81d31e6d13065d68b63171a2cc41b98746826702d405b80b1076212ac3528599134e20ac491894d023a1c449ae96410f8a014c305837916f238a45d2873f11ca2004260815f032e04cc4244153971a0ec43df83cb092e0b0436b88810dfe46c43b18bad02a61b3413081a51cba0adc77c81f511a60c620a9cbad0d9a09845c684ab0d4a1664598837306ae196c6f8901125ca04241d0873916f2054c77c46d789561a942cc8923129a59043e28b7904c20f2c3df86ff0d9a2eb43a192e7174a2cc42718e5d1df1001e0038bed17622f3c5f98bf913a60eac369c1ad164d04c60da8a8e800f2aac0988bcd175e2fac0da800701ce2a3425583ad0b6656fc5b986d316b624a405c8e51124e277c44a889711361b440719009200a21ac417880d289250ec13e811f127e05743b1822f20822d02369ca8d2b7e2dcc1e1965304c22d044ba93cf17e9001e5d7800701cf06b45924007951a2f342558b9d075a16cc4598b5b125202e4898892713be225444b86d70da6039c0729009200a21ac45c9449287609f423a815f0ee6001a459d5bf16e62f342558b9d10824014a1d876d17e92106130882b112a248ca0e8c7b07b22d045c4834d03b640cc9f280b10d32047c38880750ca65152098caab159e04c45d4884111d62e8c5c68a471166248c3528bad0a361dfa459d00504a650ea420cba311d629f4adf8b63078621045a59337126e253412b9644908329f4adf8b632ca62cc442084ab0d4a248c9738bac908329f4adf8c1f16c504c65678aab152e2f1c0988b910e962be444a900526062f2a098c1310e9706b458c413186122a0457c8895200a40241ce89b1030e16cc806944928764d8c07380e502ba1d8c31b86d302622f0c1f38bc51c6e2f2a098c597280e1d2c57c88950f76501c39388e51082201c4598515026205b2569c1ad14e12b3e56781b517512b3e5558a97036a2f1a555cbc917ce06d45448aab159706b45904aab97e22eac4e2944b0d392a6e3b592b4952f1a942cc83ad0ed12a565f18a5797f257045ce4a47ab822e9c5ef8599073a55541b84a3197ce2fac7cd8ba8855b3be4156826c931b164caa840cd9c52048c15c939104160a14066832f218526161b4819892d312cc54d48af83d2064a1e2c1b30c9d031e1e28261018d1ffe66482e31a091ece76292271f091d5e38f87870f0208844bd470186ce27e235fcf1703d1) (ReplayFast.packedGroup 6 0x1d8c3b6834d06b621dc1bd8b9d17120a7c16381db03ea093417f8347049619dca344011802204cc26080110266057c14d8ad30b320ea40768f0118f23f8c44d882f035a2c2c5938b11163616e43a48e29054a2c5a099c3ab02662dd45b98b7100a62cac53b87e70b7216644ce8c25279e2d7c5b4889b0e9238a44178b65054b02c49d04133826616641ce82a5058a0c6c2cf82e6863703a41d58bf706362cfa193c35317350c6e4e4906f078e1d8c5cd835314090b9e1ce8599075631e452285a70b62177c32785530aae2cdc5da809b094a4a42162c39d0b320eac3f38a4504662fdc2d887390e861d143278bdb08062e2a152c3ab151e2a2c3f385b90ed231e434c8a830dda2724837871b0e9228241e381638c82531433f4133875606545468bf917ea2d0407487e70b720d7c0b18251026642cc2ef41639096402443b889507a20dec63f82a5173a1b449ca4133951a16c432790d30266155c2528bbe80230044260801102be0a6c1d4816285371f9c369415f97f228b4592401187560b140af8b7316e200445b08599073a281c1ea899d0e72225c5af900f25c632020afc15f05ce16641d587e717ee26745c58c790ed208cc0ed8bdb0d321ce4a55415f951a2fe407487e7151a0eac376817902be358c32780b1177e16c414d42dfaa62193a162c2c50b320b7c173c3ab02c716643b48f810d3211a469a816285bf0eac3f38bf7133a2e2c3b4823303b60d9caa542c5939e2fe20f2c7390e6d074e2a9887482c756443928f730ce6103a0afc9c920de05e41c683c70ec62f8c8198b9d06362e22097c17b000e058c0978b4f17962e8c5138bcf075a394444a900525d62f142da8897201e2f34a048bc30aa6130ca23874a825f04bc5a581b514fa02e45138bb1175e0e8c3579337129a2554417886d04fe40148048bad14fa095c1c092eb0c9e057c5988da10efd057e8408b1513c250ec1008252825f289c0978b5d16b60a5c4c8869d03a504be0da8a2703ca04bc5fa947b151504be1d681b520724bac32783ad2072394444a88972012403c99b8a8d017206b459293dd02be038c767812f21e6279a0afd44927ba4d8ca1d815d01c6057a0f2c1e5151d09e67068b8882c705ec00381e302c609e45d18b67179e2a043a58a4d169d09e613c8b63168a29dca3d8b7284f3058c13c8b4b176229f45d789e510d240240d68a15162909e60b18279181a2d7453a944b03a50b062ab864e84f306b45ad8163151a2c941cd8c3b17f1058e0b18ba3169e2d9c5408bcd04f228b458c42798f720e6c12c87e701d209e415fc89505c509e618895b3078e2e420b1c27902c62d8c5a2947b14ed058e13c87b90fce058c5a58a7d074609644f288692822272458a83c701d20c445c6416384f216640d68c0d161a058c5ac4279975e2dcc516827916b50a6e25290ca84f3167c2dc87e70bbe0b8c44a9009164a09e432790d30aae2efc5468bf5173a129405c80e906aa20c213cd5311519058e1d487e71fc631e444a8b511392402450483c702c5078e0da817b800e078c13c95a1000e05ec0f1827917d62f1c2cc8901150e00145c18261077a2c7cad78bed14562fa213cc17b03562f1c5f5859916da05ec0038b1f04f22a1c0028b832bea2fb450a8847201e23a45f44279836605ea0f1c17b03c6001c0bd8279178e06ac5aa8beb163e06cc5438be9077a1d1499c894d2bea2fb4b2282572c1909e65b6817b178e2fa45f581e316aa1d1499c895510da279419341e397060014193417b97522f1c0038be902f62a1c0028b8303c62fac2cc899d0e8a51ec58f8a1b16aa031c5cb41e397522fa40038bc702f62a1c0028b8306b60e645b683a907a2225c8078de117d5063e3b192dc82f705ec0f18beb0b3256845d48beb163e0eac449818e83c705ec5f48ba916aa0e6c5f58599266e25344ac8811258a2e5c1e181a9163e267413a8b83069a52440d782c7112208048b68bed05d6078c339824c831f2fa45d48b97244a09e43de8a0682f706a45d48b6d07522fa458f817b16aa2fac2cc899d1706063c13ccbe917524894612836d17a5063e5f48ba901a638a40438bd3292230920bdcba916da0ea45088bea82c72d24a388b5282bf1b443b185dd07d504be802841525d6193a05bc35f107a0d545668b2e816b3f3c7ef84311d55022e5fb835f1685014e5b18b7106be2caa017cb2d107a1d841ae8bac80232d8c0458b70800f001c0088be7178e2fac3528053005e1b2c5aa933712aa21b40d983e3150e001405c8b831d9209f47b2818b05be3c3a017c05300222fac5e38be7000e00bc5438005170659044a680b517da06ac1f08b1f2b7e2db41309644816b001c0088bc717ce00bc54384ab17d61a940028b832c8225541e087bf11762534804859903562c7c05a80b101b2063c23b84530ada09442e08b6d0b16098424b86ff027e328205ac011000e06ac58f805307c62f1c5f3802f150e12ac5f586a5000a2e0cb208955101a2fa49738b3b0e8a20bc4a9887f129a40241d087b90b3202d405b8b6d02be34fca988b970da207c45ee40b797d61d141d08261092e427c31382c1039a1b1417386f506a2593c5cb40b5830e12ac9739009137e40ec1488b6d04ae03a44db83b51086146c08e8197016e02d40978a5e82bf0c241a882c318b20b9c0e68d8280a700440778a87005f)))) (q (q (ReplayFast.packedGroup 6 0x122c32788d508ee08ea245c5a90a7e28045c44477801610542d28e0887df2e245c5838b8b261b721aac76b249d0a9e15383a907161f6401485a91dbe2a2c54685930dba1ae4547835f14e60d5432e8a7a87170a9c55f83a915162a342c981ed879e171c1eb83dd113a07b445e8da8854f0e2c15383a90fb216a401483ef07cb1f6401483cf0b8e0f942298bf887cb00d4a518bf5179a2e742548eb087170a9c1d483e50b8e07b42d4838b07df164c1ce94410ace3cb429f8a6f17ed0e2e2e381ed0b520f3c1f78de70716114e53784038ff229521c5c38b2782373a1f7c3cf0b8e00d47148bf9079a29bc2f487f91936531486c8f491dd618521f2c3cf07bb171c4e083ee854f0ea415387d900520f744d7845317ea00449ef43dd879e171c3e787f3299e01dca51814d0ab6379c1ee93bd0afa1e448038bf4854f0ea42e3840303da0a9c4d78453179a0f945ad4453a19e1b7468f42a78b8e100c1e787cf0fe6295401a82a70b260e747f193bd112e14dc6da843da01e213a153cbf516b60a9c5ce4403879e171c3e787f307df002c2e38459082a01fc9c483eb8ac214bc7c643e78ef246d21f2c4a91f150f46317902705c50e361d68593277a076429c84a9073a16a41eb82331cda22548028611256a1f4c3b8875087170e7455c438987362d6a1c3c6c11d050deea1e88fc86a716ac1d3839d0b264eccacd8a071dba184444a8685200a51843938777123509c61cf83b504e108ee3fc823a86331e1c3c081c5063103fe161839f112e03fc43e9650866f1bbc39140ff8f72225444b8843201e03fa134cf9504d23a5216bc3a10f72357213dc4590b4242bc76a907284e3096435387b904f60b5c138928e85431694150431ba99e0b662d2829a84f71ee49a882d9225609ea18cc48b215e101c21e42f385e60c061808d1b01690c062148435086e3a8a179c9491d51069e90981a680330e34132801885cf191c01342e592f61764abc42df8b76244a131c3b9201240149ee944901c605749c887d504c50b162dd885485830d941638f710cf655a43208e10854b0f8c79942a18536392a14fc409091107f68c787df0c29070e1e781c283cb170407e81fc838707940e18d3a853716ec06a8459082a1a0a13ac25905c64f5ca5a426387862b02129c0f70049081e132957c840b095c15091f883ef219c9bf41e598aa0d6c65141e386b615ba0e9c2632655070e1af8c7c838307040e1884282f71d141d08e7882f31de45cd415f897e137a099c4bf26164afa076c6af01da4cda097c76d172903b6a3a895481cf1b6c0a540b78e8612fc99f409d94b2127a003c007036e05ea04acb590ed62d4a045cb710ed62daa008cbf50ed62f8a003c17b000e04bc008808b17460254ad08b14812b2ebc5138bb1175a06d42cc8261013a2e3412993032b824b244af89650c9e038c807884d11d251243788b7902ba3e6415d842120660e2c04a409d84c20f0c515897d16f1022e0458a27179e2f3404e95a1163102765e585b312fe2e44b2982610786591444a827512fa20f2045c1b50de25684513808b16462c9c59283ad0b320e7405b8b132c9e2c2c1af8c79280e3c041c48739013902de2cc83ad12fe0d5450385af184a1ce43a2809d83a6193a045c6f104c2289c14b809d0b32022c07380b713961a7205bc39d01da0e3c1e180b71f320abc51240edac8a0aec44a894d01c60b9496440e78b660e7437882612ca6232407381bf04ea289444a8897040a4014b22900f12f64c7c1c582af2b261d8c90981e481cf1bc472e8261281a40cc34c955112b220443668a6104ea07a41a693128117289c378809d0b320eac5fb899d1716039c0458c251c021da45ed87390d32166c27181570e42270c2ee850681cf0e74130964f281a2e7c34c8c91258902761308bf917ea02745ce83c32ca659145a08895279d02762d983ab0eda0d54964931f01c625844b382b9110620440fa940f063100460bd800700222f345b381b517962a045d18fe3112a225c804900f28122f0c04e8bcf28961d2a04eca810fce28b450482df163100460bd8007025e00444758bad036a29f45d7859916c603a404e8bb1142a4b2442382530ed62334807864f11d22de420a8ba1094a039c598809b1af5039e16381db06ce0bfc970814302ae1ce41f78ba4813b06d43f38b63076a2eb453e8baf0b321bb44e4906f078e1d8c5c680e702f2358c39087230c9e232c5d0866f2a6215040b382ed0aba12940e58847013a2de40ab84c50ea622e417940e793920f1c5c687e720de29f45b180e9032a2eb4598936f06e607dc1ab8eed1eb233dc25290b31e3650148d08167058100460bd8007025e078c008813302be13040af80ed01ce057c2cc8fe3112a40141d694070e723c0463c92eb0c9e06b40e9cb1108062c6a073c0e702bf057c4cb869d16e5057e0af839d289650fc5458a73279e50241af889515060e240e9864e82bf2a345fa8b4101d20d7c8644133802204cc1d680e70b32501c3b487390d3206b45918f0118f22c44a5e8b1a82670eb42d9813316e62dc42cc899d12fe2d7c5b081db058e0d9c17f83010e72564c4a6814d2012398c67493dd040e0e340718a6126be07a2099c1330b320e74a25943f151623a4a0487cb0f9229e454186990e7252f2099c5b3075a2a345fa80e9142a4b24864884b148a) (q (ReplayFast.packedGroup 6 0x2ec2168c385186103b61288053008203b41e885c70b9214141688bf1031a2f52168c3a90a1e15c429c93d112d639b41688a830d32285c5e1457195da2f642c7880906c64fa447e8a8d02ce20445ce83d9010e2d041af8bf48a0b0ea42d484fb164a2c6c1ce8e7a87a32eac58a8baf12a229f42c983b50a1e171c2e48ba522762024141820911ea059c5d8880b171a021c1e38b31175a17a43a1865b0f5903b6128805300820f441da85a90a1e171c31786e30a0a0e1471480b10ae22d5c5e480ed17e115c64d7857116b61aac5e646e38b52163c29c856715da0e22282cbd917aa14145a8462f8b8e2eac5a58baf25e612cc25385930c5e29f45d189571cd222f489d85ce87a32c545868b2107a22c9214dcb912b822f3a128c29b04a20f122a1d00f0d690a8635e872484a30a8412881b30535094614d805304a2150a36cc4590b76500c20f86d7838a475a128c00b00a616b4afa85bb0b1a094457f80690b9e23c44898a8e84a3002c2c685ad04a2402447886d506c6174c1fb8593095e10546cc46d5882a14ba11dc2590475150e005858d005216b42a18593082a14bc1b185cf11e6403c53a862f11de2bec3a18b048a87105429793c506c62a32150c29b0082150c0d982a08d13002c29b8c370836271a150c0290016014c02095f50b1a13ec61b86891832317c62e83a31bf60784368869905411a26020800b2bea00a42c681ed961a2c9458d81ed164d0a8651a82a08a8706cc0148b0d001616345928b21186e240c538429b8a86014c020829b0d122c745f085ad0c9e2f8c1ce82fd13122d4c1b68bd08d13150c5d3429b8a860a6c5e2454380160a6e2a186890536014c36a864f076a16b42e38e69158e1b5c9df85cf01c623f440882e318c23c743ff8cc70dba332a36bc5930b1e370a36ac5430d120a6c029864f076a39a46b68b350b1e4efc0718c611e3a285c65e8d790d32476c6bb46c58b4a285c06a8d5a8a8701042a1469d81460092344c0410d12014a150c4590b76169415093ea8d13150c3278c331cd20ea46278c450b1e31e462845438a864ffa32ec58f041115f62c9858f1b9515ae2e8944512d113ee2c9858f1891039e35383a301cd100e25988128537010402984fb0b8e15ac0698e290806034c00585a51c9645c414d456b8ad615f45d385c717be19741c28e29178a02c43558b528cbb379c1da85ad17a2163c2b3839b16a515f600585438a86392a2b5cb1d0b8e1fe40058e4b0b4a390414d45438b4a28d414d43ef8a8615aa0c6c39d0b26435a006c3ab073a16b42c98a010f5e0a0c0f08df7156e23cc0c6805b0d5a403c006873f1b25014e0298b5e87d31a6450b4303a1f6556c9df40538082014c0d983e9161e0c0c20e8b7114ee2d9c2548d2513b90c0e1f48b71161e0c0c6308b4486072dcc2d683a313122da40ab83ef0b2616b42e788f3201e23bc39c830316c257d455144a586d657fa1f4c4a5083a2c3c5b88a7716de2d9c2d481c7288a164469288f111e62dd4804900f28e22d845b9857d0d4a26f41f444a596e2197401487d92946533c25285a908a6050c2e788f3119a2dcc0af8b688cbb2c3c2eac5ad0afb29dc5b78b451d762dca229c5930b1e3402029c04109f62d8c2be800b16d62c3c5b88b670b52114c1d585910b9e23cc8078b730eb21ae44c693370e720d3402986991bfe2d122becb631cd22c3c5b88b7316d216b41ce898887df0fbc25244fb80824ffa20dc5a107f6130c9cd841b192a1d4c0e285d488a7143c2528b70808306ac02041ed874615f2020c04103da2d8a1f5c5fb2b150b4e39a82d2875f14fc3b58e56808301040f681ab16f101060d4804082b316140ac432189de428a020c1ab008105662d081590a150ab629b929f1b6905362e383ea808301040f682ad0052193c53785c7029a29f45d68ba3038e4b2c47b880d17561fe45d790d90da234fa0a6c5c5079a1efc22c85a5299e528c2f4858b029a4d5a156ca6f0b8e13ec32785a7055a0c8453e8b4b17562e8c01a8ee301721aa42ad87b28643169c53e8b4b17562eb45d18b8d038e02e496586a9075e1dbc41988f110de3e1c071888106f20a748ab815d06410ab62e384fb055a00d422942ad8b8a11643df85a50b1601dc1e6865d0202041c156465da2ae04f4b1344fb8b8a0f343df85c700161dec03b84590b4a13ec2c5852d0bd119565d78ba516964a545d645a78a7e2eb21aac53f06a901060d480408afb16ac4c4404183da01021eec76b151501060d58baf1762164c5d683dd0082193a2b7c62f14e915b69598b8c8ad712bc2e644df88b2122ca57918f14b21c7a260c53917b5010629f8040894b14fc5b5448b8dd211643ef85d9038a11de203961287df0a0448e431386264b2a1f2c6dd17c6004429f8d52854f0e6cb0d423b8da2258a0f6c1a904762d7c11d8a7704760a9c0f68a6f07de1f642d483e5073a26245b78b692532528c5b343e58f9e0f921f7c1ed079e171c53787f921b21be41e685e907ba089c52a910b1c5107b60f687d916ea14fc1d6876b214a493c67d858f294634020f6c3ef03da2dd21f7ccaf0b260fba0f6c3ad073607b42c98b7287df32bc36e8cb0854f2dc411dc2a714f20a9c1d4823b0fb20fbc24588fd10223f8c5c443ef9a8639b4867869909523d6c696423b854e2e1c1e78cb321fe227445e85c707de) (ReplayFast.packedGroup 6 0x2c58e8bc517be2d4c1df8be281c316a400580e0823f2a7447b40f187560ec45c640c5823e39a406281db186903160ed81d0815f099c078845d018a02ba0edc11f05aa02940f2811f0b8e06cc3fb41af858e086208fc1db05aa029465b82d5014a171c01181bb03b62b440d78157023e091c056821f0c9d091e29b85a109860a04892809b0d020344784411f83b6171c01181bb1c4a06bc71480c900ee163432787910302430c01284190abe047a0edc1af0b8e008c16a80a503760ef412883e303b61fba10fcedf05de3cb429f8ebb17e9076e71480c900ee170437f90a3098e00946508e5d050906be16a80a503b632dc0ed802305aa02942e381bb07c601dc123821f07960b1c6978ee3040206bc38082671326367a10fc5c7004616940ed81bb07c60b54052821f0b8211648d88401143a308c09c8d9e843f16940ed82d5014a16f410f42478b8e008c03b81bb07c6076c16a80a5048e0b1c77195a304ce301c35f42478b4a076c16a80a50b82087e22c86ff29b5076e01185c70376076c3588e2483b7076c35881050c9d076e35881d18daa171c20a8534834716848d48af3090e13140e2419b96ba2f3c4f48bf882ef2ab47ba40d19f2a087c74a408d81a202320b8c0f90792585c0bb81710a32268c0af417981a2066a0acc56d1761047e01a8ffa820b143c3c880350209008e0d48022820b171c2ad8de71ff500d6886817917ed008e082811f0046143c2e3803514a9008e0118159020a0b5405282c9023e143c18681db1c51042e53481c511a229aa082c1a300460b5405285c70356042c88b8acd04ce04140e887f283b735fca1941a38046047c16a80a50356068c085850f07921bac20285c50dde2a948ab94e705724eac84c8e3d12de08dc4c341d18b8a1bbc55291a522ad068e01182d526c202920acc02305aa558c052413b80ee3be2011c2d5014a042c16a80a50596074408f850f0b8e06a412383790b4638a40ab80230f7e171486c941322ae0a7c24b86f50df653146bf879311121d4c0ac402385aa0294a198379023e143c16a80a503a2091c3c88fcd02ae38a40d483c90276008c6bf826120ee076c15a828f063e0c12011c2d5014a047c28781d1048e38f41bc81570b46008c2ca807f1399008e16a80a5059607440d1837909a2091c10e811f0a1e171c2af842707f6008c46b90a2804737f40118e5a848f519c08241d183a20b540529433023e143c16a80a503560de41e48157006a0dcc09d8285197e45b415a824705750ebe5fa8bef25322f2a1bcc2cb023e0c362878c348597171c0d587f8838f01940e38a80853f0e44163847284a31efc3f7413b872204ea123ceeb2209074616a810b0149066e021848882bf099c8a2411f83520b54052864f00160f243bd8077061a05bc28c40ed8a722f0a052c0ed04a2014c020811f014a06cc0cd8365058e0eec28781d102be23c428283e50b52143c4d785cf1b523b7c4a08bca83a32c8c59283af164d066e1dd836503660b1c123815f11e207420afd00919d254c454740a581da57d408f80ed04a2014c02080a481c3173c6d48f2d288a2f2a052c1b3014902de4a28bc8814b07441b282c702be3b8c7148157050a52fc052921103b603840cd80b683a316a428781d106f215c20e8c5cf0ba6164c23a419b91e223cc804900f2a622a242b78a8c82bf0d9416385a90a1e379c28288f111e6402446681d1076a54c40cd8a8b151a2bfc541815d02be4b440a18d9e83a32c8c5388b25016e2c6c58c81c70595047e07681b30082014c128811f03a223c44a6850f0b5214142b8829f14ae164c2e78da91dbe347c6da85370b26528c17783a3109d0a7e5918c3f164907468049005053e0744593451b973657045fb447597e212cc54643799e5a12cc76f424796422c8c5388b27096614fc7618dc4823f047c0d980ec823f03b4afa804104a2014c2d386ab048e23c4804829f19fe047a123c9af0ae236a42f3411f8d5613444d785a916422c8c5898a71164a2c64259856b0a7e1dbc35292990b7e091c08f883311e60de4495888500aa146c45c8c5b0cae384c23a46ab8a0a23c4804829f16422c8c5388b2516362c6425982ca8b4f03b412880530082169c1e0850f016e0a7c80488f10a0a17049a687e10fbe531430a45a78b4a02dc14f900911e21414a518e2902ae0f8c2e084590fbe500c30a8755080e0c1cb108ee48ae316a496585d10b262fd2282c8090b52143c6f385cf0b262f6214fd4710f1a29ea05bc5a916422c8c5388b25096614fc2c98ebb0ba62c3447994a3299e233405b8b1a81ef168422c80f701e6268c14f802488031efc2e091a687cb528c7388365058e38a40ab8077223a03249088001105a442c913826d0bf2467c9688e111c321c7a076c50504a2143c02980410ae203b420083e50df22fd21f2c05304a21414020857101da100428785c70dc62fe435583e48803143c6f38aed17ea143c5ec8bf90b1e0f92076c04100a6094407685050ae2143c2d384010dc61be657685c7070a17245e582fd05dd1b8e29f8aec8803169c2b885c717ea14fc20086ab870a26ba200c3a90506059c20045a78ae2143c6f38aed17ea2f644fb840188022e722b8c5a9164614fc59283a91e9d14160298041162a03b412883b5175e164c2d38bad05060d540b38bb108022e321e8cb8d2b82))) (q (ReplayFast.packedGroup 6 0x78a202cde9204e4db21f7d3dd0da2197a129c0c304a503762c980dc82d31de40b443e58a7630f21edc58f07dd0f460058b1c877f002c5d3439187864df21c2c59713f902f672c80bc86f3170c4bb41c7838e001a1b8c00b17890c0629b830086d714bc95541478b42051a123c3ab048d0d96621800685a726bc00340a585aa02920e9c13f05a5030e06181d2866f16cc47f431f873a2602186c7e70be502fe2cb8c78817b0e445274003817e000c05e42ef894e4a12171c1ed12990b461dc93bf0a264b22165c5ad1d76204c47f42c9a3364bb2133c5ab04cd0b162d4853f1c3d0af644a9130856b087c99b42ad87360b8c76382a783da225214fc6870dc2201c48f429b9bea2022142c383241d0a0e3a7940685030e0c15e4267875a11e2123c3b9076a33b20e8c95f108e23cc0e885ce843f1abc10ac94d03da0782105d1c311c907b6804900503a31bf4a244085869e02120d7d2b307b631ea0cccd5f0d2d05a652092b282cf23c44799005201e4acc10c411f97e22d6c5a08bcd023e2fd20a6c7431cf1051e2638400823f1aa4253811f0b9502860f086ad014104be17193d7054d042e0748ebe811314fc04440f18c060f7c15d40b787363b1a057c7f31f7d02b627293f281130ec40b385170aca0a0a042c1670e65008e2e289712825003600682d5014a019401183c304c22a9a011c065001a0b5405282610046171c0a38089259a021400589af015a17241bf8699021603c405b8a9527660e743e5894d12ae402480288bd2002173c90c943b015d042e0058b1d162a311c085410597c204bc5f24089801a0b540528065262e051c2e387f9001a008c044800b015a05a42e481048113051c2e387f9001a0b5405280650046528c044814c82d3002c0a3800d05aa02940328261178a2f845d38bdf288a23f440893cf1c4e2ce20a3c1b300c9042e59389d71625019616a80a5001a008c2e3806514a206ea032c0230b8e06ec00682d5014a051c1b592f9001a0b5405281470fb200a43c8803507c63e8a006c06505aa02944f8800c819b15545d14095801624ba006c00d0016008c056809505aa029408582ef02d2066429f8b2317962fdc5fa933713d212a44a680cd1dbd06660b48095001a002c01182d5014a2c7420e8be502c603344a641698216008c0b4853f0a362c8a0b4c00d135e002c0118b1d083a2f845f28be303661b7405b410b801a002c01180ad012a0b5405285c7021626bc2e788f111e6401480781db035e06ec0b18169019a2f3c99b8b5c819b401480483c32c8a278415580cc82d32fd471b8bf882c72f145f1933716a5042e006800b004602b44d785cf11e223cc804900f03b60864997947102162f9204ac06505aa02944f8800d0016008c032870305aa029414b8de70129042e00580c50b22173c92788f1006a401460e8be081eb2c7429e8b16815f13045f240a1830e173c478900911e60ee455b924f27ba512455886850c6e1dc428a88b724420284446400d8046171c0578385015e003403282d5014a03d43778a21284e1fa46da857f02161d4c15640f5815e003429b802301ea2c8c5fa8b5917ee164c1d181631b6a2f8442795c1201e24ec5cd416397ea164c0118b230b42130c0b4900f02c505a64af8847058903d6006853f078a008c032800d0a7e03d42a482d5014a0ef405785a10a6e130c20d88c5177e2d341d18169171e0b1c10a83651da105a62c982d5014a0c544a6816382ae54da07ac689163902be00686d51bcd0226057816901aa07a407a8088801b171c0068023070a019416a80a503321bbc00685a114421294a138e710fd2058c2bf93f90d7a0744320920521320fec0ab850a83a31fa419b41998b8e00340118385033200340d7858d152a164c0e8851b17c107469978283078a059c1aa8b9e835f0b5405282c706ca06bc2c98bf92a563b420d7c365058e0b5405285ad0b9e23c44798891201e2fe45ae94fd11dd0666032800d00460b540528b23033227c459341638dde288425294271ce21fa42c093f90e3a52bc0b1419980462c3459283a30b2616ac9d481990b9e2c4c47982c706ca403ca7e87c8801b0194381802305aa029414b800d13e202569e681ed015a061c2e7821f11e61eec1dc900f156e493c31b8011012a0e8c0f087c915621a7c3088a18801b019416a80a513e2143c9e6802305aa02942e381ed0b5a173c47888f320124014807821f28924f74a1d815d01c61d8c0e8865502d205bc0f481af04162f5c5fa800d16b1082e9e693a90415074601181ed0b5a087c9e681d0843f2fdc5fc8b5d13c62f6a0e8c2d503a20292105cb9d1726278c5a441ed83da2c8a0e8c5ad0b9e23c48029009077a59144f082ab055248ea0d7c3c30416349a0ccc5930b56173c479900f0046171c8528c0f07464afc16840e183a216a44d78bf1164a2d6c5d78bcd07360eac25390cc818b002c14d8bc4816f0f445d340658046031400589af03a216a407088f311fa403c40881db00ca18bc05b913116b60dc45a74065818a26bc01181d101c223cc80788f12012076ca388219058e0b5405283c30b520d94674819903362f3c0d98064833303144d7802303a20384479900f11e240240ed947104320d9416385a900160b540528ee30332099c14281af1b3e07a4038932884332e445a493371739076e4ea8b1883a3) (q (ReplayFast.packedGroup 6 0x2d1c53c8b8514062c42044c1ab0111046e80489848113047c3ec85a9087a0b4cafa81c70ba223dc406882f11e240241bf820f01120e8427583ae811316a40c487bf164a2fd40448b9d133626140718b4125ce097c08d411f831210f416995f5038e002c32785a90ba223cc80781db11e24024a388219130a129c1bf820f0b4612849e8811e887b062421e85a50312129c260864e8653164c97985d106522d62260c9ff20f1129e0c495f50b520dfc10784b309422c945fa80892596087c4789009130a12965ad82d5054b07ac5a0885f039e0d7415244a18b523aec250420f841e2fc2250c4eb16b1123e1308d69207510f613083c10f7e20a48d886ff268a38144dd8d091bdd10763ef841711b10fa6058933c831306ac0c442b58b522fc491f8bee831306240d98029056a0f9623a8052856b06240d980290c9e16a405295f50f7e0ad41e883e512a212cc588829b122a0e8458d8b191906168ca6780df0d32170422c848e87cb06cc01483c50c9d0f462c98b8515120e841e842b5831206cc014864f2bea2fc45928a8d2a62100c80482d3279a23c406f893505690f460878b8516420a6c409878d06c62f540e384af108e14dc21e8bba878b0dfc53c43bfa6da1d1462b4189835657d43df81b3077e06242ea43bf836600345918b11164a2c345908a7109d6240c1e883c527da30da0c4c1b3001a06241df8b8512a229e21dfc5ad03660e841df895125322a2c1bf8a8113120f149f68a82877f2fbc544936d108a1e320c4c3b50b5a2fc45fa8a8d01d21e3420184b32196402416993cd016223c42c6920f0312174a1bfca8d09d62a2a1acc0bd13e901960328a78863319141a341eb9d9607ac0c942fd8b5212bc29e85cc85df0964956406380c605fa150c67305410b9609280ba85c703f46a84089964a02245fa40858366021215ad20f177d021600680b7010a2de415a8b8b03522e24588899f0b2600343d7853f170d0ad60068085055b2de405b83ad001a099e50b86991cda2e22050c5930f7216a40504253a87e0fa4aa842238b2602dc1f48768810b129405b81a9044603541cc85a90b8e091c14d84eb17ae2c8c042821f078e0c642f44247873202dc5fa8b25133e078a111c4a504460a5c0d481671c1a272c5fa894b1645088e252850f08e606a405b81671c1a2fd45918593055a31845ac421f973613ac5ce4215961e2c8c58a835b09b9083e2758bee82f72e2c0b3cbf909d62fda070c2d316fa2f3c5e6817b179503762c88b7516e20bbc5b740b7836602da067c915175d02de00680b716f212941df40b7801a141400580dd170202dc5bb8089170d02de05b80cf01ba00345c48b7d0a0a16b41ce9299170a1bbc0058b8105a60eac070853f277e1ae40719391107903761cc82d30a0a0eac06e82c502ce2f2a06ec00b01b9059e1cc82d30a0a0eac16280e18a0a2fd407088f916b1038605b9317019f14142d680cf02ce03841b8416785a600340298b7d170a2e241ce857281c3033c1698505075616b41cc82c5075d033e00685050016033c5c080dd97c627bc5f040cf85a614141d5800d019e2df41cc82c51795033e28283ab001a02dc2d680cf00a62e246068b470b821bb45c3853f01121ae45bb883d04461f9446482e4819f0b4c28283ab00160e6416280cf16b22fd417e8474819f14142d68399010a0b4c1d582c5016e2e6c1e380d30dda088c3ab8210816f02dc5d8850500162f940068b8b07322f3c2c883ab0a3102de28283b90a2e003400580cf001a037405b80c3970a25b45c440b781ba0b4c06185050b5a06541cc8371041e059c070896d128a02dc4a6420fab82295c0cec96d1731059e1cc85050b5a594c60f889511e24eeca2283591679037616980c3001a1414005816717022e24ae0839d16ee03740ce820f168d059e06182970a0a002c0b389b912962f8a0b3c39905a6030c28285ad2b82037410a816704320b8c2e742158a0a0e64169800b1542129c0ce8895129a50544a7419d83da22441a6826681bb0b4c061850511260dfc52b8699042a5542067cb7d09822f1205bd5c103da099c05b890881870034282800b01862f3c5f28b7517622e2c5fc8c0d053603745ae8bdb094206745e040cd85362f52061c2d30a0a091c00680c317460efc5bc8b63175e0a6c1d08ba5019e2d2c10f80cc819f168c5d1800b09c606742ba8ba1029e1284129841d218d030e169800d0a0a002c0618b6716fa2f145e68399055a0a6c7638b4f178614f40ce8bb281871414006800b0186033c5c08be3181a50fc06e8b53263a12845e8819d176d033e28280c305a6003415680cf17122d1c1ce92f721ae12845bf819d16f5033e169850501860ab400583991d8e129c00685050b5a002c1f2819d1b69030e282800b00a62dac5b9839905362da406182b51689030e2d180d30aea138c0a780c304a604a403380ce8a330b145fb41838732060a28bcba3077e14562c88355175913067068bca86e3002c5ef84c106e114160d4800d1622002c58e8b2509d62c8a260c91517c5129e5a98b5d1c1a2d62252cbaf090f13ac5d6447596d62dcc2758b7088e72dac5b18b751c1a2dc21f2c00b0b8e379c2ad87f30d9e3fe46088d1517f22f8c5fa83e517b111760528041162110767f38978854f3b1c1538af8863f356418f441b87520b120f1c5ad0756) (ReplayFast.packedGroup 6 0x7440468189076e063a0f2cb1926d62c320f1c53f1645078655b86d102c907460468b2483830edc3ec8b25031f164c1aa8b228313023407540e7811a29c2070c5ad03a1023604680e101ce143c1f2417b87421eec2d6818711e223cc80281ed0382403c3e987d103c21f243ba877102e31a143a6891a81c30234073800d011a0f143c6884d12ca03b471b8b870f1a21344b280ed1c6e40244788935108e403c0068a3d01c203d65fa8bbd0b260e84971947281db0034011817a81c3008c07040e78c9e03962c6800a811b01a404680e501ce03b45b4805308ca1c0c044864f16e64c7416f894c81db01a404680e7077203942d285ad0f1a21344b287d30da203b407a864f02cb11642dd8a3529c21b6207ac50f17b2164c6f3836281db1e3480488f10b5a20241fb86d50c9d039e0118b7500461e3480488f117b616b40118ce707ed0396005864f01ca059402940e580160394327408d81da02340738a8507722bfc57e830281cf003407340ed8016193c05280e7950629e414d8a8c81cb0d9451e80ed06c501a60348b2101ca05c40a580e681cb05c407380e500d20624587850f09664dd460289650d3222f42e9947301e9062603480ea82e301a407280eb161e13ec9b240eb80462c9a073c02300d22c9c5878295163103965388069801a039c0348b6e81130ee43dd85ad030e163c29c84bf249e4efc55b92210eea039414f406981d6039c034808902e2193c2c683b908a612cc86386d12ab207ea0b8c0eb00d212cc69280e716e105965b4829b16e503ae07c80e780d2022407395bf01d615f40a583b500d21e34426896501ce4bacadf8bee81d701a407395bf01120d8c075858d1e5905869c4864e81d70d8c3c695bf201223c433e80eb082a2f7a075c80917a9039e073802317e5039e034878d201223c40448403096603ac073814b8b1a193a073c58f01cd03ae01192cb17ed039e0118bda80d329dc53c808d0112039c5448a850b5a4c544b288bd00d2163c2c68a85082a2bbc2f68aea80d30824034858d150901a60348a8481cf02340448465151a00ec1e840dd8742164c153403b8b260a6c1d087bb076a16b40c393150db6039c982820912be25844b290050dce052c25685130a22403c558816502c20b44350869b0e1622c43e480eb08ae22343a0881f104e200c45388b700060fc431e829903f21fec04182dd05b600ea046c023151d0226044808d16ce002c327802301b903e60118b74811b28f404695bf1791023651e8023179d022653b8023151e2a2414a8a80804700340448023031e17140208aa50dde062405b808501f2276c8ab908d170202340b841898046063c02082730312078c011818f008202240058b7d14f251ec4d98b46831f063c05b81e50046014c22e81e3031e06242d683a9016e02240118b87133e0c7a0c4c023171102260068023170a062410981e30312008c044821904e6047a044c1890112171ca794219968e29e44388b7c83c702240118b7883130624052802300a608540f140478b4a533c06b87bf0b82116402390d500a1085605b83a904cd078e0118089014a2de20c4c0230082063a0b1cebb1695033e0678ba2808f41cc014c9d90801008e0f185930f7e008c05b8e4b028600a4174804705b22f82023c16303c6008c01480b70b26392c0a182e901ae1efc14d818917ad00a605b8e4b01121efc5d684eb05b22e9a011c16303c60e842c982d5011200a43ec83c50b5213ac14d8bad17ae063c0118bcb075e12a44d985d106f611d2011c5c509c602245d685c7299e053c10a8b710046125c19c8046842b0ea4a20856717de26946da41e382c608545b9931702c608545b9826117ea02245d7835b07322a3401487d90a7e48b45f88e6701c6078c4d98b24842b058c0448baf042a06a45fa83a91bd2227445e8399151a1f6449a841b177e0b4c4d693cc842b058c0448baf17ea0ea46f4889d117a0e643df8b250b5a29144da8a8d17b202dc06b81898b82483c02841638112058c2c98219016e06240f28bad04a62dc20c4c21902c6164c04485c709d61d140c4899d143606a458e821508aa2c4a0c4c16326da25342758219016e0e843dc808916962e9c0f280890b8e06240d48b148313061c46a81888433058c044818f04322eb45458b5928f62f2c2d2823304e62dc2119c089175a51ec5e585930752410c119876917de304434c94731c1108660b1936d12b2204410c835b07b108660b1936d09d6193c005894d031e0e843dc82d50112171c5a582730b1a105446a818908de15841b781bf1c8d063e04493fe82c708640d4821901122ebc5fa835b07b2225c44e900f117a063c5b9827300160b4c6d48162831f02245d78bf506b62d6c1ec8897201e08641cc83a9031e002c16982c502c5063e0448baf17ea0d6c1ec889910160f342e382470c9e163420a85e917b214bc0c7424781122ebc5fa835b151a0f6444e88bd0f7e36a41898935279a12cc5df845917e20bdc1bc8f1c84332d6c5928bf501122ebc1cc81e301c60be444a900904322a3405b80d50b5a227445e89b517b21efc12385c104f6484c851421981122ebc2e382890f1a2f345b98cb71e3a1fe20c4cb6305de2e32044c1890112084e0f280b6817b0f0424786fb042502260c48089005246c437f9345017a125a044c1ab011257d408fc00d1712))))) (q (q (q (ReplayFast.packedGroup 6 0x236243808980ca01a40068053021e00ec5d78b5b17ea0224327800b03561694592952b05490226042803b17ea0f0c381806900a60a5c3b5808d095212bc5e68bbf2ac611643788b2505ee022489992c9194a2f640ae80e3003a053c66f408d97ea01a46928a9280cb00ec032808580d216ac029810f00760a5c042808d018602540d7834f0fb20dc40668bf1138a0d4a04ac19d1739023603485ab00a6043c072809501ce014c03485ab01ca0254042810f011a2e6405284af177606ac59095c1019d02965f880e516ae271402980690b56025401d8297066e0292046c0e500d216ac02984b3065201a404280530966023401d85ab01ca02541de810f16b62e741cf80eb0c9e06ac592858d279a02e2075c069010a014c2d580e5012a02de01180b6811b16ac046837081cb0214034800d00a6043c3ec80eb096603945c48b770b260ecc1f340eb80a6043c3ec808500d22eac5cc95c101490396029810f0fb201a42d5803b0966023406f80e50742320c34c903a81cb014c08787d900462ebc05bca57152502362d582d30ba223c480292b3173a24545c8408580d2021404680c3016e03345f885930dba2fba066c00d00d20eb4072889d117a16ac029810f17f625b49d293cd0a6e1634327893513562efa061c00d018502de2e3808d079e014c08781bb0fb202dc2598bf1046a033205bc5c7011a0f3c029810f037601a405b81d917e102de03483ad0b56014c5fd82352799023603485ab00a6043c046809501ce014c08780b7096612bc5dd820f019f105432740b780a601a42d5808d012a02dc5f889c516ae164c16580a4816f014c03485ab011a025404285a50046171c3f7832917ea1cf42524095975e058c5d5408d810a00ec1e18261141e533c06f828d0c4e0004025909701e1021603485ab001a014c08782d3038e1744479900f010a0684075408585a601a42d58053021e071c2e888f3201e23c4802800b0c9e003404a82b5010a033c04681ab03b502565c48b8516fa080c5c340858b8e008c3f78053021e002c32781c705a601a42d582b5019e021439e81ab016e2c8c5928095077d03ae5c48b851f362df2073c1ab023d0396728878481c32e1c0d78b9a81730c5484840b7967e349458540a583562c82046c03b077234940528bcb16b254ac2c886a901722cfc070886b2511021601d83b91a4a029448c8bca80d300ec0118069164e0234042956317e50216042802317f2164c0348b27001a014c087803b01da1f643278b5d028a5624647408d804601a4593905700462f3c029810f001612a40068b8b0c9e3bfc5fb408580464164034c0530b5a01a4011800d17162fe41d0810f02ce2fdc32789890b1a2f6a034c5ad004600345c58053021e00ec0058bcf0c9e164425485d111e24024a388b9f17f2066c48a8bf300cb1b3437882610786283c823820d1576072c14740538046014c0d9800d00ca2e245c58b8707162de2032c1b300ca021405b803b00d22eb45f08bf512da0b8c5f740698366019404280b7011a01a41d684050b1a2f8a034c4d1036601a405b408d8b564f340468399075a0d6c36e84790a8a2f62046cbaf08de1d945d24085810a083c0468bad12da2fd2046c4eb1c1a2eba032c1b300462fe45fb8bb113de06a45934053804600345478a8b00ca2a341e285ab07422a144c480e5150501062dd923b0212023201dc03b00a6010401180e716d206ac072847281cf00ec0d5858f00a600ec0118b7500822d8c1418b72811b169422c8a352692107c2c5838309921b5a034cba70b1a2e92029c03b035601a408780530b5600ec020808d01ce164c075864f0b1a03e42939407095e1d3c20a8bb481f32e94524876481d701a402980e70b2600ec02083a1011a16ac27580eb175a43fc2938897095e403c07a40eb8076010407384eb05362f5a073c08d007601a408780530b560104073864f0b1a2ebc1cc90ff113a22f420a8bd907b62efa073c03b00a601045d78e0d17e9023601d806900a60104087800b0c9e0edc2d580a51c1a02342c88bca814b14545d1408d97962eb4254852680d301a401d808d0b26014c0d48a7d0dba2a2a046cb01007501a60d5803a80a700ec020808d07420294034805303520ea42c98023151e43fc44e8769117a1a642c694730c9e0bf45e040a58076010404683a100462f6c98e89590356204487f8bb080d3008c01d8041016e002c32785a9179e2a3c2c884a90a4e415a029c1950046416201dc03b161e01a401d8053164a0edc0d982231629014e075803b80d200ec05280e703662d8c4b68b6f010a2dac05b859300a6163435a8ddd16d1039e01d8b72814b03e401dc18301ce01a4052803b010a062405281b3055906261d080b70b2606cc50b86990f96403ca1f86b5174d00ee2d681890076070405b81b30b1a063c5d341c18742164c05b80e1201e4b8c50b4189842a06cc5bc403b874200ec05b85930366285c34c87cb201e50fc35a8188807702dc232810f007603320c1c0e700d2164c1da80b7004606cc50b8c731761039e04680690306039c04280b717c631842dd8b5b12260afa0c1c0a501ce16b45f881830429063e5ef8183170106262e38d731ada44ec32e40e783662eba046c02317f101a60468b0f011a039c0c483b7038207440f285a5031e193c2c68593011a01a461b81e0831f) (q (ReplayFast.packedGroup 6 0x44dc0c0922b2ac656847a880e481e30cbc836934b217a0cbc0fa834d23d603bc0b480f1150905a60d4818081e30574078816903ed03961e486eb01c90cde13786a71ed10ca61f18f62863f092434043158bea5192189d21f1e750516070914081eb051435380f48607066c099835d02cd0c06a95818285ff3e3c3838f9085fb059c0cd817b246207e2034c59d08b201a217cc643271d0bce31c91ca85df19bc53642ebaac6001a174c5a5000d0b8e630800685bf001c2c6841503560b4c16f836f046a15841b58f6085bf06ac16994210b1a15841b585eb0fe6086499242dd883e071216dc1a901f10b4e0d4828880ef01dc00341b989aa06e2153c3a9054d0b4633d84170d010b2e36183fd225d0b161758342857f01dc36242bb860a0b1c1b942b5884210642ae42ada4e2304a153c3ab17f90a9664f80be853f14eca6a429b836a05ea14cc4c30996056a14ac465000d0a3e1d5952929050a361d195008513001407c4283a8e61ed2138d271099d099e2f88ffe84bf167477242538f56072a123c39300020bfa0acc1590e86051211cc1670a7606ea11ac235000e06840b3817106b6066c0d48e6903f606ec1d580be846b06840b380f906b608ce002819a81ef051c07b8f1c845f0f341084223873a4c02041c0831032230c0f2421f8f56080a0dcc42f1142414c0ec400b801606e210cc00b10cd08560058d668427002c701420f80161e52077c00b01dd08360058ccc8413002cad842038016216a0fdc00b163d07e60058b5483ef002c56c41ed80162db20f2c00b096d078e0058dde83c3002c6db41db8016292a0ecc00b0a99075e005854e83a3002c2a541cb801615420e3c00b19c1070e0058d568383002c6d541bb80162f4a0d7c00b189506860058ba8833b002c695419b80162e0a0c7c00b1a7906360058bdc8313002c5cb418380162fb20bdc00b17cd05c60058bea82cf002c5f4416380162ee20acc00b19a1053e0058cc08297002c66141458016333a099c00b1675047e00584ba81ff002c25a40f980162a1a07ac00b1bb103c60058b0281db0d6486040eb8ab21422073ce35045e37aa072c1c91abe0aea070c7c10f86009a003c00b000d037631093d2819f42744989272819b18fc1c840c7830e09c2062c00b196a334498e8cc281870eac6e940b986a20e1205bc0b706823ef47e087a31ff902de39c88fb1f7a3fcc3d48fc2816b0bcc18080b7016a10b47eb40b788721a3a052ce851ebe045c76040a1822a3bba04ac00b038635f468b835d190d023600581f68113002c34a40858b2e410a029c3a700a501a62db858a80cb16c40c387b90b2e04ca011c1430045014e1d083d31c0215a407f4041875a4baa002c00b000900ee2138080804712fc29d81d6801f16c4522400d88b24602005c03b00a6043c0068069010a003c5c4859300462de41d6800b19c62d1c7c594071cda4ef425787390d3214dc5bd934f2ac610545bf8b11031a193a005c069001a003c5c4859300462de436e80850e06014c087800b16fa193ca3d838c804700340078b89007602140118b7d19c62d1c1d1859300d216ac029810f170e26245bf81ab16220ee41aa814a8047021401d83bd001a003c5c480690b56014c2548a2f13d223c45a3826100ca59145bb80c71621003e0428053021e00ec044800f0c9e00463788040801f01a40088023001e164c36e800d01c102260348023001e164c1cc8011010a1c0c029810f00760a5c005864f035e26845c884a9145e30046ed88f30eea1dc480787c902e21f2a007c023002201a4029810f173a06bc327808d004601a42d58011173a31ec029810f035e227445e864f001602142e8800f2799008e008806900a6043c0448095095e008c050864f014a02dc0d58238814b014c08780a10c9e025425780a5011102de2c680f8814302242c980690b5613ac05085cf175a02dc0d581e2816f004403495c1043d008e02984a9004603144fd8ba2812b02242c980690b56014c08785d111e6403c9b680a10fb22eb40d58094814323c480280890b260044042870300d200ec14b8023256605640d58b13077205ea044c01100a6043c5d780b70c9e0224046c4af15a9022600881ab164a00ec1de8b9d00d201945ad839f221e2fd2032c06907660214029810f00761f64671877905a646d2008c06900a6043c03280890022164c36e81a1095e023405c864e811b014c0348065011200442c986dd034212a4042870300760234050956316450286034806501120374008408d8b260eb42d5803b052e26c45a78e51280e39b495a88950e9a1d0434f8775200a283450f87d2802301a41d685ab00a6043c5ad8e51112a227480288bd263e02342578bbf082a0044327408d80a601a45178bcd0b56043c2e893cd02960046034850f0021022603280690b56014c08780890b26023432780a10356025425780b926da255c45e85cf146e014c087808d0c9e02840348065011206ac04a84af014b029405cc415177902962c980690a864db204ac5930b561744479900f26da2d644e580948143014c087808d0c9e0284257877e814302242c980690b561744479900f26da2eb2046c08907420194034805309d60a6c04684a9095e2f2c5d68b5917ae06ac07a8b23129a07b4050408d811213ac2c9806500d2014c0468b59139606ac04ac2cb1645) (ReplayFast.packedGroup 6 0xcc411b865100e621640e680a901fa009c080959f15121fac3eb84930802437426680b70d662b245838ae3157a1a9c13a41018ca218b407e80270152002407c85b7009e444400080cf087e177c0418081066208dc0398859039a1fb438a849323ae01a42fe87dd0162133405b86b315922b8c0978abc81fb02a400480f90b6e18b402791110002033c21f85df010641b42ff845b0d161a4c348848d016200040e68283059a361453e8a77025e51f453a40a9801203e42db862d009e444400080cf087e177c0408651082602a412186e5092102a601384c52391020e04080090002013c3168083000e194404f8073090a04a40af80f9004a16dc9f984cd0c1e5142041c081009e01cc42c808305560ac4003800128fa05bc09d91268107001c064816881030204316804f00020024159808305520d9494192670ca202a401340c98e0a0dec17f40a987be03f4266806901f1020e04082af06ca4a0c000804f0c5a194424091af07be133409f914081030004067841506ca020c82f80010c5a013c42c8331019e002494180c90282194403991af015203cc012808112e6449a054c001009e18b442c8331019e08dc00483652506050432891af09361274041869920da038c21f807303ea073407c85df021a0084054810126ae133c39687350fca02dc6c28b09153e2b2457182f504ea1b6c55e922f1511043607c80e3004a043404081b1151a29d453b937114f9020e000862d009e216419880cf00120d94941814108ca109c10e8651013e01cc04191d70146048c01281ad19b505062328427043a194404f859d0902020e24e808281930d9494184650012000402780cf084e0cc410e862d0ca2027c42c8141027a12741b180690902020e38f817b0e0a020c0644141809e41b40008073066a0092050c52b0a624fca004c007000218b40278651013e033c0048111021e10fc198823700e621640e685a5014251544578005004202a48ee8193035a06dc0a086990a020abc8368d09016e2eb45ac827516e10286000804f019e0fec316800910b207cc0508c17299d050668c819281933a2474687091d210286328809f022201cc012808102221274917849b00d24fcc0bd837b0e0a1d6c08b8e8c8103133424e8a648013013c004800708fa120c24280730146009408780010ca218b406f8943224e55841b18005028206b424e84cd216a2a62004c001009e033c21f8427066208dc10e862d0ca2027c42c817701420de43d580090102001a004c001019e0a2c000804f019e3bc40048f1f00b618b4328809f1d1205241988237014210fc0bb885906f21eac213821d250646140648669121e244446f881d03ae46fc28785131e164d647bf40c980020524027928308fa120c06783310c5a194404f843f0012094c78f885906f205dc087823700e60dec4f3837101920e0c4b79349242e193c2898f7e86e3013c31692972505052602780010c5a194404f885906f2094c2db814909320dea040c081022a0dc21bdc7050e121c2c7cb43799dea3a3408a8f7686cb0004067828b87f6001a129c485000d05a638f945102f5052624c816880130cc411b804f000218b4328809f019e028421f8177084e087442c80091d123a343d58081082613440e588e1122219a438187090e163a44747868b05161b22040c465090a0d947474009866208dc02780010c5a194404f80cf014210fc0bb8427043a21640048f771de21eac02a818b1e1646fc40d881d11be244412981d70cd2134426b850f2506417c7be848308fa1c1424c91ce80130cc411b804f000218b4328809f019e028421f8177084e087442c81151dea062c3d58edb005a0dc420984d10396237447188e1106e207c48880810cd2002438581491ca63bda1b8c465090a3bdc1b2c70b0cd2243446180fe81433d7c0508e8486c704f48d7435d8c860d66689842486af005c00e809886ab0b4405ac0b508a203921a9c4a301c90d3e51d80e4868318942264339836603e208fc11f24de01ea0cec58d03390cbe35e81c501c25382193cfab065e0c9c5d6432f86be0d5c5c6431d83120d3c0cd416389ca15e2072c163036e03945d041f788b216dc37f91b1093e0424a1740e582c606d40038163035a03940fb8a7f177e2c5c4f986990d4e3d6c5a641f782c60c741a0800717761f9c0d681f681cb2d945df80e5000e13041a040e582c603941978bc106722c5a1a1c07f00a2001a1a0c32f17810ce6a1991ad23610cbe0038bbf15f222540b1832f035a058a197c361162d0c760da816283ef513c65b859d0b7201fc186906b13da41ca078c34d25c103960da83ab073a193c2d8800714fe403400783d701c62d9444a85b706c2463c37f8bc080df039420a832f00de47dc07290bd01e202d429581f705be44f4843831d0672103c20686290b46141a19cc5a500190c762f28e5f1cca10dc6f941f7a3ee42f407880e50a5602d4197806f03ee44f4843831d00fe01a218ec40f26a610320fbc32f00de19440fb908a81e31944197806f2116058c0fb815d03ea0cbc0788bc1171e0d3458b94491092220c18e876d177907de30b800682d31c7c0bd40f1865e41b4072853323610396197927720da03948d891f5196e46c4037832f2152060484183e32b2a21ea072c0f11b5a47dc85e8fe708a2523c197906d217a47bc312832f20da))) (q (ReplayFast.packedGroup 6 0x76c3cf87a50f563d0c7a08f33013e001c05d859d0c9a110c84c8ee5212a18ac1b3878e813f143c01b805b1e8a3ce479d879f1e861e947a09217046e14ec0dd800707f6119479a860d055e229c461807b9e6e0c4c07f405b806e3ce411b807b0892016a03dc0371e7208dc287823d000e167403d8f43241a1e6c78a8f41088218742db8ee508b201a486e860f027a24f4909407b806e3ce411b80070b3a119429d864100f63c5422484411cfe3cd402b8031055622b440f803b043a3b9404f8f1280f7190401b8f39046e001c287823d00f63d043d48f3306661e4c398806880f7190428780370e5647fc8e98793128e0cfc77384490495016e0ed80371e7208dc29d850f0376001c1fd85a103c2190402d8f1504123ccc11a87a91e823d148ff90990fd20cfc08f405b83b6078432080371e72001c23282370a7606ec1fd8f351cfe00c415588ad103e143c02b803b00fa08740878f37022a0a24770807b00b6127409081a28413474c199965f0a05078601b8f39000e14ec0dd82371e8648343b7876b0f461e6c78a818903063ccc7a0832b0c3a51cc0b78605042228e20edce7f006e3ce411b853b0a1e3cec3cf87a50f563d0c7a08f3323a23cac12792ed00b2001c59b805f07f63cd20e3d06325d90486320872b23fe34dc3c9409f806e3ce407286710e063cdc01880ff118241948b5809f0555047e1258ee6813f13448348f40812f134c8b590530395017e018860d12ba001c40b84650241010e345805e806f047c04b8f350086111c73f8031006e3cec79b809f1216419414a90de838718c40e0c49d1e7d027e0e0809f006e3cec04b8f350c1a3cdc021849d243e3cfc31882b083833b8402180371e76025c79a84471cfe027c79b82951265027e02184471cfe3cdc01b8f3b047a087497682311e66027c770811501f204a406a8006813f466c9119258812f10fc021c0371e76010c73f81f31e6d010e04b8f33006e3cec11e8f3704c63cd48a980430f2e479c0338f4101323cac7a187990e4e087404f842501761edc2f8849b13da103a04fc0371e7618d428785251e2a007c18b917c812f00dc79d834d1e6e098c79a91530086479c0338f4101323d0c3d38727043a09343198fe70ca249d4287809f1e2a18941878f3d0efa1c2c473809682434194154411f8bba3d1203dcf4500b61fe41f182c11e660824099405b860646dc7994037888a047c73f8f3704ea00dc8bc8f34806f087489f8f15088a00dc08f807b047e3cac090867303823d0c00f8861107e0c5c31d8e7f04ea016c79a8ee1111629647268f048383047c73f8037088a08f485c80130b6e3cdc13a8f35082227b492d4121823e39fc321844511da3cd413a8f3680f708f4125807b1fcd047e01b9165047a01ee28e8069000d00de321913f088a08f479b833b006e3b8408f916527e2019c28e8f350242070c03d8577038e452c33f91671e82142c30d8f051e7a136423481c08387048408f833b1e863cdc3218445204605ec18f8f4106a63ccc3ce81e08243047c8b28445047a20e208fc0371dc23cdc89f8f15088a39fc19e8275022a119479a888b22ea45e47828703043a047a01bcf37227e3c54222823d00da0d7401b8e7f04ea3cd444591750c3e45e4278928d1e0a1c0c10e90bf1d7a119408b811e806f111452c823d107208f49f88f3506763d0c222849d1e7e18dc0368f370c8604848a5867f22ce3d04303861b1e0a1c9c79e84d9006e1a1423481db0415048611e93f11e6a0cec7a18445093a3cfc31b8a590a1e3cdc89f8f15043a09241208f3306160d1c795913503863c1423581211d79071e79f8f431e2a038c91d833d0492090418583471e560ae414e81c6867b038c79b8e7f04ea045479a80f90e5e496a19dc4450a46157a03dc7171e89016e89f8f1500b6111410e91c710c620741248e7f022a09d403d8f3511163c12082c7f91e89030e0b881a102f6066c06181f8806b00d40824335a1de17da0a6c59702990cc691e92152466419a0e7c1cf03f10c7603c8132861b0a240cd42ff8d3240a217ac64909710bce0bd86a703f10b9e11b818c859f1cac173405f8c8e017a162c8c301fd0afe1bb87e28567109c33042b1884e19920f2c42703c9076621381d883af109c0eb42af884e0fc2155c42707e50aa621383f483a3109c0e841cb884e072a14fc4270cd103fe21380fe81cb10c4072428b8866039203cc07901c90a1e2a380e4850712c40724275885a0392131c42b01c9094e21b80e4846f1504072421b887603920f9c43901c9073621a80e4835f1964072416f8b8210720b4c3c7058905261d6829e828339a415f409f81c2027a080c1010c9d017602e82f281bb191406e413b8a5a296a097c04d081e10442768c6a824716cc131410d945a0c32080c1a9036a06ba07ecd11049d033e21480e480a70c740cd81f9037606243a78052818f031c0bd40c98b2e06ea054d2df1fc5020e07780f8810306cc144404f8b2e43dc2704009800e0004040862d0ca2027c00480d502510026041906d01020024000804f019e194403988590c5a03e42db80a928a2104c064849f0b0a1a3401382cf08c2009407e821b067a262c14381f281fb0b3c316804f082635547e691f303e647f419d828681931c7c0648a888153002407c85b70c5a013c8888001019e10fc2ef80830102) (q (ReplayFast.packedGroup 6 0xe6c522813080c301bc0308be480df0044003406180b62ec41cd8183000e16dc0a98e7c80bf2fe402d8bb107562f6c05f8bf680bb06d40c1405b836e060a02bc4fd1d0101560e284de808b344c52c4043990a32243a18c8a807f121438c80b4807751440034033822204a407c40318062094c0728f6e80633a1c0678e88805b06f431c805d0d0a217443285ef2471007e01b8f39006639fc03d801f006639fc01b805700b23c54795802d00de3cca016c0331cfe0164795865100ae3c5401680371e721ea43d18f41216e3d0a00fc01f005a016c20a818c803f001c0198e7f007e3cec2208f350062190c01b8f39005a010c7a1879b1e821e8c7998465008a087411f803b1e56205c40a863b20ca4074155801f238e135478a83091e0a04d4038817d0362298a022c59d1e8a4f547724043808600fc79d802d00b600cc73f80371e72110479a80311c7e00ec7a0881b11be07642688852808700fc79d8641005a00cc73f80371e7208740218f330f5208947a08f451e5618743958ee70e32009c37b9258808700fc79d802d00b600cc73f80371e72110479a80431e8245ac26988a911be0762021c03f1e76110402188530c3a1904721859b23fe4eb417d8e0a808700fc79d861d006639fc2208f35006200b402d80371e7241a426881d911c6207c03e810f0512382a01fc02d006600dc79c86530f561e7c7998f43017600b401b8f390f3e3d0c3d28f41006639fc003805f1e6a18a41fd9068805b00cc73f802d1e6600fc79d825504622cfa01fc02d1e6600cc73f803f1e2a015c01b8f3900aa3d0c906830f0086075c22088db11c63cd479b901d1076207c0188ded1c7605b403e8f2b1e0a04ac08b811500e63af477080450d390156021800708ca00dc79c80331cfe059c2ce84411e6a00c404b80a31e8213448e08ee4808700cc73f803700f63ce2016c0331cfe00dc79c807b007e3c5402a8f05006639fc0168057006e3ce4021864308823cd479b84d50396028c4718469103e3cf401d821d27aa3d12021c0331cfe0154782802d007e3c5402b80371e723cec1018f351e6e018490680bb0076206c40e88df1222072c14f84d70e160c4c7a080431e7901860198e7f00aa3c14016803f1e2a015c01b8f3903ae236c471883b103e462c030803a80ab00cc02a8f37014202ec79d8037016a45dc7a0860b1cfe3ce410d803f1e2a001c07f81d70a1e048440e8911053e438c18986351e8a478c7954121806639fc02b803b0056486a07fc0331cfe00dc79c821b007e3c5402b88e311c2207c488803b053e00ac3858ebd090a3cf205dc21d038d02860198e7f006e3ce402a8f3b043600fc78a8057241a075c471881f03163af4015811700f90186184821d0591015601b8f39006639fc03d80331cfe00dc79c84411e6a3cdc01880971e82187402a84d101fd015617d80331cfe00fc78a8057006e3ce43ae872b241a075c471881f00fa045c90d403f806e3ce40198e7f007e3cd40728f370062018475e846b022e0154050807c80ab02ec10e80331cfe015477080591e5600fc79b80611d7a045c82a80f9023f42540034061806e3ce40198e7f007e3cd4072803100c203fe0e588dd20ca0a541554061806e018479c40bb806e3ce40198e7f007e3cd40728f3701763af407f881b11be01840e540ff806e3ce40198e7f007e3cd407280711e6e02ec75e80312786043c08a8ee1033e1274309911b1e7e3c1414b84d50396237446d9065122e491c15585e30bc212ac37040bb81ca11ac08b93c30143206446181e4807f00cc73f80371e7201ec01f84411e7501ee1298f36807f00cc73f8653007e08749768231226e3cca01fc03f122202ec03d403f807e03fc0198e7f006e3ce410d800707f6194c11e90e3053e182c3048f411e7a028423d84811e6e473c24c831281ff00cc01b86530c6a18cc7958f4300de095484640bb806639fc016802b24363c1203dc8c7103a001c23280331cfe00dc79c821b0ca600ec02a8ee1093a01ea01fc653006600dc05a4033823e110c01f8f37023e00dc79c8f350066112479d87ab0c1a1e943cf8f331e823d0c8f28f2b0c6a06e478282fb0c563cf4234870b0176087415882c5121902ee01b8f390066047c2248f3b0f4a3d047a287ab1e6600fc79a81b923723c12030c4d5104500ce79a80331d7a047c05d809f023e112479d81c300c1027e033919680c300fc08f80371e72087444380ff121d00ce79a8121007e3cdc08f80371e7200cc23581911dc2018404f84d51e0a143410e84491e76426c832890b053e1274189409f813e07420c8c11f01c602ee20a80ba8243047c20a82e481ff237c0eb403f8a1e0b9401f40a38396027e82982aa807f03fc01b803f1e66016c0518f1500de3cac28780bb013e18e40e040ff8886047a04fc05b0a1e02ec79b811f1e6a03fc75e8449093a027c79d40ff80b6028c78a803f1e66143c05d8061006e3ce4309951d1e0a087412491d51e75028e08f803708923cec2218f350c1a00fc799920d23ca3cac31a850f1e6e02ec24e831305662434461829501fd00fe28780bb00c23cdc08f80371e7208f42248443093a3cec79a8f3f06261eac10f86310ffa3c1475e803f0146009409c8191235d047e79b80371e7208f406781cd1e6a4fc479d409f86261ff202dc50f006e3ce411b805b1e76) (ReplayFast.packedGroup 6 0x1c0d680f9063a026c0d585a51d120a0c0bd8e090fe602540c2402d8c36187c07f810b0c3e186c30e802d007203e40228af32c26001a022c00504323df201cc0450ce600b4085861f0c36187433a857b0072088406b800680733de40bd80f5041a05c4b0986a7029605641438fe0805b042c30e8f7d007218840858f370ce605ec016861d0cea1584055830705c2063c352819d0abd02ae30f861b0ce613d4772820d0316088201cc62102163cdc016861f0c36187433a8607043a3ebc7e88fed007249a442b88ab0ac2134414a80aa81eb03d40f140ab80720fe2022c61f0c363b9400340318a4245fa016c2490216188430f861d0cea087400f8f6f1efa00c47ba8e31227e3c7c0888f0b0bb600b424c8114805b042c30f82490cea00c47ba8f6f043a188400f861d1efa44fc78f81111e16181c30d823f1e9a176c7188113008a3bc47bc80ab13323dec15c802d052a33e208ac4930dbe260a089c61f049219d4018810b1eea0874310801f1ede18747be913f1e3e0444785861b0bb63b92088c4d90259042e085867300f9042e30f861b02163c44003410b800e19d414180f90c3e186c12f40ff84be001a079c35b2776267444a8563290103b63c18fcc81d70aec1ba40e581763a747db81f322f23f12060c0e5018209d41318e9a81cb3e9474c828b1f59030674b81f31f4d02ee74e8fa904ea3eda057c58d000d02ae79b8cf100723a7a054c2bf0fc1028e7fa81f31fc902860508fd91fca09d475940a181423f541298ea68143033c0728eae8133168400340778b3e168c03b81b306d6158446a87f31f19025e11a836b0ac202ba03bc59f0511006e0f4817300ee009200ac1b311aa1fcc04b8015003603040798e29006610548aa836b01320d9c7df4097836608d2047c6cb041a3e72040c3a10f721f3412c8311129901ee03d83cd000e1164139808100fa57d44e486ed1e3a08bc11a81a102ce0b7c0f68a43020e1d8c326818d075203e42338425000a06ec0cd82ff295d02063818081004606b404482da810306b416f407b835a05c201dc023164629c403d807d0102038c04781af050600ec3688b250e1e24b44088925201e21ac58a94091636025c58687cd162238a405896251ca1025e58a839d0e1e24b440880a9161e4b149e78e33162500ee04080e3007607ea047c08101c6008c58a81fb0b72001c05183cb01420e9c589808f161a098406f84970596283c30080ec811f008c5918b1500f601f459280a1074e2c4c353808f12aa226ca0487cd21d60f6458d8b110e723b62047c02300f601f404080a3164a29c4050838110da20344828113011e025a050c023162a001c0fd80a11645028e58a81fb000e2c8c58783a901432c9420c80bf163615640ba82848103008c04080a1164a2c541ce8b0f07522c8c0038fe3017e225c58d816f10d651cc90783e9161902860408023162a07ec591864f000e2c9437f91b128a204243b180a116160d7c2338b1b241e051c1c140a183f6001c5928b23162a46c43b186ff28a211643df907905ee01a410083df138604f409f80a11635023e8d88763000e07ec0118b25162a01ec03e859d1646193c3df86530cb62c2c047907900d2287458d8201027604fc050cc6708cd023e2ac83fb02ea02d4033808f0706009486a80ab02bd025e0038b2500f601f438886990d4e0bc4586408180f601f40fd85b91646193c3df8237035e02040fd945d000d0206538828303f6008c0038b0f08b202043689451280643bc52c944d212a27ac0568fde81032c543878923125a21cc408931a80f707ec0038a270fce251c03d8f1c804706cc0db81670102063400382890336008c0dd8c61012d008e00394cf004605c204bc1b701f203bc12881670512066c0c68081000e533c4d68171001608dc3a285c108b213a41908f88810306cc0db81f9031a001c0508167010257d40c181710ed60e8c0d581fb1c6e257c4b0900f1016025c0f680a30e8a0c32051c7c70d3251cc8f7823726f1025e0db80812bea060c0b3818d01f206ac08581fa810306dc0c681ab03f603e4040817102ce066c17681890b6207e403e86a705fa1f3400580970266253408d81ec814306dc0c681f9035607ec0dd81670ab602840fc807d037614ec0b887430d4e0a247c4875f1f090286afa818302e20e8c0a64097830e0ed412c953105ae211a03ec07d17e2025c0bd8007175606b43358b2080fb025c03e805e812f06dc0bd407d812e01f4590409797e20a6c5d583ab17de1efc1ce817b000e2a248d980bf112a2f54804845902c254c4147861916dd01f60d6817a80f7001c22c85b90f7e16742c58007035a01ec24e93a280f7116466d85b90f7e1cc428f84cf13da419c24e940280e3001c0388459289e533c06f82cb211e419a038c0070b6e3592037d0e11e4d01860c0820f1e4d017e0c186d317f2016c5d8805f16ba060c003839d2366225c80785b71eb6533c06f86990d864254aa8812f0b2e26b45ed405f97f2016c5d883ab00be2fcc030808517b5018602d8bb117f2017c5f986a7030601845ba89f30261018602d8bb117f2017c5f980070b1a2f942d881830b6e1f7c22c86a7073609bc0da8a8f201a44c407188971136127c807880d0da209ec30187c70e1a101c39c8283031603aa02fc05f000e16345f285b100b62ec40308b750306)))) (q (q (ReplayFast.packedGroup 6 0x11c0d286cd0b3e019c0168025071e014c15c804d235d014e00185b70b3e0694130802d071e1b3403380250926162c026c1390071011e00181b50b3e077a00dc01b0073533c003402da7c20ada015c61b131d006e13083c3141e006c003964f12b6180a00dc0030017002c06c804d023d006684a80028017001c06f8d9a800b06dc001c01900ee068403d81fb0756001c0b88003001605ec00287f902ce3e5405f81af02de06ea002c077034201ec0fd83ab001600140b8839d07ae225400d817b01f2014c3fa805d2c72307c0f6401b800e01dc03d80190da200140b881a1073a07ec1d580f907ae225480293630306059c05f8047294606ea00cc00b02f600140b881f90d4e01dc0d0807b03f60eac00380f902ce08d406182231cd20322001c00501f206cc0448003003208fc11a8f6c803301dc00c800b046a1fe47b6401980320dd416a800b000634e404481710c8a037433d8f130c3e002c0bd800501f23e8400f8f9d1ee62b1435286a702b2326200cd25900050056340802d0cf1000e015800501f2000c0938221002a002c16840158006001407c8091049200b400586790c7e00543f7805b003207b40928f9e802b00b4005800501f2000c04886790c7e17e4080824900f601642af803900c6006c00a816880c701ec10781811e4100ae001800b000a03e4015802d0122190c33c405b8016001407c87ef00a60494a2f8f9f03d90166005866728321fe2015c00300161a042278083000e00148ec80f88037002c00280f9005a092404881108033000c005800501f200b412480910cf204040664015859a018a001c00b00ee001407c87f90032000c04780d500161fe476782351eda00540168367048a023408281f904ee3e7413386c70cf2116c86a401580161fe40b8808305e63e72001c00501f2034c00c800b0056000c043868102d6005400d402b80ee016c001c00501f201dc069826f046a002c3fc801906123d5c74a8f6d1d9e01641ba802b043a09140828c4d08ca000c4108825203a215c0ea91c680b7002c00280f90ff20db404a86a2803301dc00587f900b601dc11a800b000a03e43fc80530032023c7b6836f00d60dca00cc7bf000a03e4069822100324c24148831b010209147b6408980161fe2041c00b24f902060058d8d1e25002e0028339001501de00283388017068400280f90016060c05580f7000d002e1e787cf02e21fcc00587230e4a1b4434c8235073a0eb41ea8edd112e158c0f7400b80ee0f3c3e78171073a00143f98053075a03e411a83d5112a225c8049005201e002c9ee936301c61b4439086990c36459487587cb02521ce42cc818b01aa034c656821480ef0f3c3e787f300a639040418081082a01dc20f91790cfe033c30d8f8d0dbe1c82041c3cf0fe602bc046408180a619dc1b38077012e077407682ee80eb02d491e92ec80a71fcc029406b81aa0504725826b02d6096a029c00700a6001407c94cf00b60b641ca8e2c80c311642dd832e80a70684003800501f205c402d858d082a0504029405b80f60182025cfb90026481a01cc2e702cd00ce3aa82ce800b0014005c07b03f500160b8800503360e840198007001605c40b3810f1e3a57d407181a1051203cc0cd40339452008c0c180070b4a16cc0ca800b021e004463081ed02ca07e4074823a8017002c044802305be07ec00384590a1e059c07782510466043c0b094cf02e206ec019814301720622005c17b03f2022401182df03f6059c11982d5001603a40b892310e8a031c0408133066e0da40c4400b82f602240118167046603bc0f6800b13fe46c40c4841502020d440d783288067008c08780830fde0f8c0bd803303e21b4401c81ed01d2012c63481f5054621e4407811d082a0a0a025c3b501d205ec08780830fde07c4368878904a20f8c002815d032e211c425900f105e21dc08e8119040a44a425580b11caa012c31384628097031413d814e8073043c4d480828067008c05781b7198a00cc02d83bb036e043c0d5800502e2001c0fd803901be533c630808307c6048402580bd0602366a025c58d1ad500e600385a5036e0014019805b00ea043c02581eb0071012e2d281ab0e7a0da4025817303260e0c06d806b26f63692025c12b0096000414c800c82570da4826824b005a191410080e127da35aa090c0070b4a064c002819b002e055402581bb0452574498e825704c225340f680e9147d00ce0db8033000d016e003812b01c606dc0d581212bea07ec0c4805b0b664f7442689652562059a090c5a5036e001408781ab01060f8420a858d024104ae0db8032824301fc0b881fb0312066c0dd800d0f72061c1d883a105864c742c3953f129900ce03a817700ea00cc2d285bb08b2105418e8253043610847bb8383005a263c9a4411ba89a100422c909513d628e4a0b81f71daa0cd44ca41158436073474441139d1a3ddc1298f82819f3e040678f728223040418c867882031a04016904481ff155c8d0407b80f603fc02f81a103520a240ca81670336383416f8100821716bc1d69003263d03fe16f802281eb188407540ab82e206cc03d8235034206ec0b387b103f5025611c8ac6808b13bc93c4029835a0b4c0d48007035a00a41928039803e01140994029807206b407c80070356533c06f85a518c226b48398029042501160e7819a8073) (q (ReplayFast.packedGroup 6 0x1c84029847b27e6005c00984090559007e451926a801b0f0c07c4009843a00ac01e91790012004c20c80590056002403680af00261064006802f0846007c21084070201016610e8411000200fa017c6250c1d003604685f50fbe1042004c02b043a45e401783fd082e003400f806900e61334013843f001200f467983e300b2018c35d82070fe101ce015821d22f200bc1ff843f001200f467980631fee192a02cc02b043a45e4017843f007a002402c86c100e9016610e808d005645e40178009007a0ffc22c8077082e0ff402c90dd003e01a43988cf5004a0fec06592ec80b307142ec871e805f01fc0158459011a01dc10e8059000249c40174059843a00ac01e803f81e6044a01ec06723d900ae03b821d20e6027c015800d009a02d2015c21d0c8600aa006c0ad043a000415a800908b201dc006803d23da10fca548078807b02b410e8001056a002403b907301b65792006c00d015a002410e952d295201a4054844504d10036056821d00020ad40048459001a005c01b919701ae0364af14037803210fc066400d843a000415a800908b2023403b89a323ae00641a0843f295200bc156800c8013194401e8009003f03841fe807e80130874004801f007a0ffc1fe919b064601a48cd9259078619440398281099a0512004c03700120874039801f24b245cc8d881151fcd002610e8073007a47b4328802b0012023403b80370b1201ea01bc21d00e600f48f686510056002422c8077087e00dc9388fe6807b087403b80730ca200ac839803f08b200f410b92711fce111c004804d01a100fe8cb80b4807b51fc31185f5043a007c0398009007a008400b8005130e0dd201ec21d000201dc83986510056002403984591346547401b827100d100de0738036805703fc930844b0c3651fa00fc21d003e45e410e801f0ca201dca3f90730c3600ac034925f0c3600f48cd9259078601cc046807700f600fc8cc8383027a04fc1a2403d80e601dc22491ed06ae41cc4d1809a803f0874004807300ee007c8f69073007a024c03b807323da41cc01e8f2300b1002600480da803f044400f822b045a3a32088c111003d0456046807700f600443f84111ab723a12087c40b016903ce08a8e8b03e63dd206dd47f2466006200ed42f003a4d5a069c6430029030e00d864e8153132c07940a7a166036a043c0c3011e021c05380d30152326c003807708b21f72061c0c3000d03de859807a81db071407640f5980603a463740eb87562b0a072c0ad000d0306040872281530c5406994c4814f0224837402f80ee04049f9930d005e005c00982ac80f30ab4034406b9d4e07cc7ee403988b2023404e402d80ce440c01680ae8067491400c402f88f641d2006c07f0019008e2ae8001800202540114001805e0dd40ab80010122190c930914b01e900be0488001009a006c04d86430cfe043c0ab80a68003013400080910036026c04a809901ee3f9c01780c1064e0b1c019838f223a139c8d78cf313ce29ca019c2c71fce314c4fc402f8066024400d809b000203dc04a809902ae01ac017864d114a467c07781a6805f024400d80010066013404a809b007200bc74a406b8122006c04d800101ee055c714803306e60b1c04a8fe700d6026417a8649092601e41a5838f09e6162c075923302c6001a03cc315065a089c8cf87dd04ca32b2019c3730122006c04d800101ee01ac0268095196e0f1c9ca950f08fe1bcc0198e2902ae03ac05481e7221500be017807900be2cfc3b58b38805f2a141ee805e8003013404a8023003602440008375005e026c0724001800e13e4272800106e6091c03440a9810e02a2000c00709f2139427b82c7060a0004034410f805e0392024c049240e4a040b19184821b1474034410589ca01a2080d51100d2012420885f50be2299c26740ff8c8602b422c93d522f2539207cc3751a4e0dca07bc02f06ea0302079c4c70ab903be036835881db009c0e48198819748f494180cb23bd013e3a1804e81bb3b347be81171d25000e08d800281b703fc00140d98662000a038c071000503560fb800280d301a400140d3939e000a067c89f000503364f580028193043400140c78e92000a062ca270005030e4a38002817b282400140bb88da000a05cc361000502bea288002815b513c00140aba222000a052c8eb0005025e2da8002812b154c00140918ab2000a047c557000502362db800281131f9c00140878b72000a041c1ad000502063f6800280f7177c00140778b3a000a035c5d70005018e10e807480bb1dac0854059824e02d2029c0ad261900e601c80531d5a098c75a4053851609d47f440399fb63a940f98fd2805b000c22c859d20ba05e401e87a12129006e0da8002801700e4001800b0036338c003401b800a016c00d82010f7e0f2c24b81d30dfe016483b401b80060014130859f0036014c0038ce301be533c02d87bf0b720f2c24b82f1005a425c0e9813727e606941be815a80b7000c3f88070805b000c0038ce300a600b400d87bf0b72125c17881d30d864fcc1aa40598006167c8d740538072000c0da801b000a0dbc0df802d035a014c2ab855900b2062c05240598d9e060422f90e11e51014e001801b000a0dbc0df802d04c2167c026805301be51f403f85d70d0611ec05d405384c20a4c05d404d8bba000a016c00304c2) (ReplayFast.packedGroup 6 0x1c0048c0900263d6c4d6800b0d322c6c07d88b4801f001c00180c317ea16c40038013073a358400780e3015e1bfc5b840038f7e10542c6802b000501063df801c8037006c05340018002034a01fc00100b500ee00d803a80230a0c008400f801e004201cca53002100de4f38010806b0234028403393e60042016c0b3002100960748010803b00043f84017800201f200acbaf007a2d2c1468ba4802700145d6400b81be002a008c00700263d6c00d80108027006c0088015006a009400184150832105c35d803300362a1400a8035004a000c22c808305ee037ca678045005a3fdc00c90a1097a3b8c538866314f5004653a8001003600940088a890106005c1d58a83010a2a32001c0370006241ca4380188007006c000807701a602d48c3930d008a004c295801d0992107c23886bb000500dea3f951102a200fca439510804b00d422c802528e651fca888477111e00e2012c015006e01042f88025080e186c261834901690106046803503fa00dc01a8041011a000401a8019006e11643df938909fe01b421294cf04cd010604680450fbe00e430a949d020e50ba01cc08d0036116402287df01aa22fa01bd20f006a051c2c14035800200540568011079e1fc2016c01b1e8d005e00d8a70802b006c00a8017003600545418027811a01fc4f6800101a602540168052802f02445414015802a020c00b801b009a00440388a7100be02e415e8a74802f020c26880168043006c8778419223600da00bc01b011a1efc047804d196e011400b93570042336c09f81390486463ca67826d0fb60e5a00bc01b011e013402280172a1e01ba00bc1810276543a008c01b000a29f2000c01b0002005c043805f0072193c0138a9b0021009e00d8a8b004e020c59140278036005c043805f000200441ce961f112a00e4327810b006a512c024808a8023006c00880010072193c00b808700be09e45fa40118036000401c864f002e021c003805f17ea0eb40208967102239440218b5a800300040408bad0036004400080390c9e020400b808700be29f4ade8965109a54c4052401180ae001c0468017002247bc73e84590d7a1adc20b802700660bdc1ef4057800202045b1400ba0a2002a01cc415002d000600380010542005c00887230072183c019808d002e039421f80c7056a0e0c00c4055811a0e4c5194053809a0d3a025c07714390126091800080270ffc00940478b5e052200ec5290039011603b840080870e1c0004039ab220002018c09102e9009604c93b480471cb402240178036005c00280830046017c0128a7115062a2c53e8a8d077230941ce92bf069a0e944a6943f112229da012c02300be001c0028017010600940188b15164a0eb47288fe3161a338c5874031802e0014011805f004a0ee401888470086403c01c4043811a0d0a01cc039175a2ebc5a5962f174900e67288b5b16b250245a84031811a0ee4003800527ba28540718e7d16c62dc4014cb73017e2da2012c007000a020c44a8897201e02e458a8b1b164a502459140238036001c0648017811a006c003848b231e01b422c82e900fe163403489310072131c1c18e290912492c20487a100021b0407e40118cee0002006cbd915f2225405c800680030004046800d000e39f422c81030212004401182f7087e105c012947f00660712006c029001a023400086f1018a005c06080071cfa00240718c09194e32246548a2327b90036006808d0002005c02380b5000e39f422c81030212004421283ff07fa009401980ec802f039438c917928fe001a006c01b011a0004014800d01ee033c00b400d8c86193400d8081005217c42fd808d00021bc43288417083e108c04d807f016a010c24a803100ae02dc0068372808702342f880b5025e463c9098577021e07fc2838e2907d500a6175800180520b8c00086e905f2006c00086e90bf6011c03b86d90c86105c011803e802f1ba42fd808101821c84336922905ba00e2000c005000e0004044808d002e16343ef8054802f002402580430092005c63a8ca7289632a2021c01b0012010c55440498012012c64f8b41073a00248d980bf112a02e464e40018036023407b8001000e0024024804b9636302c6048c03054e02fa024c01b011a03dc00080070012005c0218049167d010e004845900ee011c04680430096123406e90dd0389012e00d800901ea1164046906b28060fbc64640498036001c0048c9f011a03dc0008017008e2d0405f8c712c96512c8358c9c802f006c5488ab3156a2aa41528aae8027005c0098409182500f65d786a7169500ce3e084cd00d100c66d8817f0156409200ac04d002900be05d8015803600bc00a80670066001a017c01b0f42005601780150062001c757826300963a9a018c07f051607cc7ea803d000d00ae086855c802b00ac75b802f00fe001c3218015009200c402c402b805e01fc0158feb00a6001c024c0770c86012401880ef231d014e030802e805700bc029802b00c300c4069800700b3190c03b947f08b21c4c030809c805700bc003803101a601fc01580498062034c03b87130092475a029c00704ea01ac017804b80fe00f601e81050ab900f603f810c805f0284017803d00963fac1298eb68097086c0e68eae807b028401780a31d6500be0178097017a01ec03b90be805f02b4025402b80ee))) (q (ReplayFast.packedGroup 3 0x3c13f40098016001c002800d008201a425e845905ee0024174803f135a533c7ad80df0006050c09c80230d320064061804b00aa056c1f685b100222e940278bae8023002c1d58029006600e40788b40801b01c400281950036030c05d8007001a32dc05680bb088e008401b400d8016001c002805f0172253400a8047001900060058017035e00440008f76801f097441a801f04f9002e041800b00260f3c007803f00260f3c00e8bf5002603ac0038017073a46cc44a80b919aa02140178dcc8017004c1e7800f003a03ac003801718ba02b40058c19010a2c6c05d80268017001c005807f0069003e0078b228017) (q (ReplayFast.packedGroup 2 0x10540614009801616c40028017000200240068007003a003c1d580110026038c01280af0dfe00a2009cd6107124032007c0070002003c008c0310b06483a007c00b000a005c000800916962ebc1d1803d000e00340208069097a11945d280150a76165c032874312a62554467886d09b600b41f680190162) (ReplayFast.packedGroup 1 0x20c0048001000e000c01d40018012001458a80090016001c02f8001082a2c7402e8e0d008e0e6c5888b1b29462c32004c0010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40080 : (runProg 6 (evenMask 217) (s40080,get4 s40080 0) p40080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h94 h99 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s40080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z4322,Z967,Z967⟩,⟨Z1752,Z5196,Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6084,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3572,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1120,(R (R Z4742 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1967,(R Z5360 u124 124),Z1967,Z1967⟩,⟨(R Z2679 u124 124),(R (R Z6806 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3769,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1355 u94 94),(R Z4896 u126 126),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2182,(R Z5570 u126 126),Z2182,Z2182⟩,⟨Z2835,Z7155,Z2835,Z2835⟩⟩,⟨⟨(R Z561 u76 76),Z4035,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R Z5747 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,Z4443,Z992,Z992⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5232 u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2552 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3620,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1170 u24 24),(R Z4782 u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2041,(R Z5406 u126 126),Z2041,Z2041⟩,⟨Z2745,Z6841,Z2745,Z2745⟩⟩,⟨⟨Z380,Z3825,Z380,Z380⟩,⟨Z1386,(R (R Z4933 u12 12) u76 76),Z1386,Z1386⟩,⟨(R u99 Z2220 99),Z5608,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7336 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4073 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1507 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),(R Z5783 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3061,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3428,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z4546 u126 126),Z1025,Z1025⟩,⟨(R u99 Z1847 99),Z5278,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2603 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3690,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1254,Z4813,Z1254,Z1254⟩,⟨(R u45 Z2090 45),Z5476,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2776,(R (R Z6971 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z455 u77 77),Z3860,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1407,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1407,Z1407⟩,⟨Z2250,(R Z5648 u126 126),Z2250,Z2250⟩,⟨Z2953,(R (R Z7509 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4102 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5840 u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7720,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4683 u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5317,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2649,(R Z6616 u104 104),Z2649,Z2649⟩⟩,⟨⟨Z296,Z3730,Z296,Z296⟩,⟨Z1322,Z4853,Z1322,Z1322⟩,⟨Z2161,Z5527,Z2161,Z2161⟩,⟨(R Z2810 u39 39),(R (R Z7083 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,⟨Z1435,(R (R Z4967 u12 12) u76 76),Z1435,Z1435⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5700 u126 126),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7636 u24 24) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z923,Z4206,Z923,Z923⟩,⟨(R u80 Z1642 80),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2490 49),(R Z5867 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,(R Z7800 u104 104),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3331,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,(R Z4362 u126 126),Z971,Z971⟩,⟨Z1756,(R Z5205 u124 124),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R Z6185 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z174,Z3585,Z174,Z174⟩,⟨Z1131,(R (R Z4747 u12 12) u76 76),Z1131,Z1131⟩,⟨(R Z1972 u104 104),(R Z5370 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2694 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3793,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R Z4902 u124 124),Z1360,Z1360⟩,⟨Z2186,(R Z5578 u124 124),Z2186,Z2186⟩,⟨Z2846,(R (R Z7227 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4043 u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),(R (R (R Z4989 u12 12) u76 76) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),(R Z5752 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3044,(R (R Z7670 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨Z999,Z4475,Z999,Z999⟩,⟨Z1829,Z5249,Z1829,Z1829⟩,⟨(R u113 Z2556 113),(R (R Z6449 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,Z4788,Z1186,Z1186⟩,⟨Z2045,(R Z5416 u124 124),Z2045,Z2045⟩,⟨Z2750,(R Z6856 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3830,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1391,(R (R Z4937 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u99 Z2229 99),Z5618,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2916,Z7350,Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4078 u12 12) u76 76),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u29 Z1555 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z5788 u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3068,(R Z7696 u64 64),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,Z4586,Z1035,Z1035⟩,⟨(R u99 Z1854 99),(R Z5296 u126 126),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6508,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3696,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1286 93),(R Z4823 u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R Z5497 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2783,(R (R Z6977 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z483 u12 12),Z3866,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1411,(R (R Z4954 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2259,Z5658,Z2259,Z2259⟩,⟨Z2962,Z7529,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4107 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2440,(R Z5845 u126 126),Z2440,Z2440⟩,⟨(R Z3181 u64 64),(R Z7731 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z4711 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z5324 u124 124),Z1936,Z1936⟩,⟨Z2653,Z6640,Z2653,Z2653⟩⟩,⟨⟨Z308,Z3737,Z308,Z308⟩,⟨Z1330,Z4859,Z1330,Z1330⟩,⟨Z2166,Z5537,Z2166,Z2166⟩,⟨(R u103 Z2819 103),Z7093,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z3974 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1444,(R (R Z4972 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u45 Z2301 45),Z5721,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3004,(R (R Z7640 u24 24) u88 88),Z3004,Z3004⟩⟩,⟨⟨Z929,Z4219,Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z5983 u24 24) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3299,(R Z7806 u104 104),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z4386,Z982,Z982⟩,⟨(R Z1762 u97 97),Z5212,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2527 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z186,Z3596,Z186,Z186⟩,⟨(R (R Z1145 u88 88) u94 94),Z4768,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1976 u104 104),Z5376,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1374,(R (R Z4924 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2193,Z5593,Z2193,Z2193⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7240 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4061 u12 12) u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1493 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z5758 u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3048 u124 124),(R (R Z7674 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3397,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,Z4498,Z1009,Z1009⟩,⟨Z1833,Z5261,Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3661,Z247,Z247⟩,⟨Z1192,Z4794,Z1192,Z1192⟩,⟨Z2049,Z5430,Z2049,Z2049⟩,⟨Z2755,Z6863,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z421 1),Z3845,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1395,(R (R Z4941 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u99 Z2233 99),Z5633,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2933 113),Z7499,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4085 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1565 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z5802,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3075 u64 64),(R Z7708 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3488,Z87,Z87⟩,⟨Z1039,(R Z4610 u124 124),Z1039,Z1039⟩,⟨(R Z1870 u104 104),(R Z5301 u126 126),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6529 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z286,Z3716,Z286,Z286⟩,⟨(R u93 Z1299 93),Z4831,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,(R Z5501 u126 126),Z2136,Z2136⟩,⟨Z2787,Z6987,Z2787,Z2787⟩⟩,⟨⟨Z495,Z3875,Z495,Z495⟩,⟨Z1417,(R (R Z4959 u12 12) u76 76),Z1417,Z1417⟩,⟨(R Z2268 u12 12),(R Z5669 u124 124),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2970,(R (R Z7572 u24 24) u88 88),Z2970,Z2970⟩⟩,⟨⟨Z900,(R (R (R Z4113 u12 12) u76 76) u126 126),Z900,Z900⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5036 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5853,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7743 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3534,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1101,(R (R Z4734 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1945,Z5333,Z1945,Z1945⟩,⟨Z2666,Z6656,Z2666,Z2666⟩⟩,⟨⟨Z329,Z3758,Z329,Z329⟩,⟨Z1341,Z4867,Z1341,Z1341⟩,⟨Z2173,(R Z5548 u124 124),Z2173,Z2173⟩,⟨(R u103 Z2823 103),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R (R Z4976 u12 12) u76 76) u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2305 45),(R Z5736 u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3011,(R (R Z7645 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z933,Z4239,Z933,Z933⟩,⟨Z1733,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1733,Z1733⟩,⟨(R u113 Z2506 113),Z6004,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7820,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z4423,Z986,Z986⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5219 u124 124),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2532 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3616,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1160,Z4773,Z1160,Z1160⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5389,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2734,(R Z6831 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3820,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1382,(R (R Z4928 u12 12) u76 76),Z1382,Z1382⟩,⟨(R Z2211 u35 35),Z5604,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2877,(R (R Z7320 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4066 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),(R Z5772 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3054,(R (R Z7679 u24 24) u88 88),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,Z4514,Z1018,Z1018⟩,⟨Z1837,Z5268,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z3672,Z263,Z263⟩,⟨(R Z1197 u88 88),Z4799,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2053 u39 39),Z5449,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2764,(R (R Z6889 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),Z3855,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R (R Z4946 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2243,Z5643,Z2243,Z2243⟩,⟨Z2946,(R (R Z7505 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4097 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1569 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R Z5809 u126 126),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7712,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R Z4666 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5305 u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2645,Z6560,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z290 78),Z3724,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1311,Z4844,Z1311,Z1311⟩,⟨Z2156,Z5510,Z2156,Z2156⟩,⟨Z2794,Z7039,Z2794,Z2794⟩⟩,⟨⟨Z505,Z3879,Z505,Z505⟩,⟨Z1424,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1424,Z1424⟩,⟨Z2279,Z5688,Z2279,Z2279⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7580 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z908,(R (R Z4119 u12 12) u76 76),Z908,Z908⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5040 u12 12) u76 76) u126 126),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2471 80),(R Z5863 u124 124),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3244,(R Z7753 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z160,Z3542,Z160,Z160⟩,⟨(R Z1116 u24 24),(R (R Z4738 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1950,Z5339,Z1950,Z1950⟩,⟨(R Z2675 u124 124),(R Z6712 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨Z1348,Z4875,Z1348,Z1348⟩,⟨Z2177,(R Z5556 u124 124),Z2177,Z2177⟩,⟨(R u103 Z2830 103),(R (R Z7115 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z557,Z4015,Z557,Z557⟩,⟨(R u29 Z1469 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z5742,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z943,Z4294,Z943,Z943⟩,⟨Z1737,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7831 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z968,Z4326,Z968,Z968⟩,⟨Z1753,Z5197,Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z6096,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3575,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1121 u24 24),(R (R Z4744 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1968,(R Z5361 u126 126),Z1968,Z1968⟩,⟨(R Z2680 u124 124),Z6807,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3773,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1356 u94 94),Z4897,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2183,Z5572,Z2183,Z2183⟩,⟨Z2840,Z7160,Z2840,Z2840⟩⟩,⟨⟨(R Z562 u76 76),(R Z4038 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R Z5748 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,(R (R Z7667 u24 24) u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,Z4447,Z993,Z993⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5242,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2553 113),(R Z6420 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1171 u24 24),Z4783,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2042,(R Z5409 u124 124),Z2042,Z2042⟩,⟨Z2746,Z6842,Z2746,Z2746⟩⟩,⟨⟨(R u80 Z381 80),Z3826,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1388,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1388,Z1388⟩,⟨(R u99 Z2223 99),Z5610,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7338 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4074 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1509 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5784 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3062,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,Z4562,Z1029,Z1029⟩,⟨(R u99 Z1848 99),(R Z5282 u124 124),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6496,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z276,Z3691,Z276,Z276⟩,⟨(R u29 Z1255 29),Z4814,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5489,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1408,(R (R Z4951 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2253,(R (R Z5650 u124 124) u126 126),Z2253,Z2253⟩,⟨Z2958,(R (R Z7510 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4103 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5841 u126 126),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7721,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z4686 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),Z5318,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2650,(R Z6624 u104 104),Z2650,Z2650⟩⟩,⟨⟨Z300,Z3732,Z300,Z300⟩,⟨Z1327,(R Z4856 u124 124),Z1327,Z1327⟩,⟨Z2162,Z5531,Z2162,Z2162⟩,⟨(R Z2813 u39 39),Z7085,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z529,Z3884,Z529,Z529⟩,⟨(R Z1437 u12 12),(R (R Z4968 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2297 45),Z5701,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,(R (R Z7637 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z924,Z4207,Z924,Z924⟩,⟨(R u80 Z1651 80),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2491 49),(R Z5868 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3261,(R Z7801 u104 104),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z979,Z4366,Z979,Z979⟩,⟨(R Z1759 u97 97),(R Z5206 u126 126),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2524 49),(R (R Z6188 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z177,Z3589,Z177,Z177⟩,⟨Z1140,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1140,Z1140⟩,⟨(R Z1973 u104 104),(R Z5371 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3794,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,(R (R Z4921 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2187,(R Z5579 u126 126),Z2187,Z2187⟩,⟨Z2852,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4054 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1489 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5754,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3045,(R (R Z7671 u24 24) u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z4478,Z1003,Z1003⟩,⟨Z1830,Z5253,Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R (R Z6451 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,Z4789,Z1187,Z1187⟩,⟨Z2046,(R Z5417 u126 126),Z2046,Z2046⟩,⟨Z2751,(R Z6857 u104 104),Z2751,Z2751⟩⟩,⟨⟨Z406,Z3831,Z406,Z406⟩,⟨Z1392,(R (R Z4938 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u99 Z2230 99),Z5620,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u113 Z2921 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4079 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z5797,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3072,(R Z7705 u104 104),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),Z4601,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1858,Z5298,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6516,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z3707,Z283,Z283⟩,⟨(R u93 Z1287 93),(R Z4824 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5498,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2784 u126 126),(R (R Z6978 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3868,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1412,(R (R Z4955 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2263,(R Z5661 u126 126),Z2263,Z2263⟩,⟨Z2963,(R (R Z7567 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),(R Z5848 u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3182 u64 64),(R Z7732 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z4715 u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1937,Z5326,Z1937,Z1937⟩,⟨Z2654,Z6644,Z2654,Z2654⟩⟩,⟨⟨Z314,Z3739,Z314,Z314⟩,⟨Z1335,Z4861,Z1335,Z1335⟩,⟨Z2170,(R Z5540 u126 126),Z2170,Z2170⟩,⟨Z2820,(R (R Z7095 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z3975 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1450,(R (R Z4973 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u45 Z2302 45),(R Z5723 u126 126),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3005,(R (R Z7641 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z930,Z4227,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z5984 u24 24) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3300,(R (R Z7807 u64 64) u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,Z4399,Z983,Z983⟩,⟨(R Z1763 u97 97),Z5215,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2529 49),(R Z6264 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3613,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1146 u94 94),Z4770,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5378,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u113 Z2720 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z3811,Z357,Z357⟩,⟨Z1375,(R (R Z4925 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2199,Z5599,Z2199,Z2199⟩,⟨Z2867,Z7307,Z2867,Z2867⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R Z4062 u12 12) u76 76),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u93 Z1495 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z5759 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3049 u124 124),(R (R Z7676 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u24 24),Z4499,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1834,Z5262,Z1834,Z1834⟩,⟨(R u49 Z2577 49),(R (R Z6468 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z250,Z3665,Z250,Z250⟩,⟨Z1193,(R Z4796 u124 124),Z1193,Z1193⟩,⟨Z2050,Z5432,Z2050,Z2050⟩,⟨Z2756,(R Z6868 u64 64),Z2756,Z2756⟩⟩,⟨⟨Z429,Z3847,Z429,Z429⟩,⟨Z1396,(R (R Z4942 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u99 Z2235 99),(R Z5635 u124 124),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2934 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4087 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R Z5805 u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3077 u64 64),(R Z7709 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z88,Z88⟩,⟨(R Z1040 u88 88),Z4618,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,Z5302,Z1871,Z1871⟩,⟨Z2628,(R Z6540 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z287 78),Z3718,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1304,(R Z4835 u124 124),Z1304,Z1304⟩,⟨Z2150,Z5502,Z2150,Z2150⟩,⟨Z2789,Z7016,Z2789,Z2789⟩⟩,⟨⟨(R u78 Z502 78),Z3876,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1418,(R (R Z4960 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2269,(R Z5670 u126 126),Z2269,Z2269⟩,⟨Z2982,(R (R Z7575 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z904,(R (R (R Z4114 u12 12) u76 76) u126 126),Z904,Z904⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5037 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5855 u126 126),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7746 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3536,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1102,(R (R Z4735 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1946,Z5335,Z1946,Z1946⟩,⟨Z2667,Z6668,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z330 103),Z3759,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1342,Z4872,Z1342,Z1342⟩,⟨Z2174,(R Z5549 u126 126),Z2174,Z2174⟩,⟨(R u103 Z2827 103),(R (R Z7111 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z554,Z4002,Z554,Z554⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z4977 u12 12) u76 76) u126 126),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2306 45),Z5739,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3012,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z934,(R Z4243 u124 124),Z934,Z934⟩,⟨Z1734,(R (R Z5053 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z6008,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7821,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z4434,Z988,Z988⟩,⟨(R u99 Z1799 99),Z5223,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2549 113),Z6388,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3617,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1161,Z4775,Z1161,Z1161⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5398,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2736,Z6833,Z2736,Z2736⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3821,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1383,(R (R Z4930 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2212,(R Z5605 u124 124),Z2212,Z2212⟩,⟨(R Z2887 u104 104),Z7321,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4067 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z5777 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3055,(R (R Z7680 u24 24) u88 88),Z3055,Z3055⟩⟩⟩,⟨⟨⟨Z61,Z3422,Z61,Z61⟩,⟨Z1019,Z4518,Z1019,Z1019⟩,⟨Z1838,(R Z5274 u124 124),Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3675,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1198 u88 88),Z4802,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2054 u39 39),(R Z5451 u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2770,Z6927,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z3856,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z4947 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2245,(R Z5644 u124 124),Z2245,Z2245⟩,⟨Z2949,(R (R Z7506 u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4098 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5810,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7715,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1050 29),(R Z4667 u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),Z5306,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2646,(R Z6568 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z291 78),Z3725,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1316,(R Z4846 u124 124),Z1316,Z1316⟩,⟨Z2157,Z5516,Z2157,Z2157⟩,⟨Z2796,(R (R Z7041 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z509 u76 76),Z3880,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1426,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1426,Z1426⟩,⟨(R (R Z2291 u76 76) u124 124),Z5693,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7587 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z920,Z4194,Z920,Z920⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5041 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2474 80),(R Z5864 u126 126),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3255,Z7757,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3563,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1117 u24 24),(R (R Z4739 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1956,Z5342,Z1956,Z1956⟩,⟨(R Z2676 u124 124),(R (R Z6719 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z335 103),Z3763,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1349,Z4885,Z1349,Z1349⟩,⟨Z2178,(R Z5557 u126 126),Z2178,Z2178⟩,⟨Z2831,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z558,Z4022,Z558,Z558⟩,⟨(R u29 Z1470 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z5743,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3021,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3021,Z3021⟩⟩,⟨⟨Z954,(R Z4302 u124 124),Z954,Z954⟩,⟨Z1749,Z5193,Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6060,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R Z7832 u64 64),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z4347,Z969,Z969⟩,⟨Z1754,Z5198,Z1754,Z1754⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6124 u24 24) u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3578,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1127,(R (R Z4745 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1969,Z5366,Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R (R Z6818 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨(R Z1358 u94 94),(R Z4898 u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2184,(R Z5575 u126 126),Z2184,Z2184⟩,⟨Z2841,(R (R Z7203 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z563 u76 76),(R Z4039 u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R (R Z5750 u124 124) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,(R (R Z7668 u24 24) u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R Z4458 u124 124),Z997,Z997⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5247,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2554 113),Z6432,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1172 u24 24),Z4784,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2043,Z5411,Z2043,Z2043⟩,⟨Z2748,Z6846,Z2748,Z2748⟩⟩,⟨⟨(R u80 Z384 80),Z3827,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1389,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1389,Z1389⟩,⟨(R u99 Z2224 99),(R Z5614 u124 124),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7341 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4075 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1553,(R (R Z5005 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5786 u124 124) u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3066,(R Z7689 u104 104),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z4575,Z1030,Z1030⟩,⟨(R u99 Z1852 99),Z5292,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2605 113),(R Z6504 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z3692,Z277,Z277⟩,⟨(R u29 Z1267 29),Z4817,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),Z5494,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2781 u126 126),(R (R Z6975 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3863,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1409,(R (R Z4952 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2254,Z5654,Z2254,Z2254⟩,⟨Z2959,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4105 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),Z5843,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3179 u64 64),(R Z7722 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5320,Z1924,Z1924⟩,⟨Z2651,Z6632,Z2651,Z2651⟩⟩,⟨⟨Z302,Z3733,Z302,Z302⟩,⟨Z1328,(R Z4857 u126 126),Z1328,Z1328⟩,⟨Z2164,Z5533,Z2164,Z2164⟩,⟨(R u103 Z2816 103),Z7088,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z530,Z3885,Z530,Z530⟩,⟨Z1440,(R (R Z4969 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z5708,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3000,(R (R Z7638 u24 24) u88 88),Z3000,Z3000⟩⟩,⟨⟨Z926,Z4211,Z926,Z926⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5046 u12 12) u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2495 49),Z5938,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3263,(R (R Z7802 u64 64) u104 104),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z4371,Z980,Z980⟩,⟨(R Z1760 u97 97),Z5207,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2525 49),Z6216,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z179,Z3591,Z179,Z179⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z4749 u12 12) u76 76) u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z1974 u104 104),Z5372,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z347,Z3795,Z347,Z347⟩,⟨Z1369,(R (R Z4922 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2188,Z5580,Z2188,Z2188⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7231 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4055 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1490 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5756,Z2329,Z2329⟩,⟨(R Z3046 u124 124),(R (R (R Z7672 u24 24) u64 64) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3393,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,Z4486,Z1004,Z1004⟩,⟨Z1831,(R Z5255 u124 124),Z1831,Z1831⟩,⟨(R u113 Z2558 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,Z4790,Z1190,Z1190⟩,⟨Z2047,Z5426,Z2047,Z2047⟩,⟨Z2752,(R Z6861 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R (R Z4939 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2231,(R Z5622 u124 124),Z2231,Z2231⟩,⟨(R u113 Z2927 113),Z7494,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4082 u12 12) u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z5798,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3073 u64 64),(R Z7706 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),Z4602,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1859,Z5299,Z1859,Z1859⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6524,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3708,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u93 Z1292 93),Z4825,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5499,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2785 u126 126),(R (R Z6979 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z491 78),Z3873,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1413,(R (R Z4956 u12 12) u76 76),Z1413,Z1413⟩,⟨(R Z2264 u12 12),Z5662,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2964,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2964,Z2964⟩⟩,⟨⟨Z883,(R (R (R Z4110 u12 12) u76 76) u124 124),Z883,Z883⟩,⟨(R u93 Z1595 93),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2457 u16 16),(R Z5851 u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3183,(R Z7741 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3531,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1091,(R (R Z4722 u124 124) u126 126),Z1091,Z1091⟩,⟨Z1940,Z5327,Z1940,Z1940⟩,⟨Z2660,Z6648,Z2660,Z2660⟩⟩,⟨⟨(R Z323 u39 39),Z3741,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1336,Z4864,Z1336,Z1336⟩,⟨Z2171,Z5541,Z2171,Z2171⟩,⟨(R u103 Z2821 103),Z7096,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z536 u12 12),Z3983,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1460 u76 76),(R (R Z4974 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2303 45),Z5732,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3006,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3006,Z3006⟩⟩,⟨⟨Z931,Z4231,Z931,Z931⟩,⟨Z1712,(R (R Z5050 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z5992,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3310,(R Z7809 u104 104),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,Z4402,Z984,Z984⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5216,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2530 49),Z6276,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3614,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4771,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5381,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u113 Z2726 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,Z3813,Z360,Z360⟩,⟨Z1376,(R (R Z4926 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2205,Z5601,Z2205,Z2205⟩,⟨Z2868,(R (R Z7308 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z724,(R (R Z4063 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1497 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5760,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3050 u124 124),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3405,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1015 u24 24),(R Z4506 u126 126),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1835,(R Z5265 u124 124),Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z251,Z3668,Z251,Z251⟩,⟨(R Z1195 u88 88),(R Z4797 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2051 u39 39),Z5438,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2757,Z6872,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z3852,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z4943 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2238,(R Z5636 u126 126),Z2238,Z2238⟩,⟨(R u113 Z2939 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4094 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z5807,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3078 u64 64),(R Z7710 u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),Z4659,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1880 45),Z5303,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2633,Z6544,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z288 78),Z3719,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1307,(R Z4836 u126 126),Z1307,Z1307⟩,⟨Z2151,(R Z5507 u124 124),Z2151,Z2151⟩,⟨Z2791,Z7019,Z2791,Z2791⟩⟩,⟨⟨(R u78 Z503 78),Z3877,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1420,(R (R Z4961 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2270,Z5671,Z2270,Z2270⟩,⟨Z2992,(R (R Z7576 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z906,(R (R (R Z4115 u12 12) u76 76) u126 126),Z906,Z906⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5038 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5857 u124 124),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3237,(R (R Z7747 u64 64) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3538,Z141,Z141⟩,⟨Z1113,(R (R Z4736 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1947,(R Z5337 u124 124),Z1947,Z1947⟩,⟨Z2670,Z6680,Z2670,Z2670⟩⟩,⟨⟨Z332,Z3760,Z332,Z332⟩,⟨Z1343,(R Z4873 u124 124),Z1343,Z1343⟩,⟨Z2175,Z5550,Z2175,Z2175⟩,⟨Z2828,(R (R Z7112 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨Z555,Z4007,Z555,Z555⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z4978 u12 12) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2312 45),(R Z5740 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3016,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3016,Z3016⟩⟩,⟨⟨Z936,(R Z4246 u126 126),Z936,Z936⟩,⟨Z1735,(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6036,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3314 u126 126),(R Z7822 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z4435,Z989,Z989⟩,⟨(R u99 Z1800 99),Z5229,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2550 113),Z6396,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3618,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1167,Z4777,Z1167,Z1167⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5402,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2742,(R Z6838 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3823,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1384,(R (R Z4931 u12 12) u76 76),Z1384,Z1384⟩,⟨(R u99 Z2217 99),(R Z5606 u126 126),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z2888 u88 88),(R (R Z7332 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4070 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5000 u12 12) u76 76) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R Z5780 u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3056,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3424,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z4531,Z1023,Z1023⟩,⟨(R Z1839 u35 35),(R Z5275 u126 126),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2600 u35 35),(R (R Z6484 u24 24) u88 88),(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨(R Z271 u14 14),Z3677,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1199 u88 88),(R Z4810 u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z5458,Z2083,Z2083⟩,⟨Z2772,(R (R Z6947 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z4948 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2247,(R Z5645 u126 126),Z2247,Z2247⟩,⟨Z2950,(R (R Z7507 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4099 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),(R Z5811 u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7716,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),Z4675,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1906 109),(R (R Z5310 u124 124) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,(R Z6604 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z292,Z3726,Z292,Z292⟩,⟨Z1317,(R Z4847 u126 126),Z1317,Z1317⟩,⟨Z2158,Z5521,Z2158,Z2158⟩,⟨Z2802,Z7054,Z2802,Z2802⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1428,(R (R Z4965 u12 12) u76 76),Z1428,Z1428⟩,⟨(R (R Z2292 u76 76) u124 124),Z5698,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),(R (R Z7633 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z921,Z4202,Z921,Z921⟩,⟨(R u80 Z1638 80),(R (R Z5042 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2480 80),Z5865,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3258,(R Z7758 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3564,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1118 u24 24),(R (R Z4740 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1957,Z5347,Z1957,Z1957⟩,⟨Z2677,(R (R Z6736 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z336 103),Z3764,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,(R Z4886 u124 124),Z1353,Z1353⟩,⟨Z2179,Z5558,Z2179,Z2179⟩,⟨(R u103 Z2832 103),(R Z7136 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4023,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),(R Z5744 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3023,Z3023⟩⟩,⟨⟨Z959,Z4310,Z959,Z959⟩,⟨Z1750,Z5194,Z1750,Z1750⟩,⟨(R u113 Z2514 113),(R Z6072 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,Z7840,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3329,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,Z4350,Z970,Z970⟩,⟨Z1755,Z5203,Z1755,Z1755⟩,⟨Z2522,(R Z6140 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z173,Z3581,Z173,Z173⟩,⟨Z1128,(R (R Z4746 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1971 u104 104),Z5368,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2693 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3787,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1359 u94 94),(R (R Z4901 u124 124) u126 126),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2185,Z5577,Z2185,Z2185⟩,⟨Z2843,(R (R Z7215 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4042 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z5751 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,(R (R Z7669 u24 24) u88 88),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3380,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z998,(R Z4462 u126 126),Z998,Z998⟩,⟨Z1818,Z5248,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6444,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1173 u24 24),Z4787,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2044,(R (R Z5415 u124 124) u126 126),Z2044,Z2044⟩,⟨Z2749,(R Z6847 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u80 Z390 80),Z3829,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1390,(R (R Z4936 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2225,(R Z5615 u126 126),Z2225,Z2225⟩,⟨(R u49 Z2895 49),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4077 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1554 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z5787 u124 124),Z2382,Z2382⟩,⟨Z3067,Z7691,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R Z4578 u124 124),Z1031,Z1031⟩,⟨(R u99 Z1853 99),(R Z5295 u124 124),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2612 113),Z6505,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3694,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1281 93),Z4820,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R Z5496 u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2782 u126 126),(R (R Z6976 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3864,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1410,(R (R Z4953 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2256,Z5656,Z2256,Z2256⟩,⟨Z2961,Z7528,Z2961,Z2961⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4106 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R Z5844 u124 124),Z2435,Z2435⟩,⟨(R Z3180 u64 64),Z7730,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3512,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1082 93),(R Z4702 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1930,Z5322,Z1930,Z1930⟩,⟨Z2652,Z6636,Z2652,Z2652⟩⟩,⟨⟨Z305,Z3735,Z305,Z305⟩,⟨Z1329,Z4858,Z1329,Z1329⟩,⟨Z2165,Z5535,Z2165,Z2165⟩,⟨Z2817,Z7092,Z2817,Z2817⟩⟩,⟨⟨Z531,Z3886,Z531,Z531⟩,⟨Z1441,(R (R Z4970 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u45 Z2299 45),Z5720,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3003,(R (R Z7639 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z927,Z4218,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5047 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z5981 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3298,(R Z7805 u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,Z4378,Z981,Z981⟩,⟨(R Z1761 u97 97),Z5211,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2526 49),(R Z6232 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z183,Z3594,Z183,Z183⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4750 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1975,Z5373,Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,⟨Z1370,(R (R Z4923 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2189,Z5587,Z2189,Z2189⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7233 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4058 u12 12) u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1492 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z5757,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3047 u124 124),(R (R Z7673 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z4494,Z1005,Z1005⟩,⟨Z1832,Z5259,Z1832,Z1832⟩,⟨Z2575,(R (R Z6456 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z244 u77 77),Z3656,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1191,Z4792,Z1191,Z1191⟩,⟨Z2048,(R Z5429 u126 126),Z2048,Z2048⟩,⟨Z2754,(R (R Z6862 u64 64) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z420 1),Z3835,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,(R (R Z4940 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u99 Z2232 99),Z5624,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u113 Z2928 113),Z7498,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4083 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R Z5800 u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3074 u64 64),(R Z7707 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),Z4607,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1860,(R Z5300 u124 124),Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6528,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3710,Z285,Z285⟩,⟨(R u93 Z1293 93),Z4826,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2133 u97 97),(R Z5500 u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2786 u126 126),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),Z3874,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1414,(R (R Z4957 u12 12) u76 76),Z1414,Z1414⟩,⟨(R Z2267 u12 12),Z5663,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2965,(R (R Z7571 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z894,(R (R (R Z4111 u12 12) u76 76) u124 124),Z894,Z894⟩,⟨Z1606,(R (R Z5028 u12 12) u76 76),Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5852 u126 126),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R Z7742 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R Z4730 u126 126),Z1095,Z1095⟩,⟨Z1943,Z5329,Z1943,Z1943⟩,⟨Z2661,(R Z6652 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R Z326 u39 39),Z3756,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1337,(R Z4865 u124 124),Z1337,Z1337⟩,⟨Z2172,Z5542,Z2172,Z2172⟩,⟨Z2822,(R (R Z7107 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z550,Z3986,Z550,Z550⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4975 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2304 45),(R Z5735 u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3009,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z932,Z4234,Z932,Z932⟩,⟨Z1723,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2505 49),(R Z6000 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7811 u64 64) u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z4414 u126 126),Z985,Z985⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5217,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2531 49),Z6288,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z190,Z3615,Z190,Z190⟩,⟨Z1148,Z4772,Z1148,Z1148⟩,⟨(R u103 Z2019 103),(R Z5388 u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2731,Z6829,Z2731,Z2731⟩⟩,⟨⟨Z366,Z3818,Z366,Z366⟩,⟨Z1380,(R (R Z4927 u12 12) u76 76),Z1380,Z1380⟩,⟨(R Z2210 u35 35),Z5603,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2871,Z7310,Z2871,Z2871⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4065 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R Z4997 u12 12) u76 76),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u45 Z2335 45),Z5769,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,(R (R Z7678 u24 24) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1017,Z4510,Z1017,Z1017⟩,⟨Z1836,(R Z5266 u126 126),Z1836,Z1836⟩,⟨(R u49 Z2586 49),(R (R Z6473 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z260,Z3670,Z260,Z260⟩,⟨(R Z1196 u88 88),Z4798,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2052 u39 39),(R Z5441 u126 126),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2763,(R Z6873 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R (R Z4945 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2242,Z5638,Z2242,Z2242⟩,⟨Z2942,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4095 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5808 u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3105,(R (R Z7711 u64 64) u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,(R Z4662 u124 124),Z1042,Z1042⟩,⟨(R Z1894 u39 39),(R Z5304 u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2639,Z6548,Z2639,Z2639⟩⟩,⟨⟨Z289,Z3722,Z289,Z289⟩,⟨Z1309,Z4838,Z1309,Z1309⟩,⟨Z2152,(R Z5508 u126 126),Z2152,Z2152⟩,⟨Z2792,Z7024,Z2792,Z2792⟩⟩,⟨⟨(R u78 Z504 78),Z3878,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1422,(R (R Z4962 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2273,Z5675,Z2273,Z2273⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z907,(R (R Z4118 u12 12) u76 76),Z907,Z907⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5039 u12 12) u76 76) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2468 80),(R Z5858 u126 126),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3242,Z7748,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z154,Z3540,Z154,Z154⟩,⟨Z1114,(R (R Z4737 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1948,(R Z5338 u126 126),Z1948,Z1948⟩,⟨Z2673,Z6704,Z2673,Z2673⟩⟩,⟨⟨(R u103 Z333 103),Z3761,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,(R Z4874 u126 126),Z1347,Z1347⟩,⟨Z2176,Z5554,Z2176,Z2176⟩,⟨(R u103 Z2829 103),(R (R Z7113 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z556,Z4011,Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z5741 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3017,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3017,Z3017⟩⟩,⟨⟨Z941,Z4266,Z941,Z941⟩,⟨Z1736,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6052,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u124 124),Z7830,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z4442,Z991,Z991⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5230,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2551 113),(R Z6400 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1169 u24 24),(R Z4781 u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5405 u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2743,(R Z6840 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3824,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,(R (R Z4932 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2218,Z5607,Z2218,Z2218⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7335 u24 24) u88 88) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4071 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5782,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3060,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z4534,Z1024,Z1024⟩,⟨(R u99 Z1846 99),Z5276,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2602 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3679,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1200,(R Z4811 u126 126),Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z5459,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2773,(R (R Z6959 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z452 65),Z3859,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1406,Z1406⟩,⟨Z2248,Z5646,Z2248,Z2248⟩,⟨Z2952,(R (R Z7508 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4101 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z5839,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7717 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),Z4679,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5311 u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2648,(R Z6608 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z293 78),Z3729,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1321,Z4850,Z1321,Z1321⟩,⟨Z2159,Z5522,Z2159,Z2159⟩,⟨(R Z2808 u39 39),Z7082,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z524,Z3882,Z524,Z524⟩,⟨Z1431,(R (R Z4966 u12 12) u76 76),Z1431,Z1431⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5699 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2997 u126 126),(R (R (R Z7635 u24 24) u88 88) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z922,Z4203,Z922,Z922⟩,⟨Z1639,(R (R Z5043 u12 12) u76 76),Z1639,Z1639⟩,⟨(R Z2482 u104 104),(R (R Z5866 u124 124) u126 126),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3259,(R Z7797 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z164,Z3566,Z164,Z164⟩,⟨(R Z1119 u24 24),(R (R Z4741 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1960,Z5353,Z1960,Z1960⟩,⟨(R Z2678 u124 124),(R (R Z6794 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z340,Z3767,Z340,Z340⟩,⟨(R Z1354 u94 94),(R Z4887 u126 126),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2180,Z5567,Z2180,Z2180⟩,⟨(R u103 Z2833 103),Z7152,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4027,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R Z5745 u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z960,Z4314,Z960,Z960⟩,⟨Z1751,Z5195,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6080,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,(R Z7842 u64 64),Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40080 ok40080)
