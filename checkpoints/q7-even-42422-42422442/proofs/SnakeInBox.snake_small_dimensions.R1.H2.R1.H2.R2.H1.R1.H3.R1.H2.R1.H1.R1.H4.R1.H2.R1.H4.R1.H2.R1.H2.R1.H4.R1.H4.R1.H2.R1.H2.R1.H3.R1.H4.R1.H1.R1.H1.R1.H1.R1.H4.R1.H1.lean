import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 738675560569667598) (lf 57349) (lf 57349)) (node (lf 31339638464533) (lf 1062940778772955174) (lf 31339638464533) (lf 31339638464533)) (lf 6241755165) (lf 3391773)) (node (node (lf 9597722763) (lf 828753601303609382) (lf 9597722763) (lf 9597722763)) (lf 9224227824150015983770) (lf 16040927463) (lf 3178857)) (node (node (lf 118208171532423) (lf 138004279394384) (lf 118208171532423) (lf 118208171532423)) (lf 48933703852041) (lf 140203907735787) (lf 139654889193596)) (node (node (lf 15637880999) (lf 9002902895471056437256) (lf 15637880999) (lf 15637880999)) (lf 134704738771155) (lf 140204310192311) (lf 131955086458956))) (node (node (node (lf 4630585349) (lf 1130534357884059662) (lf 4630585349) (lf 4630585349)) (node (lf 9002857884217955877012) (lf 1062958370958917700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8523603999) (lf 3227943)) (node (node (lf 13758603405) (lf 1130537658029604902) (lf 13758603405) (lf 13758603405)) (lf 4362592303) (lf 1621357445551784008) (lf 3187075)) (node (node (lf 1286173) (lf 1071984265065775208) (lf 1286173) (lf 1286173)) (lf 59928820162629) (lf 7584211049) (lf 7527082324569524437036)) (node (node (lf 15772016811) (lf 891789696731480076) (lf 15772016811) (lf 15772016811)) (lf 119311441748167) (lf 8389566573) (lf 1130481580922486792))) (node (node (node (lf 2617319431) (lf 1130494776001740822) (lf 2617319431) (lf 2617319431)) (node (lf 135802505322663) (lf 1062958370958999622) (lf 135802505322663) (lf 135802505322663)) (lf 1990885) (lf 3547567)) (node (node (lf 1171597) (lf 1098979474550980664) (lf 1171597) (lf 1171597)) (lf 11953868503918762827780) (lf 68726792478797) (lf 105564659515436)) (node (node (lf 1843357) (lf 639585919246123016) (lf 1843357) (lf 1843357)) (lf 5436399631) (lf 16175169768) (lf 109962840309806)) (node (node (lf 1062952877763625100) (lf 1062930883168206868) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1549287205854937160) (lf 8523849825) (lf 1130522262853320712))) (node (node (node (lf 13355901063) (lf 1130538756467507222) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558540946620442) (lf 9076870070726705397868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15906709733) (lf 3424599)) (node (node (lf 99516339626117) (lf 138005084799044) (lf 99516339626117) (lf 99516339626117)) (lf 48933166964805) (lf 139104396091565) (lf 109964048269376)) (node (node (lf 30239724199943) (lf 828737103596027912) (lf 30239724199943) (lf 30239724199943)) (lf 5839167571) (lf 139104664330421) (lf 131953610063926)) (node (node (lf 4362461229) (lf 891802890871013412) (lf 4362461229) (lf 4362461229)) (lf 1827019) (lf 3482023) (lf 828747552983023628)))) (node (node (node (node (lf 1161938600137375748) (lf 1130504671069667342) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 93089501971846011145191444) (lf 1044936275599589432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16980386013) (lf 3359007)) (node (node (lf 13624270987) (lf 891803996086911014) (lf 13624270987) (lf 13624270987)) (lf 4094074925) (lf 16577847527) (lf 3309929)) (node (node (lf 963857191810515078) (lf 138004682096720) (lf 963857191810515078) (lf 963857191810515078)) (lf 119310502125705) (lf 140203907735727) (lf 7527172387765978988572)) (node (node (lf 15637717129) (lf 1062924286098538504) (lf 15637717129) (lf 15637717129)) (lf 1098999269854716114) (lf 1112522164304265398) (lf 131955757547606))) (node (node (node (lf 2483200005) (lf 738675560972320788) (lf 2483200005) (lf 2483200005)) (node (lf 31339772698647) (lf 118753162035268) (lf 31339772698647) (lf 31339772698647)) (lf 14967038111) (lf 3178801)) (node (node (lf 1171471) (lf 138001057873976) (lf 1171471) (lf 1171471)) (lf 8523341855) (lf 15638241481) (lf 3383707)) (node (node (lf 85837127663780156267462668) (lf 1108013062084804712) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 100344237589254090412032012) (lf 7584194665) (lf 7527172396562072010796)) (node (node (lf 3020251149) (lf 9076861010750892507148) (lf 3020251149) (lf 3020251149)) (lf 135804653084887) (lf 1139548161054703804) (lf 738675560167014408))) (node (node (node (lf 4764852231) (lf 891797948437413910) (lf 4764852231) (lf 4764852231)) (node (lf 9076653868811560468630) (lf 8560262136579375169606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 133056612319460) (lf 3293509)) (node (node (lf 1204243) (lf 138001997414468) (lf 1204243) (lf 1204243)) (lf 1630279) (lf 110016824881924623630630988) (lf 100067235512366)) (node (node (lf 1315106069726666756) (lf 7305586267904576503816) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 7449665551) (lf 16443662547) (lf 8855392014166615818286)) (node (node (lf 3154436111) (lf 7305658333195195957270) (lf 3154436111) (lf 3154436111)) (lf 123709622493385) (lf 8523620417) (lf 1130533257969762312))) (node (node (node (lf 145136138895364) (lf 891802896575283236) (lf 145136138895364) (lf 145136138895364)) (lf 1548443) (lf 15906676901) (lf 3391835)) (node (node (lf 954862087049461892) (lf 138001997496390) (lf 954862087049461892) (lf 954862087049461892)) (lf 57729796874311) (lf 139104127393965) (lf 1638472)) (node (node (lf 1324114369164140550) (lf 74772159954952) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 16309215443) (lf 1103514964915290292) (lf 8265096213702441074752)) (node (node (lf 167130062766124) (lf 1044925280483409956) (lf 167130062766124) (lf 167130062766124)) (lf 2056403) (lf 3260681) (lf 1130512367516958732)))) (node (node (node (node (lf 1138823) (lf 1130512367651176462) (lf 1138823) (lf 1138823)) (node (lf 103916265447589) (lf 8781541992974418231352) (lf 103916265447589) (lf 103916265447589)) (lf 14832738461) (lf 3178789)) (node (node (lf 42334217805837) (lf 972868789379727398) (lf 42334217805837) (lf 42334217805837)) (lf 12953559221) (lf 16577781927) (lf 3309933)) (node (node (lf 7896026205551422750854) (lf 1062968269717995608) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 127556839325832) (lf 9372026984762366017710) (lf 7527046288075924013086)) (node (node (lf 127554490237064) (lf 8560262102494514708488) (lf 127554490237064) (lf 127554490237064)) (lf 65426915254343) (lf 1040507) (lf 139653010145376))) (node (node (node (lf 10000343173) (lf 137998641954836) (lf 10000343173) (lf 10000343173)) (node (lf 34638307581975) (lf 134148203872324) (lf 34638307581975) (lf 34638307581975)) (lf 12986944728738600517712) (lf 3424565)) (node (node (lf 3154370575) (lf 138001057972280) (lf 3154370575) (lf 3154370575)) (lf 12819292335) (lf 7449976939) (lf 109961632350236)) (node (node (lf 1302559) (lf 1130537662727225452) (lf 1302559) (lf 1302559)) (lf 120960038027404) (lf 925801) (lf 9372026947921477763116)) (node (node (lf 7315234829) (lf 8781478919489890746382) (lf 7315234829) (lf 7315234829)) (lf 135804250415255) (lf 2089087) (lf 1130504670667014152))) (node (node (node (lf 9597689991) (lf 1130522263792844822) (lf 9597689991) (lf 9597689991)) (node (lf 171527639580724) (lf 1071975465952673872) (lf 171527639580724) (lf 171527639580724)) (lf 7047258181) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 138003205521476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 127008023044231) (lf 132507057873101) (lf 1474612)) (node (node (lf 11611185285) (lf 7305649318299359805448) (lf 11611185285) (lf 11611185285)) (lf 5436448841) (lf 9224480056519836713138) (lf 105565196386356)) (node (node (lf 131403384971431) (lf 1062931982679932950) (lf 131403384971431) (lf 131403384971431)) (lf 123159866687688) (lf 7584096321) (lf 1130537656016338952))) (node (node (node (lf 145140366778374) (lf 90168208523300) (lf 145140366778374) (lf 145140366778374)) (lf 1564827) (lf 7986815079) (lf 3539291)) (node (node (lf 30238650327059) (lf 1130533262130511942) (lf 30238650327059) (lf 30238650327059)) (lf 57729259986953) (lf 9298240007368015970476) (lf 1736788)) (node (node (lf 12282290311) (lf 1071931485487398920) (lf 12282290311) (lf 12282290311)) (lf 48933972369477) (lf 65428660084791) (lf 138551351017536)) (node (node (lf 3691421747) (lf 1107975676206120996) (lf 3691421747) (lf 3691421747)) (lf 9224371956932425629850) (lf 3244301) (lf 1044920335097200652)))) (node (node (node (node (lf 1089541) (lf 1044920335231418382) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 9076861034940148318264) (lf 134702322458773) (lf 134702322458773)) (lf 6510338079) (lf 3309861)) (node (node (lf 11610988683) (lf 1062940781927301158) (lf 11610988683) (lf 11610988683)) (lf 16980091061) (lf 1621357445551800420) (lf 3162487)) (node (node (lf 1286299) (lf 1108004265991782488) (lf 1286299) (lf 1286299)) (lf 15772262603) (lf 1144045712696983726) (lf 131951999451166)) (node (node (lf 11745468587) (lf 738667310071709708) (lf 11745468587) (lf 11745468587)) (lf 47834326425623) (lf 2089211) (lf 127553751703656))) (node (node (node (lf 11074183301) (lf 1044920335634071572) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669463) (lf 1062977062656868420) (lf 135802102669463) (lf 135802102669463)) (lf 843877) (lf 3391803)) (node (node (lf 10671480967) (lf 1130531062167699512) (lf 10671480967) (lf 10671480967)) (lf 1581121) (lf 16040943819) (lf 138548935098396)) (node (node (lf 8191210140077751713934) (lf 7305541231908302716936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 129757137707148) (lf 132507124990184) (lf 8855256906177794457646)) (node (node (lf 1062952877763674276) (lf 972855590743834638) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9076798001593970114710) (lf 1148555360443547838) (lf 1130512367248523272))) (node (node (node (lf 10134610055) (lf 1130533258909286422) (lf 10134610055) (lf 10134610055)) (node (lf 12416639157) (lf 1099008059235991632) (lf 12416639157) (lf 12416639157)) (lf 7315693605) (lf 3457359)) (node (node (lf 46732801187861) (lf 138004547862596) (lf 46732801187861) (lf 46732801187861)) (lf 1035945575462789254) (lf 139104396091621) (lf 116560447045686)) (node (node (lf 99517413499013) (lf 747672310303211528) (lf 99517413499013) (lf 99517413499013)) (lf 7583965257) (lf 139104664576213) (lf 138550545711156)) (node (node (lf 1071961176664260774) (lf 828752495953510436) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810643) (lf 3219847) (lf 698139315498287116))) (node (node (node (lf 13490004101) (lf 1062939682415673380) (lf 13490004101) (lf 13490004101)) (lf 2056371) (lf 7449927719) (lf 3514795)) (node (node (lf 10256777044238822162438) (lf 1107994370387132486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 57730333745221) (lf 8523751535) (lf 1835104)) (node (node (lf 12416508069) (lf 7969885227341442498568) (lf 12416508069) (lf 12416508069)) (lf 48933972254741) (lf 140204310421687) (lf 131954818023496)) (node (node (lf 12282388627) (lf 91264834371622) (lf 12282388627) (lf 12282388627)) (lf 6510321693) (lf 3277077) (lf 1107970729880502284))))) (node (node (node (node (node (lf 155653) (lf 747682759824424974) (lf 155653) (lf 155653)) (node (lf 64325255864357) (lf 9076861025044543668262) (lf 64325255864357) (lf 64325255864357)) (lf 8389369885) (lf 3440925)) (node (node (lf 11476770955) (lf 1130504672680280102) (lf 11476770955) (lf 11476770955)) (lf 4362575925) (lf 16577798375) (lf 3211625)) (node (node (lf 118209782210711) (lf 129752774836304) (lf 118209782210711) (lf 118209782210711)) (lf 57729796874249) (lf 132507192090799) (lf 86871887822876)) (node (node (lf 15637733513) (lf 9076689871766028861448) (lf 15637733513) (lf 15637733513)) (lf 134705007239381) (lf 1144050111280365782) (lf 138552156323916))) (node (node (node (lf 1409392645) (lf 1098963530759962638) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 1071965570347876420) (lf 1499191) (lf 1499191)) (lf 15101321431) (lf 3260711)) (node (node (lf 13758734477) (lf 1107976778201088038) (lf 13758734477) (lf 13758734477)) (lf 8523358271) (lf 16175145191) (lf 3219847)) (node (node (lf 10478164980977407000588) (lf 1130534363923857512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 44535388872717) (lf 925807) (lf 98967589650476)) (node (node (lf 1053937981860438154) (lf 76971183210508) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 135804250415315) (lf 114852565098911132447113276) (lf 698139315229851656))) (node (node (node (lf 4764803079) (lf 1130504671606538262) (lf 4764803079) (lf 4764803079)) (node (lf 135801968320663) (lf 1071965570347958342) (lf 135801968320663) (lf 135801968320663)) (lf 1925351) (lf 3178821)) (node (node (lf 1171593) (lf 1107986673805738040) (lf 1171593) (lf 1171593)) (lf 11953940561512800755716) (lf 68726792478765) (lf 112161729380396)) (node (node (lf 1843393) (lf 8707502788712033533960) (lf 1843393) (lf 1843393)) (lf 7449747471) (lf 1990771) (lf 9371846805035894243374)) (node (node (lf 1433647) (lf 1062930883168305172) (lf 1433647) (lf 1433647)) (lf 1549291054346977352) (lf 8523849793) (lf 1044920334828765192))) (node (node (node (lf 13356032135) (lf 747687708499165220) (lf 13356032135) (lf 13356032135)) (node (lf 1564861) (lf 9076897092324469669996) (lf 1564861) (lf 1564861)) (lf 16443580645) (lf 3277145)) (node (node (lf 810733704834072708) (lf 135250333057092) (lf 810733704834072708) (lf 810733704834072708)) (lf 57729259987013) (lf 132507057627309) (lf 117660629778496)) (node (node (lf 1324087980348203014) (lf 8560117987306438590472) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 14430150867) (lf 1135041812513980628) (lf 138550679928886)) (node (node (lf 7583686701) (lf 90165322743844) (lf 7583686701) (lf 7583686701)) (lf 2056415) (lf 3178761) (lf 85221546950668)))) (node (node (node (node (lf 1106053) (lf 85221681168398) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337364) (lf 1062950674377506872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832804045) (lf 3408159)) (node (node (lf 7453250302387237781643) (lf 1130512369261789222) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094074909) (lf 16040911047) (lf 3342697)) (node (node (lf 963870386419851410) (lf 134150821412944) (lf 963870386419851410) (lf 963870386419851410)) (lf 128106595147913) (lf 140203773485231) (lf 109961632350236)) (node (node (lf 15637880969) (lf 1071931485487497224) (lf 15637880969) (lf 15637880969)) (lf 990910679573217428) (lf 1144050110474928310) (lf 138552827412566))) (node (node (node (lf 4630683653) (lf 747682760227078164) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508519) (lf 127550328799300) (lf 65424767508519) (lf 65424767508519)) (lf 17114587295) (lf 3211569)) (node (node (lf 25840603750411) (lf 891813891691561016) (lf 25840603750411) (lf 25840603750411)) (lf 12953575607) (lf 16175145161) (lf 3342721)) (node (node (lf 10537312397) (lf 1130538761970434152) (lf 10537312397) (lf 10537312397)) (lf 100344827939109294114947084) (lf 925805) (lf 112161729380396)) (node (node (lf 3020201997) (lf 738668409583337486) (lf 3020201997) (lf 3020201997)) (lf 122610110881943) (lf 1139548161054572732) (lf 747682759421771784))) (node (node (node (lf 2617434119) (lf 1130512368188047382) (lf 2617434119) (lf 2617434119)) (node (lf 1515577) (lf 9076861042636729712710) (lf 1515577) (lf 1515577)) (lf 1876069) (lf 3342661)) (node (node (lf 1543675923) (lf 10402529348) (lf 1543675923) (lf 1543675923)) (lf 5839069255) (lf 110016824881924623630630956) (lf 109962840309806)) (node (node (lf 1315106070263537668) (lf 8707538817509052563464) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 12322920488879407054918) (lf 16443662515) (lf 117659421818926)) (node (node (lf 7449468967) (lf 747680006884605974) (lf 7449468967) (lf 7449468967)) (lf 1008925627905638600) (lf 8389533793) (lf 1071941932593037320))) (node (node (node (lf 1188989884648439812) (lf 1130512369127571492) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 2056381) (lf 16443547813) (lf 3440987)) (node (node (lf 7822230220957683957892) (lf 1044943975603830854) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 44535120453641) (lf 9298240007368016167116) (lf 138551887888456)) (node (node (lf 12282355879) (lf 972852292208853000) (lf 12282355879) (lf 12282355879)) (lf 14430134419) (lf 9298262528114529304756) (lf 117660629778496)) (node (node (lf 167133283991596) (lf 1062939679261327396) (lf 167133283991596) (lf 167133283991596)) (lf 1728667) (lf 3293449) (lf 85221547048972)))) (node (node (node (node (lf 1204359) (lf 85221681266702) (lf 1204359) (lf 1204359)) (node (lf 101716973625493) (lf 1044936275599687736) (lf 101716973625493) (lf 101716973625493)) (lf 16980353181) (lf 3195173)) (node (node (lf 9887652997285959254020) (lf 1130522264866586662) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12953559213) (lf 15503777959) (lf 3285391)) (node (node (lf 1269787) (lf 1071975468972752984) (lf 1269787) (lf 1269787)) (lf 127557845983368) (lf 1080995317913796782) (lf 94568603549726)) (node (node (lf 127555698213000) (lf 8707908112678497615880) (lf 127555698213000) (lf 127555698213000)) (lf 48934106488855) (lf 1007731) (lf 138554572243056))) (node (node (node (lf 11074084997) (lf 891797948303196180) (lf 11074084997) (lf 11074084997)) (node (lf 65424633159703) (lf 135247849717828) (lf 65424633159703) (lf 65424633159703)) (lf 15101321433) (lf 3277113)) (node (node (lf 9961448981879698046982) (lf 972878684984377400) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 17114325175) (lf 7315742795) (lf 112160655638556)) (node (node (lf 10551960982613777399830) (lf 1108015258624950299) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 129756131049612) (lf 7584161873) (lf 138550008840236)) (node (node (lf 59926403915789) (lf 891790796243107854) (lf 59926403915789) (lf 59926403915789)) (lf 135804116066455) (lf 8523800687) (lf 85221278515208))) (node (node (node (lf 10134560903) (lf 1044920335768289302) (lf 10134560903) (lf 10134560903)) (node (lf 171528109367350) (lf 1098997064119550032) (lf 171528109367350) (lf 171528109367350)) (lf 7047258149) (lf 3375437)) (node (node (lf 1220629) (lf 127553751547972) (lf 1220629) (lf 1220629)) (lf 126458200129735) (lf 132507057873069) (lf 138550545711156)) (node (node (lf 15369347237) (lf 738665111048454152) (lf 15369347237) (lf 15369347237)) (lf 6510223437) (lf 2007157) (lf 7527172400960118521908)) (node (node (lf 131404458746023) (lf 9076770944255903072278) (lf 131404458746023) (lf 131404458746023)) (lf 123159866671304) (lf 1729451534465237056) (lf 1107970729612066824))) (node (node (node (lf 145140366778372) (lf 137999715794980) (lf 145140366778372) (lf 145140366778372)) (lf 2056383) (lf 7047274567) (lf 3318163)) (node (node (lf 47832447049751) (lf 1071965573368102982) (lf 47832447049751) (lf 47832447049751)) (lf 48933703852101) (lf 9298226494919463764140) (lf 138552693194836)) (node (node (lf 100617059360903) (lf 1098953083654275080) (lf 100617059360903) (lf 100617059360903)) (lf 46734814781461) (lf 69826975031351) (lf 139650862661696)) (node (node (lf 12282405043) (lf 9076861023945032040484) (lf 12282405043) (lf 12282405043)) (lf 6510321749) (lf 3162383) (lf 1062934733606715404)))) (node (node (node (node (lf 872488965) (lf 1130531059349127182) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 108857020432452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778327) (lf 3326245)) (node (node (lf 13758472331) (lf 1130533259983028262) (lf 13758472331) (lf 13758472331)) (lf 16980091053) (lf 13282160193960349040712) (lf 3252619)) (node (node (lf 1302683) (lf 1130538760896692312) (lf 1302683) (lf 1302683)) (lf 13758980235) (lf 1974385) (lf 138549069316126)) (node (node (lf 11611234443) (lf 828739301813977100) (lf 11611234443) (lf 11611234443)) (lf 52232641372183) (lf 2056435) (lf 130852286586990))) (node (node (node (lf 1105927) (lf 1062934734143586324) (lf 1105927) (lf 1105927)) (node (lf 100617327796375) (lf 1108015258624950340) (lf 100617327796375) (lf 100617327796375)) (lf 1594336947366314084) (lf 3473723)) (node (node (lf 11745222791) (lf 1062950677531951160) (lf 11745222791) (lf 11745222791)) (lf 532537) (lf 16040943787) (lf 109961766567966)) (node (node (lf 1581215) (lf 630578719991365640) (lf 1581215) (lf 1581215)) (lf 5436432455) (lf 132507124990184) (lf 9371765740242601426990)) (node (node (lf 1062944631225090188) (lf 9076861011850404134926) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1777753) (lf 1148555359906676926) (lf 85221278613512))) (node (node (node (lf 11208351879) (lf 1071941933532561430) (lf 11208351879) (lf 11208351879)) (node (lf 12953526455) (lf 1108015258624950352) (lf 12953526455) (lf 12953526455)) (lf 7852564549) (lf 3244369)) (node (node (lf 10182981059645083369476) (lf 130852286480452) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 126458200121478) (lf 132507057823949) (lf 117659958689846)) (node (node (lf 125906229502117) (lf 8707610875103090622472) (lf 125906229502117) (lf 125906229502117)) (lf 7584096337) (lf 139104664576181) (lf 105565330604086)) (node (node (lf 1071952929991475342) (lf 7305739405685070168100) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1810635) (lf 3293443) (lf 698140415009931276))) (node (node (node (lf 1646729) (lf 1071946881670430756) (lf 1646729) (lf 1646729)) (lf 1400987) (lf 7986798663) (lf 3162467)) (node (node (lf 84023517546408279781031942) (lf 1130538759688732742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 48933166948361) (lf 7584210991) (lf 1966192)) (node (node (lf 11208532105) (lf 8560181037701221892104) (lf 11208532105) (lf 11208532105)) (lf 51132995510293) (lf 135805995245751) (lf 138551887888456)) (node (node (lf 16308953267) (lf 1062940778772856870) (lf 16308953267) (lf 16308953267)) (lf 6241820749) (lf 3162391) (lf 698139315632504846))))) (node (node (node (node (node (lf 90119) (lf 1130494775464869902) (lf 90119) (lf 90119)) (node (lf 64325255864341) (lf 891813885987291192) (lf 64325255864341) (lf 64325255864341)) (lf 15101305045) (lf 3473693)) (node (node (lf 13624254603) (lf 91269867536422) (lf 13624254603) (lf 13624254603)) (lf 4362575901) (lf 15638257863) (lf 3228009)) (node (node (lf 118209782145159) (lf 138004547862608) (lf 118209782145159) (lf 118209782145159)) (lf 57730333745161) (lf 140203907735783) (lf 7527046286976412385308)) (node (node (lf 12416491657) (lf 972852292208951304) (lf 12416491657) (lf 12416491657)) (lf 121510599237781) (lf 1144050111280365750) (lf 117661971955796))) (node (node (node (lf 2483134469) (lf 1107970730014720014) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508531) (lf 1098987168514752580) (lf 65424767508531) (lf 65424767508531)) (lf 17114603743) (lf 3309863)) (node (node (lf 112711552835717) (lf 1130538757541249062) (lf 112711552835717) (lf 112711552835717)) (lf 4228309023) (lf 15638257865) (lf 3391869)) (node (node (lf 10478164998020038606868) (lf 1099005862830047336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 59928820162573) (lf 7584211025) (lf 8855301941074556616748)) (node (node (lf 1417261) (lf 891789697402585100) (lf 1417261) (lf 1417261)) (lf 119311441748119) (lf 139104664527037) (lf 698140414741495816))) (node (node (node (lf 1543626759) (lf 85222218039318) (lf 1543626759) (lf 1543626759)) (node (lf 7010591510958326464662) (lf 1098987168514834502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990887) (lf 3195205)) (node (node (lf 1155209) (lf 1130538758749208632) (lf 1155209) (lf 1155209)) (lf 11953940565910847266820) (lf 62129722466349) (lf 117659287601196)) (node (node (lf 123158188507292) (lf 666607517010395144) (lf 123158188507292) (lf 123158188507292)) (lf 5033746447) (lf 7986913395) (lf 8855355985369596788782)) (node (node (lf 3154468903) (lf 9076861015148939018260) (lf 3154468903) (lf 3154468903)) (lf 123709622509781) (lf 8523751521) (lf 1130531058946473992))) (node (node (node (lf 7305658333200028598407) (lf 828752501791981604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1548467) (lf 15638241445) (lf 3342681)) (node (node (lf 954848892909928580) (lf 138005219033156) (lf 954848892909928580) (lf 954848892909928580)) (lf 40136939708425) (lf 139104127590605) (lf 1572928)) (node (node (lf 1324114369164197927) (lf 8781478916191355863048) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 16309199059) (lf 1135041812513980596) (lf 139650191573046)) (node (node (lf 7583834159) (lf 891802891542118436) (lf 7583834159) (lf 7583834159)) (lf 1826971) (lf 3211529) (lf 137998105083916)))) (node (node (node (node (lf 1138821) (lf 137998239301646) (lf 1138821) (lf 1138821)) (node (lf 101716973740197) (lf 891813886658396216) (lf 101716973740197) (lf 101716973740197)) (lf 16980353237) (lf 3440927)) (node (node (lf 1155085) (lf 91269867634726) (lf 1155085) (lf 1155085)) (lf 4094009373) (lf 16040911015) (lf 3195245)) (node (node (lf 963870385950048390) (lf 135250333057104) (lf 963870385950048390) (lf 963870385950048390)) (lf 128107668906121) (lf 140203773452463) (lf 116558702215196)) (node (node (lf 101166211170440) (lf 1098953083654373384) (lf 101166211170440) (lf 101166211170440)) (lf 1098999269653364884) (lf 9372058511608756486326) (lf 131956428636256))) (node (node (node (lf 4630814725) (lf 1130494775867523092) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508503) (lf 129749620490308) (lf 65424767508503) (lf 65424767508503)) (lf 1843297) (lf 3244337)) (node (node (lf 2080497675) (lf 1130512370469748792) (lf 2080497675) (lf 2080497675)) (lf 12953575599) (lf 1080992019110461640) (lf 86871887822876)) (node (node (lf 103914386137229) (lf 1071986464089030764) (lf 103914386137229) (lf 103914386137229)) (lf 130305886871693) (lf 7584194641) (lf 117659287601196)) (node (node (lf 7315234853) (lf 7305739393590442262542) (lf 7315234853) (lf 7315234853)) (lf 135804250415303) (lf 1139548160517701820) (lf 1130494775062216712))) (node (node (node (lf 4764917767) (lf 85222218137622) (lf 4764917767) (lf 4764917767)) (node (lf 35737953558581) (lf 1044953867785797712) (lf 35737953558581) (lf 35737953558581)) (lf 7315726437) (lf 3162439)) (node (node (lf 10134659219) (lf 16844980292) (lf 10134659219) (lf 10134659219)) (lf 12027736550504451858438) (lf 110016382146554406048989228) (lf 1425454)) (node (node (lf 10773348927599370608644) (lf 6789140484234552836104) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 12322848423588385046542) (lf 16577880275) (lf 131953073193006)) (node (node (lf 7449468943) (lf 82468741349398) (lf 7449468943) (lf 7449468943)) (lf 123159866687700) (lf 8389533761) (lf 1130534357481406472))) (node (node (node (lf 1188989884648439812) (lf 90165322481691) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1564851) (lf 1892455) (lf 3473755)) (node (node (lf 954862087519248516) (lf 1130531063107223622) (lf 954862087519248516) (lf 954862087519248516)) (lf 57730333745223) (lf 9298240007368016167084) (lf 117661435084876)) (node (node (lf 11745419399) (lf 1044909887320522760) (lf 11745419399) (lf 11745419399)) (lf 1089988771796639890) (lf 1135041811574325428) (lf 123158187999296)) (node (node (lf 167133284139054) (lf 1071946878650286116) (lf 167133284139054) (lf 167133284139054)) (lf 2056395) (lf 3326217) (lf 137998105182220)))) (node (node (node (node (lf 1204363) (lf 137998239399950) (lf 1204363) (lf 1204363)) (node (lf 134702591025317) (lf 1062950674377605176) (lf 134702591025317) (lf 134702591025317)) (lf 6510338135) (lf 3227941)) (node (node (lf 9887797112474035109892) (lf 1044926383417786406) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 16980123837) (lf 1908841) (lf 3482023)) (node (node (lf 237595) (lf 1130534362850115672) (lf 237595) (lf 237595)) (lf 630859) (lf 1144046262788374702) (lf 105563719991326)) (node (node (lf 127555698196616) (lf 9076861008551869251592) (lf 127555698196616) (lf 127555698196616)) (lf 65426915254295) (lf 1007723) (lf 139654083887216))) (node (node (node (lf 10000375941) (lf 85222083919892) (lf 10000375941) (lf 10000375941)) (node (lf 101717107859607) (lf 1044953867785797700) (lf 101717107859607) (lf 101717107859607)) (lf 15101305049) (lf 3309881)) (node (node (lf 10671480971) (lf 1130522266074546232) (lf 10671480971) (lf 10671480971)) (lf 17114325167) (lf 16040960235) (lf 117658213859356)) (node (node (lf 10551960982613777399822) (lf 1108015258960576620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1062970472097464460) (lf 925777) (lf 139649520484396)) (node (node (lf 130303739076749) (lf 78070694838286) (lf 130303739076749) (lf 130303739076749)) (lf 8191327264458147414166) (lf 1148555360443678942) (lf 137997836648456))) (node (node (node (lf 11208302727) (lf 1130531059885998102) (lf 11208302727) (lf 11208302727)) (node (lf 171528109367348) (lf 1062977062656868432) (lf 171528109367348) (lf 171528109367348)) (lf 7852630117) (lf 3457357)) (node (node (lf 46731190509587) (lf 138004279394372) (lf 46731190509587) (lf 46731190509587)) (lf 117661167575174) (lf 139104127639757) (lf 109963377180726)) (node (node (lf 12148056197) (lf 747672309497905160) (lf 12148056197) (lf 12148056197)) (lf 7583965261) (lf 68727329169461) (lf 117659824472116)) (node (node (lf 131403384938639) (lf 9076861016248450646038) (lf 131403384938639) (lf 131403384938639)) (lf 104576584825608356753915930) (lf 3187075) (lf 1130538755527983112))) (node (node (node (lf 1122439) (lf 972867689868099620) (lf 1122439) (lf 1122439)) (lf 1466539) (lf 7047274535) (lf 3375457)) (node (node (lf 10256632915856606773254) (lf 1098987171132375110) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57729796874309) (lf 9298240007367613317292) (lf 1753174)) (node (node (lf 127005338427527) (lf 1107960283043233800) (lf 127005338427527) (lf 127005338427527)) (lf 64327135158293) (lf 13798700558169410289718) (lf 8855355999663247949896)) (node (node (lf 12148170899) (lf 828753596270444582) (lf 12148170899) (lf 12148170899)) (lf 6510321741) (lf 3244303) (lf 1071941932861472780)))) (node (node (node (node (lf 1409359877) (lf 1062934733740933134) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759972) (lf 972886377069330500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376054815) (lf 3162407)) (node (node (lf 11610988677) (lf 1071947981182058534) (lf 11610988677) (lf 11610988677)) (lf 16980091037) (lf 1621353597059760200) (lf 3277175)) (node (node (lf 1269907) (lf 1062977065811017832) (lf 1269907) (lf 1269907)) (lf 128656552321162) (lf 7584211053) (lf 139648580960286)) (node (node (lf 15772000427) (lf 828739302619283468) (lf 15772000427) (lf 15772000427)) (lf 65426780905495) (lf 2056427) (lf 698134917183275016))) (node (node (node (lf 1006706695) (lf 1071941933398343700) (lf 1006706695) (lf 1006706695)) (node (lf 135801968418983) (lf 972886377069412422) (lf 135801968418983) (lf 135801968418983)) (lf 1892581) (lf 3506491)) (node (node (lf 783713206178758790) (lf 1071957876786708536) (lf 783713206178758790) (lf 783713206178758790)) (lf 106115624304824) (lf 9224444023324234301610) (lf 1294366)) (node (node (lf 1843359) (lf 639585918440816648) (lf 1843359) (lf 1843359)) (lf 6376005703) (lf 16175186156) (lf 7527172397661583638574)) (node (node (lf 1062952877763674252) (lf 738671708118220820) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 53332287348821) (lf 9408965512754617893054) (lf 137997836746760))) (node (node (node (lf 13355835527) (lf 1130534358420930582) (lf 13355835527) (lf 13355835527)) (node (lf 12953526453) (lf 9076861052532334362712) (lf 12953526453) (lf 12953526453)) (lf 7852564517) (lf 3424597)) (node (node (lf 99516339626131) (lf 138004682096708) (lf 99516339626131) (lf 99516339626131)) (lf 1646665) (lf 132507057823917) (lf 131953610063926)) (node (node (lf 1026919682631049348) (lf 828737102790721544) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 62128917192781) (lf 139104664461525) (lf 109963377180726)) (node (node (lf 1071961176664260750) (lf 828752496758816804) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 2056413) (lf 3350935) (lf 738675560435449868))) (node (node (node (lf 1138699) (lf 1098968479434702884) (lf 1138699) (lf 1138699)) (lf 2056363) (lf 7986798631) (lf 3195235)) (node (node (lf 118208171532435) (lf 118757658394704) (lf 118208171532435) (lf 118208171532435)) (lf 57729259970569) (lf 7449960495) (lf 2064508)) (node (node (lf 15637733541) (lf 8707754990291166740488) (lf 15637733541) (lf 15637733541)) (lf 64327135043605) (lf 140204310323415) (lf 139651399532616)) (node (node (lf 16308920467) (lf 891803991053746214) (lf 16308920467) (lf 16308920467)) (lf 6241820701) (lf 3277079) (lf 698140415144149006))))) (node (node (node (node (node (lf 155659) (lf 828747553117241358) (lf 155659) (lf 155659)) (node (lf 64324987297813) (lf 101160439021624) (lf 64324987297813) (lf 64324987297813)) (lf 15101305037) (lf 3522845)) (node (node (lf 11476787339) (lf 137999849914406) (lf 11476787339) (lf 11476787339)) (lf 8389140541) (lf 15638257831) (lf 3260777)) (node (node (lf 819742003734659206) (lf 130852286480464) (lf 819742003734659206) (lf 819742003734659206)) (lf 128107668906183) (lf 132507192058031) (lf 105563585773596)) (node (node (lf 15637880997) (lf 1044909887320621064) (lf 15637880997) (lf 15637880997)) (lf 134704738771093) (lf 1144050111280234678) (lf 138552693194836))) (node (node (node (lf 4630618117) (lf 1130538755930636302) (lf 4630618117) (lf 4630618117)) (node (lf 65425170178103) (lf 1107994367903711300) (lf 65425170178103) (lf 65425170178103)) (lf 17114587351) (lf 3326247)) (node (node (lf 7527046286980775231620) (lf 101165472186424) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4228243487) (lf 16175145189) (lf 3416479)) (node (node (lf 10478164998020038606860) (lf 1130537662458789992) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 59928551661581) (lf 62129722695761) (lf 105564659515436)) (node (node (lf 3020251173) (lf 8781541968785162420236) (lf 3020251173) (lf 3020251173)) (lf 122610110881991) (lf 1139548161054703836) (lf 1130485978969063432))) (node (node (node (lf 2617368583) (lf 137998776172566) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 1107994367903793222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990891) (lf 3227973)) (node (node (lf 9530605704) (lf 108862053597252) (lf 9530605704) (lf 9530605704)) (lf 11953940565911115702276) (lf 68726792233005) (lf 1409068)) (node (node (lf 1351717) (lf 6124994647185017716744) (lf 1351717) (lf 1351717)) (lf 6375923727) (lf 16577896691) (lf 112161863598126)) (node (node (lf 4228243495) (lf 738672807629848598) (lf 4228243495) (lf 4228243495)) (lf 123709622509769) (lf 8523751489) (lf 1062934733338279944))) (node (node (node (lf 1122313) (lf 90170355908644) (lf 1122313) (lf 1122313)) (lf 1548459) (lf 16443613413) (lf 3359067)) (node (node (lf 954862087519248530) (lf 108862053679174) (lf 954862087519248530) (lf 954862087519248530)) (lf 48933703852103) (lf 139104127590573) (lf 138551351017536)) (node (node (lf 1324114368627269638) (lf 891787497708224520) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 14295916691) (lf 1135041812513849524) (lf 112163071557696)) (node (node (lf 7583834157) (lf 972867685371740196) (lf 7583834157) (lf 7583834157)) (lf 1728715) (lf 3227913) (lf 891797947766325260)))) (node (node (node (node (lf 1204357) (lf 891797947900542990) (lf 1204357) (lf 1204357)) (node (lf 134702322573477) (lf 8560181064089500958776) (lf 134702322573477) (lf 134702322573477)) (lf 16980353229) (lf 3473695)) (node (node (lf 24740957888523) (lf 137999850012710) (lf 24740957888523) (lf 24740957888523)) (lf 8389107741) (lf 16577781959) (lf 3244397)) (node (node (lf 963870386419851398) (lf 1130531064315183192) (lf 963870386419851398) (lf 963870386419851398)) (lf 118760746303624) (lf 1144046262788374758) (lf 117658213859356)) (node (node (lf 127555698213028) (lf 1107960283043332104) (lf 127555698213028) (lf 127555698213028)) (lf 1761367) (lf 1024123) (lf 138553498501216))) (node (node (node (lf 9463472261) (lf 85222083821588) (lf 9463472261) (lf 9463472261)) (node (lf 30239992635415) (lf 130849266335812) (lf 30239992635415) (lf 30239992635415)) (lf 6510288977) (lf 3309873)) (node (node (lf 3154239499) (lf 101165472284728) (lf 3154239499) (lf 3154239499)) (lf 17114341567) (lf 1925227) (lf 105563585773596)) (node (node (lf 8117414155484147122316) (lf 1099008061853302892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 129757137707210) (lf 7584161873) (lf 131952938975276)) (node (node (lf 4094009357) (lf 828740402130911246) (lf 4094009357) (lf 4094009357)) (lf 119311441649815) (lf 9335178535360133824700) (lf 828747552714588168))) (node (node (node (lf 4765048839) (lf 137998776270870) (lf 4765048839) (lf 4765048839)) (node (lf 1405158271937331252) (lf 1062968266563715152) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 7852597349) (lf 3293511)) (node (node (lf 12013723795) (lf 118757658394692) (lf 12013723795) (lf 12013723795)) (lf 127008023060679) (lf 139104396091627) (lf 138550143057966)) (node (node (lf 12148121765) (lf 738665110243147784) (lf 12148121765) (lf 12148121765)) (lf 12322920488879407054862) (lf 16577880243) (lf 139649654702126)) (node (node (lf 61026049777679) (lf 1062931982679834646) (lf 61026049777679) (lf 61026049777679)) (lf 119311374647496) (lf 8389402689) (lf 1098963530357309448))) (node (node (node (lf 1188989884648439812) (lf 90170356006948) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1564843) (lf 7449944167) (lf 3490139)) (node (node (lf 1237015) (lf 1062958374113345606) (lf 1237015) (lf 1237015)) (lf 48933166964745) (lf 8855504637150434525356) (lf 1671244)) (node (node (lf 15503581351) (lf 1062924286098440200) (lf 15503581351) (lf 15503581351)) (lf 1744981) (lf 2023543) (lf 131954281152576)) (node (node (lf 167133284139052) (lf 1098968476817162276) (lf 167133284139052) (lf 167133284139052)) (lf 1663131) (lf 3195149) (lf 972862741059141644)))) (node (node (node (node (lf 80273610948740) (lf 972862741193359374) (lf 80273610948740) (lf 80273610948740)) (node (lf 134702591025301) (lf 1071957873766563896) (lf 134702591025301) (lf 134702591025301)) (lf 8523620447) (lf 3260709)) (node (node (lf 9887797121270128132100) (lf 1130531060959739942) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 12685058221) (lf 13282160193960349040712) (lf 3195253)) (node (node (lf 253979) (lf 1098997066737025112) (lf 253979) (lf 253979)) (lf 5167996939) (lf 1144046262788341934) (lf 117658348077086)) (node (node (lf 1400875) (lf 6789140486433576091660) (lf 1400875) (lf 1400875)) (lf 65426781003847) (lf 2072827) (lf 139654889193596))) (node (node (node (lf 11074117765) (lf 972858891627593748) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 1062968266563715140) (lf 135802102669479) (lf 135802102669479)) (lf 123709958095064) (lf 3359035)) (node (node (lf 11745222795) (lf 1044936279022436408) (lf 11745222795) (lf 11745222795)) (lf 17114325151) (lf 15906726091) (lf 1277980)) (node (node (lf 10671546511) (lf 1108016360619688046) (lf 10671546511) (lf 10671546511)) (lf 1062970472097464460) (lf 132507192107241) (lf 7379517380278345973806)) (node (node (lf 846771849111306380) (lf 891790796914212878) (lf 846771849111306380) (lf 846771849111306380)) (lf 9076798002144061571222) (lf 1148555360443678910) (lf 891797947497889800))) (node (node (node (lf 13355786375) (lf 1062934734277804054) (lf 13355786375) (lf 13355786375)) (node (lf 106115288719541) (lf 1071986461069115472) (lf 106115288719541) (lf 106115288719541)) (lf 7315693637) (lf 3359055)) (node (node (lf 46732801122323) (lf 129752774836292) (lf 46732801122323) (lf 46732801122323)) (lf 126457260597382) (lf 139104127639725) (lf 112162400469046)) (node (node (lf 15369412773) (lf 7305658325498614562824) (lf 15369412773) (lf 15369412773)) (lf 6510223433) (lf 13724936101522781798452) (lf 131953475846196)) (node (node (lf 855780147877691534) (lf 747687703466000420) (lf 855780147877691534) (lf 855780147877691534)) (lf 1827037) (lf 3195139) (lf 698136016963354636))) (node (node (node (lf 1122437) (lf 1044925283906158628) (lf 1122437) (lf 1122437)) (lf 1466523) (lf 7449927751) (lf 3408225)) (node (node (lf 10256777031044682629126) (lf 1130537660177088582) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 44535120437257) (lf 1957999) (lf 138552827412566)) (node (node (lf 1035927981531652230) (lf 891787498379329544) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 64327403610181) (lf 140204310421719) (lf 112163608428616)) (node (node (lf 16308936883) (lf 891803990382641190) (lf 16308936883) (lf 16308936883)) (lf 8389402717) (lf 3195157) (lf 1098963530625744908)))) (node (node (node (node (lf 2483101701) (lf 1071941932995690510) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759956) (lf 1044943972181000260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778271) (lf 3211559)) (node (node (lf 13758472325) (lf 1130534359494672422) (lf 13758472325) (lf 13758472325)) (lf 1564735) (lf 1621357445551800392) (lf 3449251)) (node (node (lf 1269899) (lf 1130533264412213352) (lf 1269899) (lf 1269899)) (lf 1679437) (lf 62129856913489) (lf 7527055302971760164908)) (node (node (lf 11745452171) (lf 8707691942095406694412) (lf 11745452171) (lf 11745452171)) (lf 103367511432038939215151126) (lf 2072701) (lf 698136016694919176))) (node (node (node (lf 1543577607) (lf 747682760361295894) (lf 1543577607) (lf 1543577607)) (node (lf 105015642742935) (lf 1044943972181082182) (lf 105015642742935) (lf 105015642742935)) (lf 1925349) (lf 3350935)) (node (node (lf 9597722761) (lf 1130534360702631992) (lf 9597722761) (lf 9597722761)) (lf 11953940565911115726917) (lf 1941613) (lf 138549069316126)) (node (node (lf 1581213) (lf 7305550239107557474312) (lf 1581213) (lf 1581213)) (lf 7449747527) (lf 16175186152) (lf 8855337970971087274030)) (node (node (lf 8707709974640019669132) (lf 81369229721620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332287348809) (lf 8523849841) (lf 972862740790706184))) (node (node (node (lf 11208417415) (lf 1130537656955863062) (lf 11208417415) (lf 11208417415)) (node (lf 105565532897460) (lf 9076861061328427384936) (lf 105565532897460) (lf 105565532897460)) (lf 6778560549) (lf 3539285)) (node (node (lf 117110136283283) (lf 134150821412932) (lf 117110136283283) (lf 117110136283283)) (lf 44535120453701) (lf 139104396091597) (lf 1490998)) (node (node (lf 1368103) (lf 7305739390291907379208) (lf 1368103) (lf 1368103)) (lf 12396716473473078755400) (lf 139104664461493) (lf 117659958689846)) (node (node (lf 1071961176664227982) (lf 8707691955289546227748) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1810587) (lf 3449251) (lf 747682759690207244))) (node (node (node (lf 1006739467) (lf 1107975678689460260) (lf 1006739467) (lf 1006739467)) (lf 2056347) (lf 6912794663) (lf 3342691)) (node (node (lf 118209782145171) (lf 127553751547984) (lf 118209782145171) (lf 118209782145171)) (lf 57730333810761) (lf 8523735087) (lf 2080894)) (node (node (lf 12416508041) (lf 8781541966586139164680) (lf 12416508041) (lf 12416508041)) (lf 102762974726248130400632852) (lf 140204310323383) (lf 116561923440716)) (node (node (lf 1482805) (lf 972868784883367974) (lf 1482805) (lf 1482805)) (lf 8389369933) (lf 3375389) (lf 1130485979371716622))))))
set_option maxRecDepth 524288 in
private def p19335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c322408390e621bc01082c505860de4039836f064e26f42f58999019a19cc01a8635002e094404181ff050204b40754ae18446174c01f80710bca17ac2f186a30ce61a8432286350bf6196612881ff0cb11aae0108b1c8cb300fc4f389e300420b14161863b06de0de419389f1137a26641ca803501f2032409580ea8c7700841628b1d06de27bc2318aec8ba71214091c30705ad02be4f589e913ca02bc09144b388fe05a2057c0af13ae12cc2c5c18113ba010c591806d0bd619cc31a858a8b630dbc16289e28b17088c129816b03c912ce05789d7090e06044ee81770386010c591806d078717ac339862f0505079637486cd0956079437d439b81ea0024098807d015a02f44d542838a5608c615d81ec815f010c591806d0bd619cc31285ed0c7e194423f80af13e20e740b489c7044627c423f88730bca17b42f586a30c7e19cc33e86510c4a0b340b48167071e15c40e1810b087612bc25889ed0902146415b842b0b7102be23f8043015e271c38585eb046219cc111862502d108c6241847f10e221b42f285ed0bd60f0c351863f0ce6146c33e86970ca21aac31282cd0cca05a40b3838f0736150c2a3822f046207240e281cb0b1610ec4f785b109660d3c32c85a10d2a155c2e9863b050609821d8c22915c201c2057c47f00860ec457582390216043406480cd137a007403685e50bd61a8c33985d70c4a00240b380af026e26aa561cac30c392bae0af806703192ba60e481668ccb11fc0b482cd04460e3c2c4412393ce279402189eb0246275c23f866515d6271c1c98ae895d7279409189d7165a2baa597c1c301792cb611c86e90906010c255870b078711fc2f285ed0bd61a8c31f86730cfa194431282cd02ce0e3c0e183c30b112bae4f289e7008627c41a2864d15871a842f1870b964601b2332c9e513d6048c4eb847f0086277403885eb0ce618943178167039226ac29582bb03de06c406089988787111c2a18513087612c44f641238302279402189e713ba01c42f6863f0ca20d144f885eb0ce618bc31a8487024626ac1e189c7048605dc0e181d513da147406081eb036226621e1c9ab068a27c41c982cd08ee27b40ea8aeb04460e4615d82528247279402189e700e21794351864500ce02a409189c7018e278c01082c506f20dbc4de8347825600d4561434588f60e44166412393ca010c4f380710bda18fc33285e50d461914033887110da0e4c1e083c3068e0d141f989e3061e0084161837106f20c9c1ea89bd1332199c09586a90e1617fc0914b0f961e189a595c21701d12ca63398624964f0f841974b25891216341d5c4470a310e961d583a507e12c8e01089e29643072c0b34b1f8a4607b258ec45b06ee0b1258dc4ed09e2111c18f856505820ddc4f74ae995d20b3258cc13702152c5e2c2850b08912c560318a9a96270de41624b1184662bea587c63f0d161262586c2dd093a2c2e22889e29613007c00d8998873b11ec1ce82cc960f2be40218b058d1201bc581c6730bd52c06247805705b11886115816915b2127a2fac1c902ce02cc310869b0be9041e1d782d8801f003c005810695ff059c57ecadf00dd2bee23a804b02d115b602e82d68acf0eb4169410f87ba0f5c15985b88217043c009810a89eb15b4220856689e313d421f84f095f311cc24e4af78562091257ac0cd02112bce31f868a836700940d9814895e303340744aef8102005a576c5470ad1161e2c384450b152bae248817695d32b4c0384ae7845605a2572c04f05992b8e246844895c305a456fc5170bc52b7603686138c262b6e35185e48d0b1a14316c69b0c592b6628b868095af1a843144ad580da2b4e32686a10bc52b4618182e90f71197634f865c8a9b11242cd854d07e10536540814c959f1a843264acd87be0fbc1984acb83ae144a564c48109592b1e22882f505852b1622882f9093915862b085aa958703340724329862a0fd41944ac188560adc2dd45818b32109c2c085b8957f045c15380b102692af62ae8559089118362cc82af0b75177e1cf85df0c1916b620785ac81db165c2d585ad0a8e119c22440e781ce003c07645d9801217642eb4abb80c20ecc24782da95731484237849e956f114c0a44ab5856616da559c3ad05b107ee0fd828095630ebc16d4aaf85320a6c0ae4aad8d421a02410c0cd021916f62cc85bc8c671a4c319481f9042207c1f84aab95521a0a324c6730c912aa63518612954f151c2c44aa5890a0b5a30dc0cd0072086407445dd8bba186a045c11f01152a8e3498662952f0ab415e4609952e1822550c5e10c1d2a7e2cc85ba953b12d42874a9b89260b5a54cc0cd020d2a5e3548674952b06640ee4a9389260b6a548c49302ed2a3e32385f18d3617c232bc6a90cad17e634985f88d1f1a6c3474a8d8a8e158a545c40706612a262048299150f165c2d64a858d4619122f0c5e10cb12a0e25583128bbf177c3304a818c9219cc30c4a7f8c621a7c30145b78b3216da53ec6450d461a0a53dc19903b129e624184ac94ef1114223850e94eb10f421f850e94e712242c24a71833206f2300c6a70c0129be0a78297036d29b6106867a94d7018416b467b83320a5c14045178d42187228ac5150886145a2eac5d50cf610ea534c0cd002d1a9635386a494cf1aa43044a65852e06e218cc319065d0d6e1ad83530f01) (ReplayFast.packedGroup 6 0x17bc1a489ed040a0394090812b133201fc0498095034a0c7c4f1832713d6094623084b50a6e13ba102c39b0b6107ce591803b00d626f4065805b1356121c4ee803b0bca17b4351863f0c8a17dc328839d13e2278c07b838f03e60dbc16280db040a112c22b89ef13d6151c1a48251089103de2f186a10bf6179435185d701ee02b4004467d83922bfa0f9c9bd03e627bc32cc45b06fa0b120f9c4630a8e15a42b1858903e60a6410d465380de2b7c04145bb88fe08fc041c2290965008e041895313d2008c185c48506160b5a1e9c04f07a5008e041895313d2062c011423f847e0b32011c9e5018a16ec01189c68c7710fc28940238306275c4cc863508fe013c0e4807f02ce17d430f862702621a8c31f85d70ca20b341c78af5021226f40648023001116ee2dd89e48c6b030c4d545bb809a27740c189d708fe08a40b486270c7e1944166838f0726279c18689dd07a2050c15d86e08b4b059c0f6858b95ae18722b8c26703ad155e015837901960b1407c86430a871a842fd44fd887211ee114816887370e1c1cd43d3868a08fc1d44391896213321c2c38f0b0d0c3e06580f884ab00d45344107890a041a129c435070a0f4a083c307020d093e119839d096608fe594864e847b0df44f740af89060c1c559408393d202bc04141d395a601c20e8c043068902be21c847b015e08fc05784850302277403885eb0ce618d4317823d089611ec05785d313ce12140c089dd00e217ac339862f0c6a1794351864510e621bc4f1802108b627bc1c882231522070c15d81e9163e09540d289ed03fe12d40e981d1163611242d282418a960a0211fc9d700820c3a11ec2bb0462070c0bb822304a5033e11e8241050102be21c89e5008602bc243848113ae27b4591806d0bd619cc3128b20815f2794057804308f62c8c03680cf049e275a067c9e313e2010c591806d0bda18fc328839d138e06044ee8439059a0e3c2f586730c5e11ec225887310de116c4f7858b02ee070c11882bb163e07a44f681a5096a143c0e981d109da169414085b9019e10ac08840af93ca08fc4f380af13c5093e21c85eb0ce618940b381c3039627b4113c537044d02be021802108b601b405789ee847f010c21c8b2300da17942f685eb0bc61a8c31f86730d42175c32886250c6a17ec166838f047e275c3328547073508fe127823e895f146c15d81c303d9093e591824f073727bc22d89e2849f112c2a38589044605ac12189c70736032c4de83870ad207fc15d824e88f727ac22b89e2878717a403840af8a8e10e42f685eb0c7e19cc3288625059a19941c78393015e275a0d7c6a30cfa10ea096c6a10d31020e4f48083025a06ba128c4b513d904b609689f104a227740c089d7008211f4187c70b0bd619cc3128167061e070c24281cb044e27b2128c12d13e201c42f586730c4a09444eb8041075311f4573425180e217ac339862f0bca1a8c322846115c2088c54881c30462278c01082c3063e0aec0f48b1f034a27b4039c4b509dd01c6038800100e504b62e989e7025a275c020870b0bca17ac35186730c8a18d41288aeb13b909461e1825103fe2b6a096c23f0ba6279c1d48001007e01cc4e385e50766090c351864502590ea62e989e70e1617942f586a30ce6191431a89e30c7607fc1cbc2bb04a9085e01082c4835f020c4f481af042e275a187c537039627b2113c4b50a25085e4f28b2308fe010c03685e50bda17ac351863f0ce619f43288625059a12cc0b381c3042e27c42b8843b095e13f44f685370902144a10bc47f02ce070c10b4225871e088c08641af93d208fc4f4848713ca010c041846100ce06bc4f380710bda17ac31f86730ca218bc1128177061e070c11884ac844b0d144f884870486271c1c982cd08ee27b429b84b502d6144a0d7c9e9090e020c4f2804308c212fc438886d164601b42f285ed0bd61a8c31f86730c8a1a5c328862f15da088c0bb81c30462278c16282c3063e0fec1d489f108f6089411382cd062a106c1cb83d50cde199c33c86a90c7a194c19581af057607a20d7c1af035209821d4c1c3044621cc32c89ef0a8616242c283a9056a16ec15d84b503d206942774543888e150c27784eb034a167c0f4824d0aad08c628d823095db27940218b2300da2b862f586730c6a0e4232cc5470b12161458b83a9056a16ea10bc4830cca111c2a1843b09fa27b429b8512815f162412189c6810727a44f580af0ba6279c04189d7008219644ee870b0bca1a8c3228aed13c6008416282c3163a0de4570836f064e27bc4de89f11332085c119803515e2271a576c0410bca17ac35186730c8a18940b4847d13e22bae4f18ae180420b1458e83790c7627bc10b89bc8cb32bac2e989e7008201c42f286a30c8a17ac33986250c6a19644e38ae1045627c41d9812c95c3010457046598ba6010403885e50d4619142f586730bc61a842fd863504521962575c5d313ce010403885e50d4619142f586730c4a18d41118ae182d2094423e81ff13e22b6e31d89e28787088c114812d0766271a041c083047f06044ee408393d6020c4e385d313ce278c01080730bca1a8c32282c505860dbc1bc8327137a0d1c4cc423b8c02182a041c0831522070c01f83c300e104b624285890a8e278c35589ee8107174c4f3822315c2271c11d823f13c60084041807301d7)) (q (ReplayFast.packedGroup 6 0xdee24785ba839f0acc2c041c18b322b02003c0631521000e1bd8007000601ec34b40038006001c0e789e30612279c16e89d708ea0e7c56289bd0d061a0435186a10c8a18740e089dd0bfa000401381671332072405f89aa8383000c00389e308a20b7423a81c1157627c433280470c69073e4eb80070382014c16a82d7075e122c4f389ed039e19844d541cf800611d402381cf0c6e059a313c2f9073d17f60e080cd000e00c400184510cdd17ee23a866302d1070600385fd00aa0dec2fd8493072106ee0dd8267038117f64e389d70006012c33e89e708ea19844d581c902ce189c31f868b0bfa000a337c2c5163a0dbc59589ee8c7b0f54130863d0cdd19f6003837b000611d432689f104662bec313863f0d16001c33e80030932148434689ec8d2f124c1c980068ca300ac328468d861219fe02b867989160b5a326c309075a2c02112c473044a2ab457c463d8cf218f2112c61d0c9a05a411282cc86f727942fd837b000519f658580028bf7001c03d86e8873f00ac5628a7d0ca10dee17189e286e700ac34186810d461a84322864d05860b14166837b06e6106c18a83d50bf60e7a332c3a90cc72b6424e46618186001a329c31305ad159e24785668ca3114458945ed892208dc553405f88ea11ea003c95300be001a1cdc63f0bda01c202fc003060a01c400183050bda18fc345805f08720e6c25046378c4e18fc34585fd958a278a2fdc6610d3e19aa2f5c47515d10f46228846f0a42126a003c00713cd0e9634486730bd601c202fc05f073714c4001405f893e000a003c003092a064400389c700be0e6c2498ab08737000c24a8195000e271c0c8895313ca0c44021800305e211cc11a805f07a20e3c166864d0d42178c2fd89bd019a010c439886f04a60e941cd80191612021400b45fb8086000c17885f7803a01b21e8c3d1027a042a2f9c06315250e6e001847305e20e6c1c78ad505990e6e00182f1079e0dbc1cd89e300420b1411eca7d15f1001e4a9803f000612540c8800705ba08f4031849313c6008403785ed0c7e1a2c2f989f10beb0eb416d45f3800611c4586423d800e000c24a8310804717b4579849a800f254c0018495032a06440038223004600fc001847305e217cc1ce82cd13e20e3c2488aa713de113c11e89bd003a2c1a11ec23d079d17ce00182f103a516c6294849a847b000c178836f0736278c01082c5046303ac0374007800e008e58a89e4800f00fc00182f10daa08dc4f881d30739000e4f48007090a008c16e80030726254a001c9e9000e121401182dd0462000c2d88023046608f44f8443b8c4e10ec31f867e820f018408345d7890a0e42118ca6b138d000e2d88041000627c423e81690c3a1a842f18b2300d1000e01182dd13d2001c24285b1008216ec4e3823100ba26ac0e481630c3a188c35086930bc617f400145bb80c20ecc16c4003804616c402089e9000e121416e80028b6327a4003848500460b740f289d68727015c16b439185ba0b5a11ec9e913c60bec4f38007090a0b742b3400385a60e3c07c800300d108c6003802305ba2a944f441e580c60b5a003c00703ca01d44a941e583ca279207dc6a30d19001e4f280fb000d081635085f281f727a40c580fa83e706c422b8327072103ee0f2895281ef162c0f540f1802a02f2003c00713c9020e30e86a10bc601a2003c1f313ae11fc02789dd13d207944a98007010610f421f846113c627ac10289ab0392059c30f861d0d461a843228629046203c407b89bd019a00c400b807d0bea04c41a48a9913da29d428982b3033e075a07bc9e3089603dc01582c681e30c9c078408383e6275c4ee847f009e008c16e89e9040a26ac0e481670c3a1a84314823c800f07cc0f2895313ae277423f804f004627a44e382290106187c31186a30d2617bc2fe839308c2278c4f580c3135616c42fa8007059603ea2d8c0c5133202b401383c383620c9c04b439383e6275c02789dd138e020c30e86a10c5207944a9802305ba27a406189ab039208f61a48231159227b20f2c1e50045081601189e305ca030c4a941f393d2008c0c1895303cb0b944f140b98d5218dc13040938bfa1a4c2f4402393d2008c04981e500ba26ac02b895300c2271c03189d7007607cc4f380b900e208cc2f285eb13e21a8c33986450c4a2ba421c8aea83e70c1c242870b0bd619cc3128ae908fa159c4f841e580c2015c0318953007601744d589d713ba271c0b8c229017307240388adf02c5024e01189e90126062c05c40f1818a266205cc9e90046279407889d708fe254c05c8059135600ec5618ae88173254c591803b00d617b42f5863f0ce61944312803b138e27941ce89f1090603c44eb847f059a019425981670cca03cc0e18447039627b428984ab01721aea07bc463047a278a078c181012701d44ee89e50076254c04989e701e2275c07b89c700b226ac4f2847f12a600ec03881218bd619cc3128ae881ef0e4c2dd40f193ca254c04989e700be271c1c9800b002603c400e8b09137a04ac072836f0782198c34983c281e327944a9809313ce017c4e3839300b626ac01d806b01ee017c4e3817102da1b7c0f280f10dca025609d86bc812700ec049805f00b2275c4d58b2308fe19f2049cb2313ba00ec4e3865313ae016c4d589c70076002c00981f3164601ac2f286a30c8a) (ReplayFast.packedGroup 6 0x840368b030d1229d6298866894d72c0c3448a698a621282530c4530c3927c64ee807093df01b44eecb0313b927b631681ea93d711cc178801f08a6008a0f2c2dd05e2079452549e980020b6c0e7851493c7111c21f85689267114c237852113c6187228fc01b007a01b2000c9e9126626a4530800114be11bc52d851f0ce228ea011c02300d927a60008a5f004a279c4ca43a7874e0e841f849e78606296a06dc0db0295266618f82c28ce7009403689948bfb0094370899481c7084c071425588be2c4a000ca610002292c19f8a5a82ff0b1416183fb06c20cac31c85fc800319cc012899514b605fc000803f00822754501810714ba0c0403885e5150a2aa451d899914b600944ca810714ba0c0402e830d13ce26a44e2808104a9279e22f847b138f060450c417f94b600944ca817f0dc2298452d8025132a01b42f285e3150a145c49a8a03138e24cc4d449c794760c344ccc17d13e524d623c8b2092670304339c673137521ce1c782da90e328ec012899505ee296a370c02114751a361808a5a862f080c18b467394c20d0c52d465d804a01a44ca461f80c22a922fdc31f0bf3117c161431788ba052a186c45f0ce5036e2fc80da82ff00944ca82f7147502fe17d8a5c80632a9452d830706461aa452e4025818a01ec0188a1902fe280c05f89d50096062c52f8475030a27cc4d4802503562adc308851715d226ec0288167039629845548683062e19e45258a5b044b14cc174849a817f26a40188a190dc206140c5817f13e6297c5018453035611d430e8615155218b43418a5b0a66126c0f582dd05d2072c5258a61075e16e2018c6e1017e280c1128a5f061a00c423f8870806317ec018461d804a06ac0a445fb8bf627cc30bc45f147517ee112818914bd00c61128a5f017e280c01889d5047a187c55489e714761b84016847b029605244e281ff040606ac53189a9070e1a7a018c22514be02fc50186e1020e292c02780c313762ba430f8aa9147606244f9847b005a27140a58031019a07fc10180e9070e298a23dc02b0402052a11ec04b08f5089605f8a030dc211d41128a4b00ae0c244cc831709321a0428b823d009627541b9c3af0d190c5e2288a3a847b11d40b381cb10e5089651d80bf1406013c23a86e1077624cc49a845105c62be42fd822913aa0dcc0298225019a271205fc6e10306297c05f8309047a292a05fc18314be185c37083bb126624d40bd89f308a602fc101820114c627140188387147603a401680c9019a275418b89c714950c5e23982e3009a2be43418681150a176456782c3058a0c5c16683fb06c2106c1bf865d0c39271e51d80550306297c4cc8a5b05ea12843418a850cc6271a05fc18314be05ec4f9845300aa02fa30bc6170306297a30bca3b03fe185c0bd89f28c2f114402a89eb0c2e27a205fc0bf13d32a6c52540bf93e6060c52f80bf05d2296a05fcaf90d062aa40a58025135202fc4f489ba93d700b4171814b15562be230bc6e105ba0c245258a3b15f200b430b8682847b0b7452d8a3b047a26a405f834113751a160f586850941279605183328dc31b844f98a5d0312297c4f282ff14b527964f5805700f61b844f9818914be26640bd8a0309421a0428b85eb13c927ae52589e513d30d0452d49e7831227ca4f2c0c31375278e55486830935277634484a08dc328ec016845f14ba030c06289bb14b626a417981ab064601fc37049d79476051c4d481bb066606ac19186c2938f03144d449bd805a117c58982010bbb192c2ee814a9357013c23f8b209333148443949538a66296a185c057061521ce33c8a6090e3292c02b8aa48c2f2aa40a545f98bf2185a337c38701d10ce623a866e86670ccc1ed83388d5300ac354423d88a208f4331486f83aa12340bb46718ce2198a07ac0cb01e921b615582bc90d729f4250470b888613aa370c097151e0b0a36dc131085a051236ac38901d11aee1908ac68d530de416046a7880e10da351c4090b011a8624582da80bf012c02f466f8bd614cc337469f8256039a34ec22d072a1b6a34dc6890a5d037e06f80d08d33113c24e4663804e198a11fc23f02d114be29784a08d2f098c124469588720b0a349c3e7066112862508439093d1a3602b82d48d1710ac09c467d90d221ac1f8400980121892339c323058519c653e86688cdf2b64334466d8cd211440158683150a0b122f5c0470bd519ae23a81668cd3114424d466789160b62332c2bb0b49198e1918ac68cc3113c250465b89260b6232ac0ab0bb1188623a86208ca30bc458345b1889a16c2327c03d0bd507ce28e81f28c8b010457444fd809613f2127c04f049d15862cb856086530d4c1944125822a049209ac1170269168e2c785a2824f04540934129822a04a2099c1170265190617c86508c0f190430340098ce6002231fc6730c9d18e634a86548c631a7c31845bb8d4e16ea130c6a704c1176e35485da8c6f1a4c34e46358d36196a2f7c6a30bdd0f5633883d48c3b19ac1ea45fd8cda0f522edc66707a916ee33483d484c318e413040098bb600222dcc48b05a512ce02784b283a30bbc0e841b388b206ca2d6c5970b5916d620f8abe81a3047406845518b3615422d7c5990b6916ae2cc85b8825f046409744bd8b3a12f22d4c5970b55169e2cb85a88b03165c2d34139823604e21cfc5970b5d))) (q (q (ReplayFast.packedGroup 6 0x298c0d886910f6629ac442858b839611e402081eb0b16059a535c17d11a611bc38283a50b611c1618188ca8d2306c408c832708ae07cc38f87050e421a440e5864905860b1c06c882b0f4605f417e883894c7047c08d80bd0fae0d0c3f549e994c627a43f94a63835606c443c4a5f94be07340e4889c94bf0fbc1f283df07d6200c0e5881e94bb047c08d80bc94b7047c08d80bd03862bfa525c07b032128ee0b38b2f1039286619189029407280c3f183210fd5280e1938325119527ce08e811f002d27a60d687dc93cf0e9424d4561881a0a642b049d78122049a195c4d109b6112215cc35307ea024409382b9065527562ce810189720fc207ec0fd0202005a195c3f50655272626c84cf0891271e2ad855f08912716222843d0ad126ee515898705ca28fa4afc2df05ee257a4d4c16b03b5265614e85a88ce7104c339461384ce098c0b6861292a711ac0ae494982da06320efc4270b55076e0ef826f03b5251e28486e090e311940ae46e1856a2a7a34dc409150d03461b580d08d1b0a545434209884e18320d3c1a7041119ce14e8a8686570c54195407388ce01ca337c5790afe137426984488c370a6c30d465f813a026400b461d881216a230dc4090a91185e28482b503b2016c0ee46138176075a2fec6070cbd155e0a7821c869f0c541a7454989c22a1a2a1c4e3014606f227ecaa1069d127e244858286eb0dd42d1439187020fc2094c28907f6024406c8128857318e4302423f8c720caa0f6c16b03ad079603082d4822304440f2804f009a251a0f2c11112ae012c4a44111807e010402189c88207117c30e40bf807a01a2040c47b0c2601c2012c0cd006a19ba000c0bf004a265408188710bfa020411f80008103185c00040318a2610fc256400193e6000405f80310242292c088817d140611fc0c38a190bfa040c012899514760b9433980810bc503e623f8166806300944ca810305ba28ec010803113e6117c07882b9135103c656e861c806328ec0188a4b004a2654010811105ba040c05f817d030e19cc5018a190bc611fc040c517159e08f40b38169059a27540e18223071e03c2018c025132a008408882dd0206000424080bf00ba0c1c33982db14ba296c2f285e3071e2a1455485170a862c7453181e513e603e44ea808113520c8c01882c1138a0dbc30d4081822205f45018025132a008408180bf006e020400b80cd01fa271405e8b13038610e40b340f98222061c50c817d140600944ca8021020602fc27e82290aae0b0c07c89c50646032401c8aef1351079601289950042297416e8b1d14c6044425584a9017e000422f830d02962c4c16289a903fe27141b780810ad200d42a48a77002e109c06683b6820700040888481017e00944ca803b007e010402189d51406292c0be89f305b6040c52d808113ad0446012899514be04440208a0303ca2a3c03841118222292c52f8001091602fc02e8391004a26540f689c5003a2a3c33941ed804a26540888a4b03da26a400d8a5f0002122c05f805d0722296c0368b030d3507b651d81ed13e600e405f805d0102005c06689d50002297c2458391004a265401084510d1a2c0c3448a5f0002122c05f805d0722127425084750a36280c0ea89e9000d044601289950dc2127a078c13700b203c4088449f804a265452f82f10ce62c0c3448a5f004a2654178847314b614cc24f442b803e2b7453041ed804a26540f68a4b0086297c4a989ea83db02fc21581ec820721bc0ea810301791a3601289950cbb00fc036442b94be000424580bf00ba0e440128995003e051c5308195032218644378b03046a01b401f89d4868f0adc21585aa8573030405f423f80da1794554861d03db03044d44171884a16aa090c05d0cf103d61c78223047d02fe4388025132a26ec01e8a3b004201b42f18517017e280c574812110e200944ca89bb007a28ec010806d0bca2aa454280f5017e280c21c8475058a297c1b7818713e6052c0ff80e70c3a04ac4d4412190e200944ca89bb007a28ec010806d0bca2a1407a812102e210e416282c306de0d1c4d4832314b505c64388025132a26ec01e8a3b004201b42f18517017e2ba45014121943221c40128995137600f405f8a0302e2275207ac0bf140600944ca89bb007a271400e81ed143201a42f280f5150a2754090843908fe11d45258a5f020e0ae232ac01d05f62c4a090c9bb004a265401e80bf1406271400e812100d103d62f185430a2e179411480cb02c6195407a41ed938a07b452f80bf140600944ca801d137600f42f586251606279c03641ed804a265400e89bb007a01a405f8a03004a26540c389f3003a26ec01e85e50bc6179c5428aa90a2e18b40e48ae9070e058c21c847f14c6088c0a58a4b08c607fc0f682b994ba1a3432e41ed8002120418384ad0a3607b415c825e8cbb00944ca801d162628ea05fca6b14be02fc4e3438788ba081c0348613029502fe0128995137600f41c389f3003e19742f28a8515520c5c5318a7d147607fc100845f138a187405f869f13510e1e535817d14bd02fe012899500420dbc1c380bf058929f60128995003e00f403485e51552185c0a541e58002123401281e5132929ae012899513760004246803d14fa292c031839114760084535806c951f2c0c3448953094129f651d8473004a265417889bb007a) (ReplayFast.packedGroup 6 0x42411ac2350f760bd43d9423585fa1c120aac91307a2233a084c4970c8e001408487ef0fd614cc49687f70fba114c00f89e916061a2424d846d08e217d43424109892e0424298815482130fbc1ef811f023a08d4198800508d21ff400b8109096a0544277442b83862972084c3ef07be0cc424b87fd0c8e125421585330212233c18983230ee904263238497085614cc4ee88db02122ae2215c8fd120e232c29089dc846b125c323842b046a21bc5308933102e186450c8b030a66147c483486f800614cc437887b08de19c4433486f8006191c43a8497085608d428f85e5150a198c433442b8036047c08d8473008610ac43747fd892e191c002851b14061ff40aa486f80060cfc1a0887b1002296c05e81d510c508d624a83ef07ca0f7c1f5867d085624cc020803d007e23cc444880f109221bc11a8194907f231c451886682ab006c24a811f023620fc46388cb067e0d0446d880b02aa298a41fc01b107e239c239804312211ff624b80050c8e280c3fe88fd119e20fe1af8662902f10ac4998041007a244c44881b3102d1ff60028647092e280c24a883f0a7d042600d86830d122a14581806902121ff24eec01b13ba1a0c3448a851606198c0348109109927761e8866908da11c42fa8936907f146c4ee851e8ffb213433188448a3f006c28f806d008200fc084883f03661ff250cc1ab14c210ac30a803d007e18b40f581c3021229743fe4a038a361fbc49687f70fba007c4f48b030d12146c25049eb81da13d24f4c06d007e27a23fbc92d023a047c23480170fc6006401c87d90fee01a44f4c1090fb51fde2f28b03150a1a2432c83d10cd21fdc3fa847108ea12d43fc87df0a8e2b8a496c7e708e6010c3f1802112232c1433448a3808627aa24bc79d0f66191c3df87bb0a6211443318a850d06125c236847108e61f4c2fa87b68d870eb42f646478c8e1ecc1d28a688d0b1fe443f842b1266010401e8937114606cc412464b80860b32323c6470d0629a2323c11d023e2a1455486410a6212843448b0300e21e743d181030f5200e400b4635896a2b8a084c11d02360ebc08445f188e2127222bc159036d0e6e1cd85a88787076405e433788c20fbc1ef8537096a02be19884ee80f314dc256400593e609a413d81bd07de0f7c00287f3066e235c05787c7006627a41e1807911de240c19182df0e510f0e00289f3015e1f1c019887911ae1fcc00c83c308ae247417a890288af00144f980af0f8e00cc43c88d70fe600642f843c3820618643248456815f00144f988d70fe6006431a8879007202bc48e82fd0786192c323892c8c9729740ea86851131191e290846f0ce2240a1e1c00513e6235c00c87f30c6a21e401c80af123a0bf440e851f0bca2a143318902815f235c05782dd05ca2a9447740af91ae18d443c83c30bca178c54285170c9602bc4778647023e046c23f8645147502be36180af000205f40c38899075222ea361c83b11ae244450c86a88c970104323c17d11310f0e1e1806900da244442b8043020e23ba31ac1030c322c0c31a891d0be223bc02182e500d918d6081861916060bf428f806d12662074020892d14ba075444c45f18206186432485d708af0c344814069807e01a21e1c0710602240a002c9f304d209ec0de800507be0fbc19b845703620f0a04bc07f012d115e1f783df0f3a00cc19b89e907850e6e23184ac800b27cc2f880050fe200643f182fd0fd61aec1afc39b0c95001600285f10d861f9c24589f300321fac29687e31406115c17b82c30c8e18d41af82d7060e10bc3f746c38be227cc36182eb0fd51b0e00c804300da179454280190d8529ae021811f023602f40ea87df089b11fc52d4023808614a422682f108e6008a531c8d3110a1a16020847514b518be16e8303024223aa315c2eb119517c60d8826904f606f41f783df066e0f0e501872a83e708c416141b3823e046c0aac1d5017902ae03380c6800b02ac0e189f3000a00640aa851d03661e7401987e313d21f7422b81eb02922aa431541b38a3a06c40f5862b01f62aa40f981b30f6600cc433415580ee1f2a002c0ab038627cc00c800513d2055422c81490c2a18b429581ea800b09ec13880ab03b207744f981c3003200141e1851d0be21a140d881eb0c5e1c465818068801f08d400746858fc60b9438845f18a3a01b42f285e7150a18b453143c383861fd446d81b102fa248429482fd0d09001600285f100e217942f38a850bde18b453587f50786236a535c51d14c707ac0d886c38fc6115c50182c28be3010c16e87110d8617c4479471185ba17c43f346c38a3a06c40f5862b01f607cc46385f1892615b20aac9e90fba21ec28e81eb0c5603ec0f9886681570554055871104d209ec0de89e907de0f7c19a8003099b0c9436140ab8e2209a413d81bd13e6055405584b113d2147422c81b30c2a1a3c26683250c5a17c408f811b017a204a388c26904f606f44f98155015627a4388430f807e0c3a388c7dd08b2147425880190e22052238fc07713e51c4630a868f140613322f8c1cd03d502ae4f4887b0fea00641f783df036618542f88335120e0c941f783e507be0fac08f811b0e3e1c4404b80ab0d2302f440f415584d209ec0de83ef07be0cdc0aa88db0fea0c9c0d8872a82ab0f7c1f7833713e609a413d81bd0a3a00e4019801902aa)) (q (ReplayFast.packedGroup 6 0x2a1455480a7058a052c01a836f03fe20ec32c892f150e13d2017c27b04d2046408f802f0372029a2f7c45f005a2b740a44151800a1fcc08e811f006e005c0a888ef02060d0440e4151807605442f7889900ae017403087c7103a215c46b802103920ce4036891d0bc6145c0b18229030e22ea0a8c68502a2015c46b82df11dd17be0a8805b00c620741a088ee82a300143f9803713e5040e00280c10fe500160468691103a1aa438481030bde1f1c348881d011a198c48e80050082057c02e8059030e0542331c5ef0f8e006c020806d0bca2a1433188d68e13226402d806a820721e408188d68d5317bc342c6850f8d040e2f787c70036040a2f7c691103a02342f74691811a1a443e3834111de015c002469181520234055468585ee235a332c0bb00d518be21081348bdf0144002451f80ba2972266c2eb0c5d113602d80bc8857241c1e1c93511190e6e1f28271153d0cd60ac834305830d04479415987de0f941ef83eb1026207c19f880e82a3226442b88ef1176240c23f82eb0761048e134827b024606f43ce87c703620fbc1ef87bb066a1332091c1230582148c3e5412382a201ac091879f00ba1edc02d87ab08fe1e7401d815903561ea40c387af05820cde3d587cb039619920acc15100d6048c3cf805b0f5600ec07b87cb09020562160c15100f20b7416040f7839603dc49a407988c2120403c42c18f76054403581230f3e01643d2805b0f5601743db824f067e1f4c3e5848302b314dc25a80bb0a25054603581230f3e01743db805b0f5611fc3ce87c30f7614cc17486710f65048e05480c681c7047408c801d0a3e038c3ec410993da185204bc097118d03c613d82710d0903561a0880a80d71c7c035408f8186075a035c27b04e2047c08d81510582023c3dd812311ce010c32387eb00d6000c06a80f108be232a035c109024605f4035415182a2001425a8109024601ac29b84810a26023c3dd88e70086191c13d827102b2075c226888c82b3001425a8109024601ac29b84810a26075406341518246023c47387bb01ab0b94465408f82a2191c0478109024601ac0028351066e0c8c3f380d502b10cde4638043067e0d0446d880b096a14dc240851303aa1134442415982b21f9a0a8c08f0f3a0c8c3d9408f800a0424091806b07de0f7c04783370f520cc41cd8251023a047c0a8433784d209ec0a381b7011e0014084812300d60cdc1cdc7b7067e1f2a160c3c3018d03ae23080ea811f048c04782eb05ee231a075c4b50a6e12041cd84ec811f048c04780eb0fcd056619f87f481d7191c19f87f501ab0d0453587d6811f0424091806b000a0fbc13d826907be006c0478147020606dc19888c704a2025e19f88da811f0424091806b000a0fbc13d826907ca0f7c1f5808f036e19f419f82c0811f023c00d80050212048c03583ef07be0cc4075817d1112010403685e50bc617bc28b8097126a0352075c04307de0f7c198808f00360424091806b000a01b419f85e50bde025c06ac17d023a047c06a815104a103561f7827b07ca09c41ef83eb023e046c0ec8690811f023c2f185170bca06ac0d280050212048c03580d501d60cfc0ac82c1866e21ea0acc33f150a069400d83ef07ca0f7c1f5833104a2236c16184390682207c52d817d113903ae0d581a507de0f7c434833104a223cc49a817d11110356084812301aa01aa047c1ab0212048c035808f01ab010c020888902fa21a2047c01b00d901ae1f7811d02320f7c08f87f10f8623fc475801b05d6010c215806b035621dc198831111a61c240478017007220e406a85e500d9035654285d901aa0b02035c7f10f8623fc475842b00860bac00d83ef023a04641ef811f0d5221dc198831111a61c2439480170072056441c875301b201ac07582c08d5310ac02182eb0036047c08d833f00da03c449085e5087217bc04b881914b602f40ea889488570c8c469412382121aa43e188ff0fe2047c08e8123002e00641f783df0662234c191810310ee09a41388179085622da081c2f702051aa609181810d511cf639e88cf05ee23f239ec2fb0602232a354caa5060e09a413882bd07be0f9421b811902360512215c2bd05761d9a091c42b0bae10ac1f783df02460cc43f7412382461eac3dd842b04f609c40ec87cb039614943dd879d07de0f7c19887b306461cf42558744824710ac002846107de09ec08e826907be047c09187df00821f8c198864700da178c28b89350d521fd240bc06d15be24d23f1c1230fd60bdc3f141238856175c09147fd911a0bdc44240838082020c49a47f7920e0bdc46d47ef800a118413d811d04d2047c35441238856001423083ef04f6047413483df023e0cc409186a9896a14dc27781b702a3054400b41238036047408f830d002e00e4091804100da17942f18a850a2e24d448388db107a0c8c35485d31225048e186811f023a005c01c8485111a2214415832300e2179454286a902462242186c01b0fde223444288630207040c540830c8fdf006c020806d0bca178c5548517126a21ec08188da885704243f887c311fe2254469804100360c8c17b806d0bca178c5428517058610e43228167085620623eec00f10a51c161a488028d0b076452e4647803600843f145f588c213bc22184ac873709a41ef839a8a3f007c00d87dc892f145c32288188213) (ReplayFast.packedGroup 6 0x20e005806b001e02ac2e98041090a00dc01a801900160014230873d010602b4414806d0bde17942f181a5150a145c2fc8935063e094441e40ad8e7a010401b8019000a01b42f285e3150a145c49a80ad0caa0b0c43a8913063e17bc0d28250815b00dc002843908be059c43d81c308c209a41ef84b50a6e144438480a589d6029427640838e7a0104002882f10ce17dc04183870bc6236c46f8517096a11242a388e308fa191452d880a8157003c005806b006e02ac05680d70032044c0c0815500e217942f48a850c66038c453825510c9038e005806b006a00dc07183eb07be0e2c0bf886706f209a41f2827107be0af421b82bb085e1da20bfc201072d055646788751166020622f8080828f117c23d41138156002c0358037006a20a4417845f106a0064007800500e217945428aa90bf2052418f81a504a2002c0358035107a03041a187fa81c7232c41a8003115e26f447e40d78016174a056c0ab001e002c0358037006a0064442882b10c6117c03885e5150a2c4c2e988908157002c2eb800f80ce003c11a800f11a60bdc47f400f801e234c01080ad112a035c47580ab08fe010403680e3092e178a055c00f015a225402080ab11a600840338005022601b443b85e508d206d40ae8a850326084c10a88390cb2249206bc00f015a225402080ab11a600840028119023e035c005805d0226206403688770bca178c0da8a850a2e029c574831f0d29035e00780ab023a047c06b8877006e005a06bc0ad00ce051c0c840ad801e02ac469811b02aa00bc01a8037107221dc22f8081015a22dc01f87dc815b003c05588d302aa00bc01b887708be00d441c8021000a01b42f785e5034a2a1455482c3058a19640a5831f06de24940ff80d901ae119c2b4844709de018c29f81b3015a20620aac8eb11fe03041a088188227234c01ec45f0042046408f806d0bde17940d28a851332029a007c155001e0084465400f82aa232c0aa800f007a05fc01d805d022622320bfc03d02aa2234020847514b6044e4098afd0c9d00f6055800f005e00d40aa8835001e00bc0558037074a018c0aa8005007a17945428aa902fe19640e384b50366000c4858ab708ce0694277851b022500f61d2806300da00f40d981c787a2241a01ec03d1025055629989f0822719a423883d115521144162836f0926001432c8641044a052c0ff8113000a09a41ef891702aa071c48c422590f621fc43e84b50a8e119c571411395520dbc2288493000a09a41ef814b010207fc06c80d7022622f446088c3038f12d44f54113815a20943618822815b046408d86ad007a02b42ec40978a8e1122007c0ab012e003c01088c701ab0354465400f801e0234473804300da17945428113119505fe18f86911195003e007817f0bca01b402181c5807a0304407417f811a00141f7811907ca0f7c1f5811f150a2aa40bf8ac7063e029c0d281b5156e044c33e417f918e035606080d4801f001425a809d013e00dc01a808d023605fc2f2806d0086010401f88c7106621a4444884908a2020400788aa82ff0014554817f105e20fc433851b08a6052c277820708ce237a0bfcaa9150a001422882c506de044c41988690cb2052c47a81ff08ce01c42b484ef1606151c28d868911f211c4334411388a2044c021847300da178c5818acf0d120b340bf85930b2a175204bc0ab012e071447988c7074a0f420e2c08d0226010c239806d0bca178c5818a85159e1a2416681c50f36236c0bfc41b08e6114411282c3062a05fa0e2c33f07a2232a04bc021012d038e020800b0032296a04bc097119502ae03584f10156016c07181c51112227419f888c838b01ac055805b01c613c433181c50c8e01ac01d806d0bc6145c33581cb00d600ec23a806d0bc6145c0b48223159e09c402c83e511e6216c12782cd126e0e3c54f8586838b01ac01d87f1112a248400d881681c7038c00284b500d602ac02c805b09e2071c33281c511d62254429824f020624a20e2c4f10156071c035803b038a1894581864700d9071627880ab01c6071c3328005096a01ac02c805b020607144448849162223e20e2c06b0156016402d803b038a14cc446884d049e24320e3c4cd11fe0bc447340e3800a12d403580ab00b2016c278803b038e038c03580ab00b6019c002844908d206420e3c51b0912071447587e71112212447388f900360c0c57e8b10838b071400d87530d0a2254429824f125107163f887db0fbe1fe4178824e81c7146c03580ab00b2016c278803b00161d140e2801b0fe21f6c3ef82f108e60ec407187e0838b01ac01d84f10156016c02c851b000a1d1422284b5022609a408c83df02361e743cc8685112a214c47f806d08fe093c19d833d0bc624a428b8acf01da059c25982cd038a071c11780f3073218f23cec51b00d600ec3a9c2f113dd18f635686bf08060a3c31e474591d61f9c473801b060627ba394c26907be1c2607683e504e216aa354c45115f11a4622882c282db05b428946638cc60bc4342c2eb11fd198e475830311cd13d6400834910f513c6035806708bb0174063415184d20f7c27884ef08ce16a2081c4890a250016002890281b7117410380da805f047408f8063002d00160a8887911ae117c01683df07de0cbc081881d000a1fcc1348119023e00bc3e382f7007a01b42f785e5034a)))) (q (q (q (ReplayFast.packedGroup 6 0x7d433d40e18ac6087a06ec0dd01c2005a12ac4b50371094621e863a83ef07dc2a8423583ea005a0e3c57f038d08c60a78190845f07dc1404227888210f42c4420d852e08320adc15b0375043600a810c844b066414b800f14da06da043c087034508360dc8201841a0a020f6c5cd0f1907a62868448838f15e422441c581e6107409941b387ce0cba0d2c157032905fe0cc8a6482db06640dc415f8a06141c224415d80520e1a0acc28d0571055617a867082a3113c2f84069803a01a20a5c2970aad051e0238ae881c70a340714081851e020207cc04f01f104d617d86aa824700ac32c411f809a0e7201bc469006d046614a869a81e3104c4ca40eb80c6196a071c40113ad035e0b58af681ab109415985aa815b14240e040ab8bbe04ca052c2b103d9025e18a83fb07a9020e13a8265029e06e2040c403024d01e627485ac80d70ad428485b680cf107c2d585af053e13dc27e813480b70adc3454037806e06d40ae404580421144328403b808219aa017c053104100661d68586801f001413d8271001e020401d879f0f76011402d87b7090a00640eb8343044e1f2a00cc019001e02043df87bb008a048c02d87b70f660bcc017817d006a1ea43d189bd03021eba02dc081001e019a022c081001e1eec01d879f008a0d043db40458032003c04087bf0f761f0c17f803b0f3e011401787ab06721eca022c7bf0f761f0c17f800b0f660c4c19c8a9b0f5500ee007808100b5006600c809700ae1c7a00cc005001e00ec16e80970f660c1c3e18451008a00bc00c8123006a1e8c01b87a900d61f3c23380630f7614cc08e865f013e01e43e5846f07a219b4341836f1552052c0ff8569088e14fc0a84079801e048c04b803b008a00bc00282dd0f660c1c3e18451003200d43d180370f5201ac3e784670f7614cc08c84b515c6151c3e984710cd219b43418aa90296036435b40458f660c1c3e187bb0a660b743d58475067219a43cf868100ba145c022848b0a3e0b6c0e183af02ce012c3d2404580ba03c201dc00f0246001408e811f01061f0c02287a9006e05f40da8187002e1eac07587af00761f2c3dd852508f20cda022c00f024603040078005012e020c3e187bb02461e7c02280eb0149011608387a5008a00143d9802d08be069404e8149005e18443d58517126a01e43e54083846a003c091800501061f0c060879f0f7601e4052c3430f95020e00781230f761ecc04b8533010600bc3d580c106721e7a041c4510016020c34183d109361f2c2388667075a1f4a04bc081001e1edc033c0670f75020e5548a8508a2046400c8035006e0b143d187a9029603643584067801e048c1a08066810301d438f406b8cb2081c2ee406781821e7a02dc0c1024500f6016845f0291003e01e80ab00ce003c22e806a801f03040028081005e003c13d827103ae02b401e82dd001e187c040802f14be09c413d81d7007a0b741f282770ffa1cf43fb85670b7a092402d82f70686202a02dc84d121a08cc2d9873a807b0294041800f00b6025c0be88690102231c0e2803c812f020c052805b0102001400784610232047c444804101aa06d44638187014e0084455831f00da17942f18a850a2e0b0c49a83a908b623cc47c88f5096a120404b40d5814a020c444804100b600140078869003e01b42f18517126a23cc25a85370902030413d827115950296040811f023a005c02d800f000a0204017827b023209c408f803b00c201740eb80ad14be02940da8187014e0c7c06a802100da17942f18a850a2e0b0c215843902ce200c1a1889c81ab211444288db114e11e41d840ad890a089a052c0ad014a232c215802115f902b608c811f10f6236c00f85ef00da06942f280a7150a17ea052c119023e149405281a5014e0c7c05689350c4a2c0c03683430042202a056c863110a007c11885f8814b03dc43185ef1109016e033806b08ba020c0358acd00760014007846100ce1f9c00d806d0bc6145c063805b111224d447984b50a6e120405640838106029432340ad8a1e02b427540a58106008406a4083814a020c16480c102b20cd41a48906814b020c002800f08c212d429b80a509d6028c27640a5801e0014240853701c5020e002800f010612d429b848101ae0292056c4b50e5102960358005001e020c052805b08c2120425a8537008601b42f3862d0bc6145c13d826909da06940db8513038607a407c818705762202052c481096a14dc13d82711596120429b84b502da01aa041c00f01060fbc1f283df07d6029440f8341120d029619f83491025020e021806d0bc6145c035805b01060cfc1e14083808601b42f1806b00b6020c02c8517113a1fd442d823d117a061c186408388ee11fc44e4081801601ac01b80350032003c04180ad014a02ac0aa81810102010c0af817f0366051c27a41b391b60d24405417f801601ac01a883d06921fea0afc8bd0692201a0a3cadd028d0206463883310d2020445541558016044e060806a814b003c0568487001601ac0028461096a14dc05240ad815a020c005806b000a003c23081130016222444e80f10e0902b6041800b00d600140078461015602b4089c4b50a6e1204052c0a501c712d406bc26907be1c2428740ad82be006400580f102b201040af806d0bc6145c49a82c1085502ae05582e505ee239a055c62b118d) (ReplayFast.packedGroup 6 0x8ac25981651096072c184812110b902ce2cc864d1096013c07c8511126a070c1c78b2510b901f623a859d0b320136025823d1622059c49a88bf118a070c23e404982f609e413981850056091409b8acf0b36166442080490ac6222c026811f059a22941c7858d0912227c19f888e809300ac0bd8841030a220c13c8273048a04dc22f8687154604b413e83e307d20124247848b114a076444f822d00fa224c1db869c80fb0c2439b81cd0ad5012603e80570b3a166c224888708d6228402488a5045a15142ba838f072a0b6418488928093166c2cc858d0c9a0e3c024407d8b36166423684710b0a2292024c89306ee0f02015c17b030a117c3418a85005611b423a841d0ac500ae09b85170b361664024802b0bd605a4111802f00fa123c047c3b30b1901f65678517126a05a411185eb07da166c1f183dd0b320fa403e858d0912030c40f407d871e0b340618810805f061401780c3101100be09b85170752030c413402b809205ec0c28137159e09cc13c807d11160b341c7802f011e091c015408f8b3a09f413985990912023c28c402f8aa215aa015c17b005e20b44458185026e117c3418a85159e22941a28893021601ec443845100560b141b7813d079501f60bd8185009204dc22f8683150a0814019827304f20584123841d00fa20b44438627049e224a03ec48b113e014c0178a9901fa04c403e80b5100a0734059441d84f209cc0bd818502c2091c019859d0b360f741f48449110e11ac0ab88a1024620b401780cd075e1b520b0c59d07da09fc1f183dd0c9a100c449846908d6221c447889b08aa2282024c161009201ec1bd4049826e145c02480c3083901260bd888b009215ae061880482c305ec09b851702c2030c20e888b0092201220ec5eb009e20420b0c0c302c10a0e03d812082c30a0c0bd827d04e6075c0b0807b0d9505860b0859d0b3220140e6889f06e7122c28c428380f605ec0c2827904e6091c3ae424f86120dca09bc6810c8606140bd818904e609e422f88b9112e1074476804f050615bc12783a9048e2154312863f0a220e3c085813710360d044804283831205ec0c2868108be190c20e88ed1256159424482830a611596491833f120114c62ce859b08910a0e0c4817b030a1a0422f8531117218a42348283123d14c60c4892b02f6225c2ce85990386072c491847d8912146222ac45506ee0c8415f441d831216741f6827f07c60f7446a841d1256100c326844b08d211ac487891f124e0ddc15f8321120110760c4817b030a225c45c859d0b3609cc2cc82790ade11f411582470a5e1124225846908d6247c4938545083a248c298855783861462298c897045611f402b81650c4618dc4398574883b072c258841c8a5f225c115827d04e6122c0ec892303961b2222fc45f0b3a166c297844908da122c53a8ab911b914be234846b093e11d444d88a10a52198224fc5b10d3224c222fc52f0ac6155c0e1856508be127c53a88c8893f166c2cc804f01f2189431f8511071e29d42988621093e23922b2c56314ea22a22b1c47308ea222a2abc5990942146c28a445f9116117c443452f957214bc48445518a2e17ac44f83491115153647688d505ca1f122a5c451089e23820a4c1ad02911276008831c88bf11441718af8881711d424e438d88161a4c1c6414d88be053228fc04100d9144623f8ae4829b053416343c380260f0a27ac2af05220af2278c2950b4d13b614a82b889d70ad42db44e9890a0b4a266c0b109f9125e145812485b7172416d447784f6003c25f82690379007e00f800280c30ebc03040a788ee029a23dc96b05ea264223bc01501c911be146812688bb004400580a680c3018416c445b8926112210ec26d04c60872229c0070325037e1b380de88770bf4514439183960e421dfc285024d0e4623c85a483eb027c00b40df83ea037a1c1c38307210a7e14f8a14844309b41318220842318240994201842208021b6c6f5077a1bc211ac44506d9087e11a828084371bd41df86e881c3087c2a3821b01c10436008810c84770f44078c23b038902e608a80d901720f42039c0f100e619ca217c41301d910ae2358564884311ac2b5420b83e2082a20ec43b02c9106e1b483f08807123c2a64055887a11a402a43ab888a0eaa1fdc54b03d10cd6253833484170a2c10583d08113022418e43ef89ae139c0e3433d950e135c19e43eb897e154c2d14079853601e2105c0d904150f9e26f858087ab12ac2a042ab852a16a212dc2ab04b60af20d3c4850891035e052827501ad02e62ff8603017218c40d341f983f20a020cbc19704c10f4614583fd01b204920e2c2a50389082e53f820a83d3142c0f44195895606521e1c00b01c90aa621082a902650ec6154862e873f1f442d087c8873b111c221858887331b842db8427072f12442c4438b88d213b20b7c16f03b50e1e1488a96845f166c11741ed83da1db20c7c78f031e1e4210dc21b08d6087a0c7c5c30ed905de27b853e80ab063c0ca805502ed0de62478584864f120419340ab86c21074055433d868e070424480ec841b165c14b820d03720f7c10a839e86770a5c2af84e70b4d0ce621386e0866f0b8c4bb433589461122193c4830b7907b60f6878e861b0a6415c42db8b8e1e32160c4e303750ae626f85ac853f0c9c503428f8b3a06741404277823a)) (q (ReplayFast.packedGroup 6 0xd7c161401d803600640be80090b3a0fb42cd83dd0f8a1ee424984490f6a112c234846b02a6055c3e487d10a52128434180fb150a1ef41978321057e00741cf84c8803b165c3c1855509861c8200dc00900361ef400c800900360cfc3e6848d0b3a16641a0851903aa1e8200dc01902fa006c0bc88b900860b2446a80210046179c316801d0ac9008e00c817d005500762ce8599091a1464257850e80370114178847303a6192c1c7803311c211ac00c82f108e6010c0138847007223940e888d100361f940118689160601bc00e883104320092011c59d0b2e16c425088d90a3601b200dc2f10b36006c0388023160623643448ab90c6a237201cc59b0b321244121858c804f0e3c2cd8599023e009c472403385e211cc1d28698804f12442c140198012009c01980190f5a221c17e803b11161aa43418a85003200cc00487ad110e0bf4013805f114201241b78689160600e201dc2fd0076224c02f88a1008e22940a886830d122a14581804906de00e2023c59b0b3201fa01dc2fd0b3a0fb413f83e307ba00ec452840308d211ac44d88a10a5221ac09a403b85fa1144010859b0b2e11c42f886270d0620b4542821300922c741b78421114100e60108123105a00e410980e9019a19744204019801200cc23a803b004e023c3408517008e088c567868300be1f4422780190f8201343dc805905fe1ef202cc7d1044601643ea85450f822a142ce859b07ba165c1f480b308921ed41c4846906ee1f240d7878709820afa059c22300b21f5413e8273091607643e680b303960b3c3a040598b3616641bc404d8b32013c17683450a220e143ea40198066002401d802708ea023c34085170bd61e840238acf00321f5458887a700b21ee4027804d071e0b3456887bc80b301641d786a1016709f4139859903b21f340e5874f0ae61d2a023c1650966070c0e587b9008e1f3200cc019044608e457d87a68033166c2cc801914e61ee44d587cc811f00ec0048027006611d40478499089e017c3e8408f8a661ef203fc48f075a160a036c1b50715012622882fd042d00ee013805f0076145c3408625160600cc2a5804906060bf4466404988ea126c02485331199014e0da84f280770104019803b05ba0c0c17885eb126a24244748121102900ee013859b0b2e014c019807f0d122c0c024804100661a245818681159e24d42f5847502d2088c01d81c311ba20340478b11108e016402388c90a220e3c410806d003a20c2047c8dd0b3a166423e88e480ff152c205405f8b36165c029c21508550126010851e806700cc013818700121f1444b80410092248c49a8625160601b401088d48093009c0c38033112e16742cd85990092122c224850f08d21502024c187001223b402f80530091017e0c3800909120126024892a809b088c58c404991da11fc3e280410b32235418880210a3e178c3be8517159e05a42b985108067009c0c380090f8a235417b8900805f147407b40278012009c0c9402b8012153403640278092002401784a30906129401385970b321dec3be85bf0ef1009e232804d04f209cc123826b004e00ac15e803280a711fc027859b0b32160c07a8584809b16742cd81a6809712140c94049915200240c980090f62012445682e5110609f4139859908ca14c425184a50902076445f81cb0e8613e439f40498b3a166c02488b908ca069a024c009092a064a019c22b0b2e16643ad87630b861d92017c4650a6100ae3ea88fb05ca2392013c7ad11160b944434009805e00ac024804d005e00ac0c2817b00ae00cc2ce827d07da09cc2cc80c50186075c0458017019200241b9805280130bd4427888f11621fb440a804b00be009c03f800880a72334406834311b9013601582dd009a014c03ec3af03c9014e01582dd009a0dec029802f030a05ec059851b011e224c23a867900f902ce16e80b505f219e405940b584f209cc12382dd112622d448d822b0ec2148433f8914816709f413981d904f2091c472888711522374115852103961ce2047c2f905fe233203ec893116a246c48a88d10456072c2288b0f02c90146397874d03c21dba026c02f0056012602488c905ea23a2024c2e305d22332017c189005e23b448080c30682206a023c59d0b320dca017c18902f6167413e82730b32030c0eb83731202206c1a18922805706140bd818904e609e409b8517005622e444b804910aa00bc47680470c9a0c2449582470a5e0182017c02b031204dc28b817b112e2b3c2cc804f08fe03e42598511126a051c0e18223005e0e3c5928922808f00ac0c481370a2e061445c817b112e012442a859b0b32013440d81c9008e051c0b183a908da088c047892a809b06240bd8185005604dc28b88b9112e167413e83ed04fe0f8c13983dd05060764491847903960594026822b080624aa026c92311aa243c1ee83e908d211ac48f892707120ddc28e853b0e9101262ce8599009608f4114893508da058c2ab8922805704dc5678517030a05ec2ce82730b3209e422f8683150a00ac122804908ea17ac03e804d0b360f8c2cc83e910861ffc42880510166218405a884b076a013c2c689350912217205ac59d07da09fc1f183dd080611a4235884710b2217c22a884e816721441f183e90ade08ac1e983b702ca212c0e586a110b901f62f5847500fa210c3ff80b310c2) (ReplayFast.packedGroup 6 0x77e0ef825482b713740ad41df89ba129c2a041038206077c0a789e283fb13740fe41ed84fa07b212bc29d085d04062e8878081330b1404c810106ae1dda080c2c502020b0c08082c501320d6c3a381e10e5612ac12b41f7827207da162c353013107de14c82c1138e0f642d384d9139205540fb42c38b9e1e0a160c299138e16a2080c09906a61d9a04cc6cd01320404372428f885a063a080c101041f173c37e41018ba203f435e84270dde1bec09c85b500ce182c2be857702aa18044e481010ce60afc37886b707a21b4204cc6e50b9e026437e41bf83c21cca04cc6e5013203f62e486fe81331b9404c80dd8d9a02760f086c681330d1c2bb857d03820adc08d829b013202740ee82450b4e040c20684bb13c60a3c10781be813b026415b813901ba017c23581d481330adc04e8099018203f20cec19d03a90afe14c855f0b4d095e270854081bb095c0dd404381ba010a0aec03f02b9077e0ef8512857b1bfc2e286fa84ab140412a42b38dfa170437f4255855e07520efc19d04a9040e28a810303bd06de37d85cb0df9002600481b6851b0fd41f9877e850b0f5c5934205860e0812025cb150095081618484528097012c0c9820503190a0e21e870a837b06f423481b684ff0c1417c896880cf0c54058806684fb09f42e885cf0f2509f63b785cb0ee109e63b985c50edd09ce213894683670f640d9415182aa0542102c465095907f6253853a835f16640cc81ae81a307f40684105840a1b7a07fc10501fe005a135c14f14c9095e15b84d309ba0752127c4ab0461020e4dd80230106286a126c71d0b821c6a123c1c700d5091627384d70891033e067854f072d049e145812683f7166c0fd42438b6a1d2a120c4830a7d059620f84fb016216d45508164847b105c1a983150b6a02c427f84fc8473085c224422d884e098c1348a9f13aa0752080c42706c610342cb8581150e1574131826903aa040454f422b88c61502114c4d909e1088e2068abd0b01086612b8386842f0da40fb417b8b322a7c1cd826301da0fc425b8a86827314040bd40fd885203f409c42138a0a05a20e8c40d03a1082e19384ac82db108c0b64149856a05220c7c18f041608462e785c90f2d082e0c787710b821dca102c6d1049a1b920e6c2af052a103c0e64201856a29ea065c2410b5100a601480ca83f312ac52541f5853215a20b9c40502e505b61b183c5076d054e0a9816c821314fc25a854081b700bc0d681088197032c06d41d788c611842c04173879210da08ec11d0cbe11da08fc2b10332075c0b985970536047c32f811d03f1047e14d85970562066423b81fb023d008e17a802283e7010449a4085865a0212059c26b016502e614680b883cb0ad41cc405588c20152004c0090401077614d833c83ab109c0aa85aa83a7109c0e8c295055e073609b860c836b028c16041af856a0a02022c29b0089049614284010249014e1b08052834f103c1f3402b878a00aa021c413008506164ef81ab133d00ae202802a82fb10944a3417b899e05ec54f83d707c22a1c13384bc82f7098c1378a8707b612f20bcc1c7156905a62be815082cf0934105416586aa0d3a0b1c1dd0c6a075a0a5c14b0bfd05862318a8c826f04dc2d541558afa15dc224411f83322a540eb8a71023e06da0a8c4270b5d053614c85a88297299c2da4149884a10242d58137153d051e26685b480a70ff406c8052826f122454384b501d904d602e82d4825f10641088430810b12dc042831c819b0334482412d8356162a091c09b03e9047e234863481f710942d740f585662a7a055c2af015503a615785b6819b00240d68002816709f405940c985d20c0c4b340b589e614f201dc291007502ce00481b881570a5415e4097898a0562047c0f30155020e1788968808f0ad4023407f8b6a1824218407189c62792037c25709e901b62da831501620d4c27e406389be19ca02fc29b09c2169a02cc29b0a91014e1e885fd06fd0136050833080931034270868c808f14240ee404589c205b2021c29d025d00ee12b886c8073020c0a540338c0e025a017c459029100ae2118436804f097427a4025805a0532011c2fd066d008621286a6803b10f422184ee80372a1c339840902890066020802e8013006400e82dd162a007400d801902fa00243dc88ed060623a200ec01b003a0084474401d803205f400e8021005611a448089050a5227c2010c01b00320094235802b11920064012846b0056006c01388f102fa23b400e859d0b2e008418f832309e606d43f4402188a200840114027803205f400d802508d600ac4768533001216741f6859b07ba12fc197831111920c843ba8ae30a75009600e801902fa00240128027006600ac22580390076149c4f3403b91aa21540108321007e07ca01cc06309262ac424980630ca500ce01384bf004a007400d801902fa23b424f8683150a232401086ba804f009c012801d006611a41d2849e8067009c012801d003600642ce8597005623dc46485330d3200840aa86830fd22a14563831f00a623c2015c59d0b36116a013c01b003205f42ce859b11da247c249802a804b007400c817d0b3a166c2368025004e00ac48f4027803205f400e8025004e27c2015c4690891009e299801902fa166c48f852508d218d449140258a5a00944f888d4804b10e401083210047))) (q (q (ReplayFast.packedGroup 6 0x10b407981ff004e023c0a2408b833e02dc18d809b011505be18c850e82b70fe41fa86b281e707fc01380f3015a03f40cd40a981521bfa087c22f0ddd03ce0ff802702a6023e148822480b7025c37a4027821e016c3668051071e009c15982bd0b3e15841b686bd054e00ec37886df011e03ca097c3f707f21ae2087c0510d9a016c0a986e50542173c2e480f3871e1af437e86ff05320ae408785610dde0a3436f836d01e60d4c09740518dea01440ad8027012e13b4159415b857a025c21381cd036d014637a809702b601440b785cf061a1e2a0b7c76b02b70144366830d085a063c0b782970a86028c0ad811e82df05bc372409d895605da04cc51909021502028c6cd00b601443c485d10ed5014604c8097085a07b403c8050813310b40f685d10e2a02740b28098813b01e404e408f8ae6023a0d1c33307d60e320cec0f313a5016e02d819b82761b9202dc05b0da105ce1a3840f034e024426f8547048615a20a4c0e30d8904ce0a781b480b70524107805b026505be2e781be82bf136c2a04149842217442e481488297173c3ac41498df6016c37f414787f20fcc3864081822e0a942c781c50c16180413081a9010104de2bf857906560cca092c129024904c61328696825304a413f824c82530bcc17f830112d9049623d8984801b0034123411b8676138408d805e823f09bc0ce411d87be0f9409b839a80b7043c14c81c10226141402d411b8a7a156c0af409189be04e415c822304c6141404885b6822b048c19940ed827201ac4a383d701d9044e10981f6821f04e408e810f0afe046a077c19905360ad408f80c10176044c0de8a7103f607a41f78ab481af055410b40a98ae61b7a04ec1e30d81024624185388067045409483610065019e03381430df1019e37c8091013a019c372817d0c3602e2033c6ef0dca1be4048809d00ce186c054406780ce0972052c1c701a9019e37f8425022e029414383ff0b1e050436686b70b6a0c5420f80b10c16183c30086a50b76178409280d70dd20d440a38067069a13dc16581fd0a7a03bc37a40d787aa05cc25f83750de1029630d87010346186c0a086b90d9e029409884250c361b3c18a85b5083e02c4305860f0c02178406b86eb06a2051c033834d09ee0b2c0fe853d0dee03be269815481af186c0a086b900f605cc06386f307a21b4c537824f03361132052c08d0296052204ec6f90122029404e40b981521bfa052c6ef0dca1b1c13c80a50153170c37e40a58282102413c82a30b2204f435e86b7045e17fc53382a9076203bc05481dd014a092c06b40a58812077436880ef027a1af405286df020603cc05c86f500561bc2052c16f056205ac4d480a50a0609d413380ed049109e60be86fe83bb0a642d48a870abe156c0af89c90a7e121c0ed40d781ae041204ec6f9027a1be437781410d7a1b3404e86c103ba1aba13bc0dd0dc907860f086cc8487075c2a0423f84e6033a0eec14b01c5024637c81430486077437d86c70122078c3664091812209120a4c401077d02463778149053a1b1c11786b7098a18142008091062a0d5411f425d827a1af20eec6fb03ba1bba12bc085018d09365158a4d05f6261a0eec1dd0489091e00580bc848b1b942e386fe83bb090c20481dd0536052436681650d79090e37c8143047b1bf437285cd0df5068e09e86be82f3171c373405b868e016c2c4411d82720b04080c43d0201046e2bc81c713920afa080c50502f1029e3af8a67023a090a01ac035014d021e0e085050a020d1c270805f0202088c2a3822b0ad1016e0e08501015a0d1c15b811b0b32151c2a7805f0502068c043805a845304e44a3850900d60f5c07684a30a7d087e1ce8227016901fe1a9807e823b04e42848947048e0f5c26c81d70a7104361ce84ea80b7043402d410180be04e41a381c10912271a023c599056a09dc0cc8297008e185c05b811d0cbe115c10f40cf83320a4c15785990a1208041cd85b7019e06ba04cc1010ecd025e3778099012e054e37281338ba21bea04bc13b012d026604c82730dfe025c09d85c90dc9025e35e823d013208a415a842702660ce42d581b70a1614340a98257012e1bea099c35b0132109c20c83f5036e073c19c813f02a6074c27b83d9045e17fc3008a670cae19dc21883bb062a0d2c16483b501de04cc15286de847b026413982298dfe0af42e4809904521b941fa8419027e08f42c8811705661b1c35b822f012217fc3028639062a0d4c0ac83290bb610c425f83710d1a1034378423d8cee1804117c6c701c61ada114c5c90dca0114159422584ba2a5a0b7c50702dd05d60ba81da841b104c339801d0581025e2e88727012e1c1a0a9c2b5084e1b8428581d50b5615dc286829b048a054a0efc42d04f20b6c2e88794808b0a5454b804509c2061c2a0416384ee083425f84e7001e0894117865f0176058a081c6df03e21b4204cc6cd0dde093411e809903be08a413e81e302060b1213ec13b0e31093604c827d0479040e21382af0b5615f42bb860d03a20a54122810309e108a60ef8099047a109c306825509b208ac114423d847a1bfa0efc6ef036e026416181df027e04ec38d84c702b21c0a0efc2c3013209340ef82c582761c4a126c13b04990b0e04c82b304fb109c30684f700db106403641df884e077c306423d8dde026409d823d0d79) (ReplayFast.packedGroup 6 0x33c4b7413b944203944be405d8a7e0174011413980f60652076c0ed02720394071896281db281c4b080ed142504e64ae80ad141104de05e80e51485025e04b8a45131a02f4518412f94aa03944c9412b81c603b44c4412981ca037451b4101888a10f400e80a8803f000c00f802d12d1025e04b8a25019e25ca04bc0e50201023e49d89a5017a268a036c06d012e023a093c965142e033c5084061949e290403089d0824b129c0d2411d9426281c05d8a0c82370c3405c411784c615c2087c33f068226c205cc0b90dc904364ba80af1305040e5198a47017a263a080c981015e263207ec0a50a0203d2079c079050503c609583c281df0bec37440ed85fa1ba2074c2f90dd1039e1ac86e881cb0bdc37440e385ea1ba206ec3010dd1036617786e881af0bb437440cf85d61ba2065c2e90dd1032617386e8817b0b9437440bb85c61ba205bc2e10dd102be16f86e8815b0c0c37440ab85fe1ba2045c4470115019e0338044802b0bcc374400d801a005407240398eae00e439240a9950e07d42c040a78462097a03bc023024214fa03ac4810812075c21983c9095a14dc2c082230702275200bc07700ea005a037c06f0dd10286219804480f301e40044015802a004c05e403380660c4c374409d8e2a171c38e4097864a0a7a04ac2cb0dd1024e26d832b0a62106a048c951035624e2037c06f12be25741758a04811f01b44cd83211339008e18880230dd1023609b80d4810f134c280853c8107138c2a040818d46011203fc13d0089017602e86a080e71024022406b8b2e01aa037ca07141a0b944b0406b8b32009a011c06b0106008c064406d94162854191899e80d7020c03582f705be25ea035c96d05d6287a034c5670b7203ea033c4090299018e39787350b7e1cca02fca9d02dd016e0a1804480a7055c11c405180d2024c18740098012019a026c2b502e101260c281ad0362265a022c0090df100ce092808f0066093417b8a3480670c0c21d4027804e00cc2e685c30f2900ce3b785bf0ee5009e3c981790f2d002600482bd004e011401981d3081e025a022c1b70013009c004804509da016a022c2b3004e00cc104809704aa010e253815e8067002437a4027816e054c00480270b9e010c019805b061a01e43aa872304e60782019c08700661e2a021c0270012011409c805b01220ae40d380a100f2018c26f814704c6154c199808d00861e1438b872d0e1e11bc0b380a70bfd01161078027801201cc09c876b004e0ae40d384df04c6010e11581d4806709cc0264027812e1b8a004c027057a002402482b5004e0e3c019804300a600cc09d802700a20a5435e825b008a08ec378405380de1ada021c051052a02ac20681d10b522a1c02183e108ce15640f480e90bda07640ed81a1018202ba028c027036d01260198027036e04ec35e86fb0d9a05940f186ef00f21b1a022c3f9082a1b7436c83bd07a2014c30085530cee0aac218840f06ba1b5a019c153004f01bc019804909da009c14a813b008a096c0674049804e00cc024823f05650126013806f00920acc35b86c700a201ac28485790a7a12fc19581590ddd0126159806f004e02b435b86bd0d8e0124004c0090da1012636f828b03e2020437e4027806601bc01380cb00da017c02485530da20e3c1b686b700a61bc2036c033019601c404a807f05661bbc366806d09ee02a4074407f804e1b4401980cb012a045c0378293004e02ec35b86cd0dfa040c305828b054e01fc2c781970a8501fe0198095027610541c7807f0d9a1bbc036809d0435032e01380ca81a701ec25583110be6064a065c03301960a5412d80d280ff1b3435e807f0ddd034e01980cb027613b403780cf8dbe1af4078810e81971b44019806f0d6e1b1c09d86bd025e1b342da860b0c020f4424b812701c6023437780d30d4a0a2437e81a30de102ee0e285b50d9100ce01980b781fa1b92043c14b0ea10166195853c806700cc03786da806700cc05686bc80671b9403980270066103402c80dc806701bc039842d006602840a2403381ce0e3c1b6842d079a1adc20a86bd0dde1bc4368808701b21b1c41b8032815319bc29e406f827e054c09f80a908260164037827680ff0fd403f406f80de02a405b813f02a502de14e8228815304fc039406f81fa04fc372404381de0ad414d819900de2a1c2d481af0086139c1fd81e5040102861868172811f0eec094408b8882035a037c269023901462218100804f07fc013404d83fe0142023c17b0b5d010e2cd80ca807706b450a400983fe009c01d800902a6011c08d828e8013010c00482b3036e025c0674043870e0ab414b81990b2e058a004c29703320ab41c380a308ee002201dc1ff004e010c01d806b0a12013404b808b00e601bc10f408b83fe009c021803b00d6142414c824101d900ee026809701e60acc07e8561011600ec372408b8dea10b41e6836d0d7a161c08580a9033a1b7a039c20f0dc9013605b841100860c340ff8027085a04fc0c7894707c20132021c1b703fe009c021821902a5010e02182bd012e15841b680f303fe009c045820d00e60432045c15b0d7a10641ad84310cea19dc53386010116071436f408b812e1bb40a486b4808707fc013842d0086023c0f6404383fe009c14c85ad081e1354160808b016e04fc05081df0086143405d8174816f)) (q (ReplayFast.packedGroup 6 0x1b61b580b680930f3c01c402d83760124016405d80e601b454340078956001a019c3431359008619f8349135d001e003805b0066008406a825f01350086010800700b60f54059825f046e03f423481f8804300cc066800707aa01ec09c803700b9001e010805b020e12ac03d80990136032c05380070045032e02d80ad820e09da04dc07b0956041c1028022813302cc07e82590249017602e80c6806701ec019402180420022036c2630231018e29a85230049017e031848b00bd0046008811c80a316e429f402d80da1caa008c011015e038c507402992aa033c4fb40119412032c50240018016000419989e50136027c02d8871079e004407f810504be00a40d686c6805300a44ec401180160a1403183cf13ca0ccc04f887100b61a7c18c81b3077200c4008802d01a215dc0918949007500b619a80308023097c2bd833480170f540304001805a0004056812b025d0016135814f02fe047c28c40018002025c01c400180020404552801109d2039c056800501b202641d3831d097214f2000caa5001613a4073838f090a15b430f8b15015a03e4199802b0ace03c400080510206075c54380f3008a2abc098825f031901460728a0113a2270c1198050820700044a1895b129608cc07081cf009a072436440e180b602e206cc7c901ca2412056c0ad12de28e406c89c10c3e273c274838f162a27ec51681290ace0144119800081b302b451c8aa509d203644b78a2d066604a406e80f081b302b446c896f147212142748aa5002228b409480d9063a12e429e803c81b3001404b83a6815b02b44b7401385aa0b4c0098234815b02b451640ab8206043407280cf144d015e08580df04bd00e603080ab0012049c062803909d2015a055c0ab0011015e00a803300ae0362045c0e701160cd428080fb153e09b41318221030e0382080c485007903a658a8393032100be017802681af00cc015803f026a008a064c07900e6008c06b80c700ee032206bc04100f2117406b802301b319e429f40d780e61174011810105ad00fe03c8041018e117406e803e819304042b640bb827a009428e802c816f0d9c1e74015802a02ea055c06306620f8404c403981b200e406c80ab12d602bc4bc40ab81b2033c0728a1c802b005405580d6802b02dc0648015143d02de05b8a2a813b027438c40b7816e28fa06bc0bb01ae03a450d412781ce03e205dc0bb145228740658a348177049c51e80bb1499049e05780e3149101165448044811b023402240fd81fa011203ac0750089048630e8044814b0294022406980d20112026c04d008903ee07d8044823305c4022410782fa0112010c021008903e6353804481ab035402240f382320112077ca8b0089039e211804481bb0f1402240db87920112066c3c7008902fe2028044816710940224099886e011204bc4350089018e203804480c3018437d401d81e60072030c04500c2050c0f386e480c301140a1851b0d8e01e411e404f890200f2015c02b008901060a08044807f0b54011403d803212b201dc0990a7900e606e80c9002a259a018c01914f100be0188019056a29e401785ae80630064105402f890200c2016c13b02890096066898a803f051c4ac4019887a12a400c8465003e06341c980e70006118423184a7008a050c01686110c2a145c316802f142a280452082bb009e03e401281c304a2295a017c52b035a07ac0f781c3057609444fa81cb142d007e23280e7000600642308463094e12a42258183162a007c0178097028a18542d0852b035a1a3c31681ef01b6132c15d81c309620944093402d805a281c5168a310a5606b415d8203007100b6016803d00760c5c0d68a58805f000c00f8097062e281c50680bd12c100a64a680bd13b500962918390803306040c580e708ca118425384a90006007c00c8145005e184428b80b280330064031846501ce000c0c58463020e00944b48a31137e05744e6402580320b2403183bb08ca039c001846108c612a421e802514b2018401489c2804b039c0c08019020e009401f84650316007c001802f0e22186201fc041007e272a012c01900c61194073818b000611842318989131a25140d6820706fa04fc012401988ca039c0c5801f0006060423084630952112c05f814b003226244c2802f06ee18643248148803302fc06c80ef149e14ac00c40bf81b228b44b489f9005e184430c8517160607cc5178121017e26d206cc137145225a406c8a1a826f04dc07780bd147904de4bb80b71309018e0318136829304fc163413788ca039c001818b003e12a42308145005e184428b8136828b051451641378302062c07384a7095202ce05984a9094e118407384650316007c0018181026e051e4fc80bd13f904de0f980cd04a2070c07c8a410a56036a066c137145d02ce4b4897712b2051c07c81c304a1018e2548253020e1184254843d00c60ccc27482d70ace01140b680f080c7129c23080e700c605340a440638b32165c05980cd00c5053623280e700061184134827b001e06e40d6813f0e550526254843f087a0522014c37d0051052e4c680ef14a5052627482d7093a0e9a0a3c14712ee25644d5898a828f02f409b81f313f9051652080bd131104fe18f8008803326144ff81ad01b600640e48a51024226e209ec52d0275039e25480e7094e1bea09dc13b015e) (q (ReplayFast.packedGroup 5 0x14000853700b600aa002c0390092029c02d80010a6e0084006806f0066001412f80f50171001603f8021001a01bc0c0825902160444004805b012a000429b8021001a01bc0c081870a3601c40118029003e000c012801113490006010800d00de060400c80390a7a0004024800900fe032c05f805b00ea0c64060800504b2015c08580650229001602d825f014a02e2000c03901ba000402d80048003008401c804500020022002c53d0042003403784a3003202e408381cf0a02097c00282768067028401c402b8a7a118400484df09a2054405c4029817a00b4015802901ca255a016c95101ca2782015c51b017a00ac072897f012203da015c9a1144604b44b340238182004e01c8021014201fc063800d002603d407d85670056008c024810b00ca01bc02b8122804700e407d85670042028404b8169074615dc0238059005e008a015c03901f600842b3839b0b32028404b802b07460fc401182570a7a02ca015c03901f600842b380a101ea01241ce8227004602cc05380b48027076c0158027004201fc04e802d00d600e40508097018e00d425f808509aa139400783f1013201b4224812300660b4408080130322158401b403383b6026c0318032806b008406381db005a027c022808112a606440808034805b008401681010bea00d605d809b006702c43a6402d807200fc064402b807200840508097018e14fc29e84bf08c2021400784a30a620fc404c832b0011008600b800d004203140c58189066600b2010c0c300c2005c29b800d03160c2c0158a0d0042285a015c10f0066284200bc05b00c2150400484df0106005605680b8802306ac07b400d80c2016c00b80b9020e016c0068105001204cc13b400d801a005401c80a1005600d407e80690032004201ac0e1002f003400a80a70071005606d8034801b018400680490496034a006c061001a005401d8009061a069c15c84df13c6005a01dc00d01c100d603d8a82802b016c0828015001b0034030804d00b600240388276801b073c125805b020a039c020857d0aee01fc03081070226015400c833502c200ec2808087011600d454f800d018e062410e4055820e073c084854100aa055201dc57702aa140402c4017866600ec0b580c1022d0056004811b048a1bea008c015079e008c03f805b018a0024077831b002e018403a80b9011a042c06f8010817b033c05e4095812a1bd2065c53706660022008c25f020a004205ec33f015e25c205bc05b004d02ce018804f01f5029e00480758572137c134853d00ea150204dc09b014e26d405e89b6814f033c07289b28137250449f80af127902661b48365079d) (ReplayFast.packedGroup 4 0x480010006137c030400180b602e4000800700c1000e005800180420024001803900b60004002800f00d20032007c4e9000100360008051004d00160018039012e016c0008033001a00140768011004e01dc29f8541018e122c25f832d001e024a008c03900020eb41d0809700b600cc07d80d50232122c12f827101d2275410a8052800b0004001805b020201c400a40038072025c00080030012069c18684df00860ae40d980750ad2150429e8aa509d208b430983aa8007000c01c80010202016c03e8b150ace012c0c88005006e097c00f8131026a15b409080dd1389001610a8066800700e4000810100f2016c00183cf01920eb4199805d162a017c011400380720004080807900b6037406b80eb066616e40114001806600e40008017003200f402784450886121c001801d000a165c039807901e601fc00d80a90102004c1348089070500160008017016602da001c011003e000400b804f006200cc001805b018602cc055800d005e14d40378079030e001405e872f0f2a06ac2d989a68007004400f8001002e013c018803300b6030c05980250156003401785230b6601bc03c8731030e000c0d5808e803f008406340118146005c000803d090e013c02d80228003000400b4005805a033c057894e8007000c05e802c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19335 : (runProg 6 (evenMask 217) (s19335,get4 s19335 0) p19335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s19335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6114,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1321,(R Z7607 u104 104),Z1321,Z1321⟩,(R u45 Z2338 45),Z3452⟩,⟨⟨(R u65 Z221 65),Z6406,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1499 93),(R u113 Z2602 113),Z3793⟩,⟨⟨Z556,(R Z6608 u104 104),Z556,Z556⟩,Z1836,Z2815,(R (R Z5056 u12 12) u76 76)⟩,⟨⟨(R u84 Z1024 84),Z6853,(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2165,Z3044,(R (R Z5811 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6156,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,(R Z7736 u98 98),Z1358,Z1358⟩,(R u45 Z2398 45),Z3501⟩,⟨⟨(R u72 Z288 72),Z6440,(R u72 Z288 72),(R u72 Z288 72)⟩,(R u29 Z1555 29),(R (R Z2654 u20 20) u60 60),Z3866⟩,⟨⟨Z671,Z6658,Z671,Z671⟩,Z1936,(R u24 Z2847 24),Z5434⟩,⟨⟨(R u93 Z1083 93),(R Z6992 u98 98),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2217,(R u64 Z3169 64),Z5960⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6244,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1404,(R Z7771 u104 104),Z1404,Z1404⟩,(R u113 Z2508 113),Z3620⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6522,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R Z1734 u33 33),Z2742,(R (R Z4955 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z6740 u104 104),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R u39 Z1984 39),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z5548 u60 60) u124 124)⟩,⟨⟨(R Z1147 u88 88),(R Z7252 u98 98),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R Z2266 u12 12) u60 60),(R u64 Z3267 64),Z6004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6288,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1483 29),Z7844,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2549 113),Z3719⟩,⟨⟨Z502,(R Z6560 u98 98),Z502,Z502⟩,Z1820,Z2775,(R (R Z5002 u12 12) u76 76)⟩,⟨⟨Z953,(R Z6831 u104 104),Z953,Z953⟩,(R u45 Z2084 45),Z2991,(R (R Z5702 u60 60) u124 124)⟩,⟨⟨(R u24 Z1203 24),(R Z7522 u98 98),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 Z2319 109),Z3335,Z6058⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6128,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1328,(R Z7691 u98 98),Z1328,Z1328⟩,(R u109 Z2358 109),Z3460⟩,⟨⟨(R u65 Z233 65),Z6414,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1505 29),(R u113 Z2612 113),Z3799⟩,⟨⟨(R Z560 u76 76),(R Z6616 u104 104),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1853,Z2822,Z5148⟩,⟨⟨(R u84 Z1031 84),(R Z6858 u104 104),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R Z2183 u98 98),(R Z3049 u124 124),(R (R Z5857 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6178,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1368,(R (R Z7741 u98 98) u104 104),Z1368,Z1368⟩,(R u109 Z2421 109),Z3545⟩,⟨⟨Z300,(R Z6496 u98 98),Z300,Z300⟩,(R u29 Z1569 29),(R u84 Z2670 84),Z3881⟩,⟨⟨Z696,Z6666,Z696,Z696⟩,Z1946,(R u24 Z2853 24),Z5464⟩,⟨⟨(R u24 Z1098 24),Z7029,(R u24 Z1098 24),(R u24 Z1098 24)⟩,Z2221,(R Z3206 u128 128),Z5974⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6258,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1412,Z7776,Z1412,Z1412⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3639⟩,⟨⟨Z406,(R Z6536 u98 98),Z406,Z406⟩,Z1765,Z2755,(R (R Z4967 u12 12) u76 76)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6770,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R u39 Z1996 39),(R u113 Z2927 113),Z5568⟩,⟨⟨(R u24 Z1154 24),Z7323,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2279,(R u64 Z3274 64),Z6012⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z6366,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,(R u93 Z1487 93),(R u113 Z2555 113),Z3735⟩,⟨⟨(R Z509 u76 76),(R Z6572 u104 104),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1824,Z2780,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6840 u98 98) u104 104),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u109 Z2121 109),(R Z2996 u124 124),Z5733⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z7540 u104 104),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,(R u109 Z2323 109),Z3355,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6136,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1344,Z7701,Z1344,Z1344⟩,(R u109 Z2364 109),Z3488⟩,⟨⟨Z267,Z6422,Z267,Z267⟩,(R u93 Z1527 93),(R u113 Z2616 113),Z3816⟩,⟨⟨Z564,Z6634,Z564,Z564⟩,(R (R Z1867 u98 98) u104 104),Z2835,Z5213⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z6863,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z2197,(R u45 (R u29 Z3121 29) 45),(R (R Z5867 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6196 u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1377,(R (R Z7745 u98 98) u104 104),Z1377,Z1377⟩,(R Z2457 u16 16),Z3566⟩,⟨⟨(R u39 Z320 39),(R Z6504 u104 104),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1590 93),(R u49 Z2682 49),(R (R Z4911 u12 12) u76 76)⟩,⟨⟨Z724,Z6680,Z724,Z724⟩,(R (R Z1972 u98 98) u104 104),(R u64 (R u24 Z2858 24) 64),Z5505⟩,⟨⟨(R u24 Z1111 24),Z7124,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2225,Z3211,Z5988⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6268,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z7799 u104 104),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u49 Z2525 49),Z3651⟩,⟨⟨Z455,(R Z6544 u98 98),Z455,Z455⟩,Z1811,Z2763,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u84 Z921 84),Z6797,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u39 Z2031 39),Z2942,(R (R Z5605 u60 60) u124 124)⟩,⟨⟨Z1187,(R Z7372 u104 104),Z1187,Z1187⟩,(R (R Z2293 u76 76) u124 124),(R u64 Z3284 64),Z6020⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z6371 u104 104),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,(R u93 Z1491 93),(R u49 Z2577 49),Z3741⟩,⟨⟨Z524,Z6584,Z524,Z524⟩,Z1828,Z2784,(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u84 Z970 84),(R Z6844 u98 98),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2138,Z3015,(R (R Z5750 u60 60) u124 124)⟩,⟨⟨(R u29 Z1255 29),(R Z7544 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2328 109),Z3375,Z6078⟩⟩⟩,⟨⟨⟨⟨Z35,Z6146,Z35,Z35⟩,⟨Z1353,Z7725,Z1353,Z1353⟩,(R u45 Z2386 45),Z3495⟩,⟨⟨(R u72 Z276 72),Z6430,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u93 Z1533 93),(R (R Z2650 u20 20) u60 60),Z3850⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6646,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u109 Z1905 109),(R Z2839 u103 103),(R (R Z5307 u60 60) u124 124)⟩,⟨⟨(R u93 Z1070 93),(R Z6951 u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2204,(R u109 (R u93 Z3147 93) 109),Z5931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6210,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1396,(R Z7754 u98 98),Z1396,Z1396⟩,(R u49 Z2490 49),Z3591⟩,⟨⟨(R u72 Z331 72),Z6512,(R u72 Z331 72),(R u72 Z331 72)⟩,Z1606,(R u113 Z2719 113),(R (R Z4919 u12 12) u76 76)⟩,⟨⟨Z776,Z6722,Z776,Z776⟩,(R (R Z1976 u98 98) u104 104),(R (R Z2888 u88 88) u128 128),Z5528⟩,⟨⟨(R Z1143 u88 88),(R Z7145 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2241,(R Z3260 u128 128),Z5996⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6276,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1441 84),(R Z7809 u104 104),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2529 49),Z3684⟩,⟨⟨Z478,(R Z6552 u98 98),Z478,Z478⟩,(R Z1815 u97 97),Z2771,(R (R Z4995 u12 12) u76 76)⟩,⟨⟨Z926,(R Z6810 u104 104),Z926,Z926⟩,(R u39 Z2036 39),Z2978,(R (R Z5650 u60 60) u124 124)⟩,⟨⟨(R Z1196 u88 88),(R Z7512 u98 98),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2314 109),Z3320,Z6034⟩⟩,⟨⟨⟨(R u72 Z180 72),Z6382,(R u72 Z180 72),(R u72 Z180 72)⟩,(R u93 Z1495 93),(R u49 Z2588 49),Z3763⟩,⟨⟨(R Z536 u12 12),Z6594,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1832,(R u39 Z2795 39),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u84 Z1017 84),Z6849,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2151,Z3038,(R (R Z5783 u60 60) u124 124)⟩,⟨⟨(R u93 Z1292 93),(R (R Z7589 u98 98) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2333 45),Z3417,Z6094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6118,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1322,Z7625,Z1322,Z1322⟩,(R u45 Z2339 45),Z3454⟩,⟨⟨(R u65 Z226 65),Z6408,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1501 29),(R u113 Z2603 113),Z3794⟩,⟨⟨Z557,(R Z6610 u104 104),Z557,Z557⟩,Z1837,Z2817,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u84 Z1025 84),Z6854,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2174,(R Z3046 u124 124),(R (R Z5814 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6158,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1360,(R Z7737 u98 98),Z1360,Z1360⟩,(R u109 Z2409 109),Z3503⟩,⟨⟨(R u72 Z289 72),Z6442,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u29 Z1557 29),(R u84 Z2661 84),Z3868⟩,⟨⟨(R Z693 u16 16),Z6660,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1937,(R u64 (R u24 Z2849 24) 64),(R (R Z5440 u60 60) u124 124)⟩,⟨⟨(R Z1091 u81 81),(R (R Z6993 u98 98) u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2218,Z3183,Z5962⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6252,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1406,(R Z7772 u104 104),Z1406,Z1406⟩,(R u113 Z2511 113),Z3632⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6526,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R Z1735 u33 33),Z2743,(R (R Z4957 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6743,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u39 Z1987 39),Z2893,Z5550⟩,⟨⟨Z1148,(R Z7267 u104 104),Z1148,Z1148⟩,(R (R Z2267 u12 12) u60 60),(R u64 Z3268 64),Z6006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6350,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1484 93),Z7846,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2550 113),Z3729⟩,⟨⟨(R Z506 u76 76),(R Z6562 u98 98),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1821,Z2776,(R (R Z5006 u12 12) u76 76)⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6833,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R u109 Z2110 109),(R Z2993 u124 124),(R (R Z5705 u60 60) u124 124)⟩,⟨⟨(R u24 Z1205 24),(R (R Z7523 u98 98) u104 104),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u109 Z2320 109),Z3351,(R Z6062 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6130 u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1330,(R Z7692 u98 98),Z1330,Z1330⟩,(R u109 Z2360 109),Z3462⟩,⟨⟨Z244,Z6416,Z244,Z244⟩,(R u29 Z1506 29),(R u113 Z2613 113),Z3800⟩,⟨⟨(R Z561 u76 76),(R Z6618 u104 104),(R Z561 u76 76),(R Z561 u76 76)⟩,Z1854,Z2828,(R (R Z5154 u60 60) u124 124)⟩,⟨⟨(R u84 Z1035 84),(R Z6859 u104 104),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R Z2184 u98 98),(R Z3050 u124 124),(R (R Z5860 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6182,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,(R (R Z7742 u98 98) u104 104),Z1369,Z1369⟩,(R u109 Z2424 109),Z3546⟩,⟨⟨Z314,Z6498,Z314,Z314⟩,(R u93 Z1580 93),(R u84 Z2673 84),Z3892⟩,⟨⟨(R u80 Z708 80),Z6668,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1948,(R u64 (R u24 Z2855 24) 64),(R (R Z5478 u60 60) u124 124)⟩,⟨⟨(R u24 Z1107 24),(R Z7087 u104 104),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2222,(R Z3207 u128 128),Z5978⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6260,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1413,Z7789,Z1413,Z1413⟩,Z2522,Z3641⟩,⟨⟨(R u1 Z408 1),(R (R Z6538 u98 98) u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u39 Z1770 39),Z2756,(R (R Z4969 u12 12) u76 76)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6774,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u39 Z1998 39),(R u113 Z2928 113),(R (R Z5574 u60 60) u124 124)⟩,⟨⟨(R u24 Z1155 24),(R Z7324 u104 104),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R Z2290 u76 76),(R u64 Z3278 64),Z6014⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6368,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R u93 Z1488 93),(R u113 Z2557 113),Z3737⟩,⟨⟨Z510,Z6578,Z510,Z510⟩,Z1825,Z2781,(R (R Z5019 u12 12) u76 76)⟩,⟨⟨(R u84 Z967 84),(R Z6841 u98 98),(R u84 Z967 84),(R u84 Z967 84)⟩,(R u109 Z2122 109),Z2997,(R (R Z5740 u60 60) u124 124)⟩,⟨⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z7541 u104 104),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,(R u109 Z2324 109),Z3357,(R Z6070 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6138 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,(R Z7706 u104 104),Z1347,Z1347⟩,(R u109 Z2365 109),Z3489⟩,⟨⟨(R Z268 u8 8),Z6424,(R Z268 u8 8),(R Z268 u8 8)⟩,(R u93 Z1528 93),(R u113 Z2617 113),Z3823⟩,⟨⟨Z618,Z6638,Z618,Z618⟩,(R (R Z1870 u98 98) u104 104),(R Z2836 u103 103),(R (R Z5219 u60 60) u124 124)⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z6869,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,Z2198,(R u45 (R u29 Z3124 29) 45),(R (R Z5869 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1380,(R (R Z7746 u98 98) u104 104),Z1380,Z1380⟩,(R u80 Z2468 80),Z3585⟩,⟨⟨(R Z321 u8 8),Z6506,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u93 Z1592 93),(R u49 Z2687 49),(R (R Z4912 u12 12) u76 76)⟩,⟨⟨(R Z747 u16 16),Z6681,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1973 u98 98) u104 104),(R u24 Z2859 24),(R (R Z5506 u60 60) u124 124)⟩,⟨⟨Z1114,(R Z7128 u98 98),Z1114,Z1114⟩,Z2235,(R u64 Z3216 64),(R Z5990 u98 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6270,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z7800 u104 104),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u49 Z2526 49),Z3671⟩,⟨⟨Z459,(R Z6546 u98 98),Z459,Z459⟩,(R (R Z1812 u97 97) u103 103),Z2764,(R (R Z4989 u12 12) u76 76)⟩,⟨⟨(R u84 Z922 84),(R Z6798 u104 104),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u39 Z2032 39),Z2946,Z5608⟩,⟨⟨Z1192,Z7381,Z1192,Z1192⟩,(R (R Z2294 u76 76) u124 124),(R u64 (R Z3286 u60 60) 64),Z6022⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z6372 u104 104),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,(R u93 Z1492 93),(R u49 Z2578 49),Z3756⟩,⟨⟨Z531,Z6586,Z531,Z531⟩,Z1829,Z2785,(R (R Z5040 u12 12) u76 76)⟩,⟨⟨Z979,(R Z6845 u98 98),Z979,Z979⟩,Z2145,Z3018,(R (R Z5751 u60 60) u124 124)⟩,⟨⟨(R u93 Z1281 93),Z7559,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2330 45),Z3382,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6148,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,(R (R Z7733 u98 98) u104 104),Z1354,Z1354⟩,(R u45 (R u39 Z2393 39) 45),Z3496⟩,⟨⟨(R u72 Z277 72),Z6432,(R u72 Z277 72),(R u72 Z277 72)⟩,(R u93 Z1535 93),(R Z2651 u20 20),Z3854⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6648,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u109 Z1906 109),Z2840,(R (R Z5310 u60 60) u124 124)⟩,⟨⟨(R u93 Z1076 93),(R Z6982 u98 98),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2207,(R u109 (R u93 Z3150 93) 109),Z5939⟩⟩,⟨⟨⟨Z88,Z6214,Z88,Z88⟩,⟨Z1400,(R Z7761 u98 98),Z1400,Z1400⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3594⟩,⟨⟨(R u72 Z332 72),Z6514,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u64 (R u24 Z1624 24) 64),(R u113 Z2720 113),(R (R Z4927 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z6723 u104 104),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u39 Z1978 39),(R (R Z2889 u88 88) u104 104),Z5531⟩,⟨⟨(R Z1144 u88 88),Z7165,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2242,(R Z3261 u128 128),(R Z5998 u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6278,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1444 84),(R Z7810 u104 104),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2530 49),Z3691⟩,⟨⟨(R Z483 u12 12),(R Z6554 u98 98),(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R Z1817 u97 97) u103 103),Z2772,(R (R Z4996 u12 12) u76 76)⟩,⟨⟨Z927,Z6813,Z927,Z927⟩,(R u39 Z2038 39),Z2979,(R (R Z5660 u60 60) u124 124)⟩,⟨⟨(R Z1197 u88 88),Z7513,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2315 109),Z3325,Z6038⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),Z6386,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,(R u93 Z1496 93),(R u49 Z2589 49),Z3765⟩,⟨⟨Z538,Z6596,Z538,Z538⟩,Z1833,(R u39 Z2797 39),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u84 Z1018 84),Z6850,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2154,Z3041,(R (R Z5786 u60 60) u124 124)⟩,⟨⟨(R u93 Z1293 93),(R Z7592 u98 98),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2334 45),Z3422,Z6102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6120,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1323,(R Z7688 u98 98),Z1323,Z1323⟩,(R u109 Z2356 109),Z3455⟩,⟨⟨(R u65 Z227 65),(R Z6410 u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1503 29),(R u113 Z2604 113),Z3795⟩,⟨⟨Z558,(R Z6612 u104 104),Z558,Z558⟩,Z1838,Z2818,Z5093⟩,⟨⟨(R u84 Z1029 84),(R Z6856 u104 104),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2175,(R Z3047 u124 124),(R (R Z5840 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6162,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1364,(R Z7738 u98 98),Z1364,Z1364⟩,(R u109 Z2411 109),Z3505⟩,⟨⟨Z292,Z6444,Z292,Z292⟩,(R u29 Z1565 29),(R u84 Z2664 84),Z3874⟩,⟨⟨(R Z694 u16 16),Z6662,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1940,(R u24 Z2850 24),Z5460⟩,⟨⟨Z1095,(R Z7001 u104 104),Z1095,Z1095⟩,Z2219,Z3202,Z5966⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6254 u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1407,(R Z7773 u104 104),Z1407,Z1407⟩,(R u113 Z2512 113),Z3633⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6528,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R Z1736 u33 33),Z2750,(R (R Z4960 u12 12) u76 76)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z6756 u104 104),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R u39 Z1990 39),(R u49 Z2895 49),Z5555⟩,⟨⟨(R u24 Z1149 24),Z7285,(R u24 Z1149 24),(R u24 Z1149 24)⟩,Z2269,(R u64 Z3272 64),Z6008⟩⟩,⟨⟨⟨Z139,Z6358,Z139,Z139⟩,(R u93 Z1485 93),(R u113 Z2552 113),Z3732⟩,⟨⟨(R Z507 u76 76),(R Z6564 u98 98),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1822,Z2777,(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6835,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R u109 Z2115 109),(R Z2994 u124 124),(R (R Z5706 u60 60) u124 124)⟩,⟨⟨(R u24 Z1210 24),(R Z7531 u104 104),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u109 Z2321 109),Z3352,(R Z6064 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6132 u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1335,(R Z7697 u104 104),Z1335,Z1335⟩,(R u109 Z2361 109),Z3463⟩,⟨⟨Z247,(R Z6418 u104 104),Z247,Z247⟩,(R u29 Z1508 29),(R u113 Z2614 113),Z3811⟩,⟨⟨(R Z562 u76 76),(R Z6622 u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1864,Z2831,(R (R Z5175 u60 60) u124 124)⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z6860 u104 104),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,(R Z2187 u98 98),Z3051,(R (R Z5863 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6184,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1370,(R (R Z7743 u98 98) u104 104),Z1370,Z1370⟩,Z2435,Z3547⟩,⟨⟨(R u39 Z315 39),Z6500,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u93 Z1581 93),(R Z2675 u124 124),(R (R Z4904 u12 12) u76 76)⟩,⟨⟨Z714,Z6674,Z714,Z714⟩,Z1960,(R u24 Z2856 24),(R (R Z5496 u60 60) u124 124)⟩,⟨⟨(R u24 Z1108 24),Z7119,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2223,(R Z3208 u128 128),Z5980⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6262 u104 104),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1414,(R Z7797 u104 104),Z1414,Z1414⟩,(R u49 Z2523 49),Z3642⟩,⟨⟨(R u65 Z434 65),(R (R Z6540 u98 98) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1789 u33 33),Z2757,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R Z908 u17 17),Z6795,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u39 Z1999 39),(R u113 Z2933 113),(R (R Z5581 u60 60) u124 124)⟩,⟨⟨(R u24 Z1158 24),(R (R Z7354 u98 98) u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R (R Z2291 u76 76) u124 124),(R u64 Z3279 64),Z6016⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z6369 u104 104),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u93 Z1489 93),Z2575,Z3738⟩,⟨⟨(R Z511 u76 76),Z6580,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1826,Z2782,(R (R Z5023 u12 12) u76 76)⟩,⟨⟨(R u84 Z968 84),(R Z6842 u98 98),(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z2133 u97 97),(R Z2998 u124 124),(R (R Z5744 u60 60) u124 124)⟩,⟨⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R Z7542 u104 104),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,(R u109 Z2325 109),Z3359,(R Z6072 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6140 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1348,(R Z7707 u104 104),Z1348,Z1348⟩,(R u45 Z2383 45),Z3491⟩,⟨⟨(R Z269 u8 8),Z6426,(R Z269 u8 8),(R Z269 u8 8)⟩,(R u93 Z1530 93),Z2628,Z3830⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6640,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u45 (R u39 Z1873 39) 45),(R Z2837 u103 103),(R (R Z5265 u60 60) u124 124)⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z6876,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z2199,(R u45 (R u29 Z3125 29) 45),(R (R Z5870 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6202 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1394,(R Z7748 u98 98),Z1394,Z1394⟩,(R u80 Z2474 80),Z3586⟩,⟨⟨(R u72 Z328 72),Z6508,(R u72 Z328 72),(R u72 Z328 72)⟩,(R u93 Z1594 93),(R u113 Z2708 113),(R (R Z4915 u12 12) u76 76)⟩,⟨⟨(R Z748 u16 16),Z6683,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1974 u104 104),(R u64 (R u24 Z2860 24) 64),(R (R Z5507 u60 60) u124 124)⟩,⟨⟨Z1140,(R (R Z7129 u98 98) u104 104),Z1140,Z1140⟩,Z2237,(R Z3258 u128 128),(R Z5992 u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6272,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z7803 u104 104),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,(R u49 Z2527 49),Z3675⟩,⟨⟨Z466,(R Z6548 u98 98),Z466,Z466⟩,(R (R Z1813 u97 97) u103 103),Z2768,(R (R Z4992 u12 12) u76 76)⟩,⟨⟨(R u84 Z923 84),(R Z6808 u98 98),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u39 Z2033 39),Z2965,(R (R Z5640 u60 60) u124 124)⟩,⟨⟨Z1193,Z7390,Z1193,Z1193⟩,(R u45 Z2312 45),Z3318,Z6024⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z6374,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,(R u93 Z1493 93),(R u49 Z2579 49),Z3758⟩,⟨⟨(R Z533 u12 12),Z6590,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1830,Z2786,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z981,(R Z6846 u98 98),Z981,Z981⟩,Z2146,(R Z3023 u60 60),Z5757⟩,⟨⟨(R u93 Z1286 93),(R Z7580 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2331 45),Z3385,Z6086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6150,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,(R Z7734 u98 98),Z1355,Z1355⟩,(R u45 Z2395 45),Z3498⟩,⟨⟨(R u72 Z285 72),Z6434,(R u72 Z285 72),(R u72 Z285 72)⟩,(R u93 Z1536 93),(R (R Z2652 u20 20) u60 60),Z3855⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6654,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R Z1920 u97 97) u103 103),(R u24 Z2844 24),(R (R Z5311 u60 60) u124 124)⟩,⟨⟨(R u93 Z1077 93),(R Z6984 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2209,(R u109 (R u93 Z3151 93) 109),Z5954⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6218,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1401,(R Z7769 u104 104),Z1401,Z1401⟩,(R u113 Z2506 113),Z3595⟩,⟨⟨(R Z352 u103 103),Z6518,(R Z352 u103 103),(R Z352 u103 103)⟩,(R (R Z1654 u88 88) u128 128),Z2731,(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z6738 u98 98),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R u39 Z1982 39),(R (R (R Z2890 u88 88) u104 104) u128 128),Z5542⟩,⟨⟨(R Z1145 u88 88),(R Z7207 u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2243,Z3263,(R Z6000 u104 104)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6280,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1450 84),Z7825,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u49 Z2531 49),Z3710⟩,⟨⟨Z491,(R Z6556 u98 98),Z491,Z491⟩,Z1818,Z2773,(R (R Z4998 u12 12) u76 76)⟩,⟨⟨(R Z934 u81 81),(R Z6829 u98 98),(R Z934 u81 81),(R Z934 u81 81)⟩,Z2044,Z2989,(R (R Z5669 u60 60) u124 124)⟩,⟨⟨(R Z1198 u88 88),(R Z7514 u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2316 109),Z3328,Z6046⟩⟩,⟨⟨⟨Z194,Z6390,Z194,Z194⟩,(R u93 Z1497 93),(R u49 Z2590 49),Z3767⟩,⟨⟨Z551,(R Z6602 u104 104),Z551,Z551⟩,Z1834,(R u39 Z2803 39),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u84 Z1019 84),Z6851,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2156,Z3042,(R (R Z5787 u60 60) u124 124)⟩,⟨⟨(R u93 Z1299 93),(R Z7597 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2336 45),Z3427,Z6106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6126,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1327,(R (R Z7689 u98 98) u104 104),Z1327,Z1327⟩,(R u109 Z2357 109),Z3458⟩,⟨⟨(R u65 Z232 65),(R Z6412 u98 98),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1504 29),(R u113 Z2605 113),Z3797⟩,⟨⟨(R Z559 u76 76),(R Z6614 u104 104),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1852,Z2820,(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R u84 Z1030 84),(R Z6857 u104 104),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2178,(R Z3048 u124 124),(R (R Z5850 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6164,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1367,(R Z7739 u98 98),Z1367,Z1367⟩,(R u109 Z2420 109),Z3506⟩,⟨⟨Z298,(R Z6494 u98 98),Z298,Z298⟩,(R u29 Z1567 29),(R u84 Z2667 84),Z3875⟩,⟨⟨(R Z695 u16 16),Z6664,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1943,Z2852,(R (R Z5461 u60 60) u124 124)⟩,⟨⟨(R u24 Z1096 24),Z7005,(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2220,(R Z3205 u128 128),Z5968⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6256 u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,(R Z7774 u104 104),Z1408,Z1408⟩,(R u113 Z2515 113),Z3635⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z6534 u98 98),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,(R Z1737 u33 33),Z2754,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z883,Z6766,Z883,Z883⟩,(R u39 Z1995 39),(R u113 Z2921 113),(R (R Z5556 u60 60) u124 124)⟩,⟨⟨(R u24 Z1153 24),(R Z7312 u104 104),(R u24 Z1153 24),(R u24 Z1153 24)⟩,Z2273,(R u64 Z3273 64),Z6010⟩⟩,⟨⟨⟨Z141,(R Z6362 u98 98),Z141,Z141⟩,(R u93 Z1486 93),(R u113 Z2553 113),Z3733⟩,⟨⟨(R Z508 u76 76),(R Z6570 u104 104),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1823,Z2778,(R (R Z5010 u12 12) u76 76)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6839 u98 98),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R u109 Z2116 109),(R Z2995 u124 124),(R (R Z5722 u60 60) u124 124)⟩,⟨⟨(R u24 Z1216 24),(R Z7539 u104 104),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u109 Z2322 109),Z3353,Z6066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6134,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1342,Z7699,Z1342,Z1342⟩,(R u109 Z2363 109),Z3464⟩,⟨⟨Z255,(R Z6420 u104 104),Z255,Z255⟩,(R u29 Z1510 29),(R u113 Z2615 113),Z3813⟩,⟨⟨(R Z563 u76 76),Z6632,(R Z563 u76 76),(R Z563 u76 76)⟩,(R (R Z1866 u98 98) u104 104),(R Z2834 u103 103),(R (R Z5180 u60 60) u124 124)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z6861 u104 104),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z2189,(R u45 (R u29 Z3115 29) 45),(R (R Z5866 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6194 u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1374,(R (R Z7744 u98 98) u104 104),Z1374,Z1374⟩,(R u64 Z2452 64),Z3550⟩,⟨⟨(R u39 Z316 39),(R Z6502 u104 104),(R u39 Z316 39),(R u39 Z316 39)⟩,(R u93 Z1583 93),Z2681,(R (R Z4910 u12 12) u76 76)⟩,⟨⟨Z722,Z6678,Z722,Z722⟩,(R (R Z1971 u98 98) u104 104),(R u64 Z2857 64),(R (R Z5503 u60 60) u124 124)⟩,⟨⟨(R u24 Z1109 24),(R Z7120 u104 104),(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z2224,Z3209,Z5986⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6264 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z7798 u104 104),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R u49 Z2524 49),Z3649⟩,⟨⟨(R u65 Z446 65),(R Z6542 u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1799,Z2762,(R (R Z4977 u12 12) u76 76)⟩,⟨⟨(R u84 Z920 84),(R Z6796 u98 98),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u39 Z2001 39),(R u113 Z2934 113),(R (R Z5585 u60 60) u124 124)⟩,⟨⟨Z1167,(R Z7357 u98 98),Z1167,Z1167⟩,(R (R Z2292 u76 76) u124 124),(R u64 Z3280 64),Z6018⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6370 u104 104),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u93 Z1490 93),(R u49 Z2576 49),Z3739⟩,⟨⟨Z512,Z6582,Z512,Z512⟩,Z1827,Z2783,(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u84 Z969 84),(R Z6843 u98 98),(R u84 Z969 84),(R u84 Z969 84)⟩,Z2136,Z2999,(R (R Z5747 u60 60) u124 124)⟩,⟨⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R Z7543 u104 104),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,(R u109 Z2326 109),Z3373,Z6074⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6142,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1349,(R Z7708 u104 104),Z1349,Z1349⟩,(R u45 Z2385 45),Z3493⟩,⟨⟨(R Z270 u8 8),Z6428,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u93 Z1531 93),(R Z2649 u60 60),Z3843⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6642,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u45 Z1880 45),(R Z2838 u103 103),(R (R Z5300 u60 60) u124 124)⟩,⟨⟨Z1042,Z6948,Z1042,Z1042⟩,Z2203,(R u109 (R u93 Z3141 93) 109),(R (R Z5872 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6207,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1395,(R Z7749 u98 98),Z1395,Z1395⟩,(R (R Z2482 u104 104) u128 128),Z3589⟩,⟨⟨(R u72 Z329 72),Z6510,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u93 Z1595 93),(R u113 Z2713 113),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u80 Z755 80),Z6694,(R u80 Z755 80),(R u80 Z755 80)⟩,(R Z1975 u98 98),Z2867,Z5522⟩,⟨⟨(R Z1142 u88 88),(R Z7137 u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2238,(R Z3259 u128 128),Z5994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6274,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1440,(R Z7808 u104 104),Z1440,Z1440⟩,(R u49 Z2528 49),Z3680⟩,⟨⟨Z469,(R Z6550 u98 98),Z469,Z469⟩,(R (R Z1814 u97 97) u103 103),Z2769,(R (R Z4993 u12 12) u76 76)⟩,⟨⟨(R u84 Z924 84),Z6809,(R u84 Z924 84),(R u84 Z924 84)⟩,(R u39 Z2035 39),(R Z2968 u60 60),(R (R Z5647 u60 60) u124 124)⟩,⟨⟨(R Z1195 u88 88),(R Z7493 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2313 109),Z3319,Z6030⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z6378,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,(R u93 Z1494 93),(R u49 Z2587 49),Z3759⟩,⟨⟨(R Z534 u12 12),Z6592,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1831,Z2787,(R (R Z5045 u12 12) u76 76)⟩,⟨⟨(R Z988 u81 81),(R Z6848 u104 104),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2150,Z3037,(R (R Z5758 u60 60) u124 124)⟩,⟨⟨(R u93 Z1287 93),(R Z7588 u98 98),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2332 45),Z3413,Z6090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6154,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1356,(R Z7735 u98 98),Z1356,Z1356⟩,(R u45 (R u39 Z2397 39) 45),Z3500⟩,⟨⟨(R u72 Z286 72),Z6436,(R u72 Z286 72),(R u72 Z286 72)⟩,Z1553,(R (R Z2653 u20 20) u60 60),Z3861⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6656,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1924,Z2846,Z5422⟩,⟨⟨(R u93 Z1082 93),Z6987,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2212,Z3158,Z5958⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6242,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1403,(R Z7770 u104 104),Z1403,Z1403⟩,(R u113 Z2507 113),Z3613⟩,⟨⟨(R u72 Z380 72),Z6520,(R u72 Z380 72),(R u72 Z380 72)⟩,(R Z1733 u33 33),Z2734,(R (R Z4935 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6739,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u39 Z1983 39),(R (R (R Z2891 u88 88) u104 104) u128 128),Z5547⟩,⟨⟨Z1146,(R (R Z7249 u98 98) u104 104),Z1146,Z1146⟩,Z2247,(R u64 Z3266 64),Z6002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6284,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z7835,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u49 Z2532 49),Z3715⟩,⟨⟨Z495,(R Z6558 u98 98),Z495,Z495⟩,Z1819,Z2774,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z936,Z6830,Z936,Z936⟩,(R Z2056 u8 8),Z2990,(R (R Z5695 u60 60) u124 124)⟩,⟨⟨(R Z1199 u88 88),Z7517,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2317 109),Z3333,Z6050⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6394,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1498 93),(R u49 Z2591 49),Z3774⟩,⟨⟨Z554,(R Z6606 u104 104),Z554,Z554⟩,Z1835,(R u39 Z2807 39),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u84 Z1023 84),Z6852,(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2159,Z3043,(R (R Z5799 u60 60) u124 124)⟩,⟨⟨Z1307,(R Z7605 u104 104),Z1307,Z1307⟩,(R u45 Z2337 45),Z3451,Z6108⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19335 ok19335)
