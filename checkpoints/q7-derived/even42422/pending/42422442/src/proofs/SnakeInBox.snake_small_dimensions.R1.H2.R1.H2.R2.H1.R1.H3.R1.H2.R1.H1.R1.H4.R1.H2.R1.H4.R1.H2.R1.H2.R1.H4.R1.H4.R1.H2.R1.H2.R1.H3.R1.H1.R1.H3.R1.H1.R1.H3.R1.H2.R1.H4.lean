import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 6789140491931134230550) (lf 57349)) (node (lf 15772016811) (lf 1135012667535679552) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821735768226848834) (lf 9298059828740921819182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 13154607172) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960357789828) (lf 3490125) (lf 108862657576996) (lf 109960357789828)) (node (lf 12953460911) (lf 1117015865977405536) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 9298113886230101524552) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 81372987424776) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 108864805060676) (lf 46732801187861)) (node (lf 135801968418967) (lf 136350985551916) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 1130534357749841932) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 7305649320498383061004) (lf 7986913395) (lf 7986913395))) (node (node (lf 1466531) (lf 864785697394393132) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 139651667968076) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 792723704772952100) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363734) (lf 8560081961807954444302) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1597587) (lf 3211559) (lf 96767089967126) (lf 1597587)) (node (lf 11879686285) (lf 1135017065582231619) (lf 11879686285) (lf 11879686285)) (node (lf 57729259987013) (lf 9372062977818008420398) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1130537660848177232) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3408225) (lf 108862791794726) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 8855446073854818779212) (lf 61029271330887) (lf 61029271330887)) (node (lf 15369609389) (lf 7674674271766769500168) (lf 15369609389) (lf 15369609389))) (node (node (lf 5838921751) (lf 1144021518205829148) (lf 9076843033735778336848) (lf 5838921751)) (node (lf 8120639543) (lf 105565196386356) (lf 8120639543) (lf 8120639543)) (node (lf 5839052823) (lf 882790748645785614) (lf 5839052823) (lf 5839052823)) (node (lf 112434528969722038816768052) (lf 9002902897670079692812) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 30239724199943) (lf 1080959579020197934) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341879) (lf 136353804124246) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 1071947981182058534) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554793) (lf 108861181181966) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 9076843001849941131286) (lf 11074117765)) (node (lf 97318524510375) (lf 1135019269370642508) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 9150548929844295155764) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 16846323828) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667109314694) (lf 3285391) (lf 107763951239216) (lf 95667109314694)) (node (lf 103916265447573) (lf 9150359765465805717532) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 85221681618958) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 134149546344456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 466965) (lf 13422362691) (lf 466965) (lf 466965)) (node (lf 516157) (lf 117659958689846) (lf 516157) (lf 516157)) (node (lf 8120885333) (lf 1130494775867523092) (lf 8120885333) (lf 8120885333)) (node (lf 134705544077493) (lf 7305577264003856629774) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15637733541) (lf 1008913530995081268) (lf 15637733541) (lf 15637733541)) (node (lf 12953575609) (lf 8855220876281263800364) (lf 12953575609) (lf 12953575609)) (node (lf 8523604047) (lf 1130517867491098672) (lf 8523604047) (lf 8523604047)) (node (lf 2056427) (lf 6125057704176870785044) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 9076590807967389319204) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 1008922877850550356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249747592) (lf 9372026953419035902006) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 6051171642093026263048) (lf 15638257865) (lf 15638257865))) (node (node (lf 1225005487863463944) (lf 3391869) (lf 7674737348549831868472) (lf 1225005487863463944)) (node (lf 65424633159703) (lf 1116978477548552220) (lf 65424633159703) (lf 65424633159703)) (node (lf 131956429430984) (lf 698136016963354636) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129454063665) (lf 6789068428839538032652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537312397) (lf 15033983072) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 112163608428616) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 792718756635082774) (lf 761931) (lf 761931)) (node (lf 140204444672243) (lf 6125057700878335901710) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15637880969) (lf 1144014371850010678) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115941660810297348) (lf 9372062976718496792620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1071957873766367259) (lf 1990885) (lf 1990885)) (node (lf 1148555360443547838) (lf 8781478922788425629716) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 9076536757075279380502) (lf 1138821)) (node (lf 11068316686594672508964) (lf 109956397858883) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 127008023060679) (lf 954858784151945262) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1044943975603830854) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3457359) (lf 130852890460196) (lf 11476787339)) (node (lf 16174686381) (lf 1117024662070427760) (lf 16174686381) (lf 16174686381)) (node (lf 13758980237) (lf 8855446071655795523656) (lf 13758980237) (lf 13758980237)) (node (lf 16175161517) (lf 7674521149379438624776) (lf 16175161517) (lf 16175161517))) (node (node (lf 99516339626117) (lf 864780749122306076) (lf 130855037943876) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 16845471756) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 7674638245168773726220) (lf 16577880275) (lf 16577880275))) (node (node (lf 10773348923200854310916) (lf 1080958479508570156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980123837) (lf 16107044942) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 1130537657895387172) (lf 1663131) (lf 1663131)) (node (lf 9372063017957162926262) (lf 7305739393590442262542) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 8560117995003019984918) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 1144024269602144328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 16846028880) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 3162467) (lf 130853024677926) (lf 112710479093893)) (node (lf 31339638464533) (lf 105563585773596) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364581849158054887438) (lf 1080987063388209230) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1080992568731861164) (lf 7305793433487435923464) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 117657878806662) (lf 11678277678) (lf 134154378182736) (lf 117657878806662)) (node (lf 8120705081) (lf 116560312827956) (lf 8120705081) (lf 8120705081)) (node (lf 118211661586583) (lf 936833944174329870) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 9076734909961325903884) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10847144907794593103878) (lf 1144009973803499566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114341567) (lf 136354475212896) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 11140382747) (lf 14832804045) (lf 14832804045)) (node (lf 136905708437736) (lf 9076734911060837531662) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 135249997512726) (lf 13221798021)) (node (lf 105015240155279) (lf 117653516173379) (lf 105015240155279) (lf 105015240155279)) (node (lf 110514274869385) (lf 7896071254737473241142) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 5534653800828964536328) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11678113926) (lf 3457393) (lf 108863462883376) (lf 11678113926)) (node (lf 134702322458773) (lf 8264952078723155656732) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965261) (lf 698136016694919176) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 6051171644292049518604) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 237595) (lf 13691805772) (lf 237595) (lf 237595)) (node (lf 516139) (lf 138550679928886) (lf 516139) (lf 516139)) (node (lf 794711) (lf 828747553519894548) (lf 794711) (lf 794711)) (node (lf 9150688575524852891828) (lf 81373390077966) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416508041) (lf 1135006070465912884) (lf 12416508041) (lf 12416508041)) (node (lf 12953526449) (lf 7896071249239915102252) (lf 12953526449) (lf 12953526449)) (node (lf 139653010940118) (lf 1130534360165761072) (lf 139653010940118) (lf 139653010940118)) (node (lf 1711436586065559612) (lf 8560027921910960783380) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 62125695688749) (lf 1117009263874179139) (lf 62125695688749) (lf 62125695688749)) (node (lf 15772262603) (lf 9150666030031676768320) (lf 15772262603) (lf 15772262603)) (node (lf 16712016101) (lf 7305550239107557474312) (lf 16712016101) (lf 16712016101))) (node (node (lf 10134659219) (lf 3506557) (lf 8781587028970692018232) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9150593952646429409308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150867) (lf 1130485979237498892) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792259289136) (lf 81373255860236) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 8117414155484147122316) (lf 16644333688) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 123158724870216) (lf 2056363) (lf 2056363)) (node (lf 778267) (lf 1130511268676403222) (lf 778267) (lf 778267)) (node (lf 140204444672215) (lf 7305649321597894688782) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1044936279761125512) (lf 918839882200670272) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 112713432342661) (lf 819750794927980590) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 12348489755) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 8781397859094644441110) (lf 1138823)) (node (lf 11068316686594672459788) (lf 963880282359513160) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1035945575462789314) (lf 8855401021365870575662) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876165) (lf 1130537660177088582) (lf 1876165) (lf 1876165))) (node (node (lf 1155085) (lf 3277145) (lf 9076590809066900946982) (lf 1155085)) (node (lf 1466419) (lf 1144046259834699888) (lf 1466419) (lf 1466419)) (node (lf 14832738501) (lf 1008918473160114252) (lf 14832738501) (lf 14832738501)) (node (lf 16980517093) (lf 82472499068936) (lf 16980517093) (lf 16980517093))) (node (node (lf 810733704834072708) (lf 918841536836894748) (lf 9002947965552190685254) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 11677581358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 1130485979371716622) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 8560117989505461846028) (lf 2007157) (lf 2007157))) (node (node (lf 11611185285) (lf 864786796906020910) (lf 11611185285) (lf 11611185285)) (node (lf 12684992669) (lf 117661971955796) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 1130504672680280102) (lf 8389402717) (lf 8389402717)) (node (lf 8121147509) (lf 9076626824669780443150) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 7674737329858134196246) (lf 2483200005)) (node (lf 61026184060967) (lf 954875284275494988) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436416069) (lf 7822320306140008218676) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 16846225512) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 3178857) (lf 7674674293757002055728) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 116558702215196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 8265105231896812109908) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 12080144436) (lf 135255500439656) (lf 963870385950048390)) (node (lf 12953526455) (lf 136351522422836) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 1130534357884059662) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104933028053) (lf 130851279847436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15503581351) (lf 864790088998453300) (lf 15503581351) (lf 15503581351)) (node (lf 1144019871287656622) (lf 138554572243056) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832738461) (lf 828759098861748272) (lf 14832738461) (lf 14832738461)) (node (lf 136905708339384) (lf 130851414065166) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 9002758795676143108132) (lf 4764803079)) (node (lf 105015105872015) (lf 131954482479182) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035269) (lf 7896107283534492270646) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 7305541231908302716936) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5435940877) (lf 3277173) (lf 130853695766576) (lf 5435940877)) (node (lf 9002839869819446395028) (lf 7527172387765978988572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461298487368) (lf 792718755695558664) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762366017710) (lf 7231763265011608305676) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269907) (lf 14228414548) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 12885540928) (lf 1564861) (lf 1564861)) (node (lf 794709) (lf 936833944576983060) (lf 794709) (lf 794709)) (node (lf 69827109511283) (lf 6789077437138304417806) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 11879620745) (lf 918834390481076278) (lf 11879620745) (lf 11879620745)) (node (lf 614467) (lf 9298059827641410191404) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 11811553307) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544902529118) (lf 9002758786880050085908) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 7305793448880598712356) (lf 13356032135)) (node (lf 4362477613) (lf 1144030864524427348) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 8855355999663247949896) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 9002650693891923230728) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161207443) (lf 3408255) (lf 9076843020541638803512) (lf 14161207443)) (node (lf 105015777091751) (lf 105564659515436) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 828747552983023628) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 7305586270103599759372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15033958556) (lf 16912449603) (lf 15033958556) (lf 15033958556)) (node (lf 4362575917) (lf 139651399532616) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1071941933532561430) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 90169483231246) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3154485291) (lf 954868679756505152) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 9371765740242601426990) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1130512371275055172) (lf 1925315) (lf 1925315)) (node (lf 3416479) (lf 114359142055956) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 7674638250666331865110) (lf 1204363)) (node (lf 11611234445) (lf 1080973874818842696) (lf 11611234445) (lf 11611234445)) (node (lf 1035945575395639430) (lf 9298167915131978907694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 16845946950) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167620109) (lf 3490139) (lf 101166210285606) (lf 5167620109)) (node (lf 16308936883) (lf 1144050653250650179) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 7896161338824648720460) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980517037) (lf 6789194527430081380360) (lf 16980517037) (lf 16980517037))) (node (node (lf 954862087519248516) (lf 1080953531236483100) (lf 127556637229126) (lf 954862087519248516)) (node (lf 3825655861) (lf 131953073193006) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653250196) (lf 792718756098211854) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727597867061) (lf 8560172032700990390284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99517413499013) (lf 107214061289518) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 138552693194836) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 1130512369261789222) (lf 6241820701) (lf 6241820701)) (node (lf 8121131113) (lf 107761669537806) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 8781587010278994346006) (lf 10000343173)) (node (lf 61026049777679) (lf 1080976073842098252) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899512329) (lf 7896125296833490157620) (lf 4899512329) (lf 4899512329)) (node (lf 16040911047) (lf 15973179502) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453707908) (lf 3309929) (lf 101166881374256) (lf 918828892453707908)) (node (lf 134702591025331) (lf 136349911810076) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192783) (lf 9150666042126304673878) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 9076734907762302648328) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 188425) (lf 12886237248) (lf 188425) (lf 188425)) (node (lf 136902151184565) (lf 109963377180726) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553951382) (lf 16845488142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641074869) (lf 6051198666989325418510) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8486322024707295297670) (lf 918841538447507508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 139654889193596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338127) (lf 1130511270421233712) (lf 6510338127) (lf 6510338127)) (node (lf 1007723) (lf 6789077440436839301140) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 7231916400593078714404) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 138551552344142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249747652) (lf 9150548930943806783542) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789404873) (lf 9076428662987640897544) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288440841) (lf 3449251) (lf 7674728341350577111096) (lf 3288440841)) (node (lf 31339772698647) (lf 8265060165114212745244) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353737) (lf 1044920334828765192) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983726) (lf 8781289767206029213708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478164980977407000588) (lf 14362894422) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056381) (lf 131954281152576) (lf 2056381) (lf 2056381)) (node (lf 991329) (lf 738675561106538518) (lf 991329) (lf 991329)) (node (lf 69826975260727) (lf 8781325797102559870990) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15637717129) (lf 1080963977066709046) (lf 15637717129) (lf 15637717129)) (node (lf 1663171) (lf 8855401020266358947884) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1130511270958104632) (lf 942183) (lf 942183)) (node (lf 115457101795695841518534718) (lf 7674638249566820237332) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 73733) (lf 3342663) (lf 107763145932836) (lf 73733)) (node (lf 11216124835161333678124) (lf 1117010366271782998) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12248998395249496195084) (lf 1117002666804363336) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958123) (lf 6493920521460625080328) (lf 1958123) (lf 1958123))) (node (node (lf 3556941843) (lf 3539327) (lf 134152767569976) (lf 3556941843)) (node (lf 135802102669479) (lf 116559775957036) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820741) (lf 1130512367516958732) (lf 6241820741) (lf 6241820741)) (node (lf 16174948529) (lf 82472767504396) (lf 16174948529) (lf 16174948529))) (node (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 123158993305676) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 1130538756467507222) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 6789194530728616263694) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745468587) (lf 1116998271643877440) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 7527172397661583638574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1130534361507938372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 134150351650836) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548871) (lf 3490065) (lf 7231862349700968775702) (lf 548871)) (node (lf 8633859947400709554314) (lf 1144019869408149568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 9371846805035894243374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 16845930564) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3539277) (lf 114360215797796) (lf 9597722763)) (node (lf 16174686383) (lf 1135030264486920288) (lf 16174686383) (lf 16174686383)) (node (lf 14027432139) (lf 9150548940839411433544) (lf 14027432139) (lf 14027432139)) (node (lf 15772246187) (lf 6124994647185017716744) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 8560226106682844512324) (lf 99516339626131)) (node (lf 135802505322663) (lf 138550008840236) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 1130537656284774412) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 14227767374) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363702) (lf 8781442890692871716878) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7231952421693516349462) (lf 7158066364012550996100)) (node (lf 12684992677) (lf 1135017070347386952) (lf 12684992677) (lf 12684992677)) (node (lf 40136939708425) (lf 9372080992216517935150) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1130538760359821392) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3490145) (lf 8781587019075087368230) (lf 112710479093899)) (node (lf 1482805) (lf 94568469331996) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 1008923970718318670) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980222125) (lf 8560117987306438590472) (lf 16980222125) (lf 16980222125))) (node (node (lf 118209782145171) (lf 11544059948) (lf 127557308317776) (lf 118209782145171)) (node (lf 4362543157) (lf 109963242962996) (lf 4362543157) (lf 4362543157)) (node (lf 7986667543) (lf 1130511268139532302) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028083) (lf 9076689873965052117004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 56628540203047) (lf 1080971124630487086) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341871) (lf 138552827412566) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554745) (lf 8560226076996030562318) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 127553416003606) (lf 13221601413)) (node (lf 97318524510351) (lf 1144026463994478659) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047028745) (lf 9371909858729212428340) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 16846340214) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597698182) (lf 3375473) (lf 7674737344151785357360) (lf 9597698182)) (node (lf 101716973625493) (lf 7379508363183486566428) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 96767426125872) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 135249057988616) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 466953) (lf 13423370312) (lf 466953) (lf 466953)) (node (lf 499755) (lf 123157516910646) (lf 499755) (lf 499755)) (node (lf 712789) (lf 792718756500865044) (lf 712789) (lf 712789)) (node (lf 9298276040563618513108) (lf 7674512145478718750734) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416589991) (lf 1080962874132160564) (lf 12416589991) (lf 12416589991)) (node (lf 12953575601) (lf 9371729710346070769708) (lf 12953575601) (lf 12953575601)) (node (lf 15101321431) (lf 1044931880975925296) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 6493992585651732906004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 96768029491236) (lf 11208302727)) (node (lf 1450033) (lf 1080980466318344259) (lf 1450033) (lf 1450033)) (node (lf 1044949476249731208) (lf 8855337980866691924032) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905372803301) (lf 6493893499862860808200) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1225023082331226124) (lf 3416479) (lf 9076689898154307928120) (lf 1225023082331226124)) (node (lf 93696104730989123407855654) (lf 7896161312436369653788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 1130481581190922252) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662138928) (lf 7305577262904345001996) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12684861589) (lf 16107462768) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 13422411848) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 1130500273559961622) (lf 1007709) (lf 1007709)) (node (lf 136905775538391) (lf 6493992582353198022670) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 828759099600830600) (lf 900825489529700416) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943859833552900) (lf 7379508373079091216430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1130534360702631992) (lf 1876163) (lf 1876163)) (node (lf 1148555359906676926) (lf 101165002326036) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 90170020102166) (lf 1204357)) (node (lf 11068262641749675245580) (lf 109964249645128) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 118210990497927) (lf 963865983540903982) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 1130531063107223622) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3490127) (lf 134151425392676) (lf 13624270987)) (node (lf 132504104607917) (lf 1135039058432458864) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027432133) (lf 9372026963314640552008) (lf 14027432133) (lf 14027432133)) (node (lf 16980467917) (lf 8559964864919107715080) (lf 16980467917) (lf 16980467917))) (node (node (lf 117108525670533) (lf 878307490923020316) (lf 134153572876356) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 698139315632504846) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 9002803818478277361676) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348927598900822020) (lf 1135001675037114412) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 16643981390) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 16845668388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 7674674275065304383502) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 9076626829067826954262) (lf 4630585349)) (node (lf 1433647) (lf 112155421147203) (lf 1433647) (lf 1433647)) (node (lf 7047028807) (lf 9150404814656219037748) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 1130534363923857512) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 3195235) (lf 134151559610406) (lf 112711552835717)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 1117024657037197390) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063197843628) (lf 7674728314962298044424) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 117659959222418) (lf 11677491246) (lf 135253889826896) (lf 117659959222418)) (node (lf 106115288719541) (lf 117659824472116) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 1044920335231418382) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 114358605185036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10847144912192639614982) (lf 1144021519413788718) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 138553498501216) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 11141341222) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 114358739402766) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1105927) (lf 3408183) (lf 6494001601647080685604) (lf 1105927)) (node (lf 131404458762415) (lf 117660831105102) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035271) (lf 9150449851752004452406) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 6493884492663606050824) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95667109314694) (lf 3482023) (lf 8781587024572645507120) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 8855247889082935050268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 1130481580922486792) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485231) (lf 6124958620587021942796) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221203) (lf 1335374) (lf 221203) (lf 221203)) (node (lf 516123) (lf 139650191573046) (lf 516123) (lf 516123)) (node (lf 712777) (lf 1130504671472320532) (lf 712777) (lf 712777)) (node (lf 9298262528114529304756) (lf 6051207674188580175886) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15637880999) (lf 1144013272338382900) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 8855301941074556616748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 1130537658700693552) (lf 1843297) (lf 1843297)) (node (lf 16980549821) (lf 9002749779680795328532) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 9002839860469435924516) (lf 13355835527)) (node (lf 4362477615) (lf 1117009268907638868) (lf 4362477615) (lf 4362477615)) (node (lf 13758980235) (lf 9372062987713613070400) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 7674485120582419595272) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3539325) (lf 9076734934150581715000) (lf 12013707411)) (node (lf 101717107957927) (lf 9371954881531346681884) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309199059) (lf 738667307118845964) (lf 16309199059) (lf 16309199059)) (node (lf 16175194345) (lf 6051207673089068548108) (lf 16175194345) (lf 16175194345))) (node (node (lf 15101075613) (lf 16643981379) (lf 15101075613) (lf 15101075613)) (node (lf 2056347) (lf 131954818023496) (lf 2056347) (lf 2056347)) (node (lf 614427) (lf 891797948437413910) (lf 614427) (lf 614427)) (node (lf 140204444672183) (lf 8560027918612425900046) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1044936280432230536) (lf 918841539252813888) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377215173) (lf 7896026214343152943150) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 12349300792) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 108861583835156) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 91269531746326) (lf 1204359)) (node (lf 97318390292621) (lf 963880284506996808) (lf 97318390292621) (lf 97318390292621)) (node (lf 963880284776317062) (lf 9371909855430677545006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876133) (lf 1130538759688732742) (lf 1876133) (lf 1876133))) (node (node (lf 3020005387) (lf 3359067) (lf 96768163708966) (lf 3020005387)) (node (lf 3691421747) (lf 1135043456478969976) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 1080976068271784012) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175112397) (lf 90169080578056) (lf 16175112397) (lf 16175112397))) (node (node (lf 954848892909928580) (lf 107212853329948) (lf 9076734941847163109446) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 738675560569667598) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 9002839847275296391180) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15369347237) (lf 900815593925050414) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 123159530176596) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693)) (node (lf 8121147497) (lf 101164599672846) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 8560181045397803286550) (lf 4630683653)) (node (lf 34637904994319) (lf 1008918477656555596) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729796874309) (lf 7896107282434980642868) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3211625) (lf 8781478938181588418608) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 117658213859356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 9150548947436481200212) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897071) (lf 8560181037701221892104) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675913) (lf 13087703092) (lf 135256305746036) (lf 1543675913)) (node (lf 136902151184567) (lf 138550545711156) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 1130537656418992142) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028021) (lf 134149814779916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282290311) (lf 900818886352986164) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 139654083887216) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 828759096714264624) (lf 16980353181) (lf 16980353181)) (node (lf 136905574121656) (lf 134149948997646) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 9076545771971115532324) (lf 1543626759)) (node (lf 131403384938639) (lf 136350381572174) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 9371846809433940754486) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044872) (lf 7674476113383164837896) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3288457225) (lf 3252619) (lf 134152230699056) (lf 3288457225)) (node (lf 9002857884217955877012) (lf 7822320292945868685340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 882790748243132424) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796782) (lf 7305550241306580729868) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269899) (lf 14227767363) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 116561118134336) (lf 1548467) (lf 1548467)) (node (lf 696393) (lf 1130537656821645332) (lf 696393) (lf 696393)) (node (lf 69827109511255) (lf 7305586271203111387150) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15637815461) (lf 918834384642531382) (lf 15637815461) (lf 15637815461)) (node (lf 680003) (lf 7896125292435443646508) (lf 680003) (lf 680003)) (node (lf 123709958095056) (lf 11812429872) (lf 123709958095056) (lf 123709958095056)) (node (lf 14093884496544902529086) (lf 91269397528596) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 8560172045895129923620) (lf 7305658333200028598407)) (node (lf 62126769446957) (lf 1144030862041055299) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388872717) (lf 954873077803106376) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016073) (lf 9076437670186895654920) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161436819) (lf 3441023) (lf 127555697705016) (lf 14161436819)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309182611) (lf 882790748511567884) (lf 16309182611) (lf 16309182611)) (node (lf 132507191877809) (lf 7674521151578461880332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1835200) (lf 16913031292) (lf 1835200) (lf 1835200)) (node (lf 4362575901) (lf 13690847308) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 1130534358420930582) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 6789149494732342476814) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3020251147) (lf 963875879145463872) (lf 3020251147) (lf 3020251147)) (node (lf 8412670172896167502018) (lf 7896071250339426730030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 936856485035114564) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 127553281785876) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 8781442895090918227990) (lf 1335435)) (node (lf 11879686309) (lf 1117002669690388552) (lf 11879686309) (lf 11879686309)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1044949473161969744) (lf 1892455) (lf 1892455))) (node (node (lf 5167751181) (lf 3539291) (lf 9076680881059448520742) (lf 5167751181)) (node (lf 12282388627) (lf 1144050657881211000) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 9298113888429124780108) (lf 44535523106831) (lf 44535523106831)) (node (lf 16174915757) (lf 7674638242969750470664) (lf 16174915757) (lf 16174915757))) (node (node (lf 1237015) (lf 1080949679992627228) (lf 130855172161606) (lf 1237015)) (node (lf 66524279136309) (lf 136351119769646) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 1130500273023090702) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 107761535320076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125906229502117) (lf 954858789453594670) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 139652204838996) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 936839992360697894) (lf 8389369933) (lf 8389369933)) (node (lf 66528306077753) (lf 7674737325460087685134) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 9002947939163911618582) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 1117004868713644108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259970569) (lf 1008905279020580916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 16846274670) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3342697) (lf 7305793455477668479024) (lf 1171471)) (node (lf 99517816152213) (lf 139648446742556) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223439) (lf 9372026971011221946454) (lf 6510223439) (lf 6510223439)) (node (lf 69826438324303) (lf 114358336749576) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 466967) (lf 12885450816) (lf 466967) (lf 466967)) (node (lf 16711622837) (lf 112162400469046) (lf 16711622837) (lf 16711622837)) (node (lf 1108003719927611542) (lf 698140415546802196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461525) (lf 6124985643284297842702) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11879637157) (lf 98961281540148) (lf 11879637157) (lf 11879637157)) (node (lf 1441187619047702576) (lf 7084333445201925619756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8523620447) (lf 891809493645049904) (lf 8523620447) (lf 8523620447)) (node (lf 2072827) (lf 7674521155976508391444) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 7305703376888051138596) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 139646433083459) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 936859236700815496) (lf 9150593966940080570422) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145191) (lf 76974940848136) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435924489) (lf 3187075) (lf 8560172056890246201400) (lf 5435924489)) (node (lf 65424767508519) (lf 9150503880653881835548) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 9127026696) (lf 123159329734856) (lf 123159329734856)) (node (lf 1974385) (lf 9002650696090946486284) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020038606868) (lf 15033172003) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 136352327729216) (lf 1564851) (lf 1564851)) (node (lf 991305) (lf 747680004065943574) (lf 991305) (lf 991305)) (node (lf 69826975162423) (lf 9002686725987477143566) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12416589961) (lf 1116992774085738550) (lf 12416589961) (lf 12416589961)) (node (lf 1728707) (lf 9150548925446248644652) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1130512370469748792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388959) (lf 96766955749396) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 598025) (lf 3375437) (lf 8560181053094384680996) (lf 598025)) (node (lf 11879702701) (lf 1117010368419266646) (lf 11879702701) (lf 11879702701)) (node (lf 12249052440094493458444) (lf 1144024264971239496) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925323) (lf 7674512142180183867400) (lf 1925323) (lf 1925323))) (node (node (lf 3557007381) (lf 10940022812) (lf 135252279214136) (lf 3557007381)) (node (lf 135802102669463) (lf 117659287601196) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852433477) (lf 1130517865075179532) (lf 7852433477) (lf 7852433477)) (node (lf 132506789224625) (lf 6125057699778824273932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351843) (lf 783720904101576748) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 131955086458956) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 10403102742) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 7231916388498450808846) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11611234443) (lf 1116998268757762112) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 900815588220796974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1130537660042870852) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 135249863294996) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 7305649325995941199894) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 918844280247222339) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 918829986730311726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 936857584546742342) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3359055) (lf 9076843009546522525732) (lf 11476770955)) (node (lf 132504104607919) (lf 1117024659922944112) (lf 132504104607919) (lf 132504104607919)) (node (lf 13758980293) (lf 9298122893429356281928) (lf 13758980293) (lf 13758980293)) (node (lf 16980517099) (lf 6493929528659879837704) (lf 16980517099) (lf 16980517099))) (node (node (lf 117108525670547) (lf 810737553593761820) (lf 114362363281476) (lf 117108525670547)) (node (lf 135802505322647) (lf 139649520484396) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 1130538755796418572) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 6789194529629104635916) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078338053) (lf 918828892922937388) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559213) (lf 14362001486) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968232630) (lf 96766553096206) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1089541) (lf 3309863) (lf 7305739397988488773654) (lf 1089541)) (node (lf 11611185293) (lf 1144024267454660680) (lf 11611185293) (lf 11611185293)) (node (lf 5436416071) (lf 7084369478396991160372) (lf 5436416071) (lf 5436416071)) (node (lf 7449927751) (lf 13959299099) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3514795) (lf 114360350015526) (lf 112711552835723)) (node (lf 31339638579237) (lf 95667980976156) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 1080981565829988430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063198040268) (lf 8781478916191355863048) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 118209782145159) (lf 11543273516) (lf 9076870055333542608976) (lf 118209782145159)) (node (lf 66524816023605) (lf 112162266251316) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426780905495) (lf 891797947900542990) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320661) (lf 108861046964236) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10846928735012479320070) (lf 1116988376039227438) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575607) (lf 139652339056726) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 1130537658029604902) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 8781587005880947834894) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074183301) (lf 3473717) (lf 130851950936086) (lf 11074183301)) (node (lf 97318524477583) (lf 116553870327875) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614661) (lf 8855446060660679245876) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 5239505895649074839560) (lf 1908841) (lf 1908841))) (node (node (lf 95667109314694) (lf 3408241) (lf 8560181059691454447664) (lf 95667109314694)) (node (lf 134702591025317) (lf 7527082315773431414812) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 698134917183275016) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 5460875833932270125068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1261038683465875464) (lf 13691543628) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 499739) (lf 131953610063926) (lf 499739) (lf 499739)) (node (lf 6510272585) (lf 1130500273425743892) (lf 6510272585) (lf 6510272585)) (node (lf 9298276040563618513076) (lf 8559955861018387841038) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11879637129) (lf 1116991674574110772) (lf 11879637129) (lf 11879637129)) (node (lf 12953559225) (lf 7379508371979579588652) (lf 12953559225) (lf 12953559225)) (node (lf 17114603743) (lf 1130531061630828592) (lf 17114603743) (lf 17114603743)) (node (lf 1711436586065756220) (lf 6789140490831622602772) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 7231952429390097743908) (lf 13355786375)) (node (lf 35737416622125) (lf 1080980471888609364) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663051) (lf 9150548936441364922432) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 6789041405042750504968) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225023082331226120) (lf 3441021) (lf 108863999754296) (lf 1225023082331226120)) (node (lf 93696104730989123407855638) (lf 8855401011470265925660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 698139315498287116) (lf 1728595) (lf 1728595)) (node (lf 1657386792661942320) (lf 7674512144379207122956) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12684861581) (lf 16107044931) (lf 12684861581) (lf 12684861581)) (node (lf 2056371) (lf 116561655005256) (lf 2056371) (lf 2056371)) (node (lf 761883) (lf 1130504671606538262) (lf 761883) (lf 761883)) (node (lf 136905775538359) (lf 6789140487533087719438) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1044936280432230564) (lf 900825483422752832) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747322053) (lf 8264952088618760306734) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 1130537659237564472) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 9002893894868871446548) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 6494001593950499291158) (lf 1335429)) (node (lf 11068316686594672508940) (lf 954873077803057219) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 127007083520135) (lf 1008901980485697582) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 1071965573368102982) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3539279) (lf 6789194543922755797030) (lf 13624500363)) (node (lf 16174817457) (lf 1135039060579942512) (lf 16174817457) (lf 16174817457)) (node (lf 114912724033677) (lf 9372062992111659581512) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980467885) (lf 9002686722688942260232) (lf 16980467885) (lf 16980467885))) (node (node (lf 117110136348821) (lf 900827138327379996) (lf 8560226107782356140102) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 675618011243266062) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 96766418878476) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414894044026257412) (lf 810743601377476654) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 16912449614) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 792724804284579878) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 8560117990604973473806) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3440941) (lf 101165136543766) (lf 2483134469)) (node (lf 34637904994343) (lf 112163272900684) (lf 34637904994343) (lf 34637904994343)) (node (lf 4899528713) (lf 9150449850652492824628) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 3309923) (lf 7231952435987167510576) (lf 112711552966797)) (node (lf 64325255864341) (lf 112160655638556) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929432590) (lf 1135043453861691470) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135035764260307116) (lf 8560172030501967134728) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 963870385950048390) (lf 13087653934) (lf 9076897090125446414440) (lf 963870385950048390)) (node (lf 12416639157) (lf 123157382692916) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1130531059349127182) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 9003056020057410568204) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282355879) (lf 819754099167117364) (lf 12282355879) (lf 12282355879)) (node (lf 17114325175) (lf 139653010145376) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 16845684774) (lf 14832803997) (lf 14832803997)) (node (lf 136905708437688) (lf 9076842997451894620174) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 6789149506826970382372) (lf 1006706695)) (node (lf 131403519221903) (lf 123158389325902) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 9371810780636921724982) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860044900) (lf 6789032397843495747592) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1006739465) (lf 3506545) (lf 114361021104176) (lf 1006739465)) (node (lf 9002857885867424759972) (lf 7896026204447548293148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 698140414741495816) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452463) (lf 6493893502061884063756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221195) (lf 639043) (lf 221195) (lf 221195)) (node (lf 417835) (lf 109964048269376) (lf 417835) (lf 417835)) (node (lf 991319) (lf 882790749048438804) (lf 991319) (lf 991319)) (node (lf 9298276040562678857908) (lf 6124994650483552600078) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15637733513) (lf 864791194952532022) (lf 15637733513) (lf 15637733513)) (node (lf 565315) (lf 7527172396562072010796) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 1107982275759226928) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548161054572732) (lf 9076536755975767752724) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 9076626836764408348708) (lf 11208417415)) (node (lf 62126769446959) (lf 1135023665269669972) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772246155) (lf 918844280381472840) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803273) (lf 8559928836122088685576) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161191059) (lf 3359103) (lf 114361557975096) (lf 14161191059)) (node (lf 101717107957911) (lf 95669054717996) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 738675560435449868) (lf 14295916691) (lf 14295916691)) (node (lf 16175194321) (lf 6493929530858903093260) (lf 16175194321) (lf 16175194321))) (node (node (lf 1573020) (lf 16644595832) (lf 1573020) (lf 1573020)) (node (lf 9224227824150015983770) (lf 136352864600136) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 1130512368188047382) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440087) (lf 9002749776382260445198) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1044936280432214152) (lf 105564055650368) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111478853765) (lf 8264961095818015064110) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 16845832248) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 8560226080294565445652) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 6789194535126662774806) (lf 1335431)) (node (lf 11879686315) (lf 1008916280780783688) (lf 11879686315) (lf 11879686315)) (node (lf 1035937878814244998) (lf 8855446057362144362542) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 13288128539) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020005381) (lf 3391835) (lf 7231952430489609371686) (lf 3020005381)) (node (lf 12282405043) (lf 1135043453861691459) (lf 12282405043) (lf 12282405043)) (node (lf 13758931085) (lf 1117004865827618892) (lf 13758931085) (lf 13758931085)) (node (lf 16175112365) (lf 9076545756577952743432) (lf 16175112365) (lf 16175112365))) (node (node (lf 954862087519248530) (lf 954852741669879836) (lf 114362497499206) (lf 954862087519248530)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 747682759824424974) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 64329148440629) (lf 101164465455116) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12148056197) (lf 900827139535339566) (lf 12148056197) (lf 12148056197)) (node (lf 16980091037) (lf 131955623329876) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749)) (node (lf 66528440295481) (lf 7305793436785970806798) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 108861718052886) (lf 4630814725)) (node (lf 61026184060943) (lf 1008918479804039244) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707914) (lf 3228009) (lf 9002839867066505691184) (lf 918828892453707914)) (node (lf 101716973740197) (lf 123155772080156) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 8855446079352376918102) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 108860778528776) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3825393685) (lf 12215148598) (lf 3825393685) (lf 3825393685)) (node (lf 16711622839) (lf 139650057355316) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951430) (lf 1130538755930636302) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205973) (lf 135249326424076) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15503646887) (lf 918833290969448500) (lf 15503646887) (lf 15503646887)) (node (lf 11806208975238779568176) (lf 138555109113976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826911) (lf 1130504673351368752) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 135249460641806) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 91270471270436) (lf 2617368583)) (node (lf 131404458745999) (lf 136347495546947) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595131529) (lf 7896125297933001785398) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860028488) (lf 8559919828922833928200) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5435940873) (lf 3277175) (lf 135251742343216) (lf 5435940873)) (node (lf 9002857885867424645268) (lf 7822338307344378200092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 891797947497889800) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374702) (lf 7674485122781442850828) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 117660629778496) (lf 1548459) (lf 1548459)) (node (lf 991317) (lf 1130538756333289492) (lf 991317) (lf 991317)) (node (lf 69827109511223) (lf 7674521152677973508110) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416491657) (lf 954863187500105782) (lf 12416491657) (lf 12416491657)) (node (lf 1614019) (lf 8265060173910305767468) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 16845766704) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 6789194534027151147028) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1122313) (lf 3211591) (lf 9002893903664964468772) (lf 1122313)) (node (lf 7583703085) (lf 1080981565829988419) (lf 7583703085) (lf 7583703085)) (node (lf 12249052440094493458500) (lf 1008916274136858696) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9150666052579048063176) (lf 78074452492296) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 130854232637496) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 112161729380396) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 1130511268005314572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175145169) (lf 9002686724887965515788) (lf 16175145169) (lf 16175145169))) (node (node (lf 15033958556) (lf 17046986878) (lf 15033958556) (lf 15033958556)) (node (lf 8389140541) (lf 116561923440716) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 1130537656955863062) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 7305658328797149446158) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7181017131) (lf 1080969474624847936) (lf 7181017131) (lf 7181017131)) (node (lf 7822338331541218279556) (lf 8855301942174068244526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1044942876092203076) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 130851816718356) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 9002803823975835500566) (lf 1597579)) (node (lf 103915728511117) (lf 1117002666804314179) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453701) (lf 9150666020136072118318) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1071971070926241872) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 3318163) (lf 107763280150566) (lf 42334217805837)) (node (lf 16308953267) (lf 1144052854756982908) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 9150548943038434689100) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980418765) (lf 96766150443016) (lf 16980418765) (lf 16980418765))) (node (node (lf 3691175955) (lf 1080971123422527516) (lf 134153707094086) (lf 3691175955)) (node (lf 4362543159) (lf 138550143057966) (lf 4362543159) (lf 4362543159)) (node (lf 5839151175) (lf 828747553117241358) (lf 5839151175) (lf 5839151175)) (node (lf 68727329169461) (lf 7674737324360576057356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8412526040113556504708) (lf 963865988708352046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 123159664394326) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 1130517866820010022) (lf 6241755165) (lf 6241755165)) (node (lf 8121131065) (lf 8560181040999756775438) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 9076734915458884042774) (lf 13221568645)) (node (lf 91277957880799342247591950) (lf 1117004865827602499) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7047094345) (lf 7896161325630509187124) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154239495) (lf 3391851) (lf 7674728336952530599984) (lf 3154239495)) (node (lf 134702322573461) (lf 7379472334386467536924) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965263) (lf 9372063005305799114848) (lf 7583965263) (lf 7583965263)) (node (lf 69826438291535) (lf 127552476479496) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3825377289) (lf 13087801408) (lf 3825377289) (lf 3825377289)) (node (lf 16711688377) (lf 12214452278) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553853078) (lf 1130493676355878932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461493) (lf 6493920524759159963662) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416508069) (lf 954862087988478004) (lf 12416508069) (lf 12416508069)) (node (lf 1441187619047669808) (lf 7379481350381815316524) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6376054863) (lf 1130512369932877872) (lf 6376054863) (lf 6376054863)) (node (lf 2089211) (lf 9002686729286012026900) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 8560081973902582349860) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 139651063988302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 9371954895824997842998) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 5460875831733246869512) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219405) (lf 3219847) (lf 8781532985775163473976) (lf 5436219405)) (node (lf 65424767508503) (lf 963856087936253980) (lf 65424767508503) (lf 65424767508503)) (node (lf 131955422757064) (lf 10402988040) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913489) (lf 78074720927756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020038606860) (lf 15033720928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 138551351017536) (lf 1564843) (lf 1564843)) (node (lf 12691900407449786155080) (lf 747682760361295894) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 69826975031351) (lf 9076473702282449567758) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637881009) (lf 1135007172595253302) (lf 15637881009) (lf 15637881009)) (node (lf 1613893) (lf 9371909854331165917228) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130517868027969592) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678942) (lf 7231952420594004721684) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13490004103) (lf 3391821) (lf 9002902910864219226148) (lf 13490004103)) (node (lf 106114751783085) (lf 1135024762163740739) (lf 106114751783085) (lf 106114751783085)) (node (lf 12249052438445024641036) (lf 7896161336625625464904) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1925291) (lf 8781316786604770230280) (lf 1925291) (lf 1925291))) (node (node (lf 5704491029) (lf 10469531676) (lf 7674737355146901635140) (lf 5704491029)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 1044912086343442444) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367650955440) (lf 6493992581253686394892) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1368227) (lf 810742495423397932) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 136353133035596) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 16845553686) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 7305703364793423233038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15772000427) (lf 1116999922857476160) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 8855337970971087274030) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1130538759554515012) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 6125057705276382412822) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 8560027923010472411158) (lf 1106053)) (node (lf 26941055082509) (lf 918844288233209928) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 9371864819434403758126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 1130517868967493702) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 3408207) (lf 127554355527716) (lf 13624254603)) (node (lf 12953460909) (lf 1117024657037197379) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 9371909869724328706120) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175161549) (lf 6789077433839769534472) (lf 16175161549) (lf 16175161549))) (node (node (lf 117110136283283) (lf 819744752848519196) (lf 127556503011396) (lf 117110136283283)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319253) (lf 10403020812) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 7305703363693911605260) (lf 16443662515) (lf 16443662515))) (node (node (lf 55528894341157) (lf 107213927071788) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559197) (lf 15033172046) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 891802896575283236) (lf 2056395) (lf 2056395)) (node (lf 9150697582724241866934) (lf 7231952417295469838350) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 872488965) (lf 3326247) (lf 7674674279463350894614) (lf 872488965)) (node (lf 12684992653) (lf 1144024264971190339) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874311) (lf 7896026217641687826484) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 13959913552) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 3539297) (lf 127554489745446) (lf 95118293049477)) (node (lf 64324987412517) (lf 98966515908636) (lf 64324987412517) (lf 64324987412517)) (node (lf 100948774286038799349235726) (lf 1144031961552699470) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063198040236) (lf 101164197019656) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 100065692762246) (lf 13087637548) (lf 130855843250256) (lf 100065692762246)) (node (lf 8120639541) (lf 12080234548) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 1130512367651176462) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 9002947933666353479692) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10847144912193109418018) (lf 1135002774548742190) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575599) (lf 131956428636256) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 1130538757541249062) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238713) (lf 9002947934765865107470) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 134150485868566) (lf 13221666949)) (node (lf 131403519221927) (lf 116561319460942) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147973) (lf 7379562420672666271798) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 5460866824533992112136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11678113930) (lf 3441009) (lf 9076689893756261417008) (lf 11678113930)) (node (lf 134702591025301) (lf 7896017197248293535772) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 1130480481410842632) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 5534662810227242549260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269787) (lf 13690830915) (lf 1269787) (lf 1269787)) (node (lf 516147) (lf 136351656640566) (lf 516147) (lf 516147)) (node (lf 8120967255) (lf 828743699054944276) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618382004) (lf 8781316789903305113614) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15637815463) (lf 1135006073083625524) (lf 15637815463) (lf 15637815463)) (node (lf 12953559217) (lf 7896026213243641315372) (lf 12953559217) (lf 12953559217)) (node (lf 17114587351) (lf 1071953478740197424) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675216444) (lf 7305649324896429572116) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 7305739405685070168100) (lf 10134610055)) (node (lf 3288719405) (lf 1117009266760155220) (lf 3288719405) (lf 3288719405)) (node (lf 5302231115) (lf 9371909865326282195008) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 7231763262812585050120) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023082331209736) (lf 3473789) (lf 8560226100085774745656) (lf 1225023082331209736)) (node (lf 93696104703966975552176150) (lf 9371909845535072895004) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 698140415009931276) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488242360368) (lf 9076464693983683182604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14832345229) (lf 16107724912) (lf 14832345229) (lf 14832345229)) (node (lf 1400987) (lf 117661166649416) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 882790749182656534) (lf 778315) (lf 778315)) (node (lf 140204444672231) (lf 7231862345302922264590) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1044931881714614408) (lf 918839888039215168) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125907840344261) (lf 7379517380278345973806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1130538758749208632) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 107762072190996) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 7231871356900223533078) (lf 1597573)) (node (lf 11068316684945203691532) (lf 954873085252239432) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023044231) (lf 1116988373153202222) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007269) (lf 1130534361642156102) (lf 2007269) (lf 2007269))) (node (node (lf 7453250302387237781643) (lf 3178833) (lf 7674638259462424887334) (lf 7453250302387237781643)) (node (lf 1080969475564880044) (lf 1144046257687216240) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14027432077) (lf 963882476215320652) (lf 14027432077) (lf 14027432077)) (node (lf 15772262573) (lf 9076473698983914684424) (lf 15772262573) (lf 15772262573))) (node (node (lf 117110136283269) (lf 918823944650850332) (lf 8781587036667273412678) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 698140415144149006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 7674674273965792755724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12148121765) (lf 819750800632234030) (lf 12148121765) (lf 12148121765)) (node (lf 16980091061) (lf 17046683726) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 1130500274633703462) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393833) (lf 8781478919489890746382) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 107762206408726) (lf 4630618117)) (node (lf 26941189316623) (lf 954875276826345539) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 7527172400960118521908) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 15570526312) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 3342691) (lf 7305739412282139934768) (lf 774704907278172292)) (node (lf 64324987297813) (lf 10469621788) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1144050653250650190) (lf 1712209) (lf 1712209)) (node (lf 1135039062795190444) (lf 107761266884616) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 117659959222406) (lf 12080930868) (lf 134155988795496) (lf 117659959222406)) (node (lf 136901614297269) (lf 131953475846196) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976533143) (lf 1071941932995690510) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028069) (lf 127552744914956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745419399) (lf 864790095440904244) (lf 11745419399) (lf 11745419399)) (node (lf 17114325167) (lf 136355548954736) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 828759092217905179) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 127552879132686) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 7305658340891777351716) (lf 2617319431)) (node (lf 131403384971407) (lf 131952334995534) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 900819986267308086) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 7231754255613330292744) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288457229) (lf 3539313) (lf 127555160834096) (lf 3288457229)) (node (lf 9002857885867424759956) (lf 8264961085922410414108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 747682759421771784) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788374758) (lf 6789041407241773760524) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1286299) (lf 1597518) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 112163071557696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8120967253) (lf 1130512368053829652) (lf 8120967253) (lf 8120967253)) (node (lf 2023543) (lf 6493929531958414721038) (lf 2023543) (lf 2023543))) (node (node (lf 12416589989) (lf 900819991971561526) (lf 12416589989) (lf 12416589989)) (node (lf 581699) (lf 8855337969871575646252) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 1130538758212337712) (lf 15101321425) (lf 15101321425)) (node (lf 2089087) (lf 90169885884436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 101166076067876) (lf 13355901063)) (node (lf 7583703087) (lf 1135023667417153620) (lf 7583703087) (lf 7583703087)) (node (lf 1053954476615417994) (lf 7822338331533634011208) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712081641) (lf 8781289765007005958152) (lf 16712081641) (lf 16712081641))) (node (node (lf 12013723795) (lf 3383707) (lf 9003056044246666379320) (lf 12013723795)) (node (lf 135802102669491) (lf 98967589650476) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309215443) (lf 792718755963994124) (lf 16309215443) (lf 16309215443)) (node (lf 16175194289) (lf 6789077436038792790028) (lf 16175194289) (lf 16175194289))) (node (node (lf 1835164) (lf 16912769148) (lf 1835164) (lf 1835164)) (node (lf 4362575925) (lf 138551887888456) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1130531059885998102) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 9076536752677232869390) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1400875) (lf 107215269249088) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 8855256906177794457646) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 891820488761327684) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 8781587009179482718228) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 7305703369191469744150) (lf 1597575)) (node (lf 11611234469) (lf 1080973869248479299) (lf 11611234469) (lf 11611234469)) (node (lf 8486466154191170060422) (lf 9150593962542034059310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 13288824902) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020136461) (lf 3473755) (lf 7674674288259443916838) (lf 3020136461)) (node (lf 12148170899) (lf 1135043458626453624) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1144026463994495052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517069) (lf 91268592222216) (lf 16980517069) (lf 16980517069))) (node (node (lf 954862087049461892) (lf 954870333855924252) (lf 9076843028238220197958) (lf 954862087049461892)) (node (lf 35737953558581) (lf 123156980039726) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1130494775464869902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 7305793435686459179020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15369412773) (lf 918829992434565166) (lf 15369412773) (lf 15369412773)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 891803996086911014) (lf 8389369941) (lf 8389369941)) (node (lf 8121147449) (lf 8560172033800502018062) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 8560226081394077073430) (lf 9463472261)) (node (lf 61026049810471) (lf 1080976068271767619) (lf 61026049810471) (lf 61026049810471)) (node (lf 7047028805) (lf 7822338320538517733428) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 15972810779) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 3260777) (lf 9076626843361478115376) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 131951865233436) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465225) (lf 9150593984532266614870) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 8560226073697495678984) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 188437) (lf 13087719478) (lf 188437) (lf 188437)) (node (lf 12953526453) (lf 105565330604086) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 10403037198) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205941) (lf 5534689832924518449166) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005875364007) (lf 918833285130903604) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 139654620758136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338135) (lf 882802294390292528) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 6493929535256949604372) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 6789194542823244169252) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 136352529055822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035209) (lf 8855401025763917086774) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803303) (lf 8781280757807751200776) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436219407) (lf 3342711) (lf 7305793459875714990136) (lf 5436219407)) (node (lf 1499191) (lf 7896125283639350624284) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 936833943771676680) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341934) (lf 8559928838321111941132) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10478020865789331144716) (lf 14362001475) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548443) (lf 123158187999296) (lf 1548443) (lf 1548443)) (node (lf 794697) (lf 16845537300) (lf 794697) (lf 794697)) (node (lf 66528440148023) (lf 8559964868217642598414) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15637880997) (lf 1008906383028650038) (lf 15637880997) (lf 15637880997)) (node (lf 1630403) (lf 9150503889449974857772) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 882806692436803640) (lf 942181) (lf 942181)) (node (lf 14093884496544365527102) (lf 7305703368091958116372) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 73735) (lf 3293511) (lf 9076680879959936892964) (lf 73735)) (node (lf 7583834161) (lf 1080981571400237142) (lf 7583834161) (lf 7583834161)) (node (lf 100344237589254090412032012) (lf 1080973869248528456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13355992209000575352874) (lf 5534689829625983565832) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1220629) (lf 3506559) (lf 9076897063737167347768) (lf 1220629)) (node (lf 101717107859607) (lf 11543363628) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 891797947766325260) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 9076473701182937939980) (lf 16175145137) (lf 16175145137))) (node (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 1107970730551590934) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 91268994875406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3154468875) (lf 1080971125838446656) (lf 3154468875) (lf 3154468875)) (node (lf 8412634141899923931268) (lf 9150449847353957941294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1071964473856475204) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 9076897043945958047764) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 9076590800270807924758) (lf 1335443)) (node (lf 12685025453) (lf 1117002671837872200) (lf 12685025453) (lf 12685025453)) (node (lf 4899528773) (lf 9298276001523035996206) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 1130534362313244752) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 7674737338654227218470) (lf 81000834017453136196747268)) (node (lf 16308920467) (lf 1144052852273938499) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556295) (lf 9371909871923351961676) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980418733) (lf 7231952413996934955016) (lf 16980418733) (lf 16980418733))) (node (node (lf 3691175943) (lf 1116999920441557020) (lf 135253218738246) (lf 3691175943)) (node (lf 66524816023607) (lf 139649654702126) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986667591) (lf 1130504671069667342) (lf 7986667591) (lf 7986667591)) (node (lf 112434676557187077582389332) (lf 8560181039900245147660) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 131955757547606) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1130531060959739942) (lf 8389369885) (lf 8389369885)) (node (lf 8121032761) (lf 9076689875064563744782) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 114359276273686) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 1117004870861127756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416009) (lf 8265105214304626065460) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 16375832692) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3539307) (lf 8560172052492199690288) (lf 5301985295)) (node (lf 103916265447589) (lf 7895981168451274506268) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 9372063014101892137072) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438094895) (lf 130851011411976) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 172041) (lf 13423108168) (lf 172041) (lf 172041)) (node (lf 1116998273120780468) (lf 116560447045686) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 6789068429939049660430) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11208532105) (lf 954870335466537012) (lf 11208532105) (lf 11208532105)) (node (lf 1441187618913452080) (lf 7895990184446622285868) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8523604055) (lf 936845489918836784) (lf 8523604055) (lf 8523604055)) (node (lf 2056435) (lf 82473304375316) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9002803831672416895012) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 963886874261880899) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044945627757707400) (lf 9150666024534118629430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016103) (lf 5534662808028219293704) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436219401) (lf 3375485) (lf 107764488110136) (lf 5436219401)) (node (lf 65424633258023) (lf 1008892084881047580) (lf 65424633258023) (lf 65424633258023)) (node (lf 131956429430988) (lf 16845438984) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913457) (lf 5534689831825006821388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85837127663780156267462668) (lf 15033172035) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 139650862661696) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1130494776001740822) (lf 778333) (lf 778333)) (node (lf 113038991888536552793096246) (lf 82472901722126) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15637815433) (lf 1135007169977540662) (lf 15637815433) (lf 15637815433)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1130531062167699512) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678910) (lf 8560117993903508357140) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13490004101) (lf 3457357) (lf 9076689887159191650340) (lf 13490004101)) (node (lf 132503030849709) (lf 1144031961552699459) (lf 132503030849709) (lf 132503030849709)) (node (lf 12249052440094493409292) (lf 8855392028460266979400) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040943819) (lf 9076464691784659927048) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704687637) (lf 13087506460) (lf 8560181070686570725444) (lf 5704687637)) (node (lf 135801968418983) (lf 131952938975276) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852433429) (lf 1044920335097200652) (lf 7852433429) (lf 7852433429)) (node (lf 1990771) (lf 6789140486433576091660) (lf 1990771) (lf 1990771))) (node (node (lf 1400995) (lf 819749701120606252) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 138552156323916) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 747687708499165220) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 7674638246268285353998) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745452171) (lf 1135012670153392192) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 9150485876150976970798) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 13153894427) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 6493992586751244533782) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p36194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1042950c06b08290b563b4876b02550b4616a835305a104be228860b0ce904ae097801302551d363b5920e8e8f03a408846af8e9a17843a346ab8d5e177c355529f8f6a166c04d922d041a239c417c8cb105d4a763108650a53707c411f5299860e0bec0f252978a0a162a3f8c4bd04ea1fc294ac083015d4a4e3818744a5231c0c30a8744a51f0bd4177836c9e5b0eac1844f1381d204a2788cf2d1e221e64789528b897a4a2a946c611092a1aba945c0bf0d723e92648c4bd099e13246485159847e1edc8ac5289857a0442943c611232d3cb63cf879d1e59427e3108623213d4a160748116a507043416752818cf21ab293fc08301811e2604180b28f0b1e142f48788a4fb05f40dcc63f037111fe1d3847ea4f70f542d085a307f549e647c8857869e219c42b527785ca23cc426c8d9109949d63c18781060e14da939c5e90e9549c604180b0a4df054c0a780b0a4db13ac387526b8106030a934c17f03f6008a933c2db0355499611586d2a4c700542fc52618c5a100e1e78402a1ef1e643cf90f6a4bf0f3c02e8404a4bb2064468c8c111a1496e14a836c91a705f431d85f8907b234c41e52598c9e06a492bc6d5116120ee46d883aa4ab492c447525383f2095a6f2c4bb18ed354e6f282a91aa5454e3da9152a4a317e43df87090b1506360bb802d0bfe0632623c3210652311a927c39b076d49361ba87c487bf0f341ef524b91b621ca0c4c17703111f163da87c4a4930184040524784ae1b4a922c7b506f61f1291ec7bf2479490e1e685fd08660f7a920c6d3247f07e41b6523d8e0a162a91dc2a90bfe00c40c552398bfa10dc32852378e7e1f3205cc0e9022502d605a8009017148d62d483e5092d48ce3de85c70efa1f82918c7bd0ec21f82890c39b224148be39d87290bf148b61bf87c8a4571ef41d485c50fc218dc1c485a50cf20462914c5c5244911fe0fc827d04b911e623c856108fd489e2cd9152a44b1ef41d487e2a44712e4910c6b5224d04663dd87cd0e06183c2fc4115822a002c08c521f808e0fd23f5c0190026030a3f4c0050fd61fa290ec67f08dd10660378418a4371ef43b087e10af21c3a90cc5cd0fae453444f480791b2201a20cc3d70a6618f420c5217875e1f9290ac60b07e5484e36f861d0ca548462ff8188a41f0eb43ef45098de60322281c5030a12162a906c38702dd175e3af85d70ca1482e0948019018547760b985a702d9000e001800123b9482614e836ca40f0f5c2258633082d481614a830aa3b347640605203808e045a890c375077543ae89090e70f2643aa890c79f0f2e44828ecc01902512f5e46d88b095b7053c8ec4ac197ae2b6c04d8ac0a40303a409651ff86e245223f2c7bd0fc947f61ea817b0092008a8fdc4e90b1547e622391e2a3ef184424883faa3eb47c432851f39a6234bc2c551f1902e22ca8f7c44523ad47b630c804907ed21be44e886ea3d7049c8f4c0190181205e46e8816a3cf1c0c3c351e58896478e31991d6a3c303ac1b651df81d2207602282c9022d1fbe3f7881c811f054c04751dd8bfa19448ce83e09123230444851db8116030a8ecc58b06b205a2209c3d70825475e1eb8414a3ab18e43208258a39b0f5c8e651d3a33634628e8c0c311eb0064093488991ea22228e7c6790d9d47363208414a39705f40dc51c981de049a8e3c0e9024d471608581050045470e0aa816ea38317bc3a251bf83f209728dec5a90a2146ee31e91b987ae10628dbd1a90b9946d61eb8641083146ce0be8641037146c62d184d3092d22164778884a35f1c0c3a151ad8b46125a435c8dd10d546ae40588a09057238c41551a9a2a222828d3c28107954696437889d1035468e3398462a343210c46c880ca33f0cf433987b08fbf1ef43ef519d90d62374459519b82a6030a8ccc71906f61f1a8cbc6790d4d46168c286e4a32b210c46c88e491db23b4477883ea32707e412c51918c6219d28c7c5dd0f0546362f485ef0d9d462e2ee85df0d9d46268a188e8a30f18dc3c1518591da23bc46148c98dca1fce3f988c8a2c70df48b151838f6e170435a87d0a2eb0de48ba518186c609828bfc17f03020db28a4c7b70d6a45228bec81f11b621a28bdc27704e22f3a8bcc46b0b15456e3da915aa2ef019c06151758f6a167c38c87c6a2bb0e648ae51738ff20ee28b8c85d1017238c405516f8ff20eda401c86301c61fd63fa8802a2db063c8b5c38b04512f461ba837117a145a6159885d1083238c420516787b20f6c2c5516587ae18e40378414a2c7167c3e45161852a457e0fc838b06d9452e0a4859f02b523863da83250e320edc3e287f9a2a221723f8c7b506fe1b9446188c50ff21fc444288e10f92157c8a5515d85260b928adc59f0f8d22a630a83f88daf205436ac8db103d032636a85e70dad031e06380110191219647c83b70fef1fdc43248398fee20e23f3c7e71152176a8acd1590fad23d646588f4a2b323d441bc8cb106d455e11f88c3106723bc419515589d2144a8a9c6e50f9223148a8c8e311c1453e02f80c2a29b23bc476514b8ac212aa8a4c39d0b821f5c1dd914791da23bc42d51458b722e2a8a1c7f5102145060a4809702ba44fe071913d9016238c3ff4bd7812e02645eb513b89720efe2dc85cc877b0efc1a083bca27305242c9837302b544de13686b90dcd44d618e83990779) (ReplayFast.packedGroup 6 0x4dd62129004a6e711ac047537186c60c4a77ec0612492002c0944efb81ae034477e81c51df54dbe8ce9364a6db495c9b25073887a10c48395071a6ca2164838536b85ae48029b4c62108054c8e02a9322a6cf188c0d453658bfa193a9b1d26126c34b0c969535988e6490a9a4c7b30e061ec299dc62d045e4abe9579260a66f18441fb50858f2e1e7c842532d8c424ce2994d35d0c5a08bc95752b1a31a1e02957c879104e06a294fc431084a41c2944c2d7025549d621e842520f549663208416a46f18cc20b522da2ce4cb2915c63f24e9489e31b933aa4231ed4913514186fa45028f5c03f269147663119258a3a3188c99b48bb8c4a22ea8ccc37f253d458e03391eaa2bb019c8ec48ef80ce4742471c37f041923761ea935891b310ac99448d5809e4b42465c3d5256123060759288917f05dc90848bd8f6a48b2457c7bb246d22b6915922882b705240ad418b82ee062a0aec14902b9057e0a4815e82af05240ab4159829205621f1c3cd07c5069618b915c82f305e40d24405879e10120d4c1790351069e0bc81a68fa71edc3e947d98f6e1f623eac7b70fa91f463db87d0914b1ed48b148a38f6a46623e3c7b50f8d101e1e784068f931ed43e447d78f6e1f5a433c437255d204e4338812900b219c4024853914a214a44ec8a51145222e452888a910322944404005913a001243bc89d10ed21fe465887e9003232c400484391b2210a44cc8e31131214647188508fdb238c3f6487d91c621f2449c8ef1125212647788489137230446a47fb91ba1fea33bc8bf0ced226645e86768bb722bc2ed4897915a176a2b6c89b0ad9225644b856c9127224c2b64853913215b2428c8950ad90d3e429834e8fdb21441a740058fda00129afc5ef0d4d4d76316805d0936100a9adc63908214c2e02b930aa5a701749694303885a0c0a950c3d7254149b63df926ca4c30174930521d87b2487290fc3d5243d47de1ea91f6a42b0f5490a40f582a203d2387c7bf0e1d080e0bf82028fbb1ef43ee47e18f7a1f823f1c7bd0fc511be1ec846e82d3053c0b4419d82f606721fac3d507e90fee1ea83fa8f9b1eec3e6441787ae105a150c181054113d61ed84f4a2b70e048ad43f787aa0fda1f9c3d507e54c6631e9318842b05fc10a5233875a48ca8d9c071236547b61ea91eca6b312341fb535786c60d7418552bb835a031a200c621079e4aec200535589d214d29a9c6db0d9d4ce621b9338a6a31c0c3c553358c7a0bec95141ab8c4605e499a81aaa69f11248eb534d8c7a475a9a5c06523ad089e113836ca55f00cc957534982c24d1e08892ef803202ba96ec06522c318e48eb4bd78cf21a92439c305024d207e310881f17ae4a7242cc61125dd21561d59160902320441a788a510a9209e42c8826903f05e41e7881f10e606ac96e8404a68b00e492442eb85d60db29a1c05f01014d0600480c4a4b305e411886df24b14cfe92b864ea67b18dc33c85f8a6770f5438192b10d961e2a99cc0332472467495753378f2a499c99ad2570ca1482e030920aa6674adc32752e98f464ba2957c3cd0bfa4aba998d17107694c961e79324a65f18fc17c92a2a65b48f42c580f109e94a36110928ca52f142c94b52fb82f208e40d443e1879a0f82966c1790355235e0bc862325f5085633e8214917705e49858239259906e6036817d060e06e22ebc62302f206ac41388591176235c2eb532b82c20442994c5fb0f324a72993c5a10ba54c962908404a56b05e495a53238c464b42990c06b23714c7e2fe861d0dbe193a46dc8db103e4a92974c7030c2a4ba298ec67b0b154c6e10c836ca5db01c48da452d8a5a4bb298cc3d700de14cc20b52198b76486298bc155262b0ecc0b6531388360202988c03d0101213e477884f069d4b9631992e4a5a305e4968530f815a044a986c7030f014c2e31284a308054c262f786d28a3300e4040441587ae18cc22784148a2b14542b88518a5ef017497b5307870a08a2982c7710a750fe61ea83f8a607177c36953018b0215ec29a483b9076207a97fc35504ad4bf601b8080a5f70b640d552ef87aa010c97752f9866e05b215bc2c1056e0db297bd2c92586499e0bc9266a5eb0b1c08a52f382c205b2978c5eb0bda008a961d2c310ed4bbe24a83f68927124c243858aa5cb182c97252ed8a4e162a121c161007e02c210ac243042a022410152eb8ec217e2181c05125910bfe17f830306d922ae46e88ab0bb54ba628682c70e91499e3159266a5cf19e435452e5888e19d2971c3cd00560f82970c6790da54b7e375862f0da54b7628d82d702594b6e37591cea5b308041b652d7805614f296ac1790c560b840d552d382f218b40d552d1845e06a2967c22b01954b3643b92c303514b2e0b0803f01714b261e786290a3e1012188c311104d08760bc80bf0351084e10e821306d94b1e4358874a58b1e143c3863724514b0e44e8824a583088424a80b2a57f18dc3c592bd8bde1b6295dd2b70ca14ae63288403256f492c45852b5846206a229ec3cd0c0213ec1f0453b8a7615e429e51cd80e24732959c4e90a714ac638186150bf14abe27e83e091530f5445452ad807e058493852ab85c24a92188c85911761932187c30f06b60c4291dc17724754a960bc92a4a553002c0038126a54f001c09452a58c4601640d552a38e061e8c3c3441187ae)) (q (ReplayFast.packedGroup 6 0x4f1641c888ca78721fc40753c18c7a4d2a9dfc88111d14ef6237858aa777239c43f847aa773183c3a285ef0d494ede0d68256a76b01bc20953b38c0a00b29bcc44f26f14ec631681a8a75f03ac15053a1a7420672340c68106d947a63c685d4a0b301a482c413180ce47a409853ad80ce04a29d5c25301954ea611f8837069d498625e84c924c14e9e2e287e0a0f701ac8b045018a0241ea9d2c6230f3e48e29d1c5ef0e914e860568114a61317a4984526187be4b1c93053858c324e129cfc36d273b1c1c150539b8a5e46e29ccc5ff00594e5e30c804907f54e56043921ca727080c1b646818d02080a9c6c0ed09e94e262f785df0e914e1602483f8a6f7091493f48dd888a2372273c5fd09cd4ac630e86dd09324ac29bac60b08a223729b7c04726f5237602188dc89cf0f841ef859509ce225623d887f11294ad631392b4a52b058494a51f980e247e29acc2ab26b14db603791e2a6d718141ef53298c664ca29acc60303154d0614a830ca677106c834533580ce0302999c06724d54ca622592a0a64b4d0404052cf883a3bea95cc0550dae4b42958d33308054a7e1ef919d0c9d00b6016820703114a2602c82d9259949d601a8421031647c494e51b58ade14e283fd2d124ae48e283ec8171166193a83bc06108aa020283ac0350bfe41d41f0886910d61b5445981a904d2193a83ac43720d141ce0b0816ea0db14842128404a0d700ec04050698c0a06248d283e0882b019420a506580ca478a830c019022d417e22680809f83188c7e0505d8c5a01741188499255d416e316805d0daa4b3c0d4505984a618ec8e550098a424022829d36f200d413e31088b3116221ac9259243096a100a800c05b2649236e39185f880a73dc446d81cd00a53f3610c867d8cfa02127b4c3a50795014e827900100ae420c24d88db00a6106c06b905d1f9a1884201924b11623da42ea5051852a0b2a800d04f2106400406b905a840308042fc504f838a236a826c2f70255412e28683faa00b18842fe92b8a007179c352500191b6018c8da4fff8d02021604282029ffb4a7c8024fcd8f3e072482b4fc58ab23f127e4c63725613f1e39c850e9f8b152465c4fc38a1e045a7b7c16d23ba05a27b6c5cb02dd3dae8c6878a9ecf172c0b94f6580c23c4a7b0c6392371235e02c88d69e970b1c28748db80a6106c46d844f03be41547b8908320c63bec84048db91b6421a79cc5a10a213bee02a932891b73dc484180531eca079477d8f3911b63f14029841b21061e4c3cc84591eda418c991882510ee4d7483e92e9026e3f1a46dc41b0892415431187930f323da446d93230daa22c47b548db8c464164830905f26ca18f495188b105ae236a79cc41b1ee23d8482a4efb9ee2420c0298f6503ca3ce47a5841b1df63f1420d90830f263d9c0954f6d80aa41fc99490609ecf0b5c94c907f09364d8a7a5c07d083611247e18f671e961e4c3cc8f6f266a3db27e1cffd0f261e64829933520a13f0699186e126d93d9e31180550f261e647b385fd1ed2193c45988b110d61b544339323259a3f0c9b58ffe9ed31b848314f67a00641dc99a90749e73079420d8f391ee23d84825904f0dc2126c02b862127193d867e090629e7301f403f841b08923da47a58f611ece188c2fe93391e7203a490082d7065a06ac08b84f700053da67b48fc581ae412a7b4cfc11ed241627e0d3230dc21b543294f698c4601542fe9239267206ac45882d70daa4c8c7ff92011f853d967b281db027641ba7b2cf712016014c20d8f6520aa49d402a90831ed24a249664f6ba6ca41e27b4c82510ee4d748404f6583b6014c03e841b08923d9482680551e2641a431190651f8a41b443393390c7a21a43c687990daa41ac966870305ae1e1a7b2cf6502823c4c7e44f659eca05047b44f6580aa050483c85fd1eca474416b812d01d210647e64f699e263f027b2c5fd0f3e06aa029d0831dfa41cc02990011e96018c92c8f6900b607340e481c51ed63d947b186210dc24cec458924b26494cee3cf85d4a003014c0e690831dfa41cc02990010392071406b813b20ad41c608380f48f3717ec3cd8650a00f00bc9ac500180c649648028057093607240e2900080a73dc402990731dfa420c8389006a0f718041f0500783c241ec24d900720aa015c99d938520ad41ee9bc9080a0e3077c029506796ce048459c405380a63dc277fc1210809014e841805326e93bee802849b2711014e84290731dfa420c0ed900b00a63bec24d907b209e419c31188d70daa22c406884bd20e23c0277dc1db20e6420c77d8037010200445b381211dfe05849ca9363272641329cad39520cd3bfe0b68287015d3bee0688efb1e024e1477f5395826a3f1a9c9c1351f814e4601e93778c160fda9bac0d720c549d6311862d20f541ce8419073210a078493a5073a1063bf4839937502764dda839d073271f00f49c3c0650101401e02b93871ff9400680090071ffe18843cf86e1271b100c9c5d2b70ba9402628f9008a7133ff402a9005270f4cec7ff538585b24d8a836d0651f8a41a48369338a70718c43d0930ca7034b1c202537f8a22160424b529f8a42148c83f5073a53e019491b90728cab09cc8a446539162175632a85d50ca54df6458864aa6f71434454508580ca104a836d08520da1e4c834537980ca48da9bbc42520cd) (q (ReplayFast.packedGroup 6 0x12c1ab814f06be037406c8cd7199201ac034806719aa333c666862d02da0f2c2908cd310f2209c6774cd3999e18b41b3835f080a106c215841f018e336466982590c161bc4317833d0ce933be0d4822b018d33465e680cb00c2019402f8cef19a233dc0678d2499df339c0678d0e99a3053c0b6835f06ae14841e580cb029e05b4031800719de334409b8d3e99a3032c003814f02da15fc6778bcd00be01842c280650a6e0d7c1b3806304ae334409b8d0a99df05440a78337022133461178b14979b032c1b3857f06be16146778bcd1a320334668806100c601946b082571b7614dc2908c7f962a02fc5c24bcd80be019c66881391ac1032ea7194c1019652bc03f858906ce0d5c0a7835f0aee16140b6816f09b246c41e581d51e960cf419b82290a224e8a065d4c120d62f3406584712982538ca578dd3019e31fca6294bd006a1814a7493b298ff2f346e980cf2982538ca57919b1a4210dc20f8d2b23ca34925e6c0cb2982538ca578dd319e633b45e68cf3006a181423883df10e21fbc0c48275010233cc0a78585007233948de816f09fa135c63f4bcd886e107c67f91e519ed032ea71835706ce5304a75803b04522f349738dd302a2053c1af816d079607840e4833104b2049c06594a91c122c329d1d3a30d553826a6094e3295e37d42bf85851c1218f429c9084979b5304a718dd306ce0d5c0a7835f179a1bb4a76816d079607248cd8259298d53b630385dd1c13538ca6094af23ae37d25e6c60f06ae0d9ca6094eb007608a42bb8bcc9beb37d421b8e089beb37bc2158df49c13107c70454eb81025302a57c611007a114ca5754e9a34a0f7aa73c44920f5539633c92dea9c715fc0a785770ba605baa6bc36706be535aa67c3570aee19d4a6781e2a9c3466c8f954df8e461c3aa6ec439087e37ca0b8c14f02e1536e39187cca9b304fc69f54c1a9823372a6bc259019553560a7816ea383470435354d3865e0b3aa68c6d70351533e3d387cca99b00a40138ceca983374c0a980c32981524e0229492a99738042118e16a99310ec70054c7a9522c32a62d19b1a25530e2f786aca983034c06c8ce0a97f01748ec54bda3363482a5dc0470e8d52e60288404a96f050c66e54b58cf2234a7a5c151029e15dc2c281131e960442a59c611295d52c630f87930ca101262fe85ff1b6e01246c054af89160fdaa56c7310f994bc60a8815325e14eae2f386ac979b1f343554abd957a02645e64d979a4a4eac6cb4dd782a64eaa6b3cd671bae0bdc95454ab809e4ad2678c14319e152a6a548235045e3682a54c5890afe15dc2c28d15046247ca065c1530195529e8cd8256a94b112422381e6a0fb41f445f48af8b560e3c45754a3813a0572349c6870d2617e2a50c6110c1e143aa4fc59122e61f22a4ec5b328ee1c8ca47549b8f8219fc2c5549982fe05f412b54978b761edc0a4859310a152562748510a9270b24a3854918b1e50baa47c6910d0a17e2a46c72b0e7a17e28acc1f1017e4562a45c5e90bba1d22a44c46308b618cc8dc515984ce0e8c35f9158a90f164ca3f53cb87424f2aa42c59328fe46ac2e654838cb2102422c5481815205a2108c5810af614e2105c2110686082aa3dc28328f551fe1be809702b94b9e37692e6a8fb16b43989476a8f706b412d54798cf611baa3bc3950f9951d69ca858aa86b166c9dd9434a8d30dc41329468a8e717bc3a554718c2e0672a37c66f0f6151b61d7946b8ed2097e2e387e084b7097c1ae825aa8d307c410654678c1a078aa32c1ad061d518e364945aa8c306b49ab82588c1b18340ce545f8966509aa2ec5c528b70ebc3f15459a28e1f52a2bc25d03860982a2ac6b1033e0e9c12c54538b22228aa28c1f104ce4662a27c4f101e951362b88538a8970e941b654498b8e48929e2c23f278a12aa9d1c7cd0c1e4e8c35454478b361f2293cc7b70eaa0a4c93c87d4a88b09a49f754438e164ebaa20c76b0fc150fe47988e5279a157c3e4543d8d6e1f4aa1dc1ad04b150e6419823ea79716ec9e5543783e209a410654358b361f1a45ec59b117950ce3fb8882905b0dc4a16885d076e0d241a3820d0566210c416542d90562104a1654318cde07b2a17c46708f550b6106834d056550ae39987cca853183c9735427873a1ad49f3c5c127cd509659187190565225e0028896a8471a5434485f8a8430e749ffc5bf27fd507e1ce87d4a8031704a0053d591d64f52a0ec0bf1f61506e1bd871d0f8d4f969f386e50ace4f944625419831e0a5c16554038b4a0e4c2e283ad0fc21f8c3469402a82f0ff429a5415831e0b2aa09c6b70fad504630883f8a2df45bc3e3540f876e50363fc87c8a8170e4ca04c5a50f9911d69df8474a80f0dec8ca87c6a80b18541fb54038c6e0462a00c6b50fad4ffe3a987d4a7fb18dc95153fb8702167c3e453f9831e0b329fbc4e90a6d4fd63aa8c50a7e7119c25553f180d2008a9f7c6b727cd4fb62649210a7d70b1c35753e980de471a9f3d1850fad4f9643e847a9ed718dc7b553e38c6e1e029f0c63d08214f7e35f87d699731d543ae8cb8a7bb03ec0ad5195a32a0aca9edc7d7111212aa9ecc5970e2e1f1a9ebc5c127994f5638b915a91ef220447b53d390a623da9e8c3a704b94f3e3ae87d4a79b0e849e5c7550fa94f26149884ea78f4f0c23b415f86ee165404e810102bd) (ReplayFast.packedGroup 6 0x4d2c68a804b093e017c0308ce71ac204ec6d84d15a5fa032a689c007006e032a687cdef1be6364c77d8d2099ff017467f413d806a04f20a3cd811b6e00d40a348bb80ba22ea678c62d00ba1b5493281a899cf33c40a78153015e08946734cf18b1215fc2bb85851b4237dc70e8e0d259e47ca673ccc319aa062440a86d5256a339c06b8d1499ab37cc06b8d209987420c06b8d12831300d43028188816f053c0a980af009b1a6c0584049979a012420d885929ba02dc68c4049816e012468c8bcc809301240268e1689430d9c1af9246809b2f34026926b0942374a026cdd300d61282024c0491986009c02694cd03ae33c2026c0b7198600a40158cd5009a361266ac0b718ef053c0a98c76998702dc5e68d1919862f346e98cd50942342e034926a99ab0d9c1af8259018e1282661cbcd1ba6012430386790dd6330c35286a7091e089466a848f0c5e1bac33c86d30456342c12984a181be1282685c48f08e2014406f8d9b297a4ec48be936a99ab037c8414cc3979a02dc0a7815301621a8c0574cc1802e498a24fc015002e181c33c86eb0c5e17e433a86cf0afe0d7c9184147829e054c05880af08e208141128d810c0a04f61ef91a5031102de6e98049016e051c0e58cc1027a001c065803f093d33060698d1c828f001c93580ca816f02dc00380cb0092181c685800729ae034c68a40b7800e01240cf80b7028e535c00380cb007e33020a3c6f5000e032c303867919a902de00380cb008602dca65819f008201243038075028e116c33c86eb0c5e533c6614d0b8cf21bac66ac62f19aa330a67fc62d255d335633c800d001e0d5c2bb94a90d9d051e0cf800729ae034c6928d2920ba34ba05bc0070196012403a8147033e02dc01f813f01be3542661c6a501561a9a0a3c13f0092001c0658147007e050c0e58d48828f001c065803f29b102de31980070196010430381510afe161437a844b240e19d40f187a5066a049c29c4049979a012420d8859299202da024c049016f2f346e180b7000e034c9358d2a816f037c68c8e1a809b12549374049809a01245e68147198602dc67f83d719ee010c01f813f1a9902de5e68049028e0f5c66a8cf7008600fc0208db71bee1b7c05b4cd5979a01240268147198605440a98d0f23fa342c8418e1d1b7e366c2ff8cd49a1f466c6db80d31a41342e30888dc998752f4003926e828f01340248bcd028e001c0358d19094236fa0a3ccc3009a01240a38cff9a1633fc8cd84a099ff0d9c1af8cfe9a170d9c1af8dbf19ff529c6c64147998617f40268bcd00ea051c6df8d190082079a0a3d19b01a634540a38cd5809e4762661c04907ae2f3467b8041198601c403a8367029e0d7c8cd825d236607b4198816c99870f5c67b803f00e2375c660c13f093d12860698d28893f350c0698d0a828f16242bf85770b0a538205bcd851a9a17fc6fb861d0c9e22cc40b923b0266359a026c04d000e037c06a91d2809b01345e680b7029e054c06f84a0816f49bc5e6404d979a037c05b4049979a127c024804d004a00ac06f94c0809b053c0a9804d01be02c468c80af198208141128871028e420a660c471276652f263bc225015d0136003803f198231dc238804d10d64ecc06f94bc9983010401f8007040a013440b88bf01a65312026c04d02a221d40698cc10c42101428d919b0252342c0998d0e9983466c692404d82a60144027804d1b2d31de0a780b489cf03fc0c54049809236ea05bc14f02a602da024c051029e054c05b814f02a6012405884a19a3202bc23884951b7e08141128db72486360443881478fde22fa024c621198602440a3814f008601040248db71b02128405a8205117e205440d924b10de100c20283df08ce16f425a84e68943010c6db80490c4211c424783df1b7e21a4827924b26ca12f4201449f979a01d46608dbb1b8e01442508025093d12866e3814f02a602c468c80af092a33546df845d0d3631da24fc621198602440a3814f008601040248db71b024ac46df848f016a081445f88151036492c4378403080a128424f84e6998316242bf85770b0a034c06f8cff198247cc70e94b31a313306310814f0dbe3304a5e926f016a00940218041040a36142ff907c998318840288091028e00ac98f85fd116622c4435924b07be100c20284710942127c93784e7000e49ac6604cff829e3834702848f1a3233fc05a8025008237bc1028d87263e47c445f54c1a4de52f624784951be502de012802b005236dc6c08495044a02daa59c00723353bfe36a924b1dfe4b4aa54c1190afe0d7c3f053b38bfa0f7a46ac62d11a946de22294b29b9b11146b84d8d8cf218e437686d29aef46dc3e44d71891647b26aec6ef1ab935ae110848f016931de36e8c769abb18ec12392e09a33123c9374ccd8afe0d9c1af82610b0a14dc6878d5d1ad635c46bb851f04723332669c57f0236161429f835f06ce095c6df8d191b7636346e38dcd19a608e42928c0aa74718dc3694f4b8072044a704c6d7031133fe021848d24dd33de0a8815302fa01c40114cf3806e02c2677c24d018d339e6df8e1d256a366a670c3810f9133566df84991b75334e24e849b1c1933464178860999f053c0b64ccd8946302a662c7690a692f365e68cd1199a033c0698cc4999b33440658ccd198a3384033813919cd33366688bcd0196)))) (q (q (ReplayFast.packedGroup 6 0x4082a86c3810b3e5432aaec1371d01556e47587c6aab3375466f80d31a7154b6a968e9c809b01341144e639cc63b3406d8f7eaaaf398c72580d11d3555560308126aaa7196c2fc551fa966547aaa8c6310fc94e462d69390aa9f34dc66e80cd1a0d5406a808f14aa9b18c43c153d58702452c40993d4aa970e8c9ff55498d7e32a2aa3c0c91f6155168a18d50919f00dc114480581ca1b9c40288ceaa870e9c1e5507386b60d74165907322d9550620d8650a4fb07b40f2806324f954fe1d98172aa7b181401a9260aa7713ec86f54778b7e49929bec0a704511d6e2d694768eb31d643ad87e726f954e605f84b701c94d9e14a819b10aa1efc9b3553787320c741dc552b81ee54aa92ed25d0e4154d61ba87c6aa671df43f255318e664192a97c0bb28f554b678680cd1f0954ae0488156a87b1d54a1e4237846e1f4aa94c5c10fa94d9e14a885507561f049b35527a58606c412c55258c6e1e2aa80c0cd1d4d51a6a34837110565402a77cb1729de2e9aa91c4b5195154862ca885d10fa4fc2a8fc0c71ef154760638f84aa373344a3454f3a9e63522a8cd167023144fe04c913eaa2f13a4a4d551586e635229efc5c127bd534602c94d0aa2719cc3d948f9a76e23e2a88c80b04e25402a87c18129b154363e491891aa1542e1ad82caaa131f040fe836c83370e2c0cd87370599541e8ac8b8685bf0b7c11d54d3a9a60392a82c8e315f9540e0f882088ef702b43bd550190ba0eea3fac0e30fea20c2a7fc66f0512063c0f24237869a08dc17154fda2a21f228afc151052e457aa40c59f070253ec0ad53bf917a4efc9fc410982125202a7dd18922b553e6417880e9117222c431547582ce02b4a3a543983e250e49bd54f78206042401154f5813221fc9f854f3a2e20eea941c38d25054fe62cd93f885770e2c1b182bb045153c61478f84a9df1ae45c353038bba4c0aa76c19f24094c3e352803f261d53ae1b1835506ce0802a74c36306aa0b32a71c2990e1d53861cc83baa9bb527ca6b83faa9b30a5c0115439a87220223bdc5b102d11dd63bd8774a9af527c003803d23721182a69c7f510c508068bf820106d9533e035845ea99b45c41de519984e24662a65c18f03cd532638887c4a98f19b437e51bf875e46faa62c29906d953061ea83d708b152f61b6917f03fa17e2a59cb17017e2e1aa54c04307f5529e38485f8a947123c26f549f88c6116403291b8a923034478642b5856a0db2a3fc11b028951de0868168a88b1b342fc541b84d644823bac7750bf1504e05f84b501c94fe604d93f1896a50ba9eec4eb0a1d4f3e1cc9172a76f1fdc1dc53b3a2b603dc3888514a763202c6a453a1897a1b928ccc375117a4664475834927371fdc1dd5391871604340568168a6f7167ca3f536b914a167c8c4947ea6cf17e499e81b706154cfe0c1820aa67b1d943b785f8a5e3026c10652eb9066216a968c80511194b3e0c781eca5871b0c36385f8a5830e8ca225261899a4982958c03f274141fe311907ea4331edc90c4d938506364a687c62d1a1d31de2138c76a55f0dd4a4f52758c0a49d2829c43320a53f062198fc0a00b10848024def8e7237ba932c3a32825365e2d68d969b0f09fc6c34ccd8bf63332661c6031985498e2589490a2b317048ac525986f24f72923c38b27f141b602d906ca0d300d4834523180864b023dcc05525a119de3dc867691331ee444c4e1d84f63872706c37d1c19371e1d08dc69aa30e046a8520780d24dea8fec03526d5474e02e93b0a34b165ca0d517d88724b5a280c0330a0143de31c939a91c30dd4470507d8f2643da695c6131a55349615e8d249a3b185468e4cf787ae33da832c5b328ed413e22a9390a09701c492c4efb8752489499e87e09c3b0ebc36681b1232538362ce94a29c0b167499894a29bef47b442c82289beb06cc02f81e69be7042c0b44def852a0434a694dd78b2e03f41c0815a9ba706b47964dc78b7e4f3a6e1c7650ede1a4a6dfc5bf073a1d4ca2c8d849b7717141d687e09b6f168c26b85d29b630dc413883b49b431664a3f4d498b3a35226cdc1392031365e08687390a25364e0d781e503c61bac02f825a9b1b361c2fc87bf0532457a6c3c1b10d8e464a6c2c32907790b7e8a687d70fa615a416f884e9b030eac9db4d6784b2097404193f09ac30dd49ec4d518b3e05726a6c6b91f61352604c815c9a870ebc36487de9a5f1d9c9754d2b808208940ce4491890a12442c542e98c1e52d2173c2e9068e0b9a694c3af018d3496075939c9a43013c9b34d1d808e412a68cc45520c9345601a860507c1344e03092009a1f4004961928899cf04845a34cd58cf2334e31c86ce999b187c3c7865099870abc0c54c7780ba4ac25e6c00723ad12861f28462893f4cfc0d441478f32194205bc5fd086e4762024c04919ba127c065926b093e032c6898c77016e106c9378495028e054c0a780af040a11c468c8cd5027a330a24fc07d016f2f34689814f0afe16140a98d19015e31dc42c8205016e4bc4025806500c6017c030853700a6127c6fa862f0c62339c6698ccc893f054c0a780af040a49bc2388c77028e04f468740b79a26216424f80b7010104f6302813c816f344c9378153029e02bc347820518ee02dc68c804b00ca018c02f8df50942339c0a3449f9a26054c0a780af040a216468c81cd03c2) (ReplayFast.packedGroup 6 0x591613d81ad0756464aacdc39d2b35590e279870eac8358ec74e8f0d01b643329a8c7b126a21ecab1dd63b01ba037c72d563f9f5643340698eba946728cc0f1563da19a58ee79580d91d7558e613b9148ac6f3aec7f88133207d58d63df829f06d958ce2f685f30d9d58c62fa8021054158be00c800b016158b600c80b0ac5721243e982e30d62067c8c956298e3a165c07f9406ac4f0e14b06561586de58527c1c26f0d6e52cc06380c91f0554e62df9538ac4b0a4c11b562384d653ce1b994f2ac43574c8c491a4ac3f0c8cab99258ac3b05ec0be81e4ac371dc43d8561986660f2aa56c5ab295957ce1a682912be5570623384b50955040608095c0aa930e141439606982b552460a86b51819552635b9548ac2f17743685277824249da11bc7b70eaa08dab0ac39d064a0ee2b09c4bd0949200e40183bcabeb0794afa81eaac231c0c3c1560f8b3a4fc2b06c3a70502582e19e83caac130e243e65533875a54ca46dc5af0f9a1a2c34e88daac0f0e94b02c3310795580e13a8bdf1829580638d82b2abff01040f155fd8d7212aa62ecc5d17da0e8460d55fb864e305aafcc67303d54d1e01f9346abef0e646d855f5807651c2af9c30b033e08eaaf8c267217157beaee95d6abdb09d49f3527787421d7493b8dc698b70c641938c5aabd723ac3e251c18c1e4702af4c7110f55579e17e8256a9eb53d447355e5853a1c94936424184824d5aaf1c6b721e9578606490f4abbf56842c09234abbb204c4759174abb71cd43929444abb318243a555d78b3e4962aeac7350f65574e1bc85990202056aae8c3990771573e1c0859f29f923ce14988f111e62104426c84d056604dc17255cd80720442ae5d5672312511aae4c5dd0e89571e9eb8b86ab8b237c45155c387425002aa1c2852a8557068d082b2ab7f23a48a19258ab7b1cd42fc555b8b3e0e04aad8d50ab77113429b55b98036003405855b787b60f5428755b5873a5002ab5cf052ad63de2a22c6cb288956ce1b8820caa4720ac1064ca9a4d601ac02f845c9943001c0894c919922548c6504c898022001c05943f187e2043c8de4c75991232a42668c74991312f464446538daa106c32951fd883647f2ad8d2a924910016002817281c3039c24e80e0a98b10242304005a98a0a0400255af89364322a62d4c502e556b61cc91350eaa56ae2e09458ab531ac412d55a7873a17041dc9147279956960908b9ca98b0cdca6255a389d256861f291bc991312dc644559f8c1e1a9aaced45b0fbe171c31f8786ab3723e43eb54c5a98a05caac9c17f02fa0962685c25d1a160962a4cc0c32931560602f926aaac3184c35355578362096aa9cc75d0fb14b663e092d8a7cf1ad425e93e6aa0f13a4a82c5a907ca143aa77c5e70d4d53b61d38383079553161c1954300093c9e06b8f26a88332f41d08c5aa3f71efca625073871e50aa731c5a923f5356eaab8e63019a03547844cb18aaa32c2084c5b1071a0422002c005066e05ca668c4f10b1528d61b883ba946719cc040483980f654e241bc17b03020b323f3ca33146a008a389c7390cef16b4ab0434f91be1f1a16fc3ad288108f638887b283433344106404b874602fc35f85c1096a119c9e2400582e605bc00288af20ca1ccc5c98555175100165d58b172b2641cca83816f071a0b7c1d483cb04c61ef411e814f06fe52cca778005052a4a0ca768b93105e165c47387c8800b256c4af837f0f6a07c41c6814f05462d0c1cf823f106a20dc41c882b2b3a5414a8194ed0122024c04a81830c060a443ad82d103160d3c5c98815103615ac0a587130cee00140d087e70096047c30d91c72396356aa76c2cd06da060c0f7820885bf2eac839816f071a541c57e823d06fe2c5c13381f1174e2eb435b958105be20a446f95052b361f2216fd5770f6a453441982df0fa608ec5a1874f29d9560635b81f106fe1ed41ad83a5059a2d0c0c182df1052540aab0c10d22a908f65d5816f071a541cac083a90796098cac9871120e60dfc58b81f129de52ccace8835047e08f41cf819f168648ccab0915d1f62183c8cb559d871a20ac8a895050f8e566e04885970eb62e4aac0d50720e62bf458b8bab174e2eb413381f12aee0dfc35b94c911be239c419882f0fe608fcac09504ab330dfc9ec559783ca07b403191caaa0f05bc1c69591162e564ca838bacab2b19b43d85593a0e62bf2ac8c28d2af1563ea7c820caaff55fc3e442df874620cc16f41a3873a0eea0d0c1a30342225aac6c067024d08de1cf914d109208dc427558b8c6a472aac4c66d0f65561e3fc83baab0b1fe48ad5583899a039a9eac0fd27a9560606886e4aaff157c3eb557d8c7a1e0a62ec39f07463172abdc63f0f052f7e137826717bd53eea7d937aaaf30ea41e5555b9026556aabbc3a3175920460a48810aaa318bcaa85575896a02fc0715573a2e20ee29f2c4c904de0e8c35b93e4a27b44f4073556f8b3255baab8c2c302d14f6e2e093daaadf03f40ad556d80be018c12b5073a0e605caab5c0cd1d3141ce1c58287066e0f2c0c78337050e0e2c839543d873e50f298dc7bb071616cc83282c705724c6c0b448cf874e09f41e5419987160664467556981320562ab3c3811a91452e1c0914aaacb195c3d854e389de1d8c39394e2aac70cdc1e55561852a0c22aa2c0912a89557e74e8fdb0266)) (q (ReplayFast.packedGroup 6 0x57ce7c9879d1f6557c67d7879f1f2531d6a598c74abd70cc419b82a0a8831acca2085f8a64b017c99255e3866a06b49ab8d80836702f40d9816f2b8e05caaf0c5211ef9571e1c3964c98eb138463a55c58c26067263acc751f5506ce0b980bd07520a04a3581b32aef031c09594b31ebe3e46ad28b42836705bc1c380bd07520cf41408287029e1ef43b5874d0d0206cc18781c70f611a0600c829b0d0106ce05e83a928d604a40d9806100de02f419e82d70ed60a0406394b31f220a0405e94b3018e1dac8cf84e118ea050c7354f919f223dcc7328f8925a6209443b8302a6fb06449be55398b5a1442a93c1351fe150f6180943c9dcb394c09f8ee4aa0354047c95523806e49c2a8fc009000e030aa81c5c70fc5529e8b394a70b15479e2b785c723ce1f32a20ccc1003a0302a1fc181003e00540948312a87b03bc928c70b05410ac62e080bf056146162d5850e90af215cae2513d8c1e1d2a859c8651b8d4186a9188c49f070e443bd4df38b5a0e440538df29bd3026489e8d489bc301b48e44d47874254e2675c771025132f61c48c5d874a586262dc2930201306e1c494ac981b08e484941f386de0aca049c1f3012608325efc04504512d5e110828e817b54fc05e48e586ea1f2242bc37b109b4534b12856927991fb63b184ef0a690b963b1876d28450a9664492fc823b18f492840bd817a04740b94237807649220c2c1b50db1060e3ec874f2be504760028b2d02de0e1c1469607030608dc34b8699054a550c18a83a7000a1eec0a7917f0d0a41943078961175a2d0c5d4811d03de0db438395270bf1047634c8afd06ee1a5c5bc809b05260e843db9065023a21f43f6856527e22e1a08ecafd06ee1d5414983a10f6e257c4ad822b11e2212c17282e300b204740cf884d109e15a40a687d90d62189c12d81a910421fa4012818528e21e24675484d95fa0ddc388883f026e0aca152cbad162e2de457e81f104ce012c5c3423782de08dc1c3828d2c0e00140c19543062a2cb45d68bab16862ea41bd871907421d5447995c6846f05bc1468183070e581c0028c5d046e0c545968bad17562d0c5d4837b0e320a4ca1f87551086213211bc387051a581c0c18005162e2cb462d82a515fa1a6c11b434f8e321f1211bcbad17562d0c5d48b7906f61c64149859b1bd208dc1a742a5800a2c5c5968c5b2be1060e1c3828d2c0e0014b06833d0cde060c2d990650d320a940b49493054d0a963378d2b054d060e19e866f0f660a94146833d0cde0e1cb03960d000a1c4434d818285631afcae04183965a2eac5a18b7906f60c64149859b0f8e239442182b103060a9e93e87b0854b0a3419e83872c0e58340028b2d15fa2c5c5a18267054d02f605e82a516ad19f619a8dd2854b05bc83283950b661eec3e18005054a0a1c351868d2c0e19f442b8a83850e183c0a783a703f245fc541836d0e0e34942fc8169036234ac8c982570c5e591a42bcbad16862e9c58b86b704de2ea45bc943d0992461233ec16f072a0a9414396072c1a2e9c0028b2d067a2c5c5a1826f054f0c64a8f42a5854e2eb41528ba685d303dc15942a595fa2d0c13a83a105490a9e17483950662581c1408bad174e2c5c35b82a717520c9caf042e9a0ca0e542d987bb2c1a52b43918857175a317419e8711029e00143db8ba7054e303458b86b705d22bf45c98b4306ee07c407f8319056620fc4278d471bc2349433c867d06d90ba65d382a7067a2f7c35b896107860ba260bc31905650ba65c98b4301fe0c64174467d8cfa080c0b48c1580124182606c2931685215e5d68395074a053c832833d2c1a183c42b86a90cf23054a5980c709be32447d248578c1e1a2c4b087bb22fe4cf446d88358cbe1ec2174d0b31faa19e417494930da2197c0f240bd817a2d5a371c1cd0f61175e8a89446817b05bc05e8bab070e0a1cb0380050bae0e9cb0683cb165a2eb418a837b17522d0c38c875507420a4cb2c88f32c55175e5d38b171f062eb205ecbab02de0e1c00280bd05025834b038b2d15fa2e9c13a80052382434c38c8cbd28822bf45d38275054b4f9c5c340bd95fa580c5d380bd18ba2d0c2eb82a51835175e153829315fa1ed4b01837f174e07c42eb83c9067a37445d488570e3257aa2ebc2a70632540a05ec2a7174e001419880bd0bae305cafd8719238243e22ebc2a72a060c9c5d442a7800a2cb205ec331174e02f458b42a5a7ce303211dd1510f8a20ac3f682a7041102f63c682d715fa580c0f895772a060a944788835118a2eb435b94770fa608ec11f86e50dc602f426685d6854b0dfc8a882a50aca1f22a81d5032bc62eb2a81d1970cf2585a152c1f106fe1ed441587ed054a540ab30d18b17ad597e91e874aa99b0c8ca669258ac6306f411440ab832202aaa6dc39329b5526600d80152931574e358964495072a0cb18955387260db2332c6652aa51b9e11486790c261a92080c3790202574a359c01b002a0302323c6b30c8e1b9ab2ec08b08dd031600c80130189596e3b492b2acb3237c922565786320b92b2ac23f278a20d42b487ecaca7177c3a253c98b52162c2438516908f0e7c9e4456386f2052441f8847109e450c2b19258aca31c1c3a251a1a3424962ae5c3812b95593e01f8110815702ac114564d8752582ab25c70d09e20a82b24c29d0615591e114958103cd) (q (ReplayFast.packedGroup 6 0x43e60338827027e4b4c7f1887185ae471a38fc7a50e3e3a9c43890b901b2034c78a8f93010604e48bb902ca0d304e481648718f4a437c3d090f90e3e3a9c8be88710fde21a4925802b2d461804a9d867303a6071c83790691986062c84c82051fc60a8c09c902d23d64c64074950121ca4eb428d886c99e33a9c09f8fe28e3f1e9438f81df217121b6316925e8e3f1e94b5790ed2d461e8487c90df0c0254ec33486310f1a076483780350a7a21a443688710daa23443f786730cde07348349099040a1c7c87a905d256a439402c93192d511c7e36a8679232e33c43e190e50e3e41ec2ec87b91f255abeb5187a10f4a54ec86f81d90cde41bc8348205040e3c5424786ab20ca02d2b51c7a521be18c420d96a2ad5b441420f9114ad57437c09d902ead53411c816900b006a4d62b53c06523c951661ce85bf28b2068aa9dd53b21f15a9647c941ead47107c21c8ea726964392b50c5a10a1d5a7e850841f21395a762c085730a1d5a6e2e193f6ad3315e42e94c718996131c63856478706591c1e556978b52143a650c01319415a56b4a81430872437ab4aceaf1d4e107c09d8eb526323a42b49c35d07955a46840841f20f15a3e2d38168ad1b16848aa568ba9421a943e0931ca4ef0a4c93b568984e628d2b43c3af0fbd590e3198410aad31674ab454ff867653fa9efc3a327bd37be1c68dee998700c46615593853e590a87bc06f21ed207e02e881ea0eb188c83a4d67ab26359aa16c377285949e61d092789c0b0df47024d778b2235dab3bc3732ced58d60a89634ad0b1dc429a568386c2162a5f8c39d07360e645f84bdb8ab215245ed56818ab22c02b3fc37f0f8d59f600c8112acf70df40ae567986ea53f2b3bd57302b959d69e58b40ace716ec2db8ba4ace3202c6eb566f8c2a0feab36c06d0c8559ae0368f129ca7356c06980cf01ae394ab34c3b106d9599e06f80dd1c8959960088007015d598e32085f8991b15642ab8c8ca37f12548df565984d609c45e1564786b60d44166562b813630a2b12c019001602cab0cc0ed0225585e1ce92188eb70e343ad507189da41c2b02c8bd1639580e2c8858d14dd068e1ba81a2abf7182c1fc4c658eaa1d7463255bd873a45caac3c3a5074e46caabbce4d1d320374750550f8b1e163451854c38bc2530aa6cc38d2a1e0b3c166817b29ed534e0bd817d03d14b7e0bd92dea97b026455154b384e209ac4bd5071852e41c29d5c5dd275552a62ac85490aae320aa39d4a10d5950d61c594bca85313bc3b98538a5bf05f40f151bf8c2252a23f2c09b012e2ab215fc7750fc90ad615f82b4996732cc8df498b86e20dd44c54bf384ce2fca951d17f29b20db28f3c7f9077946fe578826716153bee2ac8efaa2e70dd4ac395349df715445cb4e9b9ac20dd48b94cb384e209ac57649739292249c45e8972992316442c7858d193531d62a485590aa232ca622cd9b1d3530fe74c813f1fa930eea6983bc98530dfca1a4c198e4a56f25f2ce0d22e228d2432c39d10ca4ffa5d3c5f50bc61d22541d42920c91f6e30786a885d316ac91787cc82031c6c080424f8e220ba20d9c60f28e61a9205ec173187606cc131816f017a1ef41c383a907960cdc12787c30b6641943ed87df0cf22e9c13a826f162e2a0c57e47db82de093c832860f0b6606cc13180bd07520e1c1e583370f7a053c8bf8c3b0e062e9c77d827504de1f6c2e3932f162e306412d424f8366098c05e83a902de0e1c1e583372b8e30ec0a787bd17ca1f843ef85c702563e446228ba704ea2ea45d5904918521c64823824f15fa3d7c0fc80d304ae0724748424f8fd6093c9cf4c2998521d5c61f4c45987602f41d48be50fc2171cabb4be58366098c05e83a902de0e1c1e583372b8e30ec0a787bd17ca2e9c13a8c1915fa38740fc91bf06da1f6c3858787070e0f2c0a7836d04ae57ac0de84f119222bf260cc3a90f7a1fac928836d03f22bf25f2c0bd02de06cc13195c718760e1c1d483cb066e2ea406394b3188a2e9c1378be518321c647d94c3b817a0eb40b781b304c605cc3bdc3872c0906ce0b98c3b036605bc05e83870752581c3bd87e10b8e04ac5d48b432b4a407c3ab8b9c8ef730ec0b78387017a0ea41e583372c0e06cc63a877b066e0ea41c3814f0f7a02eca59847f1c3a07e43ed836d04ae1c2c92881bd0f0e13c4648d47504511dee05e83a902de0e1c0a787bd2a3a07e41b692510032004c07580c30ef6324426f8f7e98eb30ec0b78387017a0ea41e583370f7a053c8bf9607036631d42d990650e06183c77d87db0b8e479c997863125be52cc95152df84b609640ff80c3000e017ca3881e6a54704ac0638b432b4a3d3a63ac1b3187605bc1c380bd07520f2c19b8ba9165a31d48698719175531d661d81b302de0e1c05e83a907960cdc8e04c45a5464a4c2e387790bbe1b4c9124c3b800a05cc63a81b3017a0ea414083c918761f7c33c92df018e580a61dc0bd02de053c2d990650c1e1ef41ca83a922fe1c0c77d94b3018e1f6c5d48f931f62311461d86b92bf62f9261dc327187531161938c449df71ef48b38efa98eb585c0b98c7503660f24a5980c717523ed43cb8f9298eb31d4b0bc28102e557ce30b8744a5471c0c3a285dd254531d60b983c9018e31d400281b31752580c3359293296657cab01cba9296657c263ac0c718e9) (ReplayFast.packedGroup 6 0x14f46d24d63a646069c115915d1a4614f46994c4f8f3600040df81d103aa474400188d1116621ac36a87c10f7a313c02e8d631b1e3674118905d1c1d36760d382d722c5363e1b4836104b218dc6ee8df10bfa0f8427b88670a7a353c8ef8e10989f06fc3cd81d106d20d8462782590c6e366402b8d1700c21f043df87bd02f6030c367801d0c264b0a627cd9900ae031c68b479b837e07440ea91d100061b543cd8c4f1ac6366402b8d169ac74c8c02e8d26989f0d941b08c4e8f371e6c68dc36506c206fc0ea8c4f861623ba3cdc79b037e07440ea91d100061b5401d8c4f264634d416d8d1e989f345c06b8d9d089a49223cdc36506c206fc0ea830b03a2474400186d50f820da43de879b04ae313c68d932304621e546984d1b8f821ef468b82350f2a368a627c1a717ce345c22680d71b391e6e1eb836506c206fc0ea830b03a21f041b487bf02f6458c12c86390c2617e23cac6390db1000e36a836106ca363c6da862311ae358c3cd88b310d64d4c1858dcf05b6499c96981a700aa36f468d8db51b9e1e543de80031b721124a738c531b921afc6274003800200ec99c80030a7a351427b8dcb05924a129a9c6d524961f042c3836b0afa15d40bd93531b7a0f5c9b2c61302394d4e6da88d71ac61ef48e992d310da08ac16b851b257e372445d920b1a351e6e0bd879aa3a307540e881bf03b205ec45891d11b8a363c6da879ba6a6373c311879b1b961f049d2879f1b7217544658637295e372436e8dc0a6a7188c3ca85d50ca217f46dc8ddd295e370497b931f8dba36f431c8dc8a427482c12b51d183b206fc0ea88b111a238c282ec6370db137763e087bf02f60f5430c85f89bb308ac36c48d180761f042c387bf06d615f42ba817b11a20f5c6ec8619023a17e431c8ddd0f3e175490986e1236e387a6ecc7c10f7a41746c88dd90c464c7c9b28de30db6334a82ec3d70f82161c3df836b0afa15d40bd8613023a17e430d863920ba37e46fe8795242541762fe931f0ca21e5471a48d18f821ef482e95012d2257441158ded11a23654a9d93650c6e4d4a468ce1923a6209443b886d0a36380c02e87bd0bfa4d9446891d10db61e347e48e42aba35a443de95e71bb257449b256918c42188c6cc55e78f821ef4af386370da21b6c9b28e02abcf390c3de87950baa574636d80c8aa7736646ca8da70f2a2342a80c7c10f7e05ec1ea86190bf218dca808d911b4e1e542ea94af0dc23672a80cddd0f3e1754370950125ee52bc7035501a95e388a6eecde70f2617543708ddca0bb41746ed8e0f0f3e484a82ece3b24264c7c701950120ba1e7c6eed4af1bb954063cf8d9099ff08c467f542ba4961b549918da32616366292fc5fd0bf637ea8fcd38509a64e5a834c62d0f721b5c0c44f2580ba127a749c6152d19389e44188131c19346619c9542935b13146bb48d18bfa108494e48378c46194240cc7a12525127e311849e902b0d8caf347218d6e4862300c37f1aed0afe1d582be8bb30e3c2d2942a8a170c7cae843e387521f82016c71f083600b41f1850b039a5a7c98c813b2025142e016841b0f4a5a52248d25f2a023ad21f1c7a50e3e00b41f1841b2d2a04ec0a0902f268a3f9a1f1c7a10e3e19bc016841b0872107c248931920ee3ad488e81d90c0213ecb48803526b2206c43783e308e21372248c02d0f4a106c248850b03b25a52248c7a1005a1e94248841f0872447489496a71d81142e38f841f0a1604ec81a450b8f1a1c7c01687a5092213ec30084390a1600d415593590276205440c903f1d221b54468932903be1c847af90210bb21ee2285c41b0c624d2c7494491883612bc83b931908625aaa016c50b005a124421288372a76073485048379a3210fc8fc8e96892342940e691f92a7500b6285841b0e3e26b4a9d803d005a04ec924903e805b142c4d6953b209e19a420d803d07f216a427b81df03b220dc38f87a10f1a109488e906921020aac301802d102a206436a88d10e42176494490351c4e14c424891549c4f109488e8e2702823faa713c41b21020aac301802d2a7600f41fc84f71c4d00b601688591e49389e40a88190daa234439085d925123d9481a4491883654ec01e83f90a0a124471384251c2d26b638f850b08364c6409d903f087e346474848378a160f5420d871f0cd21e943d0863106b21efc3e08e411c5217e421f842502f605f441b8cdf1c32362c6d6937926320aac3b88d7d05b226b2285d4af0a155a8e09d8f5e8a1719a438f841b1d02011c1fc83f70a0a142c240814319be337409d858b1d22173c29882d50b9154eea9d842d087e4452a9dcebb084a3ad2740c14302823a0283bd077222a10c48805501887244029aec13b1d21497e20f842d1d5d43e641d8278a0ef0ff421296aca0d33464864471fa0ee1c7c3d2841b21f23a9c21690e5263241a287ccd1921ca1094a5790eca0ef1e9438f90f91d4e34648728455007a073484c805d0c5a41dc816900110f2209c04081df00be06a485c822f1f2541de38f87a521f23a9c01e9076a1f31e94834871f0f4a43e48728447263145f63b88126a1f31e948be90f9213145f638f87a50ce6071c85c80d910b23c5287cc71f0f4a43e443c886d0a364d74876917d24bd4d76436851b26ba497e7c98067027e3c4c7f150f9a1f23e4c8be80d521d945f69ba80cd1e29))))) (q (q (q (ReplayFast.packedGroup 6 0x40018cde823b1e6491c40039a361514098882110d604741818d1b02621b544588003085e15140e7811d1baa036431187c10f76497c32786db046e33341628d02846f346c09886d51162000c21786230c9e1b6c94e878d009e15140e78dd523b2209406c887710da146c3de82370f1e1e1431b832d19c51e3e3e087bb1a0a0b161129560846f1f043de86cf19a638d208ec545039e37542a28d1b02621b544588003023a036446c8d0317c234aa08ec6190f7e1eec11b400382621b54458882110d6346c3118545039e1efc3dd80030f2a186408e8237858a1d2c286813f1aad04766ee861907aa1f042c3836b0afa15d40bd878f0bf608dc6e58e1108821b8408e85d50f2638f2001c0030f2b0c0c92f879519d200ac21d855507c133a63cc8dfa8f2b110c41b43038f7e1eec16286170e9613dc70181478bfa10ec9714003895e1efc3dd8147046e0b14af983030f1a000c22185d4828f188c3df87bb028e0b14af983030f1a000c32641478c4637346b88e110836051a3c7c78f0882193c370931e8f1f1f042c3836b0afa15d46e08e071c42047431c8e231c3e1e3c36f864c8263346c221813080071b6c3ca80031c3108de2fd8e211b9a3842098cd1b0a8a04c411b8e03005633a211bc04f0a8a073c68d81311baa4ad49918623259a0b5c690822b19f233d467d8e331a66065c7089163046e35d267ac04f0a8a073c68d81311baa036445892b5264634841158df91a4633d40418d01255635a4033819720b637c2680cdf90f821ef482e8dfc99f715140e78d1b0262375467c88b310d64b5a67cd25f0c46193c1378d2099d317f43df87bb058a185c3a595f309ee1e341f0919d106d04c62a281cf02623752181c6190f7e1eec162874b0a1a04fc6a24131809e4ad4181813101be387a671cd2b1a0104c61818d1b1bba15143df87bb0c6e03646888131199a2f846958cfb1a061b848f495f297c318643e087bb058a063c68184950d5904c668d85450c46013c96693230606377431b8cf91a4208ac68892ab01b20b5c3de88b1249621b428d87570eba04c419d818f066e2f841328c6a826333a40988d2b19c533a66958ce89a23037c7114cf99bba18e406f8e068607013c95a8d1b26463774690822b0c46347c45880d91a5a18e431b83031a4e384c67c92ab01064cd46b643039bba346c3119323009e4ad468f88b101b234b431b924b259a0b5c436851b0c46400409f83031af235546888d349a5b492c30c8d311a0223740418e0f20b640040338d729a3f013c95a8ddd0c320f5468d854503ae073c00087c10b0e1efc1b5857d0aea1eec0bd8d1f0c6e0474707848b0d5a2364a658e330f4657ca68fcddd1a5a18e468f4d2d9bba37343214d1f9bba348411587bd0c861bb40644d1b8a8a075c7184d1180ce4802669c7bf0f7a1e043c1851b05ae23425f7c7eb27592fb63a98e4291a34d8443645459bda050c0008cde8a03050c6f642378c46013c77f88b080071f043de8cd2800306fc0e881d50002106c2808003046e4f042a2479b80aa41fa2a2c36506c20c2420d803b06d21efc2be87bd0b0614dc3cd878b0c320fdc31b825911a210ac6de8d991ada383c16c86df046210f45f78beb1c0e135c2a28bec91a310ac6ed42378006140400081d5037e076411b857d0b0614fc1b283610612106c3cd842b270a376c6cc8d6d1c26234416c8523026a31646a7850d0f5d313e3cf8dec91a31e4c3cf8de68f3710ac21b8df08f2b1b7c71d450183b238c211bc00100ca106c83541978f821ef43ca40038002106c11b400183b2000400181971c15000e00081d923a21b540ea8ddf037e367c0e88dc5000635bc92587bd00ba18b48e992d310da4ad43dc822b05ae313c28d92bf1c55065e00081d923a21b540ea8ddf037e367c0e88dc5000635bc3df87bd032e34b411780550f7205e4933861b05ae3504716419783b206fc0e881d5000237148e886d51bbe367c0018d6f0832346a001c7c10f7a016494482d9256a186c0bc8dd91c5500068e886d503aa07440df87c106c21ef41b2800300020c240cb8623264614043df857d0f7a160c6b28d1100be23446bc879b1ada14dc02e878b256a18dc6b948d18afa160c3a782db25ee14e40d38d6d04623d846b9450180b24a2495581a9256a378c6f3822b20b9065e00081bf1abe075409d8d90800306fc0e881d523a2000c46888b310d6000430d8623032e5a42000c1bf03a207548e880030daa1efc3de80010a024c8c0d492cd04560b5c6278d1f0c7a3506299878a9a3f492c36a92b5259a0b5c0d4822b2646161c3df857d0aea1ef42c18d1f0f1618dc8b191f29a3f146c20291631a4d313e16b81d5189e458c68f4c4fa3a21b5493391631a69140600081bf03a207548e88003249614046cc84050a36350462787c106d20d843de86371ac7484c36c4d41a856482c68b4c4f837e36648e8924b2592369a280c1bf03aa36440e891d100062344459886b00760d841b2879b0616065c28081411a8114060308d13081202020cbc1bf07ae00ec3e087bf0aea160c0bd8ddd0bf2365430b81971b4a14046a080e91f851e6e1eb87c10b0e0dac2be857502f64d92000c1bf03a207548e8800311a222cc43586d50f82161c3df836b0afa15d43de817b00021e6c62783d70c7a14cc08e8ddd0f16185c16b8d631b2a) (ReplayFast.packedGroup 6 0x268e4908cc507ae12f452889f714b109b66628943121a16942e98d550b8617c42f589210d9e33cc2f183d707aa116c683816b20ca4e0c354867303be07840e681d9040a096c02989a3135629744f78a57149626641368dbe9357248466283d7151a26ac09e84b314a227de887912525ee428a4d1ca9114ee27dc4d18a8904d636fa4d5c3d522121ad435c89aa9a0f003c00e80b107ae0f5422d890d19e617c42f186a9072605b40ef8aa183c20764b498228951b12f452cd0e914a31ad44bc49218b4a24762e285d2921b24346628cf3124217142e985a31239248649087bd002e347c8cd8943001e007422b84d30162553a490c14f0b4e34c2486c90d123b17c42f186a4922712d47d5490d998a341c2f885e307b20f542d184970d4e02b44868a19151a294448e490d998a341c2f185f10d4e0f542d183d9092e02b42f586cf121a244c5508a511241244e4898a511a122962489c9131a1312f49104d078be2178c35284d3128533ce67983d507ae367c22c8d9909a617c42f18d071a3e1eec3524d07829e23fa679c3d507ae367c22c845f1b32134c2f885e3002e00740aa8cf31a0e1eec68f80cb0d520a1c0b64d0787aa0f5c6cf845909a6117c00e815519e6131452080991a0e342468f4d9f998a250a6cec5c30a69243651184c5121936661eb83d509b211626cac74b0f6536462e185369b1f0e9c9294d798b4a35d62e185d29aab005c00e80c2998b33146aa4d658042003c1ea83db1aca045a4acc12112b135ce41092b49adf10b4221843921fd35b62e3858a9ad3107c2158eac9abf1cc46af4d658a1e16b40884d5f87aa0f6c8c24d5587aa0f5c2484d1f87b20f6c6aa44c5898a470c68f83d71aca357c20f8e169acb347c1eb841f1c31357e1eb83d907aa0f6c83b8d558ba235062e7858a9a3f0f5c1ea8d1f095e41da699c431083e3ac2693cd4f2295348614a838b2829331620d8a06950309dc1de4a31870a0a1cb264a07802e003c04049c1870634624dfc59f0fcf11d49fd44c5898a26fc3f38a612c4227024dfc9bf1a42281c52887e72b9628c2526c3d707aa136451cc67108b11f9e6998a39098a270415181550042005c00783d5003a16a43f39567102623ac8ad8711148f044428a4a3987aa0f6c6aa451d8a3a224a262ca39098a167c2e685b90b6e156452b45b78b6a16da514c5670b9926fe54084c51a3e0e042cf8021002e003c1ea801d1a4e26fc6628a291142291c52687e708ce352469ac099278d33164df8d351a4e2a042628d1f0702167c5308a310b6e1734532d3b1114126fe69a8d271502131468f8a070b3e0f6c4df915b11d2450c44e914b01ee56845308a478b6e17324dfccc5140e135469a8a81098a347c2cf87111a8229845238a6522762284405914b0b3e05541ea814124b205d486f8339137d35062d495b69a6b349c54084c51a3e167cb1089c10b6e1734b3888a09a4f16d4262859f0ade34d42628d1f07aa0f6c4e0962114c23504adb4cc5898a349a2dbc3d707b616dc2dc85bb1496331452e4a81898a2a046934d2d8b72291a540c4c51a3e2a042cf83d51c02380c69691670b6a34d651c85cc9a5b131468f8a81140e167c3e185e30bea0f546968d350b5213543a18a6b1512295c88584ff227646ac8a54d3582aa003c1ea801d016228fc04c8f1a9a5b131468f85591501347e69385d11a3d349e1ea910495032a042cf87c30bc617d41ea89c1000a5884451874514c223a428a91431a3703dc8a54a5189a62942262c4c5140d28b625d8a2c94f716e452b49b9873a0ee2262c4c5095e0f541eb845908b605543e185e30042003c2fa8a7b03c207644dc800513821d1408896210a2a29824dcc4af02aa1f0c2f18021001e17d469981130e860b4452895cb146258844dc4a7b895e0f541eb867308b129462d18d26938300144e044c5898a28e6ae788a0942b15642a48a7a898b167c25783d507ae11642a88a151a36131433685591a59131651c8a2d098a294251cc4b1097228e2696ca3f0962295a514c80b22a24ecc8a54a15895e0f541eb84590ab229ac3368a652276291a509c4bb129d281e69a8a150b3e0f5c1ed8a071a5a17342da85b70b76284c51485350ed2156450f4d2d87020f54450880b22a2452c8ad80f70e2214546964a079a6a28542578a0b0962281c68d8551141d35566a0850e9a9f46249fd4d3387aa0f6c2d08d331a8335142884d3587aa0f6c69a8a070b463504507850f237a351638880f7290135062d18d271a42347a69ac38102aa003c1ea801d08e202646a480b1102623ac8ad87111a66283c6908f1a9a670f541ed96a09a631ef42e291669a5b55bc5074d2787b20f5424b8d2381225432690c4fb09fa520268fc3d51c02380c2e791669a370f641ea83db0b52143c24b87110122556a688c4d529810bc63d3874485d70bc41754d058bba179c3544d0385b608c40d34d018bfe193a67dc511280a144a67cc03507c133d62d2960899d314846be4ce388924212666c5370f09065e115819686071f043de863906052f861158d20823b14f48ce811c8f2b015c24d93688f1f19b4a60454581d24eb2217c7bf0f7a18fc17c878286071bcc36740038f821efc1eb9662800300040018cde858b4aec8e34003800606f428042378f7e1ef431f83070f15000e0018dac82631efc3de957c8007)) (q (ReplayFast.packedGroup 6 0xf5c00b800f09aa020453585ad0bc617d41ea83db0a1e1444a4982ff021a1d1217fc28d067a50c2060ca4b071214f413680c105020bfa262c3892c150f661d487de87af367c488826d12c20f641ea83d7092e48d44a185b10b5e131448b45f1851a1bf21ebcd9f0be20f5c1ea8a388be3003c00e80af0be2178c35389490be2178c353826d01820a0448885f10bc61a9c29e896d070e09b417f80c092930e24136960d01810bfeb0382fe92870f641ea8949092d24466cf85f10bc62444354493d874e469a488c28d0ce2091c37e490b8be2178c353453d8f7617c42f186a71aaa14f245dc3a30d7e02fc9ed453d87ae091c662853d141634e44858e188a7b14f43dd85f10bc63444356453d9aaa22ec0e3853c9177331412383d71a72386471d88bb1b5914f63dd83590afa0d842ba85e30bea14f41e5833705e1242e2518e3a91ff02fc496453d8a7a261a123c2470f1f09b44b042478d621e3c51f8a9b11fe2444b0b86b10f1e28fc54d824711fe24444f5890b0b7648642e6834114c923fe123878f11fe163c52089fd13d523fe12386b1147e2a6c49e42479286091c1d38a13153638a42e594d5147e16ec3c786b111fe29ac1c38a412a861734698923f174d27f61238a6b153628fc3c78a5d0d6227f4a87961693fb15646af89fc95371e3c4934a57822e05a251fc24714ba25e2503c38314ad27f651f89fd140e2a6a509c6ed048d281e2c796169287091c52e85f10bd61b623c7ca1308e2091c52e86db0be217ac1eb83d50dd6250c8829115224633cc31085fd0f1e420c94f802b1d7606fc36c90a504563c924a1c2470dd61354503894307ae0f546b2493da4320e7449e4d99a9fa22826b2c07b1d5e359475a478f8bfa00d494f44c58a9e1e3c2624d6588423af24a4c5f10bc625243544d31804217d4af54d1f87360eea684c287259d341e13a86e499e70f5c1ea9105222a10848914c718682511a53dc5cd0a9e29ea123c5f10bd6091c3674bf18b7625e25d3c8a122a225ca550c3890795285613e8d8e929316bc35348ff922216ec90c85cd0682228447f93b11291091e1368961048e0f5c1ed8a150b8e14d41368961048e0f5c010801707b6285429b877d024d2a5e13b80e492b30dd4a234937866a5192499c3831265091e2e581730b9605bc54b83a928d62974010801702520e1c123893712b20f5c00e80c3129e411481a84a31ebd2a5e1c38a5d0be217acb0686d2848f17c42f5876b0e9a0ccc62e830f048e1b4a548c4cf18e1297652e83b31ecd29be1d78a6e923f12c42e644c5923e131454b4a5d94ba0a3449e4a5d9ece172c9068a5c951b19c40404a5dac9a55e4b0383370bc617d42e58a2d0e8a008400b816f024e2a346b28a5c948316442c78a40951b0f5c1ed8c750b8e14da516ca6b02dd25b60a785b122cd24ce19c83ca924f131c51649118b26163c48842ff874e053c01085f505020f2c19b95eb06da07bc4b380170042049c2da8927126e25b4499827506ee40846e8895924f2171c4bc40c1925a030435182ff003a17c41018395029e1eec2f18021001e17d45469531033a0a841b6833d07862a42546c0c10d46249c53580c10d46258417f8967003a17c41018a4b0b6a0e540a787bb0042005c2fa893712da133c9608979024e0ea42e3895906420db4af5902c85ff258406083952c0e0cc41d287bb029e16cc3518a8d001e008400e85f104060db414a8c1b022e05a42478aa10bc606745d381e905fe1ec25d3c6731b3d2a861eb8017001e0f5404081df08b12a362ac896c94330f041b640c194d641942d98395029e1eec2f885e3004217d43548287018205a47e6822514322a3462e82a106da0f04548c0170bd6472c0078a332b2d2a361ea83db0a222e9a50cc3950b6605a4112814f132a0f0498d4995aa160f2a060ca6b0be2178c3548287072a0f5c1ea81610182265426f8aa108b126561eb83d509be116a060ca6b0be2178c3548287002e0074060800f09c602046628995143209bc6ad4a6b851a419434c83950b6629ac0b494930bd62a34aa183cb074a367c3389596951b419434c83950b6629ac0b48697029e1eec1e096070bc633142f883d707aa0074692836d0406250c338845908be4b9c6aa81c904b52a2619183b894ef12cca17456383de158a537c6c904b929ae007801d14c31a5c34c80b294bb0f541ed953894b30e540b44a5786563da2167c383059d29462d79072949b0dd48b74a4b8f76053c2d9916693ef45c40ad42cf852a0cac16749ef86ea54da4d5c295065626661d2830885a30cec0c782d08a7b14f48b383570f9a0f54700814f07b6143c27d891794de131448b453d87aa380c0008d8b006a0f5c70c83db198a09b4287853d09f621a45078a61249615642a48a6b10da36b4a8986730392117a4c3c3d907b638fc720858a921b131c2e6426d9b3e29341368cf31b3e115c486826d1b3e134c00b89871332268e8cd954e93331eec68f49878f76003c9378d1e84db33141eb83d504da116c4a1426d921a00744b38017018617c42f589210d9e33cc66281df039a096c1368a0b25162652136c3d5121a16941ec826d092e007400786a3015e05ac67981cd07b61eec0a7858b0b8617d449085eb0ce61e040f08021002e04a418785f10d9e030c0ef825b12ce02444d189ef130e26641388bf128d1) (q (ReplayFast.packedGroup 6 0x38ec31786070bf208dc51244018f4a147c72142378a361efc3de878117da286a0d5c00f0d62067c0cb8e310006386401687c106d21efc1b087bd03ba375412c823119fe264c60186b50cca2ff20d3c1971c62000c70c802d034e38ec0d58879104e072c6d6805d256a07746ea41ab90da06a60e58dac834f065c71880031c3200b431787c10f7a072c0f081dd1b5a337c6ea862d00ba21b443c8827035208ac06f86d10de238a20cbc0031c320f3c01680011b1605dc2be87bd0b0617fc21581a71c76065c72185350a3e1e4c6438c8308020cd435a86bb0eb231420cbc1a71c76000c70c842b005a1ef40d5842f1b5a334c2ee81970f0a0b5c17d8ce911a1065e0018e19034e38ec21580011b1617fca5f8dd50c4200b428d886d03b6065c0148cde835710ac31080011b1617fc3c687a30ca2390445988b1102e492c66190012616355c6be8d3901d20bec033881f025a36b428d81c92972337a0d3c0031c3210ac310802d0f7e15f43de8583034e36b431d81ab24560be40e487a30f16337c720851b29724adc46c41ab801e1efc3e080031c32069c6d688d30c7605f42158645005a0c542be87bb0b06390c29a851f0f26321464187a90e6e1c4460c8615186631f470184f909fa501c149833518a1069e21580011b1617fc02e81a71c8652c495b92c8834f01740008d8b085618842ff863719a61e3441b81ab11620b5c92581a6832f00046c587c10f7621d443b8817117222fc68082050db61a9a001c2371c8615f41b083650b06000c70181971afa14e4291904b1b5a0c4c1708c51086e10e4718937919bd065e00182371c86065c9b68e30832f00046c58e030c0a00d401687bf0f76187c3c98437023a4ce491c8e411aae22cc163886b19f213dc89e4003846e000c32086331c62065c292844319be14fe01e92488a4b08dc00186410c66065c0378dad0dc618d466f41979c8638c43c98dad0afa0d841b285831afa14e4189852305c2316409b81970f51000e11b8e430002362c2be85830a4a38c42ff853f296222c436a80031afa14e4955904b1b59000e11b85250a7e01bc31a8cdf0dc636b40be861100051b8e0008d8b1c8638c42ff94b111621b5430f804f027e4b344388d568c6b01bc988453f8a4a38c4221843d19be52bc71445258f821efc3058cc123ad140609c8cde846f18f411b934b19bd08de98c81391af9065e9b78d56825f140466f402d9bda00b40a18cde805b37b41b4857d06c20d942c189271baa00b402f806300ca018469c82571b5a38646be8309045e0b644a48e430a7e14945f5402d805a36b48e6800f02fa1f043df857d0f7a160c09785350c7e48ac2fc81cd0c1e1eca097ce19025e065c6f682371c861e5c28f86e31905065e6f6813b1af904be007817d0f821efc215841f1c62380c31a860b0bf100b66f68927025e35f40168e19129e343a016c00f1afa37b416c836106ca067c18487c10f7e065c098863d0ebe00b433489cf0bf11d7e0cf800103c9065e0cf80010afa160c29c923703c904be0cf80011bda249c6ea835906c20f2c1b281971046226c09793191c860c2c3cb862b05b6079400787c10f7e48dc319851b0ebe1c0472086090bf2276c4e6866f04ee2762097cded124e37540cb882510ee067c1b083691c32250c0978e3b04b2253c98580c71a71253e212841f1c5252bc701494980021efc3de8be724fa00b4aa64943833e37b42be836106ca160c18585351a2605046ab412f80ba18b40cf87c106d20d843de8637034e0b5c09788d10a36358a097c637084a10ac20f8e291c62380c378802d025d069e31b87bf0f7a461c3c5851b080a10ac0168e30832f065c70c862d25a6474c3dc82d70456458c69c4197a632390c31582db1a06069c0cb8e3a924f249c0ef8e31128610dc9888e029287077c718892700ca10ac70c4927924e250c0ef8e30928737b40008d8b0bfe188c3cf8651116622c440b86d52476235c6ab93451af924b62ee8780924f07146d643bf89760efa48bc4e90a1d121e0b485110a26010c30a848707ed24460248854921b0d8c1aa82ca9217002c95348ff8e06592244bc1770c0a00d444b478f84e228d2007c00f0f1d17d613b86e8801f172c00781728bd70dbc544426d8b8a1f72123c373137100761d687e2802f09bc1d193ee801f09b40078247002e0074061847f0bd6259c4968d4d129d17ae47f894e80430e9401045e3865648122dbc5bb24c914f626783db87461c821ebcf85181a434217fc3a704fa464a136c2ff07ae09b44b08a5d001e1a6c5f883db113e45340078247002e0074061847f12f2253c9ef892c87b7249c2e643d7801e09b44b0869b14810f562dd890c85ff09b451640c1851a581a007c26d001e05ba010c32b2681003e1ed826d14d60f541eb848f07b6003c17f8021070e16cc0b481172a6229ac06043db8a7a25cc474889d07b609b44b082ff2c060f5c25785b70b9914f648583db05fe0e1c1eb85eb0042005c00785b109aa020424786f50df205a462e81171a320ce48e581ea87b709b44b0890b05fe580c1eb84af198a0f6c45091510a7a13544b9453d9306288c50f9599141d0f6e2e68a7b1a590f5626f83d685ff0bfc1ea814f0a7a16b48b3826d12c20f5c52085b5095e2e9c2e643d585fe0f5c1368a6b09bd0bfe1ea8c1b05fe03021eac90b05ff) (ReplayFast.packedGroup 6 0x266c4ea814914d929c64e5871b14e1359e6c1896e938f271c4da4a6d83e249e2065cd7f1ace29b40658d83925e1c644b440cb94da17942fb80cb0f76359c3a28e409aff032c3dd896e9acf0cf40658a9386b20f2a536c0cb06b2558a533c3372c39032e0bf81811ace0e240654a3b88a614524e3c7191475032e065836c938b271454989c70e3629b24e2ca67137a1c5c4e24d6f88664a7a533c7190e3a299a6b4c59f2b7e1f1a6b3c04922fe359c1e292de9acf0f142f985e50d4e003400a8a8d951a5872065c00d002a006c0a780af0195358e0bf8181070a357e024836c9ab30cf4a89495586662552026c385001a05fc0bd801b051601326aac0fb122933fe6aa892e951f511c4a2498984e209dc4c44a4f93122a3c5279159134133ae2d084e922aa1e8c29c4a61862e0ef24aac17d002a007c0c083a519d63562154c3ab2931069615485e5001a05fc00f85f7030206940b5811112aa1d2c53083c9078e0f0c67f836d035624ba530c1a514670cf44ccc17d001a00540bd8a332c39255600f800d034a05ac088817d002a06045308129125e23ec4aa8d5f126a0ccc4cc4d5f81f60c64090833d1f71356e26c94c69ab305f40c0899894c316842e184e91ab6174c6ac8510834b29844a881a50b8647741548d5b0ba617cc2f685e5002a357c8eb84d30d49357e2f6801509b2475a6adc5c3002a007c9fb917d13f935662f6801523dd355ead08161246935564aa8d4b06de0c8c1dc885b229a05f44ba896324ee16fca3b8935283e24a43a783ab287d069649781a51271354e3ae8ce88cfb1c4415941a582da007c00a81290bda0c8c33e876b1aa609dc1de885b1092255449a8121034a46e428f90349aa725542e285a712c6174c26c854b127d19f66a589750bd6216c8a6867d1a9b4f7c4a5467d803e0054094867c9a970e744ba467d92aa0c8c0c09277125219f449a4907a902241a530ca61001a007c27b81170bca17dc154874b125e24e44b7871d1a9625d41ce8d3a9a9705f47e88015003e1dac09389351f7a048417089550ed23fda69dcd192349298607f892e920b03f407f890485530aa4681947d20ca0e5449785a5001a007c08b816b02d2243c4a8893901221c441cb836f12c603fc1918277076a2174a16892304423f6a487c00d00362982154c2a911f52406480809b121d0aa600f800d022224bc69d82a91a6605fc0bd816d1a960e2414382289a970c542f985e502fa05b467a86a90cde0a34afa42a99a7605ec69986a31a960aa43dd817f030205b418c8389289624d26a5c097124534ee69d80fb1fc534fe26985d29a7b13642e94d3b867a05b2699c00d003602bc35195b89a6319bcb0e4ced84ee0ed2672d0091ff90aa667282a919d934be8328cf502d934b61bc961e9a3323ac3fb85ea9a27171cb2d4cff801a007c0a78d110222344c497801f002a33fc0938deb02fa05ec68c82a91ab20b646bf4d199a7e0b6469d4d13926a33fe1af817d002a007c0c08cfe9a23003400f818102f60b3416587390225343e14186712c39340e0a787bb072a45fa680c5ed02fa17dc0c08309061e0eb43c04cf3829e33ca67fc30919d733ac1854cf3874a0e1c8bf4ce98526595a669c775241d1de63bc8a64999b12cc9f94cc58c664c82660c1ad2409320e6ad8e532cce39ac06c8ed498fb09744b0825698a31c44aad4c33899e12ec5c44c199ade34cc6b48ea8981b004400380b0981716841f291b10b0214425f8c59d013259da5f6c5bd096e0ffc2564be79f6e14847eb4ba784ca493a54dca250fc12a263bc87730bf129ee1ba940d077527de1b980972a2259ea383c36d0e0e1f321f1c5c507c5091e1b989f7048d29ae28994bb0a1d29962e387dc8fb716cc8328a2d0fb529761c787cc949717142d287e1144a1f8a111d5732add013e014804f1c124b3210bc21704460db2520c5c501910b7616e82d921210b6e80f82db201928fe215879327164b2251cc42709a249549b44a2da9b61a7c34685f8944b18dc33c81188ed71dac6dd4a2380d6104a50fc6790c7217e2509c66d0f51283e33786fc94170fa4054849693fb170c9aa42bf8cf6021c237400f801e0afa4f5c00f29b1273e00794349373003c95142e9801e0ba24d2c00f29ed26760078c1885cb003c17248db801e236a4cac00f2889264e00795da8403003c1004987801e53aa4c1c00f26cd1dd6007877492f3003c6b34973801e36324b6c00f1a5d259e0078dc292c3003ca5a494f801e508a4a4c00f2585250e007933c924f003ca4e48d3801e523a349c00f0d2522b6007948c9137003c8e24871801e500a436c00f24d120de00788d29047003c917481f801e22b208cc00f023117e600785f88047003c011475f870626523acd1d70bce11ba371c6231a0119962e387690fb91946032934e8c6b0cbc9024525934a26844c8899d135209dc6df44f9807e4a52217c03d07e910068a693de855b03a499542ab8afa1ef42c18131199908de3e087bb0c0e1a920d5c0010356360c6c482ad1a7906ae6a982ab055e352a0d4cb6f15562c8cb108b64834f007c0934197810200e40b4402d805a065c60886b51825065e35f86b9197500b66538c0b0d6e3292001c1a7032e38c40018e19005a10b40f08cde834f065c718802d0352003c01680031c32065c71881a708021f043df87bd0356)))) (q (q (ReplayFast.packedGroup 6 0x45ac4d742a982fa0bfc154804d0f7a58ca0afc7bb0552057a371c17112fe05f40bf801502f6098c37183851b1e49ac11446e3949e08ac4bf85f30bca00340bf801502f6098c4848391045202b44f386a50db6296413c883d116a278c0f0808108361b8c0be801524d6299a371c6db02fa05ec4f684b522464294371908293c705f40bd81e70ce21bd44f1807b09863aea52cc263001a005496f8d0f0101293e527897e82bf1a640af4a4f84c652641318171262a0e440bf817b045202b41d5893592de251449a89ef0b3628ceb3c885c930b0ebc1b6497f84c60b6a4b1c33b034924066b180ca8def0c5c14981f2882f252c05f892885530e9c13e8d6282e30aa43dd89010726105c8bf8171050e358a20bc6f7120217cc2f6817d002a007c00d841707820f0c1d383a50d32293c35186b30da2090c093896311f6344482281351fe9258e1d389288def0aa420b83a90ded243e13b826f13212406006801b120202bc68184170786032a480c4170552293c1e186f79a0605ba20bc1730553169452c8901072a258c34c890f0d2e05a4832897f0552347437b86f9082e076c2e980150b863c4c68044178bda00542e984630b86105c60c893e92ff24044b186970d32243c4c28d0314b225fc15489898df224824bfc3b30bda17dc1d8878312ea25fc4b48923128a1d5404d8f3492ff27444bf827101360a0c7864963930a24046818a59150a258c1d583af131209dc1de885b229a25d4519894a950b240467c898514b2340c1d68a85072a16942f985ed0da6262435983b302fa344419f82c702d22d5c66089289a2305f484c90f51f2608e44944cf9930a29644808d03072e25a4194896312ea09dc1de885b229a50044a54cc184d60f5a292c3b30b6a170c292826b077a216c8a6896324ca25d2542d065120129b6163833e930b24040b5893892034c5449c89011a66293c4c28a8514b217b42f2800d002a29b426986750102534a542c17f0f760e240c08d33149e0f0c1b6857f14f316942e949019a6624041468a4e92034c54484869713ce1a644c08e0d101e21fc2ce890127e227b24c2c3c9149d24064c2890094e30e741cd89a894a7132489f951482bf003400d8a5302be1a8c0584a6d8be6179414386a894cf1bb437c825a94b317640d24a5382fe05ec1318a4f02be0e4c1144a4f82fe05ec1c48229019528ceada89628e43133c3904a1b8b2229ea508c17d070a0f0c6d68dab22fd276e0c0817b07160b2a4eac38b065e34424c4c329131126f6a2685d2930b025c04c898493370cb46604999859a35141654989863a276a47cc8f927fd25ee2e28db6925f1714a31491586ea4f3c3e342e1a0420b8486a49079a760d1cb1448118bca17dc19683350e891e86ac283b884470dcc1114743873224d2399c39b1c090b6e16d80cb05520cec0d2817285530b6c15487a10e661d0c065816d021a0c544b482c7126a41944a883991d3625ba3a1c7a10552032c408874302e5241622d81e108b123462f685e502fa003400a817b11a11d0e0658743104205b2468c0810cea079a410c38d2d1d1d0e06585f30bda17940be800d002a17dc0c0817b003602bc059816505a6030c3a18d030d2e123c49083b10d9e096a408c0cb02e616842f685e502fa003400a817b102202040f386751042170c27485111b6e0fda410c82114f2156c50848218a9a25a2408c7a10b42032c006801b104215e44088d3f016520863d080cb001a006cad080b310231d6c0b647a185520b6c065833e85530aa4399c0cb12710aa616d832d055225a216ec9051aaa26f2154c2dd055252ca16ec0cb02da0c5416e8d03125e25bc38c83bd10ba454492242dd875a0eac491892912ea45644a542db819624e416d899925be5874065817d02f60b7418e8329143619c422a844f08ae2a140af88110e661e848474811a1861e8625e8a528e674d8c96988d1097a208484190bd10d6150c68a42dd93320b6c96f961d019605f4006801502f60204399867108aa113c22b8a8502be0b72399d2df2c3a032c0be800d002a05ec040867108aa113c0af90ad215e415c84686050c5a01742aa854d270233e216ed0ad215e415c846953d21610b6e96f800d002a4c4a0d3c5b314b1057e4c489f504ea2602065ca3302be0cdc2fb80cb07520e942f687830e6605f43d081a710220b7416d901485bb0b8416e908c902342dc16e901e834f00540d347a182be299c3d0867112d2156c49f47a181960e9c1d48a4f04de09d44bd473382be032c1d28351030205ec19b82cd05961ccc3d0873f13aa15544ed47a181ee1c442f285f713ba1d0c08689068e67032c1a8815f030205ec19b82cd0be617943d087330d4d1e8619e8d3082bf032c1d389291246057c49783a5003e00540938267074a24d418c83a902fa0f0484685ed2c3a405485a82e1216e1e84b08415f82be20444b748fb8d620f5c11a82311eed204640885910f6a032c1d383a507520e5c0be8923125e25d449a892906fe16ec14981f111f6237c3e448fba29a213c3eb8dd1046236a2408c915034a25720afc711122a419406583510f9a16bc60d83a7074a0ea41cb892312ea24bc3db8377128a254449a892911f6057c14981f1102124564918d67019625a43888cf5074e0e941d4835112ba1f3483285ab14e216ec48a854f137924561bb871b122a) (q (ReplayFast.packedGroup 6 0xb6c34d849112de057c05887f90b6d02c6472924d0b36271a00dc00d009e0b6c34d801b065a24d419b8938803705fc02782db22da006c12189da801b060402782db040a17b42f2817d001a007c2fb817b0196145c09e81e303ce19d420d82a90e8a02c2154c17d02f6013c09e81e305b6032c28b9315055104f602782db0196145c98a813d05ba0aa619b82a88a2f17cc2f28417815a1a9216ec5e50bee06043a2804f0196234420d813d05b60814006801f0163006c0589315022211c42d182a90782240424a85830a2e0b72065c04f05b605fc0bd80cb22da08a41c8931510c61d0a09ec181009e0b6c2f685e502fa05fc0bd81e50cea115409e80cb04520e440b6413d830217b42f2804f02fa05ec0f28675083617cc09e86a50bca17dc3a2804f05b60814006801f08e202b452382dc827b06042f685e5009e05f40bd81e50cea106c0af82db040a17cc2fb89db0d4a05842389315055253b4a2084171ec604f47bd4181809e0b6c2f985e502fe007c0c081a512c6491c4ed916d0e724c3a0afc04f05b608140af44919272171498a85a70ba6013c0be800d002a05ec26c80810dea079a154c1711212218c0b889ff1212013c0bf84912b9645b415489e690c727fc0d28975135d0b762f285f70e8a003400f811102f60b744e28fcb027a3f92065c04f02fe05ec98380ca902312e42c891528e874c5448447218b3629ea292c5c31b6d013e02782830a491a9e2dd8a9a8b6f0ef40d1832313951496027827b02e217cc2f286a689234c54484898126d627fa027c863050e1244027895d10c605c41318721139a27844ee898f13b2506c292885b13ae45342db472182e2257424885f30bda1b441318811017a1c843a1890f134e2a7454586b7063a43d2487ca7114351d0e248895d102205c405e872114e2098c18a83bd10b64534957890e8e4325742488a030e8627d44c883a30b221c82487c9a7153a16dc545481182e2013c43182630a4a24e2248c491009e218c0b882630a4a20440278863050e2732408c26302e2218c02784910a4a24e400a801f07920f1c4878a11024e37ac16c8d7a8e87218c0b8828713fd14964b793150e860dd41dd885d22a229ec2cb852510224e444a8481186ea2a3a292c1a51b061f12248c173050e218a027c863050e05cc16b895d10c608140b8817d02fe05ec2488929062a0f240ed8811065a07740b6814f072224e449f896922fe4a3c179852521563b04897908b0bfe013a292c9c50a4a4acc67f496999be36b44c38e311c8217ec027c623009d24fe3de83ad22fd24a6248892902d624e42fb85e50be617b4a20841712d20ca47c949298be617b42fb85e528824c5449489388923257443181a5065e27542d3898b0b861dc42f281710be61a9400a85d30f62134c24581df23ca124449f498b8bee17942f985ed28820cbc00a801f0252105cb518f9292eb57bc4fc495d8512218a4a5c14f072245fa4a2c5a11a79218e2fb85e50be617b4a20886312530f0c1e384171a6e34e48bf4863927205c4131898b12521f3c43149299a960eec42d914d12ea353449449238de63eaa431c171127225bc49482632242218c44e83b3051e248c4ba9199128a252c660897b12b933ce38c9172998316441df4a9b899e1802546c32506ea2384922834723292a161c488da94b319e437e4a4f83d600ec0f24a0b888e4dba109c213016527b614d944e903b143440e49e38af615e491a952b2b41274633495d4936b166c233856c9353002c003812c93430dfc13991e70f91085e0008216933f16c450542f18c120bc240ac35b1029265e18c9276922f16846ba48cf870a233a2f1c3a50bc522362d08916855b00fc1564795884e1e5240cc609103112261ae888c857f122415f498d889a4b724c3c0011b150b061608163022923ce18d88f293071eeca8c49738d2a25ca4bfc14f28e91a060a8868092ab0ebcace434f86ee0d3a48cc37f25e1240e1978982856b000415a477b874a1dea47dc28d2c1522361b48986907b171c54487e08dc7171c1c483a909551ace14e870e89572a6c9124233875251aa0d5c39b0abe158425593c5111a0d0c9cd415f92fe057c41e8171035508b613188fb1f6208bc85441ab870a098c024890f02fe05ec1148903015a24640d589a7131a26a44cb837b0b361f24474889d02d60f544cf41ab934233cc1318049121e05f400d816b04861acc4aa822d03562572116c22d0466345a0d5c5e50bee1d1437181ab13691b8e0be86e3139606ae19881aa9343098c024890f02fa05ac3598929134227844e889d707461b8a4d0c17d073e25144ba895d0dc7163c3714919920624a4131817f02f60e1411480ad02fa006c12186b313b60f044808dad045e34e2487c17f03021ef41d4836c9207240c4d3804d04de2a2a481c26302fe05ec1c2822901225434481804d04de246241ec15f12fe24e441e8397121e098c0bd817d001a005434c869b04d6269c4cb83750b361f2447587f707720c5454681e2907b20f4487c26b121e268245ac7bb2aa520f634c869b107a09ac4cb483d84c601240bf8181107a0db41c89314907b098c3de800314e209ac4d383750b3619c43e4961d11d60c549db46e384c6131c47d921885530244056950d1211057e527897f04c61b8c0aa815f055227fc6a7859f02fe05ec6a892590122) (ReplayFast.packedGroup 6 0x1ac449580bf152e4b44254423d899a12f4504410b844611c411e810b131613742d3891c8827104420985dd000e0fda085c23d123648cc2e287bd08e2088c4c5814f0b4e174c4c984e90b16267408586c5243a004400c89b482171ef40a785a70b8a13a42c5923304da1de43f186650ee60d44243810d021604144d785df08de00444dac12723ae14da4d7c745134f0fdc446499da0ca1cec34286ed10e209b24c0c9410aa6254a492c06f23ad246e4ab82230a96250211ec993047a245c11183cf1282130c88a93e1276a255c260d12b0a4640fa11ec925044608f450b899d1326130448d947d150e088c2ad8a16924b26744c982230d320f341e78981124a23f404d827120ca1cec37c90c921822374786499d8766088c0b68941132625dc4b8855b0a9601ec4b58223133a269c3898956934f25341ce87b507a617044da87f70bd624c24cec3cd079e38546ff938f19b5265631e92a09327254c11185531281262e47e822313032504260c4c3131511d62ef846e847b088c1e683d11282130411e847512e108f61118941098208f447e86db08e20f3c1ca894d09ba26044bb881f08ee34a4495928b017e4b8431c8f9a919b2204466496d8f6e0f4c1e885c112d923e61b9832326624962441c27729e511de1d7881e88eb0dd42cd84748447088c26c84d3095e11dc4a3894d12ca220c4b883750b36271a441c477130225dc4c588fd04ee0f3c1e88395103e0ebc49580bf0d7212a444288c30dc9088e23b83cd044625c42d2892111f225dc4a3839d129a12d44c089650d3224942e9837104e2026c2e1895708f236fc441896b0fee41cc1da8323126126061ce899c91f3248423b86a3129a24944bb83710caa1a5c4b2485183ba076c231423d8992262a111c47711f221442cf899513020e744fb89930cda269cae58a2f01fa088ca4083150479269e34d8924932711dc1ba8992930321444d384771302290c4c584b514b526064d786db130126be23b894712ca5454497880b12562174a0d49a78b4624744bb4995935e21424c0c995128d214647c84770f6a0f4c1e88981134e168447e8977073a272c4a3859b138a255c2df894d0ba612d42bc8e251b2e2144498885d0bd5272e4e589651b6e27362bc857b1aad272e23b89bf873a25344ced401111226724d3c953134e26fa4e3c3cd07a2132423ac475288d27162e18990937f150c4ab499392ca09dc8a4894c930317144c948f991f226044d3c5c3132526064c0891711f126064b593d512a523e647c896b12ae25dc4c085c5264d264e47e89918b4e174a4a5c3e512961c44b4e8d23246926062a0895291f3264423b839d06ea260447c896a9323255c23b839d122e11dc4b583291d36254a4c0c32912d511f643f847c88ef26444c0893b132617141e683d1134e167c2e985a3128e0264ab3880f10fe11dc25a894c934f032c4b849819322260449d8971132625dc4d38953135f16842e983810b3e05243da83d307a216d4449880913c6559c4a349a78b3e05243da83d307a2375c4048893134b17044a64995932a25924cec5c1079e0f4435a9612932b0f341e884c9137d260649d83cd12ee25344c086990d2e24944a3809b096a11e4441816b1026383447e4981929a259425e8965079e0f444c085c10d6a251c25286a3110a24944618d06932312bc26989911276251c4bb894d13031edc2e08993029226024c8c9911276134c4a384af079a0f444c9859d013211dc43f88e719c225c24c9c16b11f92646065893a931f0e5440f498b879a0f44a8a859d1a69261e0aa816c93071ad425e93da93030f4c1e8859d013222524bac10d2d1925ce13b872092df168c69f496da7a650024b4c3ad103d259e1c1925a848306b419a83ab2bc609041304963963202fc5c4495d82c22f7c08b48bb9252158445d49518512063c93e43d58b360f524a7c38511f5252e2d4948122b603dc474954526fd2526345804e928719b426a8462927f0c6418e8c2c822700fcb168112927309ec6c0493587560a04198946092530e8c25d86bf243124662c783d48feb026c0f882670fea2462025c1f104ce012a2d7c3a9071216bc25549278a46147c812490f800a30d2484c1411cf1240e1ad91809203230c462914d22a255fa46dd0250a3e40aa469c8d301f603fc56948d3958603f46184179845e01540bc48d1855e49740c548cb8c1e19ec027464d8bfe1932006c00d150912ae00684aa8dc70034371483d801a20f2456c00d19a5226e0068a1e90e300345444863801a2892411c00d14591f6e00687da903f0034525400f801a003a3fcc00d294d0ba600682e88eeb00344d24743801a2672172c00d05c91a4e00688da8bf300344ca45f7801a264a2f9c00d120517b600687748bcb00344c145b7801a25ca28bc00d12d91246006896685bb00344a742db801a2522154c00d12850696006892683030034469417f801a1a4a0bec00d115905ee006889a82e30034438415f801a489a09ec00d1195046600688228197003440f40b1801a0462027c00d0bf1008e0068022809b016496a401f8a3e432200ac13702824052006c00d02de013c0bd817f05b60e441148161001a057c00a801f02e6581c6ea8fdb024e252c81083c1026a42e2006c1710019006e2e191b8801b013c16d800d003605ac026401b9272006c0d2800d009e))) (q (ReplayFast.packedGroup 6 0x2012473c3d502d62d5243dc59b27e221ec43f914d11ce31c4a0049b7a992284a4dac0dd1db926ce22c863d293d26c635c80bf0fe1250e1f2894290eb0e645f547fb8736304a3e8c09b11ce23a443f889d145211ea35ec39f19d118a635e87d10c52129204fc8750ff6027a4d6c2b1111322249ef481186fe2042300c27d0c01269619b8d08930312ec4c0499986f626b24a8c4bb117524ce145893287ab0f540b9494187322d02494c27117e50f565ce83d5128226645d1816f174a24a4131827d12a126664a083d502de2e8c58a8b9f174a09bc494828712a32e7c267859112a22bec2da837f244a1ac48a9494187aa05bc5d2828d1253571c4a943d5973a25041ea8929174609f42dd8b9f1332133c44f914d1aee0d041bd87d5165653b419c832b12d924a65d18591125126662c885bb198217344c0c4cf194924a658a853d173d0f564a0816f070e24a434d8ba3074e16ec5bb83d5113e45344c08b41279a253c5d04981851631744a949299746164458a8929170925f60c7916d02c21d7a4a0cb9d0b7625045d1895195f62a6c5cf4941851a05bc4a88941062a0e1caa14941870e254c62e812b128204ec810495182de0e1c4a8960d12a525b65d08755168125464a889538ab22e824a8c941067a42e24a0cafb04ce2c5249dc0212cd6178a498c1a50dde224e3b3826c90a70e4c40f47f78cde25443d847e784b6356c51147c9abd21f1a392c38b031e0a544cc412d81de01b40964601867253b225cc4b90c01164e1d786c904fe350c8c9870b0c7e0b72285c2630ef50f4e19b893c87a30dd49e691470a150f3614190cc86970414ad04175871258320aec28b18b9056e1b995368217042c0ba815b0fce042c1a587f702ba0f442a4855714fe289c27483cd1486541c6a295a0879b0d2c1e687f687a30d2c3fb810b07021f9c2c9814907a20f4c3da87250b72214c47487c88e4b1f9c2ac8724879b042c3f38593098e0f321a5c15b0fce057460d834b0ab22a621a5c15d0b561f9c371834a8fef0ecc0ad87e7153e15642a489b5152915b6431889b0a6905d60aa8174859f18541f9415d82b61f9c3fb889282b71f9c2dd810b0b260f4c1e894971142173425785590aae056c4498a1d14aa247c89d8a3d150e252c34b8a9482b71f9c08585930aae15442b6881324b224c44a0895302161f9c2c9856d10260d040ae809102b603dc49d85bb07a60f44a4b88a10b9a12bc3db814910a623a460d95df12da0b3c4e49447136d25b608587e70b260d041d085bb07a60f440a487b710a623a44ef944713a524c63f3810b0b260f4c1e887b7029216ec2ab85511276214c4748931141a306c9fd8a2092630f4c1e887e7021616ec2c987b70292152449d885311d24fec4b68931183629f24b6c10b0fce164c0a485490ada204c92c8551136225f44c0896d0aae26fc52287391375260653a89c3146e298c39c950692fb26c41e983d10fce042ca4b88f10b761f5c35887d50e9e164c3db81490aae15b44099259127622842e684af10a623a436d89a50e22456c4c095950cda0ce437e9487051625f24d8c3d307a21f9c0859497114224624d2c7e70216164c2ab856d1026496449d87ad0f520ce433689b292771f9c2dd810b0b260f4c1e89497114217342b68813134a24ec2a4855924b2155c4f989fb1362279439c9507098e27a24d2c7e702160f4c1e894970ada204c42e8373073a0ee40a0913892ef0e2417442cf8e720b3a2b6c10b0fce164c0a483d307a21edc2dd856c92e31d0c3d586632bca013a4b5c5170fc111f623e880e92cb1db43b1804e92bf0caca764957a63a1792080c293063604024a6c39b2c45241e07b81a6868b0c8c483410b82160d144af4487890e162a0fdc1fd03f64ef247ecd1911c90d1647e83450aa2254a49dc55113e11f6e33286390fb524c62a8854914bd1f6e1ca86650d26069433c87da914f21c441e8a65075e18e436940a3814602a40114345914e0d14a3e897092575a7424b48a78ab225aa449c5510ab229a23fbc5510a9229cc1198a5e869715244ab4345868a16443da83d307a226942a885590a9225dc4b5895312ae1c4c1198931127625342dc85cd113e229c44987f7069617aa392ca550a9208cc52443458a92255c2ab85510ab216ec2c887b507a60f4439285cd113e22844499151068a1f1c38889531282541c4b585bb0b22173444f83d107a61ed4449810b1256137c712492b8b7616442e6889f229a0f441e987b511260d2c3ea874f068a22848a887c70e6b1c445094725939612ec27484af12ca295450484c7145626fc1f28d570e4a1cd4a41892a93ab16b48aa49cb897629124e3c5b309d21cfc0868512937f28ac5229507141126d653e8233140126be362866482eb042c0ba49a5897625324b2c4cf12c926763649644932746fc0d38047131718441fd4981942e281434b8a20923700f4a0847e78216257a111c27d140d042e48d8223021624ea1e6c3cd07a21f9a4a3c3890d1602c2495c469009d088e1118981128e156c495494784462502495c16b12d608cc60d8977134a23f44b887b707a60f440a4859f10a623a49fd43cfaaa219d2085c2231282156c085423d8b864aca085c23d0446250408589471b6e170c2a58956847b25944b58223047a25041e783d100f6152c4df8977129a255ca358665075e) (q (ReplayFast.packedGroup 6 0x2e7c5aa81f3001e09dc16986a30ece2e92169c34716aa09dc0f98173001e171435188f905a625aca2d87fb115e1ac44a089bb919221824b5cb55068e07cc00781730d4623e4559827705a611dc1c789bb128309dc47383bc91f31a8c2e282770bb21a743b58a0912822acc47c83b5137652b41a8868b12d526ee42e880b15f636845c8487589a60f9422d47fb895e24823b3cb8523fe2bea1a3cb55068e2e944e4827727ce2e121a3cb5504ee003c1ca81f302e611dc35182d3818e31fca78421ba0ca1c441ca84770bb251f44dd41f3973e05b410d81f316aa2e8413b89dd1b09086e007839516aa09dc0f9817308ee41944b480c718fe3e145ab81a714da276c7c941f3973e003c0b985d916aa09dc10d8a0905a6280c2ec8a0904ee1d9c1a48347073a2b9c621951501f60c8c407880d105e210c97881f317ba1c44a054767941209dc50e876685a7003c0b98b55043609dc3b587fb18aa0e6416947fb82e6003c5aa821b0ff61694506876b0bb2282443a876b141209dc50d487584ee0d241cc8acd178e5454a7c92f08ff71764504827710ea280c3fd8277143a2b9c6098ca7017e294a50ec2772292220c56e476795ce1d9c621487584ee1dac43a82d30ed609dc2ec88751412286e47c83b510ba202ca8a8ab284372d5413b8173001e0e5410d84771436323c64f84bd284d286e5aa800f02e60e5410d847704ee2e94a2f8b84843705cc00790650e2251f45aa82770bb2086c64784bd284e26ec64f421b801e05cc63f80c728fa264c5aa82770b4a132410d49bb93761dac47c8b2b06de0ed442e884117222d0407f86f691f30c741918c2684371e347cc8f851f560a3c26e82051046086c20d865d0c363dc47d7860523ea0622169c5d918722b5c1b988f901f60c8c2cc83b519322174398880b28160b4c0ab47678b3a23e2096c12d04ad1d866a187670ec2060228bc5172d0d285e48c8559193920b607f83231059284614d8312814f029c0114a0986e60dbc563474d941a0ebc1ca814f0f7654c450490650e461cbc68285f904021d3469282a12c4a069a504c39520ca1a7434987231411283634f882329b628262fc87672d0d281625e8ca29407327c8a48c8e94031d842fc434b89da0d2a4ffc6b9253527ee38480f109e927e634f868d009d27de5cf827515f527d66338c65189127ce1d5943a936f18fc3c54929925226da4f8ccbb1972315a4f2c9d10a2d27864f08c1104ea2efa4f0c26f04ce2f624dbcbbf04d62f224b6c5e126bd2406606926a91c30e042cf94f5288d225e48086e48ff70e743fd4875873621d23c3c5910b9a46a445e456b818e31fc7c24401899652121eac56b27510f364b68ba485a70b4c04d8099157d0b4e5e9809715ad003e5d18897001e10043c383d513c2272457d8ba5079a2e841388a3510ba4544405937b156620ac5c295ad16820dd49ec8b91249a23843888b2b071a04343ad829501224cfc16943cd84e2272451a885b174a21748a8914d13ca2e7c26b8375170a1704a0f874f136e2d9c25b83cc93cb09c44e48a3513bb216c8a689dc93c32bec1ba827113ca21843f9892f0b8a2784a2d49e5877627943b5894093d3165c4724897801e225c3c349e784e22bea4f2c3bd06522e82473c3290646310241cd14d174a1f5c2e08b84801f0f543c384011072003c47349e38b82566a4efc7bf2411239e4e4869b06ea239c1dd885b229a2e7c4eecba52b6a2e12007c3b313ba05b41d785c50f7a07e40a7839106da277c14e86a10bf21a3c00749df925e239c4a0837513b60ee443087f3125e277c4f0c6b1173e1b9425e8b8493bf25040a781f9075e1ef41c8836d1f06171490b9443272229ec2cb8b9093bb0ebc2e293a728b61d8435085f890731e1c1ea8401076605b441c89dd06ea2e945d08b850b820ca41e8959b2ba62d024eec83916ee053c2cd89c9146627bc2f58b410be62caa4e4c39d174920e649785c51071239e13b8b9e9073239c5cf44018f0e0f544e48b15080209aca0d88611002270c5c2883916cd10065c2941b10b610045d249c993921e1a44bcb7723322bea085c10b112d22ae08588aa8bb7042c2ed47e982161fa24edc329063a31624e4c9c916ed275e14484d91efd274e26c891c93932c542cd89bb04d629ea4ddc39b1629239e5bb827706ea166c9f68a7b0d620e5c3f14343817e1ae41a1478791ce27243c389d315661a6c4dd49bf835a374c6c0920b03d526ee9b58afa92bf4bbc09447c989221f22402d66525f91e1e1ea89d3156620144df89bb137e4dac4af936b24520f8c3668afb074e0e14467827d03f20cc400187870e16357a4afcafb04fa573c4788ba1170a2e944eb93d712bd275e5d095ef165526fe9b5962715f520164e98ab307aa26fc4ed8805137726ec4eb4805805a20124edd22907c618dc9704805962a2e845cf8b67170a09bc05f880493af2e849ea8b90937f26fc063802d01922c54a0e8b84937f270c4eb8d51101e20044df49d7812e275a4dfcb15173e2d9c13789be92bf257c5a049d9870a0a2cb03415d870a05724ebca3115f5274e55995cb16ed272e07d80fd1879260e0f882670419221e6859630900b133440245d7999a260c44383410bad0d0e264826f24221b941a1834122ad2726473816c9387168c269891c937f01ecac149bb89a6252a402c07b0c92) (ReplayFast.packedGroup 6 0x184c11449999ece08cc2e5897709be0324063912713323eaa544d0cd2c7626049928faa950f48f4aec4a8593be276a53ec5832c960db24ccc963133202fc53e408f8046029c0474999963e2c745838b1913322c3a53fc97714ea09bc94590cb14fb1adc5c74a75971225445d94a43963e2c74521887b162129ce5cd83db172929c605f8b8a94d30a4c07d8c1694cb110c21b8eaa8fef0cec3fb4a2b8e8628aa531c4e91f8d297e5a880bf1615296e22c803d08c1295e2e3946294ab1cdc33187b294a718f43188460949721c45324a49820e56823f7c7410fdd291e274853500de4aca515c7690f5219b45154a45873a0e645a54a4396f62c3c29e8b80947b1c5c8b94a37a28e506a519c26b1a3d179633d85e4945f1ac4ae04a2daa0e3514ad148bb964e2cd445d8b068a9f2e2c5db88bb16350efe1df854f0b9928ae27485c70ed2344c53291650a691fee3b687fa94530e4c2b884ef0bb61f32513c74b0f5128968668f8501aa3a72510c55116c9287e1f6845e943b054466847e78aa22e52052c7e7014a008a4c2c7bd03f2261250dc7730f7a286c150950910e1286e2ee85e10bbe0a849204a0380ce471a267cf291d7203347d444cb899e132c6f249f78cfe597249fca03127e27dc625454fa28a153c5c14347868e2e5a0f4c1e9272e117a50bc27704d62c62506d3a30fc5282613b826b1839280e49f8a02940b0494091802294070ca41918c2a93ef0c9c61249e78b661db441149e18722053c1b6950903f21b624eec571236926662dd8998927f0c8449f483984221eb49b78839092d276e350868f009d1f9e3f3802288d711ac0bd49c983f209ec11449898bfe31da4c0c98101ae033c7954981a92243324bbc4cf0976131c649496b8812198422c4955817e3eaa4a9cebb027e3fc24a3c57109e2295a32ec65d0cce013a4a0d02d02723a9a494c4ef0a7123e681f81391d75239e3ac858a90731a6c27047ff9d763eac0668f2a8ff713a43a189650fdf0fbcb4b47e790da4dca3b3c4cb0976131c636464383f209ec3214751a39a41ec8c9474d8072069a39fc117004602840d3470f89de1c3a38ec01909e24ef235dc009022e069a321c39126f917b64a88b82814f028405345db8d3e1d222e4c29b116915ae032905e895711bc2f785e70f0511ee0fc827f04510d1e38e871716610bae205845a85a721b41b642a780d6008a085c7ef0bb5024e2e5800d02dd00b617589df05b60962006c077001a05ac085400d801a003c016826300ee54c415381a71a56024a153c00d001e00b4131807720ca1a64a49809387125834049421ba0ca06943d386c70df907ce0d881e6836b17b46a1402d80ee05ac016810b92a62e72016c00f00ee00341c4802d074e23ea070c013000e045a016c02d0ad5024e1c49607067a19bc153402d80ee0a34006c07702d6024c007807707120384b03816b017a00b400681a7036a07cc4fb80ad021507ce866848f043506d6006800f034e0384016807702d602f41c483a9294643340f981b520ca183c2d9814f0f761a3470e82190e0e013a0f9cc7f018e3eaa0dacfc504ea2f6a016c0e1001e01dc0b583892c1a571c01641339fe2050487640eb82663f8a070c0770502003c00681a702d602f41318091012631fc06380e30ffe21f45c2926316ee123c7d5400d80ee00341d3800f07120b4c1e581b502d641942d980eb017a053c3dd96071a4a0db496c81ff01c21434283897702f617242c594a903e6103448242d380ee0a04006421b973a042eb39810b113e45345d29675174107ce24184de836b01dc0068175001d03ae03b800d074e05840b5800f0b660e2425596090af6183c07c81b5292603ac345828103e61ca428689770bf2125c1ec88ad12aa1384318825903ce01f40ff817a83e7003c07c80e081d7003c2d980772c120e9c307814f07121aa436592d907b20af4075939d05de24f20dac5b3074e053c1c487bb03f2233c45a870701d607ca07cc5b30e99003603b816b001a0ea4016c0bd130203e2006cc7f018e00340169546801b0b4c00680c718fe058403b816b001e16cc1c484ab2c121a8c2bd89e1036a0384286849709c22e847c283c90cc257c20dac94725c21f7a006c00f029e01dc1c487bb183654c4006869d0d464194345821b022e0024485820306da4e7419982a9036a0c3a169c0c718fe01dc0b5809309be3eaa10dc01901d64e4a0f9c14f2bd622d2085ca170b9a163c64f40f9ace62e7c58a80171749038663a8cb1196d024e4c08a05196901de00781f30d2e05b400781f30d320e54832868516aa086c1a3871108f6279c47382d305d2186c4e48ba515f636c442d885d10c245344008ba110720dc4415809310fa2ddc5c28b2b013612d42e086bb01c250b41058479283e01dc07c8751021511ee39f89e716ee2e1457d8ba11722026ca908d84868f003c0b981f30d3224bc4948c7f018e0e544b4821b16aa0d1c473833f13123de21a3c00f02e607cc4978c7f018e0e544b485c50d0a419439f817d13261b143ee863d0c62003c0b9812b0d3224bc494892109b21be47a78f7b1f023df4210906684372d54007817303e6419434c85d9034a195c10d826312521b1c0d895f50fce1e8c321421b801e51f42ec869904360b4e4e48b77170a2bec5958b910136119c25a83230b2a11eca198db083e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e861b987a08b6f0a0c2db4839886e41d23f0c1211aa5047621b811c8f0f15645be477787362c6a3b3c39b073a2c7a3a6c39b16311a3e347866482fb0e3c0be87cc8d1f26bc3608a2a8ceb1e1c45e8567277509961cd8265146918ee04d82672ae916b61d186bf0fb212943a7941689c70dc45d3447f88fe2fd413a8bba88ff09bc1338bca87af538c39b804e833b09dc13582711781066601b9386808306740228041034d00de01b874c8143063c967819903ca018c4f580a11069066601c890d03310efe01e83fa85a749441694279814e0584a27425f8eee59220c8c6070ce902960c8869b1ece0e1405288cf04fa0e9c2e581911b0e1b6c11583b3040a05bc10b8a1505fe097c33883bf0dda09e423043bf83f255b40ea926b08f509e6035926b13920754b20425f8b96136c3b392a1219a445485282791076474a10bcd8703f206f40d7847b014e58d416e419183223d9c05288cf074e09f40fc83850b961a84b03833729aa05bc7c180ad13921a3c0008217107a290c44340ab870a09f40fc80ab0d420e9c23f8a15182618ecb1a8679009d06462e584df1ece029413e8049077e06441d381f9070a1fac12f92d906da22d400082370d4a27243088ca884bf233c19b838504fa581c1d3925104be221a0c8cf67070a02941d3827d03f206440528f670b96137c1df827d070a581c477897718590efe1c2827d0092581c0fc83a7119e0cdc53e847f142a18ec0e48c830cf21b3c3de85c709c625fcb1741798d7232fa075c0eb205902962e580a502dd040e76780d91cc902960bc8f67050e0efc34d85ad075203241c280ad06ba08a406383c112fa02ac1b085b10d46040c0cd898100fa06fc2578483014a0f5c50e45ad82f23d9c14383bf018e0e1408183cb066e02b47c182870d360e14b0386a303362604612807f00fa11340e484af014a471c278853707af16d45df822d845a0f5a271c7e114361f8a1dfc1790d363d9c14381790b9605bc2e584e1018e02b44c042199956307435f8cbe82f3172c0b788391ece0e140bc83372d2625f20bccf671072172c0b7804915a65124081817909c61a6433886fd0d2a031c25783852c0e2a441df84e90b5a086403e8453292a143c8e38bd284330e140cd955902c2086411289d503da594450c43bf992222ec1df4a91a36611340f382250335138e06385cb1ece2b4ca24883912ee137c2714a89a5225252271d0cd224e3eac11a896316aa488c5884179818e172c7b384e3070a20e4b038ad30766081426d86db0dfa26d40f081cd2b621d9c7d590cd21da42940bc903e89c73d9c1c288392c0e172c0b78ad309c62a4454481611fe2031c54885cb09c6449c86689b51f5656c481f8963026a1b7c87681e122452ffe2ab855917fd2f7e5ef853a98634334893903f1e56448c85290832732187411894d0985b58f49569636973b29c458d46d18cf218bc37586d0880f18b4203483d875220f2569c1031ece30945698b9c985718e43fd4c2581920ea433c8c24984f461c31b92bc973b2e745e348bb9142454445d840e95a7171c1d487e10d8a1dcc16e4a25874a277a4dad63f144a037c06b8e749303260456989b51f09309606493a304bd251e29d8535255213a44a34c1783f202ac0fc86a1035e17e4b1a80a4910f0e9c13e81f9070a0a848c6888705fd304e50a81af014906de0db82dc8e371c6c5cc4c118f7a35b25f9c5c72a652fae2f0918e85b33e2c85880d31d4105e611782d921f205e25efc4ef0f052f760c7890d22d92f662748bdb17b202025edc03d007214425ecc06100ca4fda5e9d2930a7522ee2a788bb28a62f265c6895117712efe5df859116392efe2e688a122a22efa5e3c5590a9d2efe58e8b0728a62c6a5d1c4ef174527b60dc85368247048c4f64ba38eee1aca5cec4c709762dca56bd2a9181a2b5a5abc19303cd2d565c780bf163d2bee55f853895cf2b0c3d94add8fda013a56bd62d024d2b4e4c08faa95971efc4ed4ac388b22b0c230410382063db2561c03d2cdd2afe9b68534832355b404092fd0322272254fc37b15952a76034805f03d52a6653a8b18921330fc0a18908952b17748014a8f82763a1253fd39d24a21eba521c15123c1282e2c589e78cf61a9241ac18f29d245b2300cc0d25f9040e7b381030b66208c4f3828b867a20d2081c1030516180417295949333114c499ce8119e11fee37e8a590db1125e05f8b8285173d9c081828b092e0ce4499835d12f9125e7b3810305160e142e586012a86031c34d87fb1be6125c040806500c20b9429d47fb8b963d9c081828b070a180434d84db2a8608cc33786950dfa296417286d924e61eaa300c33d1ecd125e2d684e909b6320c0b08511280a4552207c55116250aee9a48d94833754b40cd8e7501b23b720cdd52d01a6033c72d4109827e3f640698f4282073d9c11985cb092e1804a718339107203243fd80ad1f06042434780c702060aec052819b12ca013c20784e109962a22207c40f0cba59b429d47fb9ece125c3008233019220e438985cb192225dc26f80c7219a3eac53f8963019e290a24bcf67107226643478f830b6202b424b87fb067a1eb43d8865f0e85125e7b3838518ba1a3c2e580e1238e0cf41e5849706ba2a2c4b24839850e3d9a24bc83904221eb43d8853b0896282c24b49999ece0e14b0689989517) (ReplayFast.packedGroup 6 0x1ae45d944e198ee2e3a0bacf6714a213840ba45ed8cde1eca270c5cb02de08cc38985510bd9132e2a88b9a82eb3d9c528817514a231b42ac8bb712a22e2a0bacf6d107a172c0ba80c9018e3bec08695a3099613847d5912716aa1afc63bc6b7171120f62e387bd029e05d477d84e90eb6043473193c908d21d0441e4659a3661962197c32f2c35198ea718769135e199436083d7009e198c3d445ed8bda2e6a63ac69714e5294658389ff14e6294458e8c75154a15445898549162a28b450d4c7598ea1c4c2074c758a922c52638c549133531b61c183372b2127fe2ac8b1a84d309a44ff4c658bd25722386c70d05413166ac581e298af3a040754a4f83ca293cae249f58f0e27d262ac4190f6105e60bc8cae98971d94af24c4986ee21748a887c497a7183c949423b86f61ed411d4a65989229945e94c49886210f421f8eac98873adc2158eb09883011c1fb4c3fa9ae59ba61ec06f025130e698493030e9530de61b8141028639f261bcfe1027e3a9261ac637009d26a64d48746985b001c08848f3984618fc12d409d86fa02723eac8f30fa930462748c10984b13a453546cd88d2046228bc3af0d3a145c349835312921c8c90d45178bce1b3428b4c13863a304a48fc32322d21aea309c3ab123d0106309804098471a146a194630ade02c260fcfcd273d304e1ce90b29813226c29d4a6989d229a242bc3930d1a0ba240fc31b10ad005e2648016871f0e3c40f4bff99ea1c8c0c086570bb20cf414695f50c7e0a2a5fac37d03e2099c04e490d8b42144a41ac18f22da20d46a2890c97d3079c511d51f26851cae39581809127288c20846c58d8a224a2c9c3850b252f9667a860f071216943dd83a704fa07e44678049116a1c1c63e87eb2bd5005e00b855f27c92f4e88184391d6d288e5118bc697971fac39f45c983f20eac2e44bc78c72473412d4a9f88c618cc22d48d1a1be3c5423990ec8d03053c1c889848b671da413641b587162a7a0bec6910d3216cc3428395029e1ef41d6817d036a1a02456c60311a105f6342817d0bba22b25e1d625191204a2562cbc3158a03fc56a4bc381f603f461b48ad8d8a22b25e0c12116752efe60d800e8d770c8c1b783b48d0322b4362868105d206044ef8fff0d76080a5ddc121166d2e9e1aa83ca95c71ce43d941b58d0a1a440da46bd82421af2563c32b20a1164e2c989849397272c56380ff15c52b4e36a804c81431c440504a9f831e2722548ca43022d29f64888f6c94e729cc7b64a75870e0302539c17512231524006478798ca1d4c62546758eae2d2a263c12119ce1d4c5a543db96361afc5c5436b8be60dac48841758b9605cc0ba87870466131c5c041758f0e029433a83db098e16ec5bd8af5153605d45bf46758b960f6c1d386750f0f131c3c34a698b565282515c273145528be1908377052603fcb004195832a07b2515c37117ca0d2404e46e3808a079a363c4ef29bd19d690688fa8b1f0a0c3639556898f172c0b984c70b1e172c11986e31456026c33a85b8945702942c782332d011b8e371816e92ef08cc0b9458f8b1e3db41ed85cb02e625561c3960c8b1f163c4aa88a110fa02942c7968101364fc45104955898e25522a7c6c70a9d25562e685bb1449248e1ce8bb6923f06b4408d3711b011f4635c826910210276706809d2b1d1b8e2d986e287b70f6c3e88b0e92330f247c947d187b61f444bb85cb09be031c4aa8b728fa30f6c7b387d1014a031c5b98af5170202fc13384bb0b8e48944918f848fa30f6c4a88b7287b7131c1ed46758b1e19d22dcc55917690f6e05283db0b1e3d9c2dc891f0466246451587d1178524661ed80a50b72246445091512c0a2bb248fc3db014a16e45768559183e4efc60745b9923e0f6c2dc8f67046602945348bb9277e2c1248fc3db12a20294534489f813652f22dccf67144216e448f889f110a2f1c2e39225017e28ba534caf728a22e3245ecbb1117a2bfa515cc23117a2f0a512c559176d28862ac8b8a9437155c58649ed8aa22e0a4b3c381153d1a0e2ac855716d903ae0758ea6897f01b409344b18d0611ba1edc3db1ece12c460d8557144112c61ed89ed097e12c44b349ed87b6286c6468bff0b1e0e8c90c86bf0aae259e2ac8c788cb327b429a454f8cb21bf21edc4c714363d9c2e583db1836153c0b781a50eda467a2a7c0c70b1e172c06484df1f5615445aa896314e6488c60443db94363d9c1c4858f0b96029453485bb0b9a227c450914d10fa0f6c26f86f912ce153c9e58aed0136498cb038be892cf163c2dd85cd113e45349ef854f2796581c59e43db8b1e3d9c1c48a1b014a3db453485bb0b9a228443e889f229a419430785b3029e1eec1ed8a2b15da153c04d93cb1e5611e493181611f9a0f745f4949512ce28943a44a2b94d20e8c90c86b1051a28aa1edc0c71f56163c0648963224e0f6c5144a69818e172c5aa8fab09be1be47c28b1f146b099c58243db87b629d2515c6710df91a0e341836c94532c4435a8b1e94373d9c37185b31ed9023e436808e943313a45144a1584ea4bc248fc58f123d11fe2e18cea833b067423f49eb86f229a207cc76101f127561c59418897316e425c4967874a259a32ac3710ca91f861d087e085fb0bf46f0499b814a024a4bec449271d24e60fc893891770eac4cd488784fa53b241dc5fd1add)) (q (ReplayFast.packedGroup 6 0x1f9e02f94ce836f09ec0db87e72c8a1b9c1c8838502d91f9e13d83ab009207e4b22869505b6277c1c28d870f2e267414e89e102d906de13d87e7072206dc3f3884d104521b60b08c56909b0eac1c881f9029e277c13d9645127217e493581930c0e37d2411d6612c891f9e4808938836f1a5402481b68dcf07e437347d18a6e4d3429c479da9361b3a175c3e52b4603a48e3955505d51e5e3df87c1009d1a0e34187168e3716944114717875e4e9a341ca0128b919ae0498b2c8a932cdc5a88b5f16b20e84af643b78a922d72052c0a517350c5e1cc8317076d17362e68b290e2e2cca2e6c7190e35172e2e5907d21de1e5c89645cb8e221e4483e879d21e116ee74c90b101b63c122dcc0d51ef11646a8d84e28b1b0b6406b80df1cc915661c8886d014e08a21a3c3471769155e0498b1716f22eb44d68b86817b024c05e455184f657e22a4cb4f16a24efc578453d81262bf45bc93bf170d0ede1bd8c49076d0016049800489970c6c42644bb8d6e3ec2207d3af2cd110067b084588543049c5ef40939eda024c2e582a1099629cc2ac8557166211ac59142a18542024c2e5840f0b762cbc54d8c7115dd0a8626580930b962ccc04985cb1ece306c25d40a5972a56d45c1409381263d9c1d38387014a23ec5398549001a14f420082a106f615645a38b8b06320a4c66088a11082093c34145498802103c2ac8f67012602941c383a7132e23ec5a3453d8ab215447b38093014a0e1c1d388fb172d10067b38a7501490a867b38093014a31d41c383a711f616e2052c40f0b76029453984010f8616442a8837b0a92155c006899b0a7a30cc2e688a122a21f1c388950705422bca29ec7e715362be2200cf6709961564200853d175d10062658a731ece1524006899b0aae103c200866b18362c0c5a48b8d16de0ddc18c82930b1a570a335c55914e61a0c5a38b0106320a4c65d83770b1b23b4127440189963d9c2a4800d1336024c2c68c1b080116367b38a730a920034274899b0ab2172c0498683176a541c020872905020cc40d695f50cd6078c23484571aad14f660d8bb088031dc420044cb9ece024c4aa8efa849f568c1279506881f3d9c1c380932c1a02945124401814a24d48c59196836f07e41d589df05b607e41d589df036e3022049c0a501262c7c2dd84cb163a29cc2a88b13081e2a942a4899b162a2bb451684011619103e0498559163615445898a73081e11ac50d40939eda103c049895114e627b42ac8b8b08d6155c5b14093814a024c59a84cb177216441bd8b8f1b323302265ca730d2e103e0528a990a92266c26585bb081e14f45768a9b163914f6052853d0b222f22207c40f0b1a3d9c60d89fe8b1b103c26589511ece306c51044cb8a92266c05284cb0fa22ee2265c0a5081e3d9c60d8a24881f132c2c6840e89970294265458d8a7a25442c68b82913b25645a445af9c3a276a25cc4b91549151e138827715fd0f565dd8076814b3d9c2a38c71014a3db41c3960d07aa1564655427d83f209f41c2804915090296052854794e616bc2e38a7c897302fc55740a5913a029404984ba814b12e40528546897312e444ec2330a8f152400744b987aa16e42a38559160212e45c54547975e514c474889d19822e221eac3a91eda0e1c47d8c7518e23db41ea8a5712210f562e583d50977156459843d59eda151c91994490d6216e43da837b0ab22c6c5c58b47160212ec1ea46cb92e22c722a3c0c7001a29cc36589e5295213547d584bb0a8e303a4f2c54717391b2e53986cb0a8e29c47d584bb171525c605f8b8c8d971354a54446b8cda13544a183e50696116403280a3246a11acaef46878d0e1244ab2897087ab0a4c1cf83d4892f125c58945f78d9617dc4f287ac98b73ea428f8f9a989b018409443d5817e07c413383d52ca9302613f919293bb51ac1ad86c706a21da43328c0913ba1cbc3e64c178632316a5ffc72903011e1e1f5949e8d4f1e1c63587571899138627086a716312a3658e8959161d27d63e789f48f0f146c3c345738af615ca537c719151928f634c8bfe8e1b0e24aa145c982a21722363c7630d8d024e151809281e703cc38645ad8b8216b24aec253182d00b61d5802c8bcb257408a42178722085a2b9c5730bc922b62cb8a3c8e3b054438e46298b8218a2383c7bf0e0d00c601888ac94530d549e846a789c228a2150cb6f16e21a9c5b54201854208023a2c60f0e891f463e88b1e91e729bc1aa88f299b718f49904cd3a03214848614cd1a07a14848894ccd8d6a1b9233ac7530ce932ee9e58cb7ab862e2a65ac37f22a522f645e8b7a9963069c4798c8924d532be051816891e71b2447996868fcb227c3f28af499572e2c5da8b0109722eba653d0210a464352651cc89034d327e1be958f2cf529262768a488d1300a40c545cb8b9605cc15183d3012516de34485b6993b06c432f81ea993340fc29091148913096c12b862f0911324e86695af1f0907ce32d81f282ff13542a7817e992340fc647d52721d9007e00f90d48cd71984335804e991b06c433081ea825b0d8c09643f1ab460fc4083802297bf2f7c29b43d387060f4a63ec1ff26e50fc627483f098f317842ee878a812715240494c778bc6281c0dd82ca94a340841e4902c82eb19cc0f6409382ea024a41ec26722811f465d98b050fa22e3a270c4e10d7e) (q (ReplayFast.packedGroup 6 0x64c56e451d8ed604ac28e45318ed2199429d85390de21b0437991cd269613bc3d4804f0c2e079a28ec97b0b8a518c3b58b39063a0e640068b6916c20dd43da80c70b362c345b1826b08ce16f405f83b51ea6343428e885a835725ec0d543bb8ed62ce41cc8b6f16d625cc5b041ab8b4e247426e84f50356169c48e84af0ed62ce4586945d0d061ac41cc86a117a245ec1dd886111922daa27ac5a7123a053c3b585c50f7a1764832947d0e461374241848f0b16069c07680e109ea049c4ee41ab96d609ac2d3891d095e1dac59c831d07322dbc5b18375017e1ae40d5940e847f2dbc3908b6083ef032c0b6409f8712030203cc0bf283621843f9880110b62214419826b073625cc4d886b9097a2a5c11f86470952200c03c81f7013e52e2297ca3727bd08ee2df8b42833f4544472859716ca15944158375073607c4a1b823b01221d6c591406d8392072c3ec819f08c601b4308879689ff19ec50e449389fe00c2036c1cb0392067c230904d05ee4aa4036852f08c6174c48b91f680db0bdc0e581c9033e1184386904d0a5214bc231853109260bdc03691c702de16c40b483c502e51c369548cf68a63072c0e4819f08c20bdc03687d90386472c17b806d2392049c3f58173078a561c1b681f92c4a320a0cfc1c903961c340cf42e787ee3a4c1fa419fa39a1fa417b806d209a067c08d87d30e9e14c44ff8b39062a0b9c425880b0ba616942d08b6f1bae2d923f4c2f700da41343e9853113fe264455547d9839241340e582f700da5314320863f17561f4e09380f10a6a170c4ff47618b8e01b432c80f1024d1c368e68baa8997132c9fa8c8689971d4c3ab8c52893f22a430a813d0a0611a41fb43118622235a1e0d0b921da1b8487942e38eaa0e843db831b0526453442484cb109e1f4c1718a21156a07bca2a4319804a1b6c05e42d187062b1a159c59f06e60eec8b9885d0e22202c68d82d0850b01ac7b0420f943624043aa8950841b288405f88e883e725c41338a20830f4ccc5424025804a05ca046c08d06d9053644f893512a9052e1ca94ad0d2e0384651402591420014012411fa34227aa012c0bd0d3225c44ce866b017a1a5c012808581362792012d1c306ee0c6405e869707121eec4f6814f20ca010434281872c4a4e740128a21010a07c4133898306da20a41e083c31b5e36cc423402593da053c34b89e506ee0a4c1c487bb074e1c341b6884d03de07fc3db83a10166009401b811f105220c442788810aca4fc4474411f8e1a2134142868512b60ddc1c4820d2c1a266c3aa811f107e28bc50081f305d1047e1d087b706320a4c8a68849109e33a417185690296053408f87d90fd235ca0c3c9ed20ca1c440a7837706320a4c05e83890f76069c07b8d25056620fc4228849105e260c51083a70e1a58341b6884d133607bc3db83a10ab61d54107884f13fe33a417181870ce2047c24f8cfc8e1b05bc34890650e1a0a141d386990d2e0e243b08a570d92350c4798c2319621c0c997863125d20b1c12c86fd0e9207fc26d87e702f5308619e8c2102dd312654e926a978f2f1c9a54c43997e32e462f4c3382422cf2496c5e112591c3e3879593025120461d5881098430e1c49e49358136025c49a4ad1840a227c04b8ad0981f3bbc09c8e4c9813302409f81371c91302676f81391c8d301e33684d90c7218dc5618a12980b19e49d586d8934f2f7c4d346278c4e4bea00ac0151f6e04ec7ea4bdf911a011cb4642cb866e0b2a5ead021026e3f6a3e6c2771875176e3e687070bb52f264fe943d27ed252634e8948975b0cb46904727a04e04e4750429987160a6439382cc97572eac21f843d084a3aca5d5cc43088610b4886436786ce2dea453d49b114d1e56925879482171c040854927924e438a5d4c51f0a4241025c9cbc116ed2e1e35287410c2214525bccc0f0d6a30821b3c367180e1ae464b43678d6e1ad460241fb86ce07ea506d55508bd07f62e2835d03f207f450693a696d310449f0863904d92d0e1948753073a5a92599c4e909e2045a596c91719ea1ca427485c30b4a1eec2c5848311961dfc4fe840909b90c36198830c94bb169452e4b1797fa09ac63149f586761ec2353c9f50d4e319a255c52b0956162a58ac5d928fa045a57ec4d314f1085610a836c95df0e6418e8cec95d703cc2c54adf8692418256cc4c91bd12ad614680bd051a0a0456c8adf01962ad40b58aa5012e0324574c4e11e612ad61408adf0196169455a828d15d6174c5208ae916212bae0b58d6a95d3138425e912695bf2b3c1408b1c8d271a2c67a860f07121a4c4b2828a95b30a1c1408aec959f0a041438aed050205ac9b58aa495931774a774ab585020a3458c4a9b9fe6410c54cc13521e52a165428143028239da542ce87027e3ee22e6c5cd068d29f6140804894e704845a2490fa96e37aa3bac36500020b2a15bc04103cd02260a7877501120ada1fcc455007a0fe2049c093121d28e60498a38945b024cad24a2581263e42510c093162d1576049855c9437024c5674a0181262e4a4adc09312b527fe0498b6893db024c55a49e581262de24cec0931685266e0498ba892e3024c57e495581262f524a8c09315d524d60498ad89223024c564490181262ba2268c09309a123b60498ade91d3024c5c348a181262eaa426c0931759208e037806108b9) (ReplayFast.packedGroup 6 0x1f0c59c89ff054620344218809109211c44f587110e322db40d480030546056c2d081f7047e170cb468bdf134e04442ef871c847f2dc44cb800e83ef0f8c49782330e9e003c35e8b0c83570264b0741a1ac5e593a0cfc0791699056e03c8b4d02d627fa071c4e92d15028691e913c81270e6c13292eb04d101e60498b71262a028407186db2a7e01e41dd953f035601e65b681550142056c1cd80e304ee0ca41de885d22a208fc0d08b6f033e4e44591854d1146158403c8b62833f038c5b7819f15e50286a9f85c501c6028413b86db0766248425781f716da4c544c79065075a183c62383bd10c21fcc37286b10fba09cc14790b9067e29b4410848f054a589464488732abd09ce3468871048f153403b41f7aa7e038c36d84f503ed056e0508b0c81c754fc071815b12f62daa0d0cb6f115a2d920adcb6b048e2db40ad8aab065202845868b61073609ac0d08b6f0b363a6c6c28cf316ca2184591875b10020244aba8b6283430284586826b0d322bcc1b881f101360684271415b84e62ce41238b6d01422d84a8a880f102621fc475815b129a30045fd917517c6185c9fc8bbc82b7024ca9f815b0d3205c4645415baa2a203c40080990142024c1598c032cb2056a159c24716da0284a9f83b30b8a0eb449087e3071e1bb45978b1717fa2f3c192873284e70dcc1cc824716da0c7c139826b076a2174405951516c109ce1238b6d063e0e640508bf117f1091e98a80e32a7e06ac0718b6b2a7e1b142d3876b0b8a174c28e819320cd056eaba8c7a8143024c5b8815b2a7e24bc5b5827306e2091c5b7919926d62d8455580a1035621745b69151069e35849268b2316ca1c444ba82918a9a2d9a123c15b2a7e24bc5b58273075e17144c7838f0fc62aac5b18b230d6228ac25e8b610a2e2db419289bb0779056e579953f01c624bc1d7885302b62aac34082912a7e2dac5b7827706ea028442e884122a225645b081ab1f0602b45b680f7065235845b2875b2849056ea9f80e3075e214c49781f916d62dbc13b95cb16c2056c1c5827b0b5e01248fd415b96de167ca668b2281c7024c5b840a1aa7e2bbc1de8b3906521dac5b640938142024c1ce8af316c656ac3c740a18142024c243839d2a7e0ecc5b58af323321e3c5b0885b229a038c59c8dc70a4a01da071c39d16c61704050809315e61e3c42d914d0fae1ac42978b0d090e2dac3a783ab01c60a0c0d6943b06c607fc8bb831281c7121ca3d8b6a8143038c5b7409381c62dbc24380930d362daa049c15b1556053c001839d048e024c59c8855052a0cb45d69247021a1c44050917304d62c32050c5970b3631ba049c24702b62aac24389ef063a216c8a68dc701262dac5b08b6d0512166c337833b01422452123c5991645056e2cc86631672091c5b682b30d36056c144833b07a10ace3318b39048e2db42cc8487073a2cbc159833b04c60f466918834848f167c1ba839d2a7e0ecc18f83d10f42091c74d95a70b7e1c4407b80772d1a31ca331c6630b32185c34d815b82b630ba331c599090e2cbc30bc32d0e4916660718b6f090e2dac1ce869b16c2166c47e40e381c60dc42438b6b0d322bca071c48716d654fc34c86630b322d8c1ce8b6d06520ee443088012b4e278c59c86b10f9e2d845798617096a026c138952f01c5198e34b8b6b090f121c36886a30cc62bca368cb6f06ea58e45b14487873a121c13b823e890f54fc2cc8b6d073a0ca413b83bd10b64534a008b6281270a8c049839d06523a6c2d3838d029e000c1d980770b862d9408684e9090d132e3c684cb02561e1483390488d831b04897879322651b063cc879122611a160208a2685c30b84849467d8f5a2a1c3d846578992341a0adc3731a92202c42e839d11061e3c519859d02b62ce46968b2f17c62f1434c81b68b3316641ce865706de0c8c1dc885b229a56d45b1459980822daa0a5c5d911a604545b28aab0296195c5a683790b3233d40658711023e150c59c8b71197a098c19980cb00822dac5b08b67161a2b643b886b700ea30dc36887b08297052c5f28b4c8ccb010427a46638caa2d8a32bc5d9164518fe0b588d28ae319f467a440f8ae25a6210dc5c31379069674a85231d0501063e186db0cae009451e8040829702d42b28ee8808305b40a587c30db6195c01286990bb21a5c8328041034a51f40b586850e461e9c362840f0b1e06c431f8283043518fe26c86f917d1103e1ca814f0f76103a0a5c7c30db6195c01286990bb2052c3319065034a1be437a87b10c7e57d2331c16d0f861b6c32b8a3d0049052e3e186db0cae00940a58697147a19bc50782830f661cc40b686850f861b6c32b80250d3217643dd814f072a41944988723081f0ec433181a7182a080c2074663ac4a307a32bc6910d0a0aa433181a50cae0cd43d846638cc628f40b6466382e60a3465e46479da61484763414b8f861b6c0a580250dde32f40b942b7987e527a0a5c6ef0d221bac34c814b1a5e1c8c4b08a3d0bb20adc0b6414b82960e541c4816c8297191c34b86990bb20a9451e816d02961464b4746478d2e34bc3988723180e060230bcb63161a2d845b8804b15e515965688abc8a6313746bc451d92f61b142e2876b0b4e069448e81930a3a2dba0c9d4630f7a1da433286630a621bc436086f30ec24aa43d4871d2492049c0f3806f28e2)))) (q (q (ReplayFast.packedGroup 6 0x1227cc5d9000913d61b7891e89c70ebc4ae412d902a04b2265c797139d12c63cb87f8895b4214b2182a68953182c620449f802630b2243c90b0e8d11f65df807688bb16842e1823d09d25a3431e851123ae001c24f43b580ee032c0074233abc23d3a0c9c769076a25dc2d9946d0466064c4bd89c308ba4c2498184f50e9653943d4419392ee08cc2d3946b06a20d6ca3685b30ed6171c0c9847d295a41944ee84f50fb61b1c397856d132653942788a0c832725dc2e382330b4e174c3b589af13a6064a23ec97728da16cc1da876908fa01e433987a908ba30e223ec9770b8e08cc2d385d308361372231c4dd054d08ce119816c88bb25dca35835f28da16cc2e387690d1e16844fe84e92606229a218c43100f10ffe256856709510ed61da800487a310549b6829185221c9a1ddd2b309d22afa1dad46d0b661da4a7289f4875b154c03c438f8ec624a2171c1010abe15a43e382e311bd0e2e290851f203d0dce80b8523218d0c9e0fc8385074e0db2192d0330a46445a16cc4b10b150ab61568c5505661eca156c06101d2049c78983352c35090e074867304860cf40b595cd15c63d2a121c243055a0ace22f81f709a63472156c0e9083201bc3d88333024d090e3d98333067205ac08a89a90b42309203dc07b00f106ee5f6807880e3532c19f401b8c8201c400d41878b1a0b642dc8e9881d7473422281bd0c8219440dd81c10486061c07593330b1a0ab448440eb830e090c04891cd088a06f4320865103761c9c15980eb1d310ace06f81392029061e12191cd088a06f43208651037607040c382910282050c1568e7a830f090c8e68445037a190432881bb0382061c0a0813b02860c9415682b301ae397a156c16125960ab41f292cf0169061e0c38243a39a11140de86410ca206ec641825f064e0a4415980dd01be190432891cd088a06f40dd825f058a03dc1218c82864f4aec477425f84be16ea162c909058a097e12f9576858b0b1406f80d91dc90b160a08e7b01ba391a121c13b0589061e8e681bd0c821944121813b030d03ae8e68445037a1864320865103761634726837307ca4ccc075832709f10dce956933301d50b168e686410ca201c41b98e47058a39221b9c243266639da121c0830c32090c27c83e5064f063c958416782ce02d2192ce791cf6035c72e431b9e7e04dc7a8417996f21adc0bc42cd8e524f72159c143151d0a460a18290854f29942318078823f167408f41598b3a11f40ac429182763a22139c00123da4e142408e6284d34bb4990825684cb0ffc03c425f81be036478741f788c22eac03c41d380de3d820d4c27110c9067e22e8c1900f1056e6b2807882af4e545f9414b81160a9a080c3a10fa901e603c819e813f1ecc0e982cc80f3027c5b7815b155601e46a88091229603dcaeb8b2326d62bcc19b828717b9027e03c815b1556027c59188af16ca03f46d08af30d4655a45b0409f80f2056c555837924b203ec2ce815716c21a8c04b8af280f301e459189ff013e169483988af16da15545b2409f93fe06a41f192290c6e040403c8b23013e245c3b98c6d09d213743f785f925c1027e04f814a83532dc440988eb02b62aac5b7915b0e22000c4ff81010b4201e459181a90b86245c274888d17b20f4c19b823f161a243c57994510b1612045b041a980f22dbc591809f16da20248a689ff16ce132caa58acf140d040604f8b6d02b62aac5b793d516c9027e03c8b23013e2dbc080833903522dac1e98b0d03ee2bcc11fc287031e591a0fbc15b15560e04407882f012e50da0d4c3390bd9040639c823e813f003c0d4833902022ce43b88a07013e1ec20d4c0791645040611989ff101222145b881010a4a27045b08b0d05622d8a04fc1c70bc501e60fb81a900f2027c40988eb101221248a6815b15562dbc5b58b6704be2dc43f09477114a2ce45868af30666233a12fc1a913fe01e45b3854316ca202442483e324521dac3a78b390d7a2c3419e85f683ef06a403c8c1b047e2d9a0d4c07902970a445b6407982b62aac406884300f22ce40a58b6d13d627fc388871919ea2dba0a5c23300f22ce404f8101901245345b58b712b862d8a03cc9ff0b86027c15181a906661dc43d687b10c1201e42d181010b02161427486932cbd01e619983a50546056c55580fb00f20ccc3b887b102b6071c0e69607070a159405a814b022a07dc770414ba39a27f203cc7710f621eb4304825f00f2137448b407982b601e40a5874a83530a8c0ad81a9022a27fc31f8b6d064e0cc47f141a996da27fc27489170b4248cc2e1809f102623ac0ad8aab09ba2dac5b88b6322ea1ad45b78cf507121a7459687290ada38e2080c3330ee22bec3d8409f8352027c080880f10fe09945b6815d06662bcc5b193f90d0e2d82132c15b1556577404f41a98352027c3e1800f047f150c5b241a9820206a4199877128dd07de0a18e468353056c555809f102623ac8ba8b6c813f040404f8b6e820306a4080804116dd04060d48b390526056c55583790546203442189ff16da0c6c08081f70c7e15c464041f796da06a459c89ff05462034421815b155616840fb89eb0a9a1c4467a8c850b862234274968d17be269c3058a6b0a6e04442ef86c102621c720fbc69716dd06a60d487c3167227fc4048b61109214944bd800f0fc22dc20d4c15b1556) (q (ReplayFast.packedGroup 6 0xf41fb85dd26950e062078d90834305840d042df8c3a20ea133c757188508be13382df046a08bc80842df9e9a08c47ac4267a01a406c11c8f4e849b236c290892683e307240e581f683df13646bc418398ae3474153415d921659944af4149824230cc05f8b08823f034406d8e6081f30f2462b40bb8f661ec42d986fc813b27040ae87f6802f356cac486790b66565200aca01014a2d4c05d8b95002e2e640b58ab1013a2be41438015172e57bc5948337031e20d43af869b022502ee00b8b99140202945a9816b1562027457c8287002a2e5caf78b29066e185c4438b3f16260c8413790b8802f28040528b5302d62ac404e8af901961a643518be517362e5400b8b74813b02745cc80bb03e2099c0528b53140205ac558859f012e327a04ec0bb03e2099c0528b531402032c5cd816b15620df404b809d1306327c5ba88290abe1a5c8a69265172902ee00a80a516a628045898ab5074e02ec5cc85a50712032c67a960717361c4430783d302d62cfc024874916522ac41d0829313d6158c38340bb814a2d4c589801514021f0c0b583d315621734a7d4015814a2d4c500833d01762e6c0b583e314622be416a80f916262ad449783d3172a045413a801481f302945a98a0101762e6c0b58ab101962e645188af90b8a0b7c59f92290d6208ac133839f092e50e205dc0bb172a1edc0528b53067a280407c8b99071213e4b068b2916260e8c35b826f02d62ac40a48379023e2be404b943703e220a44238c9f167e157c1d28182823f13e45948a01014a2d4c67a8711050e1a8c65e8b75023e2cfa07cc0a516a628042e380bb172a1f3c0528b53067a4dac57c88cf162603240638497097502ee0528b5300822e64500816b156202ec5ba9567101e21fc0d58b82817701045cc8a01014a2d4c0b58ab10702167c146866f067a135c292869b0dfa2e4457c86b126f62024409914d11d6351c3e48b3e814b28040528b9701762e54020866f17320dd407c8b7503de14945c8824d1736068c609945910ba2cfc3a79151066a1eac14cc711249909360528b9701762e5450080f916ea14945c884d7125e270c5c18567018e125c13284b71f3503e60528b9701762e540208b9901f2466457c40f9814a2e5c05d8b9500822e642cd8289049a03e45cd424d814a2e5c05d8b9500822e641ce88fd14f62ca4135833b29fe063c58981b1053103e605d8b95014a2e5c500892f0ed6064c58980c7092e2cfc0958b9104d604847a740bb84ee02ec12680a50baa2e5a05dc0f9099a01ec13b80a5172e28045ba839b0b4a13e4594836f06462b64558839509c62e6c1ce86bb0f9a218405d88010fe6039c372809101361adc0b48af91626038428c827b0335138e0528b970cca280207cc3b309c62dd41cd816d014a2e5c27c8b2906de28042648277170658e42338b9b0ed6064c07c8b3f17222c4c24b8a610b7a222cafe439b96ea2e644b9919907320e6c57c8b3f036e2c4a271ca0104ee270c126cb9b073a4f9c5c140a5865200b45ca8277077a216c8a6824d01490d8e26684e30be909360168b9504ee0ca41de88610fe621748a8880b140209345ba84c92a2a25645588b99072a11dc58986e50d722e0a126ca010b8a00b45ca827706520ef4430880106c602ec5c180c7097a516c54b824d00f6134c8664363940217140168b9504ee0ca41de88610fe62e0c25e836328b61ac43724363805a2e545c184bd04ee0ca41de88610fe628045898497226e3eac26984e2805b28040168b9b0b222184400836312f62dd22c8ca01005a2e6c4978b1304d636121b1ca01005a2e6c4978b1304d628045c18497018e12d4a09863b00f6275c57c402d805a0a0c1b1402d805a16445ba4363805a2dd434b8b9906ea07bc6c2885b229a36fc5c883291706278cad685c10d622cfca0f83ab035a51ec4f9874f2a3e0d8c0ff8a050625164634b85d9173107be138869b15f100b6238802d04e209ac57c8b130d3206dc5cc8b3f06ea0c7c5c1402d873a00b43908b98805b361442e882b073a0ca45f88ab1029e11c43dd8699072a2be404d86910b2256cc58981ef05063c3485c816119125894016812717a91766589852f1705175650081931386152c5c840178132005c58945c782d62ac214cc29905b916ee2598ccc830745344198183109d16e626992348b671c0c61a413d8c6e04f22d7cfbb0a423fa22d5cf1d0a423bca2ccc5231de116362d08cfa8b133bb42908f0688bb170c22e93f68b0b42fc20f90c48ae710ac85d441b8836192a2b8c41b0c9d0f8620d83e087bf106c1ef455d88361572202c41b0809100e20d840289a3106c2ea44398836134203cc43900f110ee21d8078886f10dc03c44c3898601e225bc4b700f1156e2ad8078899b133403c4435886a01e2219c43300f110fe21f80788a97152c03c442d885a01e2215c42b00f110a62148078884f109c03c4425884a01e2211c42300f110862108078883f107c03c441d883a01e2221c44300f111062208078887b10f403c44e38c9201e21b4c27b09c50c965d4832484d3475413441a986e206a2188c62306210c7e18f95a683f70da40fd427d874e09f2096c35b025908fe19b823e8ad3170c5e442cb87060b2a2b3c19316d115962c48572859b16ac166455380aa189a295c52b13f514761ac877487f3182c1fc451794ba) (ReplayFast.packedGroup 6 0x4060bb860302164d6205ec7652c91011630882a6804b001c9bb400582de04940f98101000a02f40b9828d0db600943e1866b133a266c38c81230d920f64a248bd302de28b40958045041a3a340428a230e91048e0f98122841b05cc05e828d02021b2437e944911d20e1c0228a25025655e40f08671096e3a220f9c173184204060b980bd02020a3417f4101820207ca092c0bd14ea05ca080c0bd02e60a3433180bd024a05cc14683850d365834337833d2c9a04043fd86fd0c6e1ec2092c0bd0d3605cc05e94d50246164c08080c7041a23a448989e482472674002866b1336213405e86db004a0b8c0b94109a7ce2b7c2c241038242339c2a08b3e808b05ac3328045020604ac084812302c20c62091c16b09be01ea084c045020604ac09c816b00f6137c25d8075188a0364779410382860cc4022807b00ea022c08481250206097c091915d010a16c40db86aa824b0cc4084804500ea058448480d317de04fc79f4123808a0e1c081854502d1042609c807514a221b406c8c0e8153061c624825e80d301ac8ed404582d60014332807b0212087403a808b066201a405481232576078c0f580450c19048e198866500f601d43ba8125024649fc3c481ad2bfd048e16280850d5502a603a821d021201ec0b58665000a01a404581b7018d01a61988069018e323413e40698b620e1c19884d5024605a405180a900d2519c54e44d589aa0114ae244d586624aec0f1410982d601ec05e828d010a0422081c143020508760b58665043a13523bac07b0cca0c6426fc08501791356080810911de0c640b084bb1b36036409c8ef28977036c06f84ba863301d4b1b80df2abd08760b580bd043a1fac0b5800500ea0e1c18c807b0ce216c40fb82a700d60f949018cae843b05ac3328109043a0c6626a807a843b05ac05e410380ea55ac0698102821301d464181610212035406f813f1e79040608084de81170e1c3e1816b017a030418c40838116020c8d8405580aa08723b9c28d02d90efe30883be8ed309ecaab476189e2364210cc15302a2008a0bcc17904311d7e5ce8fb28bb317642218079220d1a3e3478e1b0886335a347c43f087a33622dbc68f0b6d06060c0894909b9027e19983830e720a5404f8a068c6b150c00a432f8c6a071c1974757867a17b219cc28d0672295400b4755a06a148c88f4751a1ca1d440a18eb48ea343940a0813b1fd64d1481a40bb94b202ea1e7c607079d1d269e8825b06aa0724aa14733a1e6437c21090e48e6307e43a882568847439421190de8e5f2a0c355472b895e021403d8c3a832f4bf40cb438b8a0e4e3216cc08d05b10dce1c583728e53039496882b08e4f120402392972bf5139e01988b310d6205c27383e08e4b17f440d881710de22cc92184c90ae11c36606962f02510ad61ab835506a2079c15a81ea8e0f156c5ce46f983be432420f90c08bc7178c216807922011bce856841f215d1bc610b893c880f017420345b78b6e3aac21690fc8dd3152c00746d198824a5c363c5dd0d7b03fc00891d68d73165c4d042af9fd20abc888469d8d721a7421a84331d451ae686c8ea10876439a34ece9f0882436a349cbb928422ed2259c4b314ee233437446678bba199c3c3468f8d1e10742148eae8d1f3ad421a9100811b02342c5426784ce27c207fc5df07de11ba07ec0fd01fe2a9a343c687220a10fc7574687886201e475d46358ee218d2211c4231d4d0dee04294c685c71d5438c837b05c5199614680bc8ca319e42d9453d8b3e10b429e45b79d76108c88a45a989a60f941a58459054e019403f80a3004648d40458c7c8b0b09d49d0457383f20eac42a8a908aaf120494b453d9d6a110c88c450b870a317226dc585086e15ca10bc35125fd083e8108521219105362d4892a8203136c042c4d902e60a34107877b09b2040426a8085016a0a340a68f0c841f136426a853d0203136426a86db05120124328850b074e1a642c985b7129e06dc01281010dda085a080d1c3041e23b450d890112a2244438c85c106f60402285c4d9010a0a2417fc20d2a3908be2fe802f07c1021626c816f010a142c328408589b2267426c80050cd61a1c26c86db004a1354257868f045e27944b88467010a30a2117c4d909aa1bb433286510d0e0e1c1318217018e08342ab83a928920bfc5108a25025608ba2abc4d90cca1bb410b84d50aad0bfe36d802504c623ec510899b13ca166c40f884d2af251243ef8a2502564cbc7ad4217870e0e9c17f821712791a3e26c88e88d0f1a1c26c80050cd51a1e388865109b21b6c01287191ab2266a332c4d902dd198e3bd816e8a7b1b6c29e80248ca313640b9464f81e25552325c3ab03f255b2324c5c32d0919062d08a892d1918fe31380d70c773344291851f2061189e31385230a3e3d4a313cf9f0a423d7230cc8ef18ad185e99486f104b50f5e020892f1ab619b4ac4854f0d864d449a483d70e8644f2304cf9b0a423d522f1ceaf083e3ad22eccebd086e3aba2eac5d51f4610947ce45d5887a10ac7cd45c78b8e3e5421b8f9c8b8f107c2158f968b3f3af42158eb48b233b4421b8ed68acf159c78f841f1e31159e21584371e2d145e39585168ac71c2c3c044e394122fdc1378c688297168427493f70296162a133cc4304ce1d4c63044bb82723bb21d1c2c701c10e7e2e18e628737))) (q (ReplayFast.packedGroup 6 0x26142e28069035a0da47c19443242d01a60db812500d20cfc0bd8933000a075c0db812500d20cfc0bd82e30c0e190c0b581e3089603b4228812b250a170c5998535252622320f1c005036e0494034833f02f6169c07685d30b8604aa0ebc1b7024a01a419f817b127e075c753843f21d9075e002812502f601a40db893f067e075c13d81e3029e03b409593e90b8609cc21141d7836e05ec0928069067e24ca034c17b03ae24cc00281b704b24aa494282290b86471c5238b3300d2075c2d3814f13a22594a4d827b04b509660eb817b01db25040a1935c80d3001411485c303ae05ec0db839103f2053c30c8a03071e4ebc12c836d049201a407684e90bc901a600285c30b4e053c6c880690b1509660bd81d70aa2000a114c12500ee075c0bd85510a95075e002817b0722075cb478f8304b2099c11442ff85fe557474842ff827e04e47df422984f608a2133c6730cde137212cc25923461a1a12cc0051f060e44b47827b03f237dc3398229844a079a0ebc12504f60e440fc825925e608a40eb817b054e07dc13d81f90722049497982290002190c0db814f04ce280c3f58117103a05cc66d87a884cf09ec6414259800a096433984d909a6099a169c7e724d5099e002817b04f6079c0008b570c8605ac09283910b4e053c97985cf0dce2a54352825b0cf61fac2c5811716661414990815a84b304940db827b0c8605ec1c881f925e608a40008d7103ae056c12c84dd043a2ccc4494259800a173c533889311de265412acb330a7109362138c9082f709ec0bd419980ca3d820bdc00504b206640db817b02d604941c881f9049a272405692f32b02095c1ad83af2cc2299c20780f5014e01f4106424d84b2190c0928199036e07e40ea81d9049a4d0c8428254849b07640ea800104b2190c092819900ee06dc0bd839103f2053c03e8f61049a095612b83af04d21ec49a49524849b07e412a87eb06da0b4c53f824c84b300143218125033201dc0db817b02d60e440fc825b04b2017c9a195810186476c1b08d292d1e08a45458c150b7207540ec82670b9e1bf43528a950bde4c843c59351049b24fc1264267800a560402f80c3182a4d0c8ed85b90b4e053c94b858b0a0e099c22c84d9152a4d44134c93f0599099e02f80770ad646e466d861b152a1ebc2e586db127e339c81490231dde414c8134199800a06dc0bd85a70b86066401c8b330a6e15ac2e9419984f600141c8968f2b023e0c0db817b03f2095c1ad827900ca01f4002838114ce13720bdc005072207e4095864f2aaa09ec2e180e90fd65a3c12d825706c225fa0b5c005036e0e442d3814f0f761a8c134816b04ce170c13d817b0c9e5554030858b01d25a3c935939504b505ee00286a304ce05ec0cc831882f7001401b807d05fe5a6c224840902f50bfe00285c30f76169c17f431994323642133c005024a0cfc49f839108ee1a6403b827b030f1e140958187205642dc5dd827714e5061e09586a704ce131c13b901482d700140b581b7024a09a419f893f0d460e4423b87bb0b4e053c16685c3030e190c13d81e306320c944fe84e90c62255a192c00507224a14112968e863300142e1876118ae4fdc08b42cd80ee04ac3c2824c830f00142e187bb0b4e053c0ad899313fa5a6c255801111e905ae0db812504d20cfc34c816b25ca0b8a0b5c1b7024a09a419f816b0c660b8a0b5c16b036e049413486a3059a190c13d844b067e24fc0bd8cc5030d05ee00287bb0b4e170c205817b05ff1a3438e873e859b06dc0928269067e0b8a0bdc0050b861eec2d3814f0d3e13a416694950b16013c236817a85c709ec0f5416b836e0494134833f127e1a8c34c82e305fe06440b542ff85c60cfc49f86990c6605aa171c9931be64cda134c26905fe066417142ff800a1c6c31c947d081a190c5e5876885c70014134871b0d4651f44c986990c66118a134c0050e36179c351947d1326169ca6d8699036e0494134815b0c621974159853102550ace29d820c84d30014159871b04d21da2159c03728fa017c5e54269800a169c1c88125036e1a8ca3e8993006e09a438d865f04f6179c30d878d0d321eec10288630f6213740ea807d13921cfc93582b30b861c72159c07702560dcc1928ce50c4e17fcaa088b31162205c36a81890f72426c291900e84d3001438d865f281635e4561820d8a9601da0dbc00503f20eac0db86a3041a51f438d899304d200dca8f82610c5e18e40ad4269800a08340db871b0d4651f44c985c907560e440fc8b150e7e5a3c110825923aa192c317815a841b00140db85c90756053c0fc88b50722277c2d396450c8624e434f820d0bb600142e486431272591435189f704f60e4423b86990f76053c0fc83ab13be05cc1348fc9061e0bfc1598391029e0b8a17fc62f13f10b8e002805f0f760b8c2e794090a06056a159c0050d320e440538559034e075c0ea82e309ba0acca0442e3833e118499b420d800a019c9d6873f113615a20dbc20d1f0606da0adc45f02b50b1629181371cfd09f601a933a84bf495caa0421d800a169c0a784831a810836002814f03f20eac1c889df036e5914321893904f61a6c05686a10bf208a466a91cf000218bc2b985a9144614f20f9c875000905ce00285c3029505be816852121c905ae26e869c824b05ac00241238e725412085c6dd21a1) (q (ReplayFast.packedGroup 6 0x48455945c5951a2c2a2e1c2370a4b47740eb40258a4a00948f1452587ea104c00184e9046e08a4347858b0d8e0fdc62080070a490fd690a83f3085e0fd42ee8bcd03ed16e611b822917b111de007800d0d462012054c21108ee02a22d3cfe3026e40b22d2c5a7087a16922d3c5a7084a10c487f45a78b4e440a2d8c437223116a621591068b4f107c88645a5885610dc87e45a396a212f45ac452584521494347800911cd168664a8cad2b962b822c9c17b02a645e2071c23701c5163655c8b7d11c22e2a2c1cab91a4e2ed22c0c3fd059915ce30791ae8ad313a42834473a18211cc7864559846e50a2071c22901c5154676d8fa701b639c21edc3db02eb10940ba43dba1b2107c870408387b62eda002c083000915163b0800486730ce40024541ad3600121c0c381000914de2d4800483df07bc0024017802e001229acd91000914c62dc80048a4b163400245079e7200121cfc39f0009141632480048297052c00243d787ae001227fc6410009006e00d80048487090c002445d88ba0012279c52500090ab6156800489e346b400244ef921a001226fc96f00090ed61da8004881f103c00244d997be0012173c2e70009135e2b4800489ab269c002421b84360012269d327000912ee58a800489572cb4002448595fa00120fec1fd000911fe4c7800488f729e400244778d060012231c71b0009117e36280048847214c002441797ca0012206c9d3000909b6136800487c725a400243d988ee00121e7c91d000908f611e800486d3251400243259042001218cc92f00090b96605800485c71dac00242dd87c60012166c9fd00090ace5208004853f22340024279ad1a0012139ccf5000909a68fc800484cf5a3c002425d9b6e00120b8c17100090966962800484ab49ec00240cb81960012128d229000908de2e180048453168400242118b8a00120f8c4d70009078e269800483af174c00241c18ba200120dbc5cf000906c62d38004830f1694002417b8b4600120bac43121ad05ae99092ed04b503ae48b800481530ebc1e740a19b3a0012036cb0526d62ee2034c25704ba462c41b4001800a01a40d781ad000201b4050892f05ca55ec05491c709de06c4b08827b0c8636440b58559022e03ac446416b800a01a40d6800100da028449782e52af61efc2f785c30d36169c38e40a9800a1efc2f785c30d360e442d3968f0e3a029a050c06d00021a6c03481af035a190c05080a903620b72054c00507225a3c05385c30b4e17bc3df871c814300142e191c704a901b60028001125e01a40d8827b035a04941c8806d08f607040de81bf26a224fc13480a9010a412a036c069000206bc09280a7035a04ac0d882dd09e60a7c97980f48003001403481b1035a0e442d3814f00da000405081750f1631e42f7816b0962272400d85cf038206fc0fb416b800a01a40d881ad000201b405081750f1617bc63c816b0e36105a0bac0050722169c0a787bd0b8a2bac4c240a1857e0282079d2f318ad028600285870b0201a40d8816b0e3609ec1c881f913922a2c0e081bf0cf61a94242821d054d0006002806d00d206c40b5871b035e09ec321839103f2064c3b180a1000203cc0ba8a8b13b6279a0bac64300d206bc036816b0326028400082bf01e500060d881af072200043cb89c91596184411b836504f214cc0ad40f3800a170c1c885a7029e162c50e8b33014e5a3a050c0050b8606c40d7827b0c860e440fc85a7029e06fc4e4855909e2473c15f96831a1501b60028069036205ac38d81af04f606b432185a7029e03cc2e180a100da07240e681bf0f5e156430784f10f2e282a050c0050b86169c0a78f831596471c59982110b1501b60b580f300da13740028069035e169c339817502f6029c0508105292905ee1c889c9037a1ec2050c0050ce6170c03481b10e36169c0a787a9057e02820bac0050b8601a40d68391088a27f48df894680db00140b5827b00d204941c8817b0ce6468c0fb80eb139205d497991bf00da11fa0bdc00502d6170c2d3806903621c6c0d7827b0c860e440fc8df700060a9c0e086070ab213fc35240f3800a03cc03481ad025605ac38b81b1035e04949a88673246e0aca079c00501e601a40b581b10e360e442d3814f039206f40e589c9015a05ec0f882a700365a2c8df417b82f646fc976815a82f7001405685a7029e173cb4540f3800a01a40d6816b03621c6c0d78643072207e40a785810b0603cc1b68251011e13b4279817b039644f43d4417b800a16042bc85a7029e19f20b5c069035e09ec0d68643024a0e440fc814f127e0cfc0b581b7030e16042c1836d04a2023c278817a830f0014034816b035a0494321827b035e061cabd87bf0f0a170c2f785a703ae14dc8e381271f061c720ebc00502d601a40d687850b86049419f86430b4e14cc2e9856b01d9061e002833f127e061c09591c70b8614d40eb856b1265075e4e28004830f061c00241b7800a05ac03481ad024a0cfc49f81b1035e09ec1c881f906b60d9407982fd036e290ca2185e5047a4bb416641b7800a09ec1c8968f014e0a7c3c1818782f6170c29c417b830e01da0b5c00500d206b41c8814f130a03cc0b5968f28ba00142e287bd12fd05ae002816b029e0e444c283af0b8a11dc3de8069035e09ec0d681f91486510c05386e7242d05ae002814f0722) (ReplayFast.packedGroup 6 0x1bb4188808503e201ec118831304a205b2189cb8101322aea118c0851c8a3b641448ecd04623b2c0e691cd1dae3b4ca5784211da10c460f887e5016a1bb40b6828d04a228d4766408b818e07c4257869901161f9405a86ed06220b145c08b55163e2aec582859d10790c4657b8aaf16e62fd458842c5858a0c445878aed1c4e06aa188c6bf017e3b62162caa3154a012c5564025854e00940fb42b7846e003a157c5e9124a0e3a150d6430bc509fe11b82a084ab01fc371423399ce2e8207ec0850422075c07e91dc83531e647fc40fd98da0494108836901fa08441b48125022a005c06582dd0ae617347fc418d863a0ca45a341838ffe034406a8e5a802f021433680170422064c22f840d09a60156a6b91f7293d005e02a8183051a0cccac4860f002d060e02a818d03060cd4ac44183810a05b423580551bde03ac23e866700aa19b40208085066a1ec405d874f0ede26cc13182830512535c68e80c728e208cc0c18449038a06a2119c74f083206e40fb81a980a6301433581a9046605047c58f731f1a26247c442339e863d1479d89891e8106a67a381411f1d063602a866d066a1ec43b79589092219b404291dd0c960ada0afc23729b9028600d91b900de0c4a02ac08500aa028432581b10ee60f5c19e80850b8502860508055035231e412a82830cda02140d489b307d20f94020800f06f602ec0bf869b092a057c37f833b2b8a06346418233089209fc2d580d70c8d09fe06780dd0c1106361bd866d010a26cc020800f0f1a1b6c3f58cdb20b2480c13f82c50a420c4406e866521060abc84f820703190c467908f0109263b8a162c78d058a037477a8eeb09263b7a162c78d0b5e420c249903a84ff1e348318be7026e124c80e423399061124669858901a208ca12ac66d010a015405081a9136631e42078255067209fc2a794d707f6365c0b6427f80aa02840d4804104fe4eaca61878a84ab015405081a918f20a0c336808500820dec0248a590a9e1ab416d879700021c2c193816c835319b40428a130f6206a412a94d7058a59bc3a1828314b10b16020800f010a1254141837b058a0a1431d837301ba0c4428f859886233bdc2908f22858b320c224863f06e5095604282830a9d06a63368085054e527c0ed854e814304ac33680850c96028420c81a594b6116408fc61104a90286042864b0cda18348ee40558cda0214188811f0aa202840fb81a5051a01542e1812a80ab021408f80c7043619b40428311023e154405081f700aa0696336808518560dea02ac085023e1544020800f0cda0c440508263051a0cec02a81a50a4619ac7d641a59d163d5c06a903680ab0104007866d010a0c4408f8551014207dc8d98a130c2a1e3436d84d111621b5402a89430e9617a48dc80e1237e0ee429196370a861a0c24b8e5e80ab3474b1b82c50d0606947478e5f0c5601540d48b548d0704fc06a8f36858b04e416240a1810a103c02084490142003c09580c70c7e076c1b94551862219b404284590aa218e4428837a831b17fc0c691f108351546336808508b20a9c03287fb23720a342e1411f8cda021408f864b0eda1fec14691dc823f4afc1bd8263010a19b42f889b318f2010400783110f461d3c3c6812b018e19ac0ed81f714a61e2c8dc85ef0dfe004400992310aa2193c4a1833b039e480cb1b86830926047c76446839cba036c762464f85121ab2188c66d00821e3404286db0f624d243a7864f0c96003c9a88c79257e26dc529863d017617c409580c704c60744029866b0c121a0c34785211f3a3dd42ff83108d1f14847c446839ea63d647ab89891e99193e33687b1010a08a40bd8ae7036218f43b987fa896b04dc81442e9971612d45be41198bde0464936835305d117ae733841f1cd116fe5ad826b163516c62d485b1220116a620f85a88b272dcc05f8b0e899f08dc3e844c38f2e164a1dcc3b9099e034406d8e728773396409f8ee686d7193c25b81a98cfa0dac0d483b916e62e2c26193d5171a07bc2a18b84877306a42578b8b002a03ac2a68b8483530dac3e7867d095e010420781a9051a2dcc5c684c3013219b419c837b14b22c9caad96210e2200545099589045203aca3983332c4e4afa0d4c1a902d90dae55781a986d606a2016cb5116e62e345c5839d06ea166c1948e9b077200b442e9151114654d459387110ced0dae0d884af0c9506a60928b510cfa0dac00685bf171a1a6457b8b8b065206a22dfc37504762e2a1b5c00d0b7e19f40208b73171a130c2cd919915ee0dac42d885d229a4544a0f95350e9e1cd21b5c375073a068c2f5941b2a6e098c5938b1106d62cf233ec67d096a2e24264867d96f612f45b9466b8d962d54a2c8a5e89d713ac38184ee8ccb44342909036809b495c02640fd81fa0052331ca73173d197681f84332085193e25b84c3192d18be31792da82f32e740bc8fb08c9708dc0eb4643836e12a639384a88a0708dc1c784690cd2013a1f9c413046e190c1738009000e475c3ac85dd07e6140c26a46498dae330a321c6d1243d19067ed81df084a3fb230cc5b9075a0052306c33d0f6102a6317860725c202a48e74603825641c419f45c98b922b322fcc4e92c3117962f2843f085a44522f2ceb5084a3aea2edcca12c6d174e48582fe8ba3107c86e40b1830e02c22e7d2150a79172e8e687308b93))))) (q (q (q (ReplayFast.packedGroup 6 0xc6e0b081128633152c13543118cf20552173c121166e09dc33142c5801a003c24f88af19410ade0b08804856313b428342a58e06096213fc00f17fe09ae03b8273001d0996132804083ff078c0ff42358c4e15345ce4231973a1d4c5aa41ff82f6192a002c005229d07ee308889a83e3116c2db41bbaabe58dc06e8c08818b049408a8f4b07a603120d1ca07074a0cba0cbc5ff0d1105f6599853482ab183c2d9410ba19a042c86741058c66064207fc5ef2ca502ee54a84cb0d5502a66198b84813b15340074041808215542a6809d0452005204ec00b0c962e12020c00b1716005c0208155013a02a4b21935b0be205b2054cb8b0082055404e80e50cde002c0fb80ff045204141f7816d051a0cf405d409d802e002c11b80eb032613cc1fa836b013a0abc054802526964f042ee89f50d0902a600591e3082a4db42ed409d802e002c054404197160104005809d0362075c15b8b8b002e152a082c00b081e005c5ed933681ff002c00b891b03ed039600b800b095a02a633785a4813b05b40928aae813318842b888b10daa474c969822b05ae309a045c4f90229010e07680430c3202162a5855b007a4d0c042808b00ee003c140827326de31fc18d408b807a020403181e523da4e142dc800f0d4622bc527408587f216e423e8ba08087010c21b841f010a04dc25a841520490216021841f086e43940328519082a3f7a021c54b204604dc7ee80390a324d0c03280631f0e0f6c39990d7212a002c0ef862d0de61ee44128877080e128c05485d0805b0d745d3401d89ba002e0f88085003a002c14681250dea01ec024802d14461bb43a4402d874e00b40fc83850b9637dc0ad402d816a1f9472a8cc7085610dc72883f31c9d002e016800b003a021402185d9010a473437d8616808702142f1402d805a011c021402d83e20214016841300164ddc29e4043805a002c2e9402d83e2021401682e7008607c4042802d05ce05b40a7800b04ce0c940d3835907e6173c274827908ba0b349548505252100b60db816d0362053c04281f1003a058c9b7921f188219dc2748105005a162c0428002805b17742c380ff0d7a4c0400881ff27ee135c439836c801700b4042820d003a02141418a23178e163c18c808b0102002c13f81ad14cd022e0d78a66805b0214337801d14460a0c5e381f102da00b40d184da805b02143378041003a288c1418bc7063207c4016808b01322c145788b0306ea02743a882650b520dcc006409d862a0724ad489e28133022c0f88085054a19bc020801d14460a0c5e3858f063212bc1388b4f16ba119c04d962b0ace1c4401e837307ee1ecc3d485e1066a1e2a045cb5104e22bda016c1b100020e4419d818f1b26065a00ec1f1010a031c04581b1003a00b404e8cb3072203940cb806502fa02640d1c3730a9600320bec01d013a02140be40e5803a0274016808503e201ec045814f018e03940bec55b0b7d0396665866f1cda10ac21b8e6907e6399a04ec125011500b60428707010a027404281f1011600742c980410d96166c016807b029e19bc00185d907e6167a016c0410d9606c40928cb314be0e441358767032e018ca7f88fd160d00760458125010a07c403d84af005a007452f8b4f161603945ad809d0e522d7a072c0850ab50076042801d0e0e07c42c9808500821b2c2cd809d0ece29ea00ec1f1005a021403d808b095e03943fe8801110a21840be81a303f600745a3831d2bee538458083750d322ed200ec211010a48cc00e83b50d6206ea0fdc3290e55068e6c28bb716fa0ac458d417d90022184020817d03460dd4a70809d0ece2d2c35d8b351bde0eb45cd41a3813a2ee20bec80110c21ff444281a316fe0ac458e402d810a01ec2578b5102fa2e3c01680e5100221846c281a3171601045c6402d82fa2e3c0f88b5116e62c44042807b011612bc0fd8a711b0a36fc4308c7f100200b4073869901362bda0fdc1f116e6021403d808b029e12bc0208b8d2332166c0d18af72b7a000c430885f07221c440db8801100e039c048826701ee07ec0a2854b075a046c63f849727ee0fcc14f41fb862a17b20bec4af03e2022c042807b16a22c445b9817d0a9631fc0c9870682fb0394400886102fa2bdc34c8b8d06ea3614a708b8b05c62cf20bec3710fea53845c6817d167902760c9854b0769026633785c6811702140f8807b0462031c0b6828d0972164c04c808b013a02d43768e4b1cae094411a8b55058a2c4204ec1c1036e05b4146823103e202141c2854b075a1c1c63f8497013a142c27481fb1bee15a424f91c7099d022e118816d03e20214300808b13b21c1c146833d0cde1ec493e93c123da159c06784da811702140f8823102da12e43f286ed04a2022c365870718a21d5a118c08503e201ec19c80c7062208c4722839b082a1642118c31106720ff406381f104622c3c04c8aa4846307c4257823106f602645b986bf11120ffa1bdcaad135a2aba1b9c5b9085d0ce61bd837303e2021419c803d07ee1a543f2437b86e6031c0f8808506223b4c19c904f08563b5a1b9c0c7010a1bd42e34339810a01ec0638e69018e021403d83390dea39b219cc08508550c4604281f100f6031c6068601062239a419c9375085639b219cc08503e2180403d80c7181a17ac188ccc9199607c404283f323ca399c21b8e6c8463) (ReplayFast.packedGroup 6 0x4c8a042d12f1f5e429c8438ff3219e330c31692b880f300a401e808100c625f402e8057000a02bc04280eb07f207941318079049a2a6432040858052001409d8084815f00a44be805701330e04014803d0102152c162405d80ae00a401e938501d6075404c897d01020b140ec81d100b9026601481d912fa015c0028c8f000a2a6c21380799fd604d4872405d80524d0c2ea820f01ae326202bd4af005101462908fa0805300a4019c5e50d0e02640199123087e3af2019c443087a3aea015ccdd088638ba014c0290bb2001417f8047027246dc2cf402980520ff42f182ff26de011cafd8541063100a600280290056001c8f2402b801600ac2f18105054208dc17f80ed0f4a14e419d8b328057122c9bb402982723ad2002cd7d1af6001481f800b004e078c0149043005640d431991e5020a1054b2180071d2208dc2818e6300f257ec817402b800a40fc01381e3005610b4748402b8052410c002903f004e078c0ef9021083e40bc9ba803d1df24d0c0678f5e8053001481f802703c610dc2158443205e40d44be8e90804f001481f8051004e3a44229902f0066410c22690350c4200a47df886710d622cc91c80271d2200cc8218005207e0144229902f028240b443388692496113481a86210a9a101402e81c9202500a60138e91007200a48058051000a40fc226903508a640bc019904300561e7c2aa902d0392076c809902100ba20e2015c0350c4217f491c927511660a8c435817d07c213dc2a1800d022900a6019904300a2001481f80271d22113481a862108a640bc014904703aa40b43cf81411f7e0b240df92392026068445988b100ba3be4435924b045e150c2024029804e3a44019904300a2001481f844d206a1884229902f0f3200a499c8fbe805300cc821879900a2001481f80271d22113481a862108a640bc0df81d1023a404c810802f0f360622013c07505fe00cc8218005207e01d4013903502b6002c68e904700ae402c014814311b203b445988b1102e1b5445f82050056408452881c3051e2f8480940578066410c002903f00ea009c0ad8d1d208e40d446c80332086001481f8075004e056c13490351af635f445886d5028640b40e781bd2042404c0db94ab11aa4a5c82289f71ebd01460199043086e10ac221902f206a0e6c7484033800a40fc005803308ae1372019c03303ba03b2019d0211d220bfc015c0d301b20622002c02b0cfa00cc33884af000a40bc019840f0056410c057903503ee14d402b86db01fa010424c849b208a3d7c1df80c70506094c2a7901304fe014428f9048815f410c0198005205e112474882ff0636036c77c4057805619f2019c033005600148178d7b1afa413c1f98e91085240d2015c02b00ae109481a405780ae00ac002902f095e02668f19643000e03acafd4057805600ce002902f208611042138e91271e40d2015c471000a40bc0ff83e5005600ca028c6370cf204f48e79047002e17ec04c4033895e00cc82280511d2207040fb4051800a40bc0288f5f01a246fc77c405199de560481080dd1df100ce82180511ebe00cc81080df01ba3a44ac08ef880a31b74002902f01aa1274748843919c6223c3ca90348067410c36e8005205e031c122901300663a4467190350932017451c4033a08612bc03a80db027e07dc77c831b1f7d00ae002902f07ca0fe42238e91206a014401590450932189406f80d501b6100c8108f5f1df221e490380c7104e404c11591d28057137c108862e800b10c40028e91006607fc01583dd095e07c4662835c800b00cc238802b07ba113c26f9035042218bc00281d9208a3d7c80584990c4a015c8fe92c7080500ce33e802b0ce210c2015d0430066089481080af1ebe034477c802b0db61b741108359208902be821803302ce12bc32e822520420714809862307ba19f465486db20a63be2019c4af0cba0f740cf84af0cba07fc82185fd07ba00ac37086dd2042411411080af1f7e00cc6ae901324c240d414281991ebe035474840af895e0584b328400807f00fcb3e80ae833f13c42bd84de805712bc32e904307ba0dac23881ff05a63a440cf802b01aa3d7c14282df20890b4e257865d06d607fc82185fd07ba137c22c89b3293e006c0cc90490c360b4c80990450f263d7c2a9925708350dae0b39043044a40840ed902d0f3e05047df8161255a068408980b504f63d7c4578ae30512307405f85a0844b10c41ee80dd1df2035c1698f5e82cf3a4421a83dd095e0a9c0f88a9f02ce192c0eb82110cfa4c84020862f1ebe1274822416781b63be421a81b10452059c1028225201609f427e81131f7d0d6639780b4838303541428f5e83133be49568f5e804f3a4409f8fbf1d22110c0c490490c7a1114817831b1df2009c6bd8d7d01da06dc0e083592026188c08e90470e06232c296838b0b150d660e180d920410c6e1b5835920264bb4748844303c611140c490490a4e0c6c0e081610a1e044a1b5c645054e40fc24a8e91255a0d7606a8f5e86b33a442218e910c46078c222902f00560474823831b81da0b1c0d041898896410c222902f0bfa1134748802b03c6187c3c982ff03123be4aa088b310d60f8427b831a8313112c821844d088a40bc748802b0bfa187c3c99541116621ac1ef881701b2026c07690210312073c80543398a5a46ea197c06f1e25)) (q (ReplayFast.packedGroup 6 0x11600592810dd60112069c00f07aa2e4c5398121148a25cc5a440398056005c33e88f90056005c33e8039067a01dc062c02f193100e60158017007207fc33e4039870200bc47c402b807200ac06280d18b6214fc01440c5805600e429e402b80564ed4014402b846e0cf42928237055e0cec19e8039005616e49e0934b0f5217743a587bb0052333c00584dd02f608dc29484830b1500ae01c800b09ba08dc0bd81d7000600a42ec8529090200ac2c540b789ba009201cc039046e0cf466786070cbe1e5c19a87a70a4a02dc25482792bf64aa401440b783c202ba01cc335007102be014936d0bc502661b08a92810b0d7c1ab83ca804701fc03e8022807f02d4b328237007e47ac27481f307e21fbc20484c281030e54832808110b24dbc1334081846e061c0eb83950f761374014821d091e14a413393450bc501965a282e31765017e1d58a1080b33f341134053819246341d58488808717e429a4039825600a201ac0050276001401783810052116401a8043007200bc029816f00c601dc135850d0189014e0178029000a0724029820f0a4204842a686e12142194c9524053800a04dc006807704d60cf419b8331054a08cc3c987eb2b9a3fea021d1190a420034135813b010243cc28692f4807300d4017805f233600a452d800503b604ec1c08ded02de003403b826b00c60f1c1e188c1042900d6002802f07020164032802908b200e401a8a5b013202141e480770a42428431181210a9a073c02985ff0085026609d8004810b0e0400290e502de126c006807704d6018c1e188c1061202a2032c05100ee04ec48c4059805e0e040148459007200d400280591f423e147bb805b0c421b848368a3f10f221dc7da88271172235c8e992a511b23e4c11682d727fa3eca02cc02f00b2035c1074059805e016406b90c880b300bc1c0802908b200d452d800501ae126c0208ca5023e042c0eb82110566473c0548637102100e60178faf2232126c020867d01a212547974035806a02440e28980806b0714002802f005200d422c80d719263c3402084950cf900d609d81c91f2500be017805d005211340328449089e001409d8035078226cc7b092ed061e1bf433140358052112401780050276437c22690ed089e43cc031805d03a207148379099006a188c02c8635001a00e202cd0f321be17f4014800509ee0f844d9886915a643ea01cc0350bfa04541518725031500be02e8029089a1124227800510a2075401791070102433c843803925f2016201cc029000a00344d9803880b3045427b827d040a081c9a38f2e805f07540e48029089211344288005026e017401791051fe24294866908300b220e427b84fb0a8644a400692f4805f07540e4802908921134428805d089e0264042802f21260374781402f800a016405784731e1a00bc3118005023a434c921883b10d2042c36a831105c24a92057c0dd1f8202dc76e82851e61026601480052182427483c86e100b2188c2ff857111621b5495a932322120a147cc408583aa07240148449089a2144002813700ba02147e9909320aa058437080350132035c7bb4099850a548c854847105bd02160ea802908921134428807f00ba001402c808520c6014c05b828521110216311800500b204dc0148035023a02145ea90d302c20b1c08a934709ee081413e4085806a188c3708fc1107220ec27b854308e2003493881131e9101760028029089a113c22480eb03fe192c0d8805d010a1e340c3821b081204ec09b85550f3202bc04c85730351026608a811311a24fac04c867d225102be56a94811935026607e81db03aa0b041968a590ff627245f586ac80bb448c040811302763cbc02e90f2810b00a4226864b036207fc0758409089e00140429123010219f4089813b01fa005c79790f31582076c0ea82c101310216014844d0c9606c40c3821b03fe03ac204851b0892113c0148005027604dc04285a71fe23f9c0e481d50cfa3f4c7e780170ae6188c01a811d1ff1021608a8113010a441486f8f1b0cfa076c0ea82c106762b0407e809993921fea042c5fd010a550426886230db619f487681c92149021645988b710d622442ae84fb010a44a487687a327d5021633e9007002e3c549f58f3280f319f4260404384be4a9201cc523226100a602b803b007a00a4002804303b6075401c8bd50b62263403292fd010201e409b8ee8810304dc7f9407980f24e6440b88b3010210dc88440818c3a1b7c2ad864c80f310dc83c4039807215ac2d84063800a04ec2d3405780520784021c0050276010a01dc03d005200ec0ef81d9039a078402b851900ca017c031851900be019488a9105210643348528fab20d2081410382b71e55018e03190c101ae3e62031c41d0ea1015e014803b03c200f40028c91082a05d409a8feb083a3f9a01dc029007a169403280810a324bf401d805719224b740ed81c91861015e01e800500521694032851925fa015c09a806308663c6c86f81db01ba4302031c03d00521694032851925fa2a6c797805d83b6037486740579fce10cc7f9403d80ae00a402e897d007a4d0c040806300f2076c0f080af01320212057c02900f2076c01e934312fa015c30a838107ee152c23b8980810b02148408feb21423e8488e9119015e4322042c085084e3eac7f890a52252420c86680af8c92) (q (ReplayFast.packedGroup 6 0x8dc0ed81dd038621440fb928d19aa00d401b833f00a6099c1a88355043e0a3c564932104c1014e11b8211008e4a14070811723761fac02f803d8d8205e201bc57d064a036c063824900d6022201ad3eb064a1aba019c1b7002200e411b90650066076c01a8851237e069c16383a3291646e201ac1dd03ed00ce0199065036e004401c823700ee15ec4c991bf133e069c16383a325d24a14a4591b901dd00ce8328007036e004401c823700ee08444828cd5006610543309383291205ac03783a3006a1a8c0ce8ca6806b19f4b1b40338c1e08dc2bd8579054e527c01b807d0bce522c19682c7057204ac19280f52b02028c04786a8800f06dc0088671000e419434b86911326057c56188510c721bf2003c1b7002200cc00381db10a20a0c8df80c7036e036a003c671036e08dc108856f14b21bf401a81f7054e006c7b082850c721844a5291bf000e1b640af869b042e55c4ae24035836e19c437e823700ee06640ba40338ce206dc0088039046e15e40958bef05f60cb435786b30d820d1c01986fd21ee07dc48283bf02fe1d7a019c2830ebd009606283f90069004e06288f88023004c008802500fa19c40db82370ade15e4a5080331eca56840b682371eca076c2b786fd007a069c0b48391250100f611b812b05da0bcc2bf857d02ca05bc08e80588067004c008807d0af605b4019834b014614c2019c011004a004c33881b7006a00440128013036e00e411b807702da076c03e8671046e084437e8f610c761e1417a863701b900960db8013002200e411b80770af615e40b681db1aae19f4062867d046e15bc2bc812b17de3d94179806105f6141c289832d08924ee43e58c5b023a014a009c1b7002208dc842807703c23bf40ba4011836e00f4153803300220f940144011802200cc11b807700f200f4153802507d607dc00d8011006600e411b8013050a18e403982830d860b6c309807102321ab2039c2110dde1fea009c2a70dfa0a0c009850d05fd004e06382110d822e740418e6f02723d62008c03d007208dc108857f0afa15ec2b785790f0a0bd40db81f7054e0ce49f0863d19b60044009800707ca4c343c084ef0bde01cc196811102c64a3c06e947b0dfa0a2410140dd842208dc3c085ef022501ce1088237007207dc31e87810bde4c34496816d20ca1a9201ec1b70079015e005844b020900f6019823700ee015c66280ef046e015c66281f1006601cc338803c80e708dc01c860b00ee46441f2867d1931015e0198039046e01dc108856f0af201cc3c2892d27060be4287805725ca3f248c881dd04b60f9433e818919a5015e019867100ad01ce0198039046e01dc06e8603067e072c07980730cb619c413284110ea901ce01c92e500e503ce01c856f0af2143c536851080e708dc03b863b02da01cc33e80a30eb5037611b8077007200cc06e856f0af203cc082863325ca46e42878511058e127c0ee8613139a19f462281898a9a138a079c63b03e219f41f2854a81bb08dc32d81dd0ce2184c208823480a708440794033836e08dc4858bef01ba04ac17982ed05f6037c01982f7007207c49bb860b046e01dc10881dd0ce219f40298c5b04b603ce118912a806708dc09582f305da0bec06e803301bf08dc31980a0806707cc0db803281bb08dc06e80f307ca4ed406f40dd81e608dc2bc80dd09de3c4c03780de81e708dc2b785790a220cbc0ad40dd8a1a037406fc1b703ed037611b890b0c2a0fdc09582fb05da0bcc01c8c3d03a60284222801902da254c33e86fd065a062c0d38c64807308dc0cf818301ba037c079819f031206dc01584a10071067e07980dd046e067c8428ce3089a26cc3d8419f81e6037c06e8c550f66315c28681b7054d03ce06f80dd046e15ec2b785790c661054b2184472372005c225850f00de1e9c0798291246a19f20c4c02f046e060a06fc2370c6a01da06ec1b701ba08dc03b817501ba08dc03b80df01df0014290875481bf0374002813b0e3d03760b681b701de037c11b8673121611640c480dd2cdd062607780df046e19cc09583350f65037611b80dd01de037c339845907ce04ac19a82371eca1ec49a482a903121a2c3a54189a37e0c9206ec0ef01be08dc095890b0312037433981f681bb078c06e966f0f520bec3d9418981de037c0db845a82df08dc5e140df846e242c77e80df036e07c206fd5fb1152037a077c1b702de51f411b812b121615fc2bc801703123d946268673066a5684283801901de0fac3d883050552067c1c886aa833f099ca8480b2831715fc2be8212831308dc0958c4b28fa15e46cb856f0312144c0db846105e224ca0c4c23702560cd433982ac83070cd4095417583ee00d464c416f846e059e77e8032811b054c046415582da0bfc086833f01d9050e5be8391071a2bd41a78b2481bf00ac3d940dd88a2485206bc785025604f41198125028617240148b41174a0c841d090fb0792435406b800b03c6198c0548b93280223dc0d540d7a256035c06f80dd1f6a3b0cac08f34828704f42a68232827b04ac00241378016590209ac3ab061609841b2811fa3b6162a08ec1b117de242c0948f1305ee095c00c816903f202ca089c56327c605543df906513c2530a085c1b1029e24b425840db8216060c3ff80db1ce9042e0c18edc81b32ed48cc8b7c81ab00ac90a82cf0f65) (ReplayFast.packedGroup 6 0x15dc2ba8381081207bc0ff867101fa01e4a6183270a49017604c803b00160e0420481ff03de19c4027808b00a21a5402e80448133001c005803b0ce2017c14685248077001c12e803b024a026405a95492c5e3034093802881330264511808b026d0266045808f80162602045c28d007700ec0b6408997ae540a02ac22900a90216175812a81071814273407980161fea039c00f01ad01c6141817e80db002c2a7406b801e0a92034c2291821017e0058a5880b3003c12c404180822e22029c00d1565014600586fc80971c141c540438452143a01ec7970401005e003825d002d00ee00381b10016075a01cc0d916b5005e003800b002e00ac269866f005203543d893190b6100d635a84c910f6033c9f38341242100ce0cd83c901d9007e2a082cd01d21d1c40c95cd143d006e13c829f07da11143a38042801f0cf40038125003e00cc007812b2552006c26f95b1000e137c26982290006243c499855714c61d1a00dc0070066134c005801f001e04ac01a84dc801f001c01984d30052003c2a0844d01d9003e003802909be006c0198c1b003e003c013c0c7004e03b4017814900a1006e00d80330bee094200dc01f00361fac477951f0052001c53e88cf0066007c8cf86732a260a041e98703013257d40a589b68037001c0198229003e00e48cf95130502006c38189d1010a16cca8b9524807300a4003803309a6002c114801f025613a401c85b90502006c0428c9d0f3900e60038033003e04ac2698035848626642b44033803e00cc00b80390f624d2401d8035074e0a041e9802d098a0aec16a88ef0bbe01a201ac00700721ec401d801f0066106429584df002e06e40f49555025605443b680350d561eec0c3838912ad00d600380390f6200ec00f803302561db400b81b909be10640f49555006a1ecc23189d5036500ee031803580721ec43d98033003e049408a82c907a649f41438007006a137c00b86aa807319cc019c1250066328400f91c7005100ce00f80292b6224ca00fc007003e1dc43d8919f0776001c00f87710f62467c0d186690f5a00cc0e38cbd0e960abc3f64033800e007c3b887b1233e068c334828b0f5a0e9405e874b030211ea00fc007003e004c0038033001611ec00b86e88067552401986ab006b049460d808a8067018c00fc035000e00f401d84df002e2fbc01982e3189a114c22b9549233e00e4a8980f105360c1c283801f03a20b2c06481250e1a012c56283671fe9012e064889f15d100f6003803b09be134c01a8061233e19cca8991bb158500ee77e803480730a040d686f0806b24cc019c90b024a121c04f80b8803f552450395f4803758341408a288027137c0144007806a00cc00d8007046e004c0078389003e0844b038ab5050202fc35f80c72a8d00d60098237170900ce11b8013170a00d411b8013001a003c01984f908fa04544e5812b0036172457284bd036e3eea01ac2370026003c01984f908fa09ac3888b911656305c5a04033846e004c00382110065006e11b8013000e003c1c4821100360304019c3cd01ad004e11b8013003600cc0958035000900ce0098007051a002c11b821113b20cc40608a07005a0d4c2a586710dfa29644df8185149d006e003828d001608dc507875701ca19bc30686110ca1004e0db801b0066152c0098237000e04ac1218333026500de50381c5135500ce00d8007024a00cc2a584bd0cfa18d455b80070af2306c091950517622cbc4b387111ad100ce33e801b000e04945c484cd155e18d460d894b1719006e00d854d1715006e00d854d175d006e0038125003e12f435a82370422006c89582370ea61d745a38ab900662cc407d8523006e242c3a38fef0a3e43dc7f44037846e40e431d8fbb093e3d8201ac007046e084426380d6803f08dc1088ba50a9608442a6801f002e2eda00fc01f04222eca00fc211171e007c25e86db046e001c1088039045600ec06b8037156a001c36d8039074e00d201cc211018e03242708b55007100ee0db8007067a00ec11b8211174a04942a58673136618d41ee821115762b8c1f28b3517020c4c07d846702b100ee0038237042200ea00fc237000e08443a7801f00772e948cf854a807306dc7d2401f846e084400f8ba4806f001c1088385070e0e240368aba806b0cc41e580068067001c11b893b052a0e0c1958c76804b148488d4007807208dc03b8211000e007e2a68bb680373f248934007800e08dc123400780722e2c5ad839d000e2ebc13b93e6800f00e40038b5b02da06dc1ce8b8b046e16d400f8bb500360dd4297867116360a0c2a786fd293e184435882db0fae566c478818d064645441d581ad053a2cc44f488ff2506029200fc039000e2d6c0db8b8b0d321a5c58082e916fa09c4025809b16360a0c8588f09028204ec979816f1f75001e0b68007036e006e11b8167007500464118f12800f08440038039006606dc0088237006a007c482801b19aa009419686af006e2fbc17982ed05f6096c06f803c806f08dc017948901c20bfa012c039046e01dc108812b0f0a00141738ca6803f00e4008823700ee007c196812b0206001200fc039002246fc11b80770ade0cfc00f8169008e4a1408b80250fd6066a00fc211046e01dc1a9835106aa0e44564896d250e1e044f980a1033a007a01ac211000e00e401981b70022)))) (q (q (ReplayFast.packedGroup 6 0x430486790c921a204ec02d900509461f32012c00500ee083c07781db038a1ecc031804b015e1dbc01280d1018100960028025020a3cb41b28031120502be0908c3302062d2c35a8024804f053c0d887bd03260b8c03b820f03b61ecc031802702c6012c69283af02250176339802a805f3a740cd813f25e63f6a015c277099a0074017805d00560f4202ec5e3026e00a2017c5b100ba00bc2ec40138766048a001c12d002e003c00983b30246014409a802b0006053c13b805d026e02bc3218932826f3bf42dc83f90df104d69b6805c8267053c0d887c108d20282096d315001d034e0a991772a9d0176015805d26321ec2046d21d06060282003c0070119002e00580d28113002c0444123800e149205dc00b0175047e003855681c7002c071411d801619f208cc00b1a09045e00395ba8227001c16c4111801612aa085c00b170d04260058546820b002c270410380163daa080c0070cb103f600591ce81f7001c2d640f580161d32079c007148d03960038a1c81bf002c50b40dd8016258a06dc00b000e5a2a06cc0070fd9035e00591c081ab002cacf40d1800e526a067c00715b50336005918c8193002c8c540c5800e1f8a060c00b0d9d02fe00586d2817b002c35440b980161aaa05bc00b176102d60058bb2815b002c5a240ab80162c62052c00b16b1028e0058b2e8143001c2c5409980162bfa04bc00b156d0256005828e8103002c5bd4065800e075a024cebd1f5e03347974031800e466c08f4017801e005c00580310a8e2bfc032878f10ba45440248b7b117a53cc04d84f9156e2cbca3e906501320052024c00b00622bfc032878f10ba454442d914d0a8e010498b8ab7010202545d88bb30b82507c3eb874f0d62012400a83450b2e2cbcb3f871106761eb2024c00b008202545d991591632053c1b883b300922d1460980770e260b34274823d165e4fa42778711062d0126003817b048224dc0d68097066a019c9ab804880cb002c1ce839900c90266388882c80630ecc0b6800b0062258c063809509c2551a04ac00b03260b8c04c4031801600c400080951766064c04cc12b0cc6001204ac00b168a13e45d889ef10ba454442d914d0766371c03b871300bf27a400a401780162eba007c00b002e017c0078bae80bf05b40058017024a2d62024c4e9026900c60a78098802f005c0928b5b00be00c404a8049014102560058007169e132402f8b5f0f6e053c0d88af101360edc3dd947d20ca2a0c00a87231a0a232c2ca858b09ca2d4423386b50b8238dc44a4049824a017c00084f9013d00c600b812516b6028c024800b002e04945ad805f16be2d4435a85a3014602045788b5d04ea0dfc3f88cb50a92225c2c285610b2e0d2446188c5118e22648a688851056454440391830c52238c10487c50e9e1c0404a80cd020200c4a3f89368147049402f80a180162d7c58586b7018e297caa3409784822fbc49b40818016001c0a781b10f7611eca3e9065090a004c04084832459017e171819302560f54002401782da003c5c58ab9002e2c049b5837d04ea025c5da80cb176e1ad40844017801e2e2c00b80cb0d46105c5db8b7d135a2c6a00bc007001e2e2c25e8bb50b1a028416e9225002e18dc0638b9d00be3eaa050c00b001e02840078bb7176a2e2c55c95cf11e2570c5a38223166203ec2c140a1818e03240bc405f8016078c0c8805e802f02ac00588cf03fa0e1416e87bd0fd629f44c2928f0e16563400b8058806b002c5a28b3d16962cec01a8b48813f002c5a88b5d16be2d645a780358d6a170423380350bad02662f98000811f22bc01d408b800e134a042c00b081218cc2dc80b680f3002c33f86ce80e3001c1c984e9030e215c53485e90ada1de201fc161007d01b60bd83ce80bf0174009841900de4584136405d81a214f202ac3e503c61eeca83896b0d9a0e7a009c0070025014600384de8093000405681b4808b078c042403b8aaa005200bc1ff005100460da80008017001c03c801107a6011401d828300da19c402f805501fa005c005816d0b860c9409582bf021622ea008c00700f20a0c01d804900aa0da433880170016004402888ef02da4aa409581ff03de192c56b898b0d5e15d404c88230a664724360832715820d1c7858f271db50146008816d00f206b401d82830ce20cc4aa48a4e8023001c022807900760a0c02a83690ce2005c00581b10022000432586af0256242c5f781ad2b8a085c09681e72532099c030870f00e22f0a022c00700f20a0c02a803b06d203a4022808b035a12fa022c00700aa03a401d8369259601e4141806d0ce2014400581b50a2e0174196812b03fe192c02281b11e950176003805501d201e4141803b06d219c402e80b91e96065202ec00700760da402a92cb00f20a0c338800b0362192c7b2966b00ba07b2008c007001600ec0d8864b00aa0da433886990d2e264c1ca8bc30022099a03cc007001601e40d881d680f305b401d867101fa002c146808f0c9602642048078811f01540959549051a05748ae808e811700ec3388255022d017601d867103d60ad416183371edd015600380550016075c02e803b0ce2022c028809903f618e4a4f4099807619c400581a480ab001c2f4800b03ae00ec02e867100a9017601d81ff03de026402e85e10c9e001c005803b081e14e402e870b0c96) (q (ReplayFast.packedGroup 6 0x13a4005877d17e60b34358863901a202fc000801d0dc9002e001803b065200a413b80350072002c274814f0452036c02295070a6e206411e400b8006005419f803b09d20ca40148277006a00e4540885d22a20404020800b008a541c2ac874480171714063811d1f16002c84b40418006005419f832900522a0442e9151006a078c2e280c721323e4c005c6cb0472002a01cc015000600ec1ca88af07c60f6419f90b90a9a0254038800c8053000c2ad8003002a00a40258987012e0e54194803908fe0f8c1ec8d29067e03747c94039800600ec014804b01460dbc4c38097072a1eec0a78229016a0e74b0a823b10b600348a6888509d20154050846500ba016c166811d008200e404280fb063e01e405580ad0756044c17e890280bb08f402dc74f2a520102025c8af007500a60018987012e0ca401d80b700b6020402e875b2722024408483bd10ba21848a88801005201ec02580e680bb000c02d8081016e261c04b83290076028c02e8109077a21748a880290ab501760018f83000203dc06f8a6e80b7000c05b8987012e0ca48cc859b0132016c05180010e32037c07a8a4c80b7000c4c38097016e166c194803b00b602b448a87110cee091a02dc03b130e025c08680b723322eb404c404d895e048a01ec1090079012e25b8040808f26b45a8403b8076000a01ec27515e100e63dd818700ce00c201ac55b000500be4158a148057000c1b18029802a1f0c0f183e500524bcc08680d7029900a61f282990a29002e52f800b0b250096832860f0049009e53480258cf602f200ec4e9023a541c09980d4802f063c16540158f1a000a007c379001d004e23680a0801f35249e181aa801709dc1ba93ec8007003c1d9816d0016000c00b800f00260e545c58015176e1a8c1ec8b01173a024c58d40158caa1a8c58040138006003c009801704ee2ed45db8375004d004e00783b3002601dc9198003002a2c040078bb506ea0ecc0098077168e06344f7885d1082454402f801700062e2c25e800b001e4e4459880010526093c5ce807b0f99005600b800317162ed400783b3002601dc0a7800b04ee00745a3818d13de1ae442e801522a201a49268711053e1204036401d897a1df45f986b10b0a32d446185610abe165c44284a50b020052009c51b001e0ecc005801303c60832005c01d0006003c00b827707662df45a3802507322ae44b9800b176a2c040c6913510ba2104014833f166242e483287110dee08844834029801e005c13b801d00062d1c5be8025157244d443087f310b645341cc8973176a002c58084c9005232dc5db40298006003c00b827720ca1cf434686e50d62292c119813c803b000c007801704ee0ecc00e829516fa009455c8029176a00e43908b010eee1a04491402980062df40128ab9003a0e340a7800f0f760f8c4918bb700162c0442a8b1b135a2e2a012c003002e003c4418a2b2b960e5c4918b0108462ed200ec01d0006003c00b827716fa2cc41b78025176a05c45db8027a2922e2a012c003001e005c13b87212b961ddc0008ab8803b000c00b800f16fa2c04515919900162ae45da839708fe248a005c0170992003c13b83712d12026c42e8861105621f440087f30416285423c80e70cae17d40bb834d03ea17f421d861d2a8222cc041886b102e22ac0a381970e2a13d2001c017001e04b400180250026002c00e84530a7d0076014800b095e00742288027055a24ca014d47d1325009e13b8315029e0ecc0c18335255223bc017833b0052009c0719284805309dc1de885d22a202440268803024e3224000804a804f018c133400b84ee0ecc0148005088a114c07682ff062a34741de906510ba4544005819305c601dc5e081211139002e68e9065008e002c19d817c8017001419a800a8027004c0074025801e004c0078017025a000c02e802b029e06c413b83b3095e009402d806100de1ec4156808d063a00d409581290ede006407882b1004e1eec1ca85650141009e3d8812b060a0c045f780770e9e009c0a781b1007a05945e18113127219ac69c403d83620c940678475057500d601387712aaa00f401a408d889a43cc87290df265a3f8a037c075023609dc18a83bd10c2217c400880701ce051404880f704ce069c031c3910171016e02e815b08321ec419a8277062a01bc257814f03620ecc09593e911de049c294802f0032023401e804d04ce0d441aa839128ae0252026c277077a21748a880912c4a200c13d804b8b262564365403d83621eec0d382bf01c9009e0c982e3025500960078017025a000c01584af04ee0ecc002802507fa113417f80ed02c60c541de885b10ba22148a8802703260b8c03b80a9172604842de846712b2129c5a483d90291009e0968003001e005c0158025089a0bfc0b180ed000a053c0d8827707660cd419d804b01c230540618139005e337c0e18027243a142412580cd0c723d8406480e50079012ea3e800b053e1e8c11e4027825a000c00780170056009422680ed06760bfc0b0800500ba053c0d880e1182a030c02481391d7e1874a3c83391d5e3a5c761804d24710096002800f002e04b4001802b00ba053c0d882770766056c03f807d004e0094982854501b214ec3b680fd0096076c3d980631a4a05f425d8737017202ec13d83b08097003c00b800300ba056c03a84af04ee) (ReplayFast.packedGroup 5 0x8a400582dd00ca016422987090085003600680350032003c3818001004200943a08013020e0a5c52480170171004e274822900fa01fc10c8023004e013c3cb8012804f10243bf81270a81009600a800f0ae60086001808f001b00d400c800f0002003411484e9004201fc28380350002192c0928747022d0066001809d002a00d400c800f000201ac065873b261a01442f3954901790086229806480330004007806b074a00341c1801913560cac0e283ca80330004007800d070601ac1d28c4d121601847b282fb00320544168851d13720744016400d802a522c006400f802a000416e802500160e940078021189a3d9414d8331061607140df82d115421aba010c015001e000416e802500160e9401093892916183c027829d0619003e00082dd004a002c0138021006a022c0f1844d01de014c5c28b2b001e2dda013c003006a000416e800b189a3d9427682b10662568422a8453023a43aa012c03500760b3422680ea801b00543579389071202c2005c0730006005433a83cc800300440058b4f001a1eec4c38aa9029e00ec114802b138e13a459080a1004a2d7c0138001008e2c2a013cb4f014a2bc401e837716a24f9c2dd8349005e2312012c071004d0036005800d0022027a006c00d0023014401a400d8006156c3de898700162aa4052803b076e00346f9826304de2c2c00081f9075e457c008810d12f219e4085400d8076002c4c38aa9076e2d445ae8b4f0b361ef40528343161600041d7915f0eb6024405384b30c8a01f413d81af2995002e0b6804d0006002c0a7832900522a0443087f3007609dc01a8229001a1eec01589c709d2015405080250dca0004082401d85ea0bbc089400d802a000c005832900522a0442e915110b6453413b803500a2003403b86931b7e25645c0400d807600d4028814f01c5002e001832900522a0443087f310ba454401d8277006a00e4005800d005600541c683510dca1ac43ef816309fd003600a84c902c60594172814316fd002e0018329005209dc01d8039150221843f9885d22a2002c00e80030076002c3ad8091021a0ca40148a8110c2200413b803501ce01d417f800d0696568c61e81f2801b00ec005875b001a053c015815700d100ae1238002801b000c00a803b00161d6c0488329005209dc01a8039029e2a044308801045200ac073880300ea15340aa800d2552011403484e9010e4e54059804106b60312020c7bd029e09dc34081130d96164c1cb87208057000c01d8329005209dc01c8a8110c21fcc42e9151003b12f408e939100562e32005c003048e000c194802904ee00ec01a8039029e2a0443087f30452))) (q (ReplayFast.packedGroup 4 0x344994003800600040028007001615341da4007800e0044002848700020cc400740058006156c00a80030002004c0038011022a13a40758229093e00340ff801b034200143a380092a3e005c08880ff003e066c2378057079202846278048802f00340694005801a268c11e81ff000213a4114800d01da00141e285010039004e00a80070022045427480eb0452127c0068001238e150411e863d0262004c1289161006207fc0d080328027005424f81152c222fac26c829f0036135410c811e802304940004007800204940098003000e0044457809c8023005400b82c90002001c6508019002202e4065811900164c3449d401980020f4c00689a52a920a1c62c4017800200d4139823f00a202e2003c0070069004e19b8000800f07fc01d88af021e001c2a0840b0432038a003c00103fe0034003832b0792280c56b819a800f00ec07581ff000e114428680130006003401f87e51e21004e00689a50001001e00a84e9021e000445782290706003414f82bd0e5a1d0400391c727d203cc0ad86310f060ea40444007801a00041d28a05025e001a007c0ed001b00ec00680350452003c51d8064801f00d403e800d001e3d9407491c7053e2e8c1f5844900260b32007c22900ca00d4006800108a6010c14f84ed001e049401b95cc801f) (q (ReplayFast.packedGroup 2 0x31c3f5951f047a29f41558172800b000400680050792066a005c03b0002001c001800b05ba13ac02c400980060034499800f00120004003800d079223bc641400f8012000c006800101f206ea004c001000604940078c0d24d6001c56b800d01f20022007c17b00c9002600689b4800f000419880058006) (ReplayFast.packedGroup 1 0x8003024a001c004803b001615a413c8615001a001424688dd15ae1502006c015001600ec000800711de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36194 : (runProg 6 (evenMask 217) (s36194,get4 s36194 0) p36194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s36194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7309,(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z4547,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1786,Z5549,Z1786,Z1786⟩,⟨(R u49 Z2530 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3677,(R (R Z7538 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1232 84),Z4700,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1951,Z5772,Z1951,Z1951⟩,⟨(R u113 Z2720 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z4130,(R (R Z7740 u64 64) u128 128),Z478⟩,⟨Z1402,(R (R Z5219 u15 15) u79 79),Z1402,Z1402⟩,⟨Z2156,Z6088,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6950,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4326,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z6354,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3046,Z7112,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R (R Z7342 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u118 Z1137 118),Z4583,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1821,Z5585,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6620,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3759,(R (R Z7604 u64 64) u128 128),Z281⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨Z1994,Z5807,Z1994,Z1994⟩,⟨(R u118 Z2779 118),Z6831,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u12 Z522 12),Z4188,Z7806,(R u12 Z522 12)⟩,⟨(R u12 Z1423 12),(R (R Z5236 u15 15) u79 79),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 Z2198 44),Z6130,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2970,Z7006,Z2970,Z2970⟩⟩,⟨⟨Z953,Z4406,Z953,Z953⟩,⟨(R u29 Z1566 29),(R (R Z5300 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2356 109),Z6434,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3080,(R (R Z7144 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,Z7386,(R u65 Z67 65)⟩,⟨Z1175,Z4616,Z1175,Z1175⟩,⟨Z1837,Z5640,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3823,(R (R Z7651 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1345,Z5099,Z1345,Z1345⟩,⟨Z2042,Z5883,Z2042,Z2042⟩,⟨Z2815,(R (R Z6882 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4215 u15 15) u79 79),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1468 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2245 44),Z6184,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2992,Z7044,Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1019 84),Z4452,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1638 80),Z5427,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2396 45),Z6464,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7202,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,Z7510,(R u65 Z116 65)⟩,⟨Z1200,Z4656,Z1200,Z1200⟩,⟨(R Z1869 u108 108),Z5704,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2664 84),Z6734,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3874,Z7697,(R (R u8 Z374 8) u16 16)⟩,⟨Z1380,(R Z5169 u103 103),Z1380,Z1380⟩,⟨(R (R Z2081 u72 72) u103 103),Z6030,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4236 u15 15) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),(R (R Z5268 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z6246,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3026,Z7082,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1035 84),Z4510,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1736,Z5507,Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z6517,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3260 u128 128),Z7244,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7318,(R u65 Z20 65)⟩,⟨(R Z1117 u54 54),(R Z4559 u103 103),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1799,(R Z5559 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6578,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R (R Z7563 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u84 Z1240 84),Z4712,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u118 Z1960 118),Z5779,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2764 118),Z6771,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z502,Z4146,(R (R Z7765 u64 64) u128 128),Z502⟩,⟨Z1407,(R (R Z5223 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2179,(R (R Z6100 u64 64) u128 128),Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z6974,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z906 u20 20),Z4354,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1530 93),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z6392,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3050,Z7119,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,Z7347,(R u1 Z38 1)⟩,⟨Z1142,Z4588,Z1142,Z1142⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,Z3765,(R (R Z7629 u64 64) u128 128),Z291⟩,⟨Z1321,(R (R Z5062 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2000,(R Z5828 u103 103),Z2000,Z2000⟩,⟨(R u118 Z2783 118),Z6839,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4198 u15 15) u79 79),(R (R Z7816 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1432 12),(R (R Z5240 u15 15) u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨Z2978,Z7014,Z2978,Z2978⟩⟩,⟨⟨(R Z959 u20 20),Z4418,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5304 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),(R (R Z6445 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7150,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R (R Z7397 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1182,(R Z4627 u103 103),Z1182,Z1182⟩,⟨Z1848,Z5657,Z1848,Z1848⟩,⟨Z2645,Z6715,Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3829,(R (R Z7659 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1353,Z5122,Z1353,Z1353⟩,⟨(R u8 Z2046 8),Z5958,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2822,Z6887,Z2822,Z2822⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4220 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z5256 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6190,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2996,(R (R Z7052 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u84 Z1023 84),Z4463,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1649 80),Z5458,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6480,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R (R Z3182 u54 54) u64 64),Z7209,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7516,(R u65 Z126 65)⟩,⟨Z1205,Z4663,Z1205,Z1205⟩,⟨(R u109 Z1905 109),Z5747,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2669 84),Z6739,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7708,(R u65 Z434 65)⟩,⟨Z1385,Z5184,Z1385,Z1385⟩,⟨(R u109 Z2110 109),Z6040,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2866 u54 54) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨Z722,(R (R Z4242 u15 15) u79 79),Z722,Z722⟩,⟨(R u93 Z1497 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2305 45),Z6256,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3031,Z7086,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1039 84),Z4519,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1751,(R Z5524 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2512 113),(R (R Z6529 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,Z7257,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7328,(R u65 Z24 65)⟩,⟨(R Z1121 u54 54),Z4566,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1812 u103 103),Z5573,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6592,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z247,Z3729,Z7576,Z247⟩,⟨Z1254,Z4720,Z1254,Z1254⟩,⟨(R u118 Z1967 118),(R Z5791 u103 103),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2771 118),(R (R Z6778 u64 64) u128 128),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z506 u76 76),Z4156,Z7773,(R Z506 u76 76)⟩,⟨Z1411,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1411,Z1411⟩,⟨(R Z2184 u108 108),Z6108,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,Z6986,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z921 84),Z4378,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1534 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6408,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3055 44),Z7126,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,Z7362,(R u1 Z43 1)⟩,⟨Z1155,Z4596,Z1155,Z1155⟩,⟨(R u44 Z1829 44),Z5610,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2603 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3793,Z7635,(R Z295 u72 72)⟩,⟨Z1329,(R (R Z5066 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2032,Z5838,Z2032,Z2032⟩,⟨Z2787,Z6848,Z2787,Z2787⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4203 u15 15) u79 79),(R (R Z7842 u64 64) u128 128),(R Z564 u79 79)⟩,⟨(R u84 Z1444 84),(R (R Z5244 u15 15) u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2234,Z6156,Z2234,Z2234⟩,⟨Z2984,(R (R Z7033 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z969 84),Z4427,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1604 u79 79),(R (R Z5308 u15 15) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2364 109),Z6450,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7169 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7498,(R u1 Z92 1)⟩,⟨Z1191,(R Z4636 u103 103),Z1191,Z1191⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨(R Z2652 u20 20),Z6722,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u8 Z357 8),Z3847,(R (R Z7684 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1357,Z5148,Z1357,Z1357⟩,⟨Z2051,Z5982,Z2051,Z2051⟩,⟨Z2835,Z6891,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4226 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6202,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3000,Z7057,Z3000,Z3000⟩⟩,⟨⟨(R u84 Z1027 84),Z4478,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2476 80),(R (R Z6489 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3232 u64 64),Z7224,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7522,(R u65 Z130 65)⟩,⟨(R u8 Z1215 8),Z4670,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1924,Z5757,Z1924,Z1924⟩,⟨(R u84 Z2673 84),Z6745,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z7721,(R u65 Z447 65)⟩,⟨Z1391,(R (R Z5211 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u109 Z2122 109),Z6058,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,Z6923,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4247 u15 15) u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6278,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,(R (R Z7094 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u29 Z1044 29),Z4527,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z5531,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6536,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3331,(R (R Z7271 u64 64) u128 128),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,Z7335,(R u65 Z28 65)⟩,⟨(R u118 Z1131 118),Z4576,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1817 u103 103),Z5579,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3739,(R (R Z7587 u64 64) u128 128),(R u8 Z262 8)⟩,⟨(R u93 Z1287 93),Z4727,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,Z5796,Z1983,Z1983⟩,⟨(R u118 Z2775 118),Z6818,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z511 u76 76),Z4174,(R (R Z7786 u64 64) u128 128),(R Z511 u76 76)⟩,⟨(R u12 Z1416 12),(R (R Z5231 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2188 u108 108),Z6122,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2959,Z6995,Z2959,Z2959⟩⟩,⟨⟨Z926,(R Z4392 u103 103),Z926,Z926⟩,⟨(R u29 Z1554 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z6416,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u44 Z3066 44),(R (R Z7136 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,Z7373,(R u65 Z63 65)⟩,⟨Z1167,Z4608,Z1167,Z1167⟩,⟨(R u44 Z1833 44),Z5619,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2613 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3799,(R (R Z7642 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1337,(R (R Z5070 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2038,Z5857,Z2038,Z2038⟩,⟨Z2797,Z6861,Z2797,Z2797⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z4210 u15 15) u79 79),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1452,(R (R Z5248 u15 15) u79 79),Z1452,Z1452⟩,⟨(R Z2238 u108 108),(R (R Z6168 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2988,Z7039,Z2988,Z2988⟩⟩,⟨⟨Z988,Z4436,Z988,Z988⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5312 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2384 45),Z6456,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7177,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,Z7502,(R u1 Z102 1)⟩,⟨Z1196,(R Z4644 u103 103),Z1196,Z1196⟩,⟨(R Z1865 u108 108),Z5695,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2660,Z6729,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z365 8),Z3861,Z7689,(R u8 Z365 8)⟩,⟨Z1368,Z5160,Z1368,Z1368⟩,⟨Z2073,Z6006,Z2073,Z2073⟩,⟨(R Z2839 u103 103),Z6897,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4232 u15 15) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5264 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6238,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3012,Z7064,Z3012,Z3012⟩⟩,⟨⟨(R u84 Z1031 84),Z4498,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5495,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),Z6496,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3237,Z7230,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3651,(R (R Z7530 u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1223 u20 20),Z4682,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z1947 u54 54),(R Z5765 u103 103),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6752,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u12 Z462 12),Z3886,(R (R Z7731 u64 64) u128 128),(R u12 Z462 12)⟩,⟨Z1395,(R (R Z5215 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u44 Z2147 44),Z6068,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u118 Z2882 118),(R (R Z6931 u64 64) u128 128),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4252 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z5280 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6288,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,Z7107,Z3042,Z3042⟩⟩,⟨⟨(R u93 Z1070 93),Z4542,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5542,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6556,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,(R (R Z7291 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3397,Z7310,(R u1 Z11 1)⟩,⟨Z1091,Z4550,Z1091,Z1091⟩,⟨Z1788,Z5550,Z1788,Z1788⟩,⟨(R u49 Z2531 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,(R (R Z7545 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u84 Z1234 84),Z4704,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u118 Z1953 118),Z5776,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2726 113),Z6766,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z491,Z4134,Z7742,Z491⟩,⟨Z1404,(R (R Z5220 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2170,Z6092,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,Z4332,Z883,Z883⟩,⟨(R u93 Z1527 93),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3047,Z7114,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,Z7343,(R u65 Z34 65)⟩,⟨(R u118 Z1139 118),Z4584,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1822,Z5586,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6624,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,Z3762,Z7608,Z282⟩,⟨Z1307,(R (R Z5058 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1996,(R Z5823 u103 103),Z1996,Z1996⟩,⟨(R u118 Z2780 118),Z6833,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z554,(R (R Z4194 u15 15) u79 79),(R (R Z7807 u64 64) u128 128),Z554⟩,⟨(R u12 Z1425 12),(R (R Z5237 u15 15) u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 Z2199 44),Z6132,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2973,Z7007,Z2973,Z2973⟩⟩,⟨⟨Z954,Z4408,Z954,Z954⟩,⟨(R u29 Z1568 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z6436,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3082,Z7146,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R (R Z7387 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1177,Z4619,Z1177,Z1177⟩,⟨(R u44 Z1838 44),Z5642,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2626,(R (R Z6712 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3826,Z7652,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1347,Z5117,Z1347,Z1347⟩,⟨(R u8 Z2043 8),Z5907,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2817,(R (R Z6883 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4216 u15 15) u79 79),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1470 29),(R (R Z5253 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6186,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2993,Z7045,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1020 84),Z4455,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1640 80),Z5430,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2409 109),Z6470,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,Z7203,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R Z7511 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1201,Z4659,Z1201,Z1201⟩,⟨(R Z1870 u108 108),Z5713,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2665,Z6736,Z2665,Z2665⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3875,Z7703,(R (R u8 Z377 8) u16 16)⟩,⟨Z1382,Z5172,Z1382,Z1382⟩,⟨(R Z2082 u72 72),Z6032,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z2862 u54 54) u64 64),Z6908,(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4238 u15 15) u79 79),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),Z6248,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3028,Z7083,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1036 84),Z4514,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1737,Z5511,Z1737,Z1737⟩,⟨(R u113 Z2509 113),Z6520,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3261 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R (R Z7319 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1118 u54 54),(R Z4560 u103 103),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1800,(R Z5560 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z6580,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R (R Z7565 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1242,Z4714,Z1242,Z1242⟩,⟨(R u118 Z1962 118),Z5785,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2768 118),Z6773,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z503,Z4148,(R (R Z7767 u64 64) u128 128),Z503⟩,⟨Z1408,(R (R Z5224 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2180,Z6102,Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z6979,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4362,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),(R (R (R Z5289 u15 15) u79 79) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z7120,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,Z7351,(R u1 Z39 1)⟩,⟨Z1148,(R Z4591 u103 103),Z1148,Z1148⟩,⟨(R u44 Z1826 44),Z5595,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2590 49),Z6660,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,Z3767,(R (R Z7631 u64 64) u128 128),Z292⟩,⟨Z1322,(R (R Z5063 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2001,(R Z5832 u103 103),Z2001,Z2001⟩,⟨(R u118 Z2784 118),Z6840,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4199 u15 15) u79 79),(R (R Z7817 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨Z1440,(R (R Z5241 u15 15) u79 79),Z1440,Z1440⟩,⟨Z2231,Z6146,Z2231,Z2231⟩,⟨Z2979,(R (R Z7015 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z960 u20 20),Z4420,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5305 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z7489,Z88⟩,⟨Z1183,(R Z4628 u103 103),Z1183,Z1183⟩,⟨Z1850,Z5660,Z1850,Z1850⟩,⟨Z2649,Z6719,Z2649,Z2649⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3830,Z7663,(R (R Z352 u79 79) u103 103)⟩,⟨Z1354,Z5123,Z1354,Z1354⟩,⟨(R u8 Z2048 8),Z5960,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2828,Z6888,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1475 29),(R (R Z5257 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6192,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2997,Z7054,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1024 84),Z4466,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1654 u128 128),Z5460,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2435,Z6484,Z2435,Z2435⟩,⟨(R u118 Z3202 118),Z7212,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,Z7519,(R u65 Z127 65)⟩,⟨(R u8 Z1209 8),Z4664,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1906 109),Z5751,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2670 84),Z6740,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7710,(R u65 Z440 65)⟩,⟨Z1388,Z5186,Z1388,Z1388⟩,⟨(R u109 Z2115 109),Z6045,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u118 Z2867 118),Z6918,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4243 u15 15) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1498 93),(R (R Z5273 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2310 45),Z6258,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3032,Z7089,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1040 84),Z4520,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨(R u113 Z2513 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,(R (R Z7264 u64 64) u128 128),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R (R Z7331 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1124,Z4568,Z1124,Z1124⟩,⟨(R Z1813 u103 103),Z5576,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6596,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u8 Z250 8),Z3733,(R (R Z7577 u64 64) u128 128),(R u8 Z250 8)⟩,⟨(R u29 Z1255 29),Z4722,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R Z5792 u103 103),Z1968,Z1968⟩,⟨(R u118 Z2772 118),(R (R Z6805 u64 64) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4160 u103 103),Z7774,(R Z507 u76 76)⟩,⟨Z1412,(R (R Z5228 u15 15) u79 79),Z1412,Z1412⟩,⟨(R Z2185 u108 108),Z6114,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2952,Z6989,Z2952,Z2952⟩⟩,⟨⟨(R u84 Z922 84),Z4382,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1535 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u44 Z3060 44),(R (R Z7127 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,Z7364,(R u1 Z44 1)⟩,⟨Z1156,Z4602,Z1156,Z1156⟩,⟨Z1830,Z5611,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3794,Z7639,(R Z296 u72 72)⟩,⟨Z1330,(R (R Z5067 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2033,Z5840,Z2033,Z2033⟩,⟨Z2794,Z6850,Z2794,Z2794⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4204 u15 15) u79 79),(R (R Z7852 u64 64) u128 128),(R u12 Z567 12)⟩,⟨Z1446,(R (R Z5245 u15 15) u79 79),Z1446,Z1446⟩,⟨Z2235,Z6160,Z2235,Z2235⟩,⟨Z2985,(R (R Z7035 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u84 Z970 84),Z4431,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1606,(R (R Z5309 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z6451,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7171 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,Z7499,(R u1 Z99 1)⟩,⟨Z1193,(R Z4638 u103 103),Z1193,Z1193⟩,⟨Z1857,Z5671,Z1857,Z1857⟩,⟨(R Z2653 u20 20),Z6723,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u8 Z359 8),Z3854,(R (R Z7686 u64 64) u128 128),(R u8 Z359 8)⟩,⟨Z1358,Z5150,Z1358,Z1358⟩,⟨Z2067,Z5990,Z2067,Z2067⟩,⟨(R Z2836 u103 103),Z6892,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4227 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5261 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6224,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3005,Z7059,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1028 84),Z4479,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5475,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6490 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3233 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3642,Z7525,Z139⟩,⟨Z1216,Z4671,Z1216,Z1216⟩,⟨Z1937,(R Z5761 u103 103),Z1937,Z1937⟩,⟨(R u84 Z2674 84),Z6746,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R (R Z7722 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1392,(R (R Z5212 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u109 Z2128 109),Z6062,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2876,Z6924,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4248 u15 15) u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6280,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,Z7096,Z3037,Z3037⟩⟩,⟨⟨(R u29 Z1050 29),Z4531,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1759,Z5536,Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z6538,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,(R (R Z7282 u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,Z7339,(R u65 Z29 65)⟩,⟨(R u118 Z1134 118),Z4578,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨Z2575,Z6606,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z263 8),Z3741,Z7595,(R u8 Z263 8)⟩,⟨(R u93 Z1292 93),Z4728,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,Z5800,Z1984,Z1984⟩,⟨(R u118 Z2776 118),Z6821,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z512,Z4175,(R (R Z7793 u64 64) u128 128),Z512⟩,⟨Z1417,(R (R Z5232 u15 15) u79 79),Z1417,Z1417⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨Z2962,(R (R Z7000 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z927,Z4394,Z927,Z927⟩,⟨(R u29 Z1555 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z6418,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3067,Z7137,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,Z7374,(R u65 Z64 65)⟩,⟨Z1170,Z4610,Z1170,Z1170⟩,⟨Z1834,(R Z5627 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3800,Z7643,Z300⟩,⟨Z1341,(R (R Z5072 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u8 Z2039 8),Z5859,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2801,(R (R Z6862 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z4211 u15 15) u79 79),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u84 Z1454 84),(R (R Z5249 u15 15) u79 79),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2239 u108 108),Z6170,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2989,Z7040,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4439 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5420,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2385 45),Z6458,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7180,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7503,(R u1 Z103 1)⟩,⟨Z1197,(R Z4647 u103 103),Z1197,Z1197⟩,⟨(R Z1866 u108 108),Z5699,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2661 84),(R (R Z6730 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z366 8),Z3866,Z7691,(R u8 Z366 8)⟩,⟨Z1369,Z5162,Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6025 u64 64) u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2840,Z6898,Z2840,Z2840⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4233 u15 15) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5265 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6241,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3017,Z7065,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z1032 84),Z4502,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5496,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6500,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3254,(R (R Z7237 u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3671,Z7533,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u84 Z1228 84),Z4684,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1948 u54 54),(R Z5767 u103 103),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6756,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4122 u15 15) u79 79),(R (R Z7732 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1396,(R (R Z5216 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u44 Z2150 44),Z6072,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2885,Z6946,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4314,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5281 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z7108,Z3043,Z3043⟩⟩,⟨⟨(R u93 Z1076 93),Z4543,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5543 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R (R Z7292 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3399,Z7311,(R u1 Z18 1)⟩,⟨Z1095,Z4555,Z1095,Z1095⟩,⟨Z1789,(R Z5551 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6570,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,Z7555,(R u65 Z226 65)⟩,⟨Z1236,Z4710,Z1236,Z1236⟩,⟨(R u118 Z1956 118),Z5777,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2762 118),Z6767,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z492,Z4138,(R (R Z7747 u64 64) u128 128),Z492⟩,⟨Z1405,(R (R Z5221 u15 15) u79 79),Z1405,Z1405⟩,⟨Z2171,Z6096,Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z6971,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z900,Z4334,Z900,Z900⟩,⟨(R u93 Z1528 93),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3048,(R (R Z7117 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7344,Z35⟩,⟨(R u118 Z1140 118),Z4586,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u44 Z1823 44),Z5587,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2587 49),(R (R Z6625 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3763,(R (R Z7611 u64 64) u128 128),Z283⟩,⟨Z1309,(R (R Z5059 u15 15) u79 79),Z1309,Z1309⟩,⟨Z1998,(R Z5824 u103 103),Z1998,Z1998⟩,⟨(R u118 Z2781 118),Z6835,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z558,(R (R Z4195 u15 15) u79 79),Z7813,Z558⟩,⟨Z1426,(R (R Z5238 u15 15) u79 79),Z1426,Z1426⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨Z2975,(R (R Z7008 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z957 u20 20),Z4410,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3087,Z7148,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,(R (R Z7394 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1180,(R Z4623 u103 103),Z1180,Z1180⟩,⟨Z1845,Z5643,Z1845,Z1845⟩,⟨Z2628,Z6713,Z2628,Z2628⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3827,Z7654,(R (R Z349 u72 72) u103 103)⟩,⟨Z1348,Z5118,Z1348,Z1348⟩,⟨Z2044,Z5954,Z2044,Z2044⟩,⟨Z2818,Z6884,Z2818,Z2818⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4218 u15 15) u79 79),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z5254 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2247 44),Z6188,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2994,Z7047,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1021 84),Z4458,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1644 80),Z5433,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2411 109),Z6472,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3180 u54 54) u64 64),Z7204,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7512,(R u65 Z118 65)⟩,⟨Z1203,Z4660,Z1203,Z1203⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,⟨(R u84 Z2667 84),Z6737,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3876,(R (R Z7704 u64 64) u128 128),(R (R u8 Z378 8) u16 16)⟩,⟨Z1383,Z5179,Z1383,Z1383⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R (R Z2864 u54 54) u64 64),Z6909,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4239 u15 15) u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),(R (R Z5270 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),Z6252,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3029,Z7084,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1037 84),Z4515,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1749,Z5516,Z1749,Z1749⟩,⟨(R u113 Z2510 113),Z6524,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,Z7254,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7320,(R u65 Z22 65)⟩,⟨(R Z1119 u54 54),Z4563,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1801,(R Z5561 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z6586,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,Z7567,(R u65 Z239 65)⟩,⟨(R u84 Z1245 84),Z4716,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1963,Z5787,Z1963,Z1963⟩,⟨(R u118 Z2769 118),Z6776,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z504,Z4152,Z7770,Z504⟩,⟨Z1409,(R (R Z5225 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2182,Z6105,Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z908,Z4370,Z908,Z908⟩,⟨(R u93 Z1532 93),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6402,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,Z7122,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3530,(R (R Z7352 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1153,(R Z4592 u103 103),Z1153,Z1153⟩,⟨(R u44 Z1827 44),Z5605,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,Z3773,Z7633,Z293⟩,⟨Z1323,(R (R Z5064 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2002,(R Z5835 u103 103),Z2002,Z2002⟩,⟨(R u118 Z2785 118),Z6842,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4200 u15 15) u79 79),Z7840,(R Z562 u76 76)⟩,⟨(R u84 Z1441 84),(R (R Z5242 u15 15) u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,Z6148,Z2232,Z2232⟩,⟨Z2982,Z7024,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z967 84),Z4422,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1592 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2362 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7161,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7490,(R u1 Z89 1)⟩,⟨Z1184,(R Z4632 u103 103),Z1184,Z1184⟩,⟨Z1851,Z5662,Z1851,Z1851⟩,⟨(R Z2650 u20 20),Z6720,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z354 8),Z3831,(R (R Z7666 u64 64) u128 128),(R u8 Z354 8)⟩,⟨Z1355,Z5132,Z1355,Z1355⟩,⟨(R u8 Z2049 8),Z5966,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2831,Z6889,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5258 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6194,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2998,Z7055,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z1025 84),Z4470,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5464,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6486,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),Z7213,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7520,(R u65 Z128 65)⟩,⟨Z1210,Z4666,Z1210,Z1210⟩,⟨(R u109 Z1917 109),(R Z5753 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2671,Z6742,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R (R Z7711 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5208 u15 15) u79 79),Z1389,Z1389⟩,⟨(R u109 Z2116 109),Z6046,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u118 Z2869 118),Z6920,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4244 u15 15) u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5274 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),Z6260,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3033,Z7092,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4522 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1753,Z5527,Z1753,Z1753⟩,⟨(R u113 Z2514 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,Z7266,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7332,(R u65 Z26 65)⟩,⟨(R u118 Z1125 118),Z4572,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1814 u103 103),Z5577,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6597 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3735,Z7578,(R u8 Z259 8)⟩,⟨(R u93 Z1281 93),Z4723,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u118 Z1969 118),(R Z5793 u103 103),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2773 118),Z6816,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z508 u76 76),Z4162,(R (R Z7775 u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1413,(R (R Z5229 u15 15) u79 79),Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z6118,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2956,(R (R Z6991 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨(R u84 Z923 84),Z4384,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1536 93),(R (R Z5294 u15 15) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3061,Z7128,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R (R Z7369 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1158,Z4604,Z1158,Z1158⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3795,Z7640,(R Z297 u72 72)⟩,⟨Z1335,(R (R Z5068 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u8 Z2034 8),Z5853,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2795,(R (R Z6855 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4206 u15 15) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u84 Z1448 84),(R (R Z5246 u15 15) u79 79),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2236 u108 108),Z6164,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2986,(R (R Z7036 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z971 84),Z4434,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1627 u16 16),(R (R Z5310 u15 15) u79 79),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2382,Z6452,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7172 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R Z7500 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1194,(R Z4639 u103 103),Z1194,Z1194⟩,⟨Z1860,Z5674,Z1860,Z1860⟩,⟨(R Z2654 u20 20),Z6725,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u8 Z360 8),Z3855,(R (R Z7687 u64 64) u128 128),(R u8 Z360 8)⟩,⟨Z1359,Z5158,Z1359,Z1359⟩,⟨Z2068,Z5994,Z2068,Z2068⟩,⟨(R Z2837 u103 103),Z6893,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z671,(R (R Z4230 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1486 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6228,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3006,Z7060,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1029 84),Z4486,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5476,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),Z7227,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7528,Z141⟩,⟨(R u8 Z1217 8),Z4679,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1945 u54 54),(R Z5763 u103 103),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2675,(R (R Z6747 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z455,Z3884,(R (R Z7729 u64 64) u128 128),Z455⟩,⟨Z1393,(R (R Z5213 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2133,Z6064,Z2133,Z2133⟩,⟨(R u118 Z2878 118),Z6929,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4250 u15 15) u79 79),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6284,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,Z7098,Z3038,Z3038⟩⟩,⟨⟨(R u29 Z1051 29),Z4538,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1760,Z5538,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6546,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R (R Z7289 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,Z7340,(R u65 Z30 65)⟩,⟨Z1135,Z4579,Z1135,Z1135⟩,⟨Z1819,Z5581,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6614,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z3756,(R (R Z7596 u64 64) u128 128),Z267⟩,⟨(R u93 Z1293 93),Z4730,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,Z5804,Z1987,Z1987⟩,⟨(R u118 Z2777 118),(R (R Z6828 u64 64) u128 128),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u12 Z515 12),Z4176,(R (R Z7795 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u12 Z1419 12),(R (R Z5233 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 Z2191 44),Z6126,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2965,Z7001,Z2965,Z2965⟩⟩,⟨⟨Z934,Z4398,Z934,Z934⟩,⟨(R u29 Z1557 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z6420,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u44 Z3068 44),Z7139,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,Z7375,(R u65 Z65 65)⟩,⟨Z1171,Z4611,Z1171,Z1171⟩,⟨(R u44 Z1835 44),Z5632,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3803,Z7644,(R u8 Z306 8)⟩,⟨Z1343,Z5092,Z1343,Z1343⟩,⟨(R u8 Z2040 8),Z5867,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2804,(R (R Z6873 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4212 u15 15) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u84 Z1457 84),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2240 u108 108),Z6180,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,Z7041,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1017 84),Z4442,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5421,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),Z6460,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7185,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7506,(R u1 Z104 1)⟩,⟨Z1198,(R Z4648 u103 103),Z1198,Z1198⟩,⟨Z1867,Z5701,Z1867,Z1867⟩,⟨Z2662,Z6731,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z369 8),Z3868,Z7693,(R u8 Z369 8)⟩,⟨Z1370,(R Z5166 u103 103),Z1370,Z1370⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6026 u64 64) u128 128),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2846,(R (R Z6900 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4234 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2263 44),Z6242,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3018,Z7066,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1033 84),Z4506,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1712,Z5498,Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6504,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u128 128),Z7238,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3672,Z7536,(R u84 Z177 84)⟩,⟨Z1229,Z4687,Z1229,Z1229⟩,⟨(R Z1949 u54 54),Z5768,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6760,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4123 u15 15) u79 79),Z7733,(R u12 Z472 12)⟩,⟨Z1400,(R (R Z5217 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u44 Z2151 44),Z6077,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2891 u128 128),Z6947,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4319,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5282 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z7109,Z3044,Z3044⟩⟩,⟨⟨(R u93 Z1077 93),Z4544,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6564,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3392,Z7307,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7314,(R u65 Z19 65)⟩,⟨Z1107,Z4556,Z1107,Z1107⟩,⟨Z1791,Z5558,Z1791,Z1791⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6572,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R (R Z7556 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u84 Z1238 84),Z4711,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1957,Z5778,Z1957,Z1957⟩,⟨(R u118 Z2763 118),Z6768,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z495,Z4142,(R (R Z7758 u64 64) u128 128),Z495⟩,⟨Z1406,(R (R Z5222 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2172,(R (R Z6098 u64 64) u128 128),Z2172,Z2172⟩,⟨(R u113 Z2928 113),Z6973,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z901,(R Z4340 u103 103),Z901,Z901⟩,⟨(R u93 Z1529 93),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z6366,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3049,Z7118,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z7345,(R u1 Z36 1)⟩,⟨(R u118 Z1141 118),Z4587,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1824,Z5592,Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,Z3764,(R (R Z7622 u64 64) u128 128),Z290⟩,⟨Z1316,(R (R Z5060 u15 15) u79 79),Z1316,Z1316⟩,⟨Z1999,(R Z5827 u103 103),Z1999,Z1999⟩,⟨(R u118 Z2782 118),(R (R Z6838 u64 64) u128 128),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4196 u15 15) u79 79),(R (R Z7814 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1429 12),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2229,Z6136,Z2229,Z2229⟩,⟨Z2976,Z7013,Z2976,Z2976⟩⟩,⟨⟨(R Z958 u20 20),Z4414,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5303 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6444,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3093,Z7149,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R (R Z7396 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1181,(R Z4624 u103 103),Z1181,Z1181⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨Z2633,Z6714,Z2633,Z2633⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3828,Z7658,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1349,Z5121,Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z5956,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2820,Z6885,Z2820,Z2820⟩⟩,⟨⟨Z618,(R (R Z4219 u15 15) u79 79),Z618,Z618⟩,⟨(R u29 Z1473 29),(R (R Z5255 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2248 44),Z6189,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2995,Z7049,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z1022 84),Z4462,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u80 Z1646 80),Z5448,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2420 109),Z6478,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3181 u64 64),Z7206,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,Z7513,(R u65 Z125 65)⟩,⟨(R u8 Z1204 8),Z4662,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z1873 45),Z5742,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2668,Z6738,Z2668,Z2668⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3877,Z7706,(R (R u8 Z379 8) u16 16)⟩,⟨Z1384,Z5182,Z1384,Z1384⟩,⟨(R u45 Z2084 45),Z6038,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2865 u64 64),Z6915,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4240 u15 15) u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),Z6254,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3030,Z7085,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1038 84),Z4518,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u113 Z2511 113),Z6528,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R (R Z7256 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7322,(R u65 Z23 65)⟩,⟨(R Z1120 u54 54),Z4564,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1811,(R Z5563 u103 103),Z1811,Z1811⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6588,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z244,Z3689,Z7570,Z244⟩,⟨(R Z1251 u72 72),Z4718,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u118 Z1966 118),(R Z5790 u103 103),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2770 118),Z6777,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z505,Z4154,Z7772,Z505⟩,⟨Z1410,(R (R Z5226 u15 15) u79 79),Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z6106,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,Z6984,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z920 84),Z4374,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1533 93),(R (R (R Z5291 u15 15) u79 79) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6404,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3054,Z7124,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R (R Z7361 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1154,Z4595,Z1154,Z1154⟩,⟨Z1828,Z5608,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3774,Z7634,(R Z294 u72 72)⟩,⟨Z1327,(R (R (R Z5065 u15 15) u79 79) u103 103),Z1327,Z1327⟩,⟨Z2030,(R Z5836 u103 103),Z2030,Z2030⟩,⟨(R u118 Z2786 118),(R (R Z6847 u64 64) u128 128),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4202 u15 15) u79 79),(R (R Z7841 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨Z1443,(R (R Z5243 u15 15) u79 79),Z1443,Z1443⟩,⟨Z2233,Z6154,Z2233,Z2233⟩,⟨Z2983,(R (R Z7026 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z968 84),Z4426,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1594 93),(R (R Z5307 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),Z6449,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3102 u108 108),(R (R Z7162 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z7492,(R u1 Z91 1)⟩,⟨Z1190,(R Z4634 u103 103),Z1190,Z1190⟩,⟨Z1854,(R Z5664 u103 103),Z1854,Z1854⟩,⟨(R Z2651 u20 20),Z6721,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z356 8),Z3832,(R (R Z7677 u64 64) u128 128),(R u8 Z356 8)⟩,⟨Z1356,Z5133,Z1356,Z1356⟩,⟨(R u8 Z2050 8),Z5978,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2834 u103 103),Z6890,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z5259 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2254 44),Z6200,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2999,Z7056,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1026 84),Z4474,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2470 80),Z6488,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3211,(R (R Z7214 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R (R Z7521 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u8 Z1211 8),Z4668,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1920 u103 103),Z5754,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2672 84),Z6744,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7720,(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5209 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u109 Z2121 109),Z6054,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u118 Z2870 118),Z6921,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4246 u15 15) u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6272,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z7093,Z3034,Z3034⟩⟩,⟨⟨Z1042,(R Z4524 u103 103),Z1042,Z1042⟩,⟨Z1755,Z5528,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6534,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z7268,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7334,(R u65 Z27 65)⟩,⟨(R u118 Z1128 118),Z4575,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1815,Z5578,Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3738,Z7580,(R u8 Z261 8)⟩,⟨(R u93 Z1286 93),Z4724,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R Z5795 u103 103),Z1972,Z1972⟩,⟨(R u118 Z2774 118),(R (R Z6817 u64 64) u128 128),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z509 u76 76),Z4164,Z7785,(R Z509 u76 76)⟩,⟨Z1414,(R (R Z5230 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨Z2958,Z6992,Z2958,Z2958⟩⟩,⟨⟨(R u84 Z924 84),Z4386,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1553,(R (R Z5295 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z6414,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u44 Z3062 44),Z7131,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7371,(R u65 Z62 65)⟩,⟨Z1161,Z4607,Z1161,Z1161⟩,⟨(R u44 Z1832 44),Z5618,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2612 113),(R (R Z6697 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z3797,Z7641,Z298⟩,⟨Z1336,(R (R Z5069 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u8 Z2037 8),Z5854,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2796,Z6857,Z2796,Z2796⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z4208 u15 15) u79 79),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u84 Z1450 84),(R (R Z5247 u15 15) u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2237 u108 108),(R (R Z6166 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2987,Z7037,Z2987,Z2987⟩⟩,⟨⟨Z980,Z4435,Z980,Z980⟩,⟨(R Z1628 u64 64),(R (R Z5311 u15 15) u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2383 45),Z6454,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7176,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7501,(R u1 Z101 1)⟩,⟨Z1195,(R Z4640 u103 103),Z1195,Z1195⟩,⟨Z1863,Z5694,Z1863,Z1863⟩,⟨Z2659,Z6727,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z363 8),Z3857,Z7688,(R u8 Z363 8)⟩,⟨Z1360,Z5159,Z1360,Z1360⟩,⟨Z2070,Z5998,Z2070,Z2070⟩,⟨(R Z2838 u103 103),Z6895,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4231 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z6232 u64 64) u128 128),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3009,Z7062,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1030 84),Z4494,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5478,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z6494,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3235 u64 64),Z7229,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3649,Z7529,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1221 8),Z4680,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1946,(R Z5764 u103 103),Z1946,Z1946⟩,⟨(R Z2705 u54 54),Z6748,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨Z459,Z3885,Z7730,Z459⟩,⟨Z1394,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1394,Z1394⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨(R u118 Z2879 118),Z6930,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4251 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6286,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,(R (R Z7106 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u29 Z1056 29),Z4540,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1761,Z5539,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6554,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,Z7290,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,Z7341,(R u65 Z31 65)⟩,⟨(R u118 Z1136 118),Z4580,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u44 Z1820 44),Z5584,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),Z6616,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z272,Z3758,Z7597,Z272⟩,⟨(R u93 Z1299 93),Z4731,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1989,Z5806,Z1989,Z1989⟩,⟨(R u118 Z2778 118),Z6829,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u12 Z520 12),Z4180,(R (R Z7796 u64 64) u128 128),(R u12 Z520 12)⟩,⟨Z1420,(R (R Z5234 u15 15) u79 79),Z1420,Z1420⟩,⟨(R u44 Z2197 44),Z6128,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2967,Z7003,Z2967,Z2967⟩⟩,⟨⟨Z936,Z4402,Z936,Z936⟩,⟨(R u29 Z1564 29),(R (R Z5299 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z6428,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u44 Z3072 44),Z7143,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R (R Z7376 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1172,Z4612,Z1172,Z1172⟩,⟨(R u44 Z1836 44),Z5638,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2616 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3809,Z7646,(R u8 Z310 8)⟩,⟨Z1344,Z5096,Z1344,Z1344⟩,⟨Z2041,Z5870,Z2041,Z2041⟩,⟨Z2807,(R (R Z6880 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4214 u15 15) u79 79),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1462 u76 76),(R (R Z5251 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨Z2991,Z7042,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1018 84),Z4444,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5425,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),Z6462,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7187 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7509,(R u65 Z115 65)⟩,⟨Z1199,Z4651,Z1199,Z1199⟩,⟨(R Z1868 u108 108),Z5702,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2663 84),Z6732,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z372 8),Z3873,(R (R Z7696 u64 64) u128 128),(R u8 Z372 8)⟩,⟨Z1375,(R Z5167 u103 103),Z1375,Z1375⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6028 u64 64) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2847,Z6901,Z2847,Z2847⟩⟩,⟨⟨Z696,(R (R Z4235 u15 15) u79 79),Z696,Z696⟩,⟨(R u93 Z1491 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),Z6244,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3023,(R (R Z7067 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1034 84),Z4507,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z6512,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3259 u128 128),Z7242,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3675,Z7537,(R u84 Z183 84)⟩,⟨Z1231,Z4691,Z1231,Z1231⟩,⟨(R Z1950 u54 54),Z5770,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2719 113),Z6762,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4124 u15 15) u79 79),Z7735,(R u12 Z475 12)⟩,⟨Z1401,(R (R Z5218 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u44 Z2152 44),Z6078,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2893,Z6948,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4322,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,Z7110,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1082 93),Z4546,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5548,Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R (R Z6565 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3393,Z7308,Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36194 ok36194)
