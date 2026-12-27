import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28079 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 8855220868584682405918) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1433647) (lf 1044920335634071572) (lf 1433647) (lf 1433647)) (node (lf 16107839688) (lf 5534689832924518449166) (lf 16107839688) (lf 16107839688)) (lf 112434676557187077582258228)) (node (node (lf 11476787339) (lf 123159530176596) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 1130534360702631992) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826971) (lf 9076626829067826954262) (lf 1826971) (lf 1826971)) (lf 136905775456441)) (node (node (lf 954848892909928580) (lf 7896107283534492270646) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499755) (lf 6493920521460625080328) (lf 499755) (lf 499755)) (node (lf 15906676901) (lf 1099005866386817128) (lf 15906676901) (lf 15906676901)) (lf 3162407)) (node (node (lf 12886196380) (lf 1071941932593037320) (lf 12886196380) (lf 12886196380)) (node (lf 12953526449) (lf 5460875833932270125068) (lf 12953526449) (lf 12953526449)) (lf 132507057873069) (lf 3162487))) (node (node (node (lf 2483200005) (lf 9298275992726942973982) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 1130537656955863062) (lf 105015240155279) (lf 105015240155279)) (node (lf 117112149942421) (lf 8560081961807954444302) (lf 117112149942421) (lf 117112149942421)) (lf 139104664330421)) (node (node (lf 94568470126730) (lf 7822203208151649861676) (lf 94568470126730) (lf 94568470126730)) (node (lf 9002857884217955877012) (lf 1130531063107223622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305045) (lf 1071971071530221604) (lf 15101305045) (lf 15101305045)) (lf 8389566573)) (node (node (lf 118209782145159) (lf 9298113886230101524552) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 8559964864919107715080) (lf 1466523) (lf 1466523)) (lf 16040927463) (lf 3424567)) (node (node (lf 1026919682631049348) (lf 882790748511567884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127007083520135) (lf 8707529812508821061644) (lf 127007083520135) (lf 127007083520135)) (lf 132507192058031) (lf 6346391615862070296604))) (node (node (node (lf 1543577607) (lf 136351119769646) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 1062940781927301158) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116164807) (lf 8707538824106122330132) (lf 135804116164807) (lf 135804116164807)) (lf 136905775440087)) (node (node (lf 783713206178758790) (lf 9150666019036560490540) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 1130537662458789992) (lf 135802102669463) (lf 135802102669463)) (node (lf 794717) (lf 8560181059691454447664) (lf 794717) (lf 794717)) (lf 8120967233)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 7305703361494888349704) (lf 8389107741) (lf 8389107741)) (lf 13282196222757368004680) (lf 3211591)) (node (node (lf 15772000427) (lf 698140415144149006) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 8560027917512914272268) (lf 57729259970569) (lf 57729259970569)) (lf 7584194609) (lf 9297942725255005323292))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (node (lf 131954281685166) (lf 1062946279485440048) (lf 131954281685166) (lf 131954281685166)) (node (lf 794709) (lf 1062963871201722388) (lf 794709) (lf 794709)) (lf 991351)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 7231754255613330292744) (lf 3825655861) (lf 3825655861)) (node (lf 7315726437) (lf 9076861034940148318264) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 14832345229) (lf 747682759421771784) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 9002893888271801679880) (lf 4228309023) (lf 4228309023)) (lf 1925227) (lf 3318163)) (node (node (lf 130303739125925) (lf 1130534357884059662) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 8560117989505461846028) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1085498367650955440) (lf 138548935098396)))) (node (node (node (node (lf 1138823) (lf 98966650126366) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 1130534358286712852) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 6124994650483552600078) (lf 5839167571) (lf 5839167571)) (lf 136905641320661)) (node (node (lf 1155085) (lf 1736788) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 1130512371275055172) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056395) (lf 8781541974282720559126) (lf 2056395) (lf 2056395)) (lf 136905708437688)) (node (node (lf 954862087519248516) (lf 117659958689846) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1007659) (lf 936830095480487944) (lf 1007659) (lf 1007659)) (node (lf 9003074085041038983332) (lf 9076897092324469669996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391789)) (node (node (lf 15033958556) (lf 1107970729612066824) (lf 15033958556) (lf 15033958556)) (node (lf 11953940565910847266820) (lf 6789041407241773760524) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 139104396091565) (lf 3277175))) (node (node (node (lf 10000343173) (lf 98967589650476) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 114360216412196) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 8707745986390446866446) (lf 134704470204565) (lf 134704470204565)) (lf 9150688575524852891828)) (node (node (lf 3154239499) (lf 9297969755648862617644) (lf 3154239499) (lf 3154239499)) (node (lf 65424767508519) (lf 1130534361642156102) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832803997) (lf 7305739406784581795878) (lf 14832803997) (lf 14832803997)) (lf 1139548161054703804)) (node (node (lf 963870385950048390) (lf 9150548947436481200212) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 9076473698983914684424) (lf 2056347) (lf 2056347)) (lf 16577847527) (lf 3375425)) (node (node (lf 10847144912193109417990) (lf 138002669076492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457260597382) (lf 6789077436038792790028) (lf 126457260597382) (lf 126457260597382)) (lf 131957436268718) (lf 98966515908636))) (node (node (node (lf 2617368583) (lf 105565196386356) (lf 2617368583) (lf 2617368583)) (node (lf 7583703087) (lf 1130537658029604902) (lf 7583703087) (lf 7583703087)) (node (lf 122609976533143) (lf 7231916391796985692180) (lf 122609976533143) (lf 122609976533143)) (lf 135805189939383)) (node (node (lf 3288440841) (lf 136350985551916) (lf 3288440841) (lf 3288440841)) (node (lf 105015642742935) (lf 1130537662727225452) (lf 105015642742935) (lf 105015642742935)) (node (lf 843877) (lf 9076861030542101807152) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 1302683) (lf 137999849668635) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 7231952413996934955016) (lf 16980123837) (lf 16980123837)) (lf 132506789404873) (lf 3375437)) (node (node (lf 1053937981860438154) (lf 792718756098211854) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 110514274869385) (lf 7231871351402665394188) (lf 110514274869385) (lf 110514274869385)) (lf 132507192107185) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 1098975076504469552) (lf 12282405043) (lf 12282405043)) (node (lf 991329) (lf 6494001593950499291158) (lf 991329) (lf 991329)) (lf 8121147449)) (node (node (lf 3557007381) (lf 9150404814656219037748) (lf 3557007381) (lf 3557007381)) (node (lf 8120639541) (lf 8707493781512778776584) (lf 8120639541) (lf 8120639541)) (node (lf 7852630117) (lf 9076689904751377694788) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 10551816850382935736334) (lf 828747552714588168) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 8707754990291166740488) (lf 12953575583) (lf 12953575583)) (lf 15906726059) (lf 3178857)) (node (node (lf 130304007577765) (lf 738675560972320788) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315628101) (lf 8560172032700990390284) (lf 7315628101) (lf 7315628101)) (lf 16443662547) (lf 100066161770526)))) (node (node (node (node (lf 1089541) (lf 9150449838557864919070) (lf 1089541) (lf 1089541)) (node (lf 91276186993368266130636814) (lf 1130504671606538262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 936831195394785294) (lf 16309215443) (lf 16309215443)) (lf 139104933028069)) (node (node (lf 237581) (lf 1753174) (lf 237581) (lf 237581)) (node (lf 134702591025317) (lf 1130531062973005892) (lf 134702591025317) (lf 134702591025317)) (node (lf 794717) (lf 9076861016248450646038) (lf 794717) (lf 794717)) (lf 2056315)) (node (node (lf 5838725143) (lf 116561118134336) (lf 5838725143) (lf 5838725143)) (node (lf 1548459) (lf 9076464691784659927048) (lf 1548459) (lf 1548459)) (lf 7047274567) (lf 3522861)) (node (node (lf 10773348927599370608644) (lf 666609718919331852) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 116561655931012) (lf 8559928838321111941132) (lf 116561655931012) (lf 116561655931012)) (lf 1080994218402152620) (lf 3187075))) (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (node (lf 131404458745999) (lf 1130500274633703462) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098995421161226388) (lf 1044949472289554446) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528440148023)) (node (node (lf 3154370575) (lf 8855301941074556616748) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957927) (lf 129756331991148) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338079) (lf 936849889374437424) (lf 6510338079) (lf 6510338079)) (lf 8389599345)) (node (node (lf 188437) (lf 136353669906516) (lf 188437) (lf 188437)) (node (lf 4362575917) (lf 8707601867903835865096) (lf 4362575917) (lf 4362575917)) (lf 16577781927) (lf 3506497)) (node (node (lf 100067236438150) (lf 1062934733606715404) (lf 100067236438150) (lf 100067236438150)) (node (lf 4899528773) (lf 8559964867118130970636) (lf 4899528773) (lf 4899528773)) (lf 62129856946281) (lf 116558702215196))) (node (node (node (lf 4765048839) (lf 136351522422836) (lf 4765048839) (lf 4765048839)) (node (lf 11216124835161333678124) (lf 882802294390292528) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553951382) (lf 936849887495389204) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9150697582724241866934)) (node (node (lf 149536802717704) (lf 7379562416274619760686) (lf 149536802717704) (lf 149536802717704)) (node (lf 7010591510958326464662) (lf 1130538762373087342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 936857586492817464) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 10478020865789331144716) (lf 698136016694919176) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 8707691939896383438856) (lf 12684992669) (lf 12684992669)) (lf 136904835899593) (lf 3539277)) (node (node (lf 59926672416805) (lf 882790748645785614) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 6789194529629104635916) (lf 128107132035269) (lf 128107132035269)) (lf 132507057856721) (lf 9298023790048298139676))) (node (node (node (lf 109960357789828) (lf 1572928) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308953267) (lf 882806692436803640) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 6789194535126662774806) (lf 1827037) (lf 1827037)) (lf 66528306077753)) (node (node (lf 99516339626131) (lf 7896161325630509187124) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184567) (lf 7231763262812585050120) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564517) (lf 8707908145663846449220) (lf 7852564517) (lf 7852564517)) (lf 3473695)) (node (node (lf 10671546511) (lf 891797947497889800) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 1071971069651173384) (lf 1581121) (lf 1581121)) (lf 9224444023324234301610) (lf 3342697)) (node (node (lf 130304812884133) (lf 1130500273425743892) (lf 130304812884133) (lf 130304812884133)) (node (lf 182526178721804) (lf 8707754992490189996044) (lf 182526178721804) (lf 182526178721804)) (lf 16309182643) (lf 136350046027806)))) (node (node (node (node (lf 4630585349) (lf 116558836432926) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221931) (lf 138002669158422) (lf 131403519221931) (lf 131403519221931)) (node (lf 7852433477) (lf 936839991487938574) (lf 7852433477) (lf 7852433477)) (lf 136905641205941)) (node (node (lf 95118293049477) (lf 1966192) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 1130534361507938372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820701) (lf 936856485638996004) (lf 6241820701) (lf 6241820701)) (lf 2072827)) (node (node (lf 118209782145171) (lf 131954281152576) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 6789077433839769534472) (lf 1564843) (lf 1564843)) (lf 7449927719) (lf 3244337)) (node (node (lf 98967590576260) (lf 1130494775330652172) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 6493920523659648335884) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3506557))) (node (node (node (lf 13221798021) (lf 109962840309806) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 1130512369261789222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7986667591) (lf 6493929535256949604372) (lf 7986667591) (lf 7986667591)) (lf 113038991888536552793096246)) (node (node (lf 86871016292486) (lf 109962706092076) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015777091735) (lf 138005085552756) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321431) (lf 936856486444302384) (lf 15101321431) (lf 15101321431)) (lf 8389533761)) (node (node (lf 3825377289) (lf 138552827412566) (lf 3825377289) (lf 3825377289)) (node (lf 4094074909) (lf 936839991085285384) (lf 4094074909) (lf 4094074909)) (lf 66528037642341) (lf 3260741)) (node (node (lf 1035927981531652230) (lf 1098963530625744908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4899528713) (lf 6125057699778824273932) (lf 4899528713) (lf 4899528713)) (lf 62129856913457) (lf 7895981168451274506268))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607917) (lf 114361021718576) (lf 132504104607917) (lf 132504104607917)) (node (lf 712789) (lf 8560172037099036901396) (lf 712789) (lf 712789)) (lf 8121147509)) (node (node (lf 10134659219) (lf 109962840309806) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 5534653800828964536328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 1062963873617641528) (lf 1990887) (lf 1990887)) (lf 3408145)) (node (node (lf 85837127663780156267462668) (lf 698140414741495816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 7305793433487435923464) (lf 4362592311) (lf 4362592311)) (lf 1080992019110461640) (lf 3539279)) (node (node (lf 97318390292645) (lf 138002669092878) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 8707655913298387664908) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1085498367919587536) (lf 8855392004271011168284))) (node (node (node (lf 1006739467) (lf 131954818023496) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 1044936279022436408) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 7305739397988488773654) (lf 1810587) (lf 1810587)) (lf 991289)) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (node (lf 136351858475188) (lf 8707502788712033533960) (lf 136351858475188) (lf 136351858475188)) (node (lf 15638241477) (lf 1107999870830952518) (lf 15638241477) (lf 15638241477)) (lf 3227941)) (node (node (lf 12953313437) (lf 1044920334828765192) (lf 12953313437) (lf 12953313437)) (node (lf 12953575609) (lf 9003074032256896827400) (lf 12953575609) (lf 12953575609)) (lf 7584194605) (lf 3285391)) (node (node (lf 8707655931444491223180) (lf 1130511268542185492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 183624750645262) (lf 1107999866938638348) (lf 183624750645262) (lf 183624750645262)) (lf 68727329415253) (lf 9297933719155262193694))))) (node (node (node (node (node (lf 1106053) (lf 9150368773764572102686) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 1130531059751780372) (lf 26941189349415) (lf 26941189349415)) (node (lf 16107962577) (lf 6789068429939049660430) (lf 16107962577) (lf 16107962577)) (lf 112434528969722038816768052)) (node (node (lf 13624270987) (lf 131955623329876) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 1130537659237564472) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728715) (lf 8560172038198548529174) (lf 1728715) (lf 1728715)) (lf 136905641238713)) (node (node (lf 954862087519248530) (lf 109963377180726) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516147) (lf 6789068426640514777096) (lf 516147) (lf 516147)) (node (lf 16443547845) (lf 1108015264664830060) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 15033680028) (lf 1130534357481406472) (lf 15033680028) (lf 15033680028)) (node (lf 869299194305118384) (lf 5534662810227242549260) (lf 869299194305118384) (lf 869299194305118384)) (lf 139104127639725) (lf 3211639))) (node (node (node (lf 4630683653) (lf 136350046027806) (lf 4630683653) (lf 4630683653)) (node (lf 131404458762415) (lf 792723704772952100) (lf 131404458762415) (lf 131404458762415)) (node (lf 134704470319253) (lf 936849887092736014) (lf 134704470319253) (lf 134704470319253)) (lf 9298276040563618513108)) (node (node (lf 774704907278172292) (lf 8855220876281263800364) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 1062958374113345606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980386013) (lf 1098992669294493732) (lf 16980386013) (lf 16980386013)) (lf 114852565098911132447113276)) (node (node (lf 819742003734659206) (lf 123158724870216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056371) (lf 8707538817509052563464) (lf 2056371) (lf 2056371)) (lf 16577798375) (lf 3391803)) (node (node (lf 1368103) (lf 891797947766325260) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 6051207673089068548108) (lf 127008023044231) (lf 127008023044231)) (lf 131957436268774) (lf 6715326497336932417564))) (node (node (node (lf 2617319431) (lf 138550143057966) (lf 2617319431) (lf 2617319431)) (node (lf 3288719405) (lf 1130533259983028262) (lf 3288719405) (lf 3288719405)) (node (lf 118211661586583) (lf 8781325800401094754324) (lf 118211661586583) (lf 118211661586583)) (lf 136905775440055)) (node (node (lf 1006739465) (lf 9298239971626505338924) (lf 1006739465) (lf 1006739465)) (node (lf 100617327796375) (lf 1071986464089030764) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321425) (lf 1044949474571255856) (lf 15101321425) (lf 15101321425)) (lf 7584096321)) (node (node (lf 237595) (lf 138554572243056) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 936845488643506184) (lf 12953559221) (lf 12953559221)) (lf 13282196226605860044872) (lf 3260743)) (node (node (lf 11745452171) (lf 738675560569667598) (lf 11745452171) (lf 11745452171)) (node (lf 7047028745) (lf 8707601870102859120652) (lf 7047028745) (lf 7047028745)) (lf 7584161841) (lf 95667980976156))) (node (node (node (lf 13355901063) (lf 109964048269376) (lf 13355901063) (lf 13355901063)) (node (lf 131954281685164) (lf 1130533260654116912) (lf 131954281685164) (lf 131954281685164)) (node (lf 696393) (lf 9076861015148939018260) (lf 696393) (lf 696393)) (lf 8121147449)) (node (node (lf 14161436819) (lf 136351119769646) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 7305541231908302716936) (lf 4362543159) (lf 4362543159)) (node (lf 7852597349) (lf 936857587298123844) (lf 7852597349) (lf 7852597349)) (lf 3440925)) (node (node (lf 121506572181645) (lf 1130494775062216712) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 9076680864566774104072) (lf 4228243487) (lf 4228243487)) (lf 7449976939) (lf 3514795)) (node (node (lf 130303739125901) (lf 1130537656418992142) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249731208) (lf 8707691942095406694412) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1085497268139327664) (lf 94568603549726)))) (node (node (node (node (lf 1204359) (lf 7379517371482252951582) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 1130537656821645332) (lf 61026184060943) (lf 61026184060943)) (node (lf 7718215763) (lf 6493929531958414721038) (lf 7718215763) (lf 7718215763)) (lf 136905641320629)) (node (node (lf 3020005387) (lf 123159664394326) (lf 3020005387) (lf 3020005387)) (node (lf 103916265447573) (lf 114362363895876) (lf 103916265447573) (lf 103916265447573)) (node (lf 1663131) (lf 1044949472826425366) (lf 1663131) (lf 1663131)) (lf 1121531563521933496)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 8559955857719852957704) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1892455) (lf 3440941)) (node (node (lf 1315106070263595045) (lf 1130538755527983112) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 125908377215173) (lf 7231763265011608305676) (lf 125908377215173) (lf 125908377215173)) (lf 139104127590573) (lf 3309943))) (node (node (node (lf 11074084997) (lf 105564659515436) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971407) (lf 138002669273124) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364932) (lf 936857583674245134) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9298262528114529304756)) (node (node (lf 3154370575) (lf 98967589650476) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 1130537660177088582) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353181) (lf 8781478932684030279718) (lf 16980353181) (lf 16980353181)) (lf 1139548161054572732)) (node (node (lf 963870386419851398) (lf 9150666041026793046100) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 6789140484234552836104) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040911047) (lf 3408193)) (node (node (lf 100617059360903) (lf 1044920335097200652) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789254) (lf 7231799293808627335180) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 131957436235950) (lf 100066027552796))) (node (node (node (lf 4764852231) (lf 109963242962996) (lf 4764852231) (lf 4764852231)) (node (lf 4362477613) (lf 1130538757541249062) (lf 4362477613) (lf 4362477613)) (node (lf 135804116066455) (lf 936845489448812564) (lf 135804116066455) (lf 135804116066455)) (lf 1117028513516142806)) (node (node (lf 1225005487863463944) (lf 138550008840236) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 135802505322663) (lf 1108015261108060268) (lf 135802505322663) (lf 135802505322663)) (node (lf 942181) (lf 936856486981173304) (lf 942181) (lf 942181)) (lf 3195139)) (node (node (lf 1269907) (lf 96767426125872) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 7305739390291907379208) (lf 12685058221) (lf 12685058221)) (lf 136904835915977) (lf 3391821)) (node (node (lf 1417261) (lf 1130500273023090702) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 7305658327697637818380) (lf 128107132035271) (lf 128107132035271)) (lf 132507192074449) (lf 100066027552796))) (node (node (node (lf 73735) (lf 131954281152576) (lf 73735) (lf 73735)) (node (lf 12148170899) (lf 1130537658700693552) (lf 12148170899) (lf 12148170899)) (node (lf 991305) (lf 6789149499130388987926) (lf 991305) (lf 991305)) (lf 8121131113)) (node (node (lf 5704491029) (lf 9150449850652492824628) (lf 5704491029) (lf 5704491029)) (node (lf 8120705081) (lf 9076428662987640897544) (lf 8120705081) (lf 8120705081)) (node (lf 7315693637) (lf 1044949475913433156) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 10551960965571011592206) (lf 1130504670667014152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 9076689871766028861448) (lf 12819292335) (lf 12819292335)) (lf 16040943819) (lf 3211625)) (node (node (lf 103915728511117) (lf 747682760227078164) (lf 103915728511117) (lf 103915728511117)) (node (lf 7315431437) (lf 8707745985290935238668) (lf 7315431437) (lf 7315431437)) (lf 16443662515) (lf 105563719991326)))) (node (node (node (node (lf 872488965) (lf 105563719991326) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169870) (lf 882790749182656534) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 8781325797102559870990) (lf 14430134419) (lf 14430134419)) (lf 139104933028053)) (node (node (lf 368653) (lf 1835104) (lf 368653) (lf 368653)) (node (lf 134702591025301) (lf 1062957274601717828) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321693) (lf 936839992964333604) (lf 6510321693) (lf 6510321693)) (lf 1024123)) (node (node (lf 5838921751) (lf 8855401031261475225664) (lf 5838921751) (lf 5838921751)) (node (lf 1548443) (lf 6051207670890045292552) (lf 1548443) (lf 1548443)) (lf 7047274535) (lf 3457327)) (node (node (lf 99517413499013) (lf 698140415009931276) (lf 99517413499013) (lf 99517413499013)) (node (lf 125357748953220) (lf 8707502790911056789516) (lf 125357748953220) (lf 125357748953220)) (lf 1135039063399415980) (lf 3219847))) (node (node (node (lf 13221601413) (lf 131952938975276) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 1130504672680280102) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002017000365523092) (lf 1107999867072856078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13798705064518622167126)) (node (node (lf 96217938911371) (lf 9298023798844391161900) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957911) (lf 138004548681836) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 8560118009296671146032) (lf 778327) (lf 778327)) (lf 8389599329)) (node (node (lf 3825393673) (lf 138552693194836) (lf 3825393673) (lf 3825393673)) (node (lf 4362575901) (lf 8781388844198808289288) (lf 4362575901) (lf 4362575901)) (lf 15503777959) (lf 3547567)) (node (node (lf 126456052433063) (lf 1130533258238197772) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259987013) (lf 8707538819708075819020) (lf 57729259987013) (lf 57729259987013)) (lf 7584211053) (lf 131951865233436))) (node (node (node (lf 9597689991) (lf 1474612) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 1130511270421233712) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108003719927611542) (lf 8560117993903508357140) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1117028512710705334)) (node (node (lf 149536802701320) (lf 8855301942174068244526) (lf 149536802701320) (lf 149536802701320)) (node (lf 9076653869361651925158) (lf 1130538762775740532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 8781541992974418231352) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 1130481580922486792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 8781478916191355863048) (lf 16980091053) (lf 16980091053)) (lf 136905372803273) (lf 3359055)) (node (node (lf 59926672416781) (lf 891797947900542990) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 7305703363693911605260) (lf 114912455598217) (lf 114912455598217)) (lf 132507057856689) (lf 105563585773596))) (node (node (node (lf 109960357789828) (lf 116561655005256) (lf 109960357789828) (lf 109960357789828)) (node (lf 1089971177462849682) (lf 1130511270958104632) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1810643) (lf 936845489583030294) (lf 1810643) (lf 1810643)) (lf 8121131065)) (node (node (lf 117108525670547) (lf 8265096207105371308084) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184565) (lf 7305550239107557474312) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778560549) (lf 9076843027138708570180) (lf 6778560549) (lf 6778560549)) (lf 3490079)) (node (node (lf 12819095703) (lf 1130512367248523272) (lf 12819095703) (lf 12819095703)) (node (lf 4362543153) (lf 1107999866670202888) (lf 4362543153) (lf 4362543153)) (lf 1941613) (lf 3195245)) (node (node (lf 130303739076749) (lf 828747553519894548) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862215) (lf 9076689873965052117004) (lf 7449862215) (lf 7449862215)) (lf 9224480056519836713138) (lf 138549069316126)))) (node (node (node (node (lf 1409392645) (lf 8855401012569777553438) (lf 1409392645) (lf 1409392645)) (node (lf 105015240155303) (lf 1130531059885998102) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704818709) (lf 8781397854696597929998) (lf 5704818709) (lf 5704818709)) (lf 136905641074869)) (node (node (lf 774704907278172292) (lf 138555109113976) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 1130537660042870852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1024093) (lf 936857585150640164) (lf 1024093) (lf 1024093)) (lf 2056435)) (node (node (lf 100615985488007) (lf 136352327729216) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 7231799291609604079624) (lf 1564827) (lf 1564827)) (lf 7986798663) (lf 3391797)) (node (node (lf 125356406571173) (lf 792718755963994124) (lf 125356406571173) (lf 125356406571173)) (node (lf 12027736550504451858438) (lf 6789068428839538032652) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7584210991) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 116559910174766) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715618958) (lf 114360350629926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839052823) (lf 6789077440436839301140) (lf 5839052823) (lf 5839052823)) (lf 13798705064517816729654)) (node (node (lf 95667109314694) (lf 9150539918246993887276) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505339063) (lf 138005219770486) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321375) (lf 8560172052492199690288) (lf 15101321375) (lf 15101321375)) (lf 8389402689)) (node (node (lf 172041) (lf 136354475212896) (lf 172041) (lf 172041)) (node (lf 8389107765) (lf 9076545756577952743432) (lf 8389107765) (lf 8389107765)) (lf 108807751488355205487820872) (lf 3293509)) (node (node (lf 3154485291) (lf 1130537656284774412) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7231862344203410636812) (lf 57729259986953) (lf 57729259986953)) (lf 7584210993) (lf 9150359765465805717532))) (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (node (lf 105564995961004) (lf 138002669371440) (lf 105564995961004) (lf 105564995961004)) (node (lf 794711) (lf 8707754996888236507156) (lf 794711) (lf 794711)) (lf 66528440393833)) (node (node (lf 12013707411) (lf 7896161322331974303790) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 6124949611188743929864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 1071971072872398904) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 10537312397) (lf 1130485978969063432) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 936856483759947784) (lf 4362592303) (lf 4362592303)) (lf 1117020816129425608) (lf 3277145)) (node (node (lf 97318390292621) (lf 1044920335231418382) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 9076590794773249785868) (lf 936859236700815496) (lf 936859236700815496)) (lf 1085498367919587504) (lf 116558702215196))) (node (node (node (lf 9597722763) (lf 138551887888456) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 1130531062167699512) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 936849887629606934) (lf 1827027) (lf 1827027)) (lf 8121032761)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (node (lf 136352328261814) (lf 8781289765007005958152) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638241445) (lf 8707908146763358076998) (lf 15638241445) (lf 15638241445)) (lf 3260709)) (node (node (lf 15100797085) (lf 1130531058946473992) (lf 15100797085) (lf 15100797085)) (node (lf 12953575601) (lf 9076861008551869251592) (lf 12953575601) (lf 12953575601)) (lf 8389500973) (lf 3482023)) (node (node (lf 8707709976289488486540) (lf 1130512368053829652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 183625824583694) (lf 8707908114877520871436) (lf 183625824583694) (lf 183625824583694)) (lf 68727329415221) (lf 94568603549726))))) (node (node (node (node (node (lf 1138821) (lf 95668115193886) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 1062934734143586324) (lf 26941189349391) (lf 26941189349391)) (node (lf 131956429430984) (lf 936830095883141134) (lf 131956429430984) (lf 131956429430984)) (lf 112434676557187076642734132)) (node (node (lf 13624500363) (lf 136353669906516) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025331) (lf 1130538758749208632) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056403) (lf 9076680872263355498518) (lf 2056403) (lf 2056403)) (lf 136905708437736)) (node (node (lf 954862087049461892) (lf 116560447045686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516139) (lf 7231790284410349322248) (lf 516139) (lf 516139)) (node (lf 16443547813) (lf 9076861061328427384936) (lf 16443547813) (lf 16443547813)) (lf 3309863)) (node (node (lf 123158188507292) (lf 1098963530357309448) (lf 123158188507292) (lf 123158188507292)) (node (lf 1613893) (lf 6051171644292049518604) (lf 1613893) (lf 1613893)) (lf 139104396091621) (lf 3228023))) (node (node (node (lf 4630814725) (lf 138549069316126) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 882795697320525860) (lf 131403519221903) (lf 131403519221903)) (node (lf 134705007206597) (lf 8781478919489890746382) (lf 134705007206597) (lf 134705007206597)) (lf 9298276040563618513076)) (node (node (lf 94568470126724) (lf 8264952087519248678956) (lf 94568470126724) (lf 94568470126724)) (node (lf 1499191) (lf 1130533262130511942) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 1107999868549251108) (lf 15101304989) (lf 15101304989)) (lf 139104664527037)) (node (node (lf 963857191810515078) (lf 9150666034429723279432) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 8781325793804024987656) (lf 1400987) (lf 1400987)) (lf 15638257863) (lf 3506491)) (node (node (lf 1324114368627269638) (lf 1130512367516958732) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 126458200129735) (lf 6124994649384040972300) (lf 126458200129735) (lf 126458200129735)) (lf 1080995317913796782) (lf 86871887822876))) (node (node (node (lf 4764803079) (lf 1425454) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688749) (lf 1071947981182058534) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164759) (lf 936838892378947604) (lf 135804116164759) (lf 135804116164759)) (lf 136905775308983)) (node (node (lf 3288457229) (lf 131952938975276) (lf 3288457229) (lf 3288457229)) (node (lf 135801968418983) (lf 1130534364192292972) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305041) (lf 1071971072335527984) (lf 15101305041) (lf 15101305041)) (lf 1729450434685042752)) (node (node (lf 253979) (lf 138555109113976) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 8560081958509419560968) (lf 12953559213) (lf 12953559213)) (lf 13282196226605860028488) (lf 3293511)) (node (node (lf 15772016811) (lf 747682759824424974) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 9076536751577721241612) (lf 114912455614661) (lf 114912455614661)) (lf 132507192107241) (lf 7379508363183486566428))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1071953478740197424) (lf 1466419) (lf 1466419)) (node (lf 991317) (lf 6789140491931134230550) (lf 991317) (lf 991317)) (lf 8121147497)) (node (node (lf 7748434236364146507923) (lf 138550143057966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 936825697433911304) (lf 8120639543) (lf 8120639543)) (node (lf 7047258181) (lf 8560181070686570725444) (lf 7047258181) (lf 7047258181)) (lf 3473693)) (node (node (lf 8117414155484147122316) (lf 792718755695558664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 936857583271591944) (lf 12953575607) (lf 12953575607)) (lf 16040960235) (lf 3162467)) (node (node (lf 103915728511141) (lf 698140415546802196) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772246155) (lf 7305793435686459179020) (lf 15772246155) (lf 15772246155)) (lf 7986913395) (lf 95668115193886)))) (node (node (node (node (lf 1204363) (lf 8855256897381701435422) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 792718756635082774) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 6789077437138304417806) (lf 14430150867) (lf 14430150867)) (lf 139104664576213)) (node (node (lf 106507) (lf 131955757547606) (lf 106507) (lf 106507)) (node (lf 134702859493557) (lf 138002669535300) (lf 134702859493557) (lf 134702859493557)) (node (lf 9224371956932425629850) (lf 1107999867609726998) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905708339384)) (node (node (lf 5838659603) (lf 109964048269376) (lf 5838659603) (lf 5838659603)) (node (lf 1564861) (lf 8707529810309797806088) (lf 1564861) (lf 1564861)) (lf 7449944167) (lf 3457325)) (node (node (lf 1315106069726666756) (lf 698136016963354636) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125907571875973) (lf 7305550241306580729868) (lf 125907571875973) (lf 125907571875973)) (lf 1135039063399416036) (lf 3342711))) (node (node (node (lf 13221568645) (lf 109962706092076) (lf 13221568645) (lf 13221568645)) (node (lf 105015105872015) (lf 1062939682415673380) (lf 105015105872015) (lf 105015105872015)) (node (lf 990909030104334484) (lf 8781541969884674048014) (lf 990909030104334484) (lf 990909030104334484)) (lf 9298276040562678857908)) (node (node (lf 253967) (lf 100067101294636) (lf 253967) (lf 253967)) (node (lf 93694038668630720082395158) (lf 1130538759688732742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826911) (lf 9076626837863919976486) (lf 1826911) (lf 1826911)) (lf 1139548160517701820)) (node (node (lf 1543675913) (lf 9298239993616737894484) (lf 1543675913) (lf 1543675913)) (node (lf 1548349) (lf 7231862342004387381256) (lf 1548349) (lf 1548349)) (lf 16040911015) (lf 3440961)) (node (node (lf 127005875364007) (lf 1130531059214909452) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200121478) (lf 7305586270103599759372) (lf 126458200121478) (lf 126458200121478)) (lf 131407344877742) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (node (lf 7583703085) (lf 828759098861748272) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568553951430) (lf 8560081965106489327636) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1117028513516142774)) (node (node (lf 149534520999944) (lf 7896026214343152943150) (lf 149534520999944) (lf 149534520999944)) (node (lf 135802505322647) (lf 1130538762238869612) (lf 135802505322647) (lf 135802505322647)) (node (lf 942183) (lf 8707746009480191049784) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 1269899) (lf 698134917183275016) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 936849886690082824) (lf 12685058205) (lf 12685058205)) (lf 136905372803301) (lf 3457357)) (node (node (lf 26941055131685) (lf 828747553117241358) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 8560036924712169029644) (lf 114912455614601) (lf 114912455614601)) (lf 132507192074417) (lf 7822284264148849655836))) (node (node (node (lf 598025) (lf 136352327729216) (lf 598025) (lf 598025)) (node (lf 16308936883) (lf 1107982275759226928) (lf 16308936883) (lf 16308936883)) (node (lf 12691900407449786155080) (lf 7305658333195195957270) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 991349)) (node (node (lf 5704687637) (lf 105565196386356) (lf 5704687637) (lf 5704687637)) (node (lf 106115288719541) (lf 5460875831733246869512) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693605) (lf 1062963874422947908) (lf 7315693605) (lf 7315693605)) (lf 3408159)) (node (node (lf 10551960982613777399830) (lf 882790748243132424) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 1044949471886901256) (lf 12819292319) (lf 12819292319)) (lf 16040943787) (lf 3260777)) (node (node (lf 130304812916909) (lf 1130494775867523092) (lf 130304812916909) (lf 130304812916909)) (node (lf 182526178721860) (lf 936857583540027404) (lf 182526178721860) (lf 182526178721860)) (lf 16577880275) (lf 116558836432926)))) (node (node (node (node (lf 1409359877) (lf 7896107270340352737310) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510375) (lf 1130511268676403222) (lf 97318524510375) (lf 97318524510375)) (node (lf 1089988771796639890) (lf 9076473702282449567758) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104933028021)) (node (node (lf 3020136461) (lf 136355548954736) (lf 3020136461) (lf 3020136461)) (node (lf 103915996881045) (lf 1130533261996294212) (lf 103915996881045) (lf 103915996881045)) (node (lf 761941) (lf 936845490522554404) (lf 761941) (lf 761941)) (lf 1007731)) (node (node (lf 100615985488019) (lf 117660629778496) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 6124994647185017716744) (lf 2056381) (lf 2056381)) (lf 7986864231) (lf 3506479)) (node (node (lf 125906229502117) (lf 738675560435449868) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 5534689831825006821388) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1135037413930598572) (lf 3391869))) (node (node (node (lf 11074183301) (lf 1409068) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 1130511269750145062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653250196) (lf 9076861011850404134926) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 13798705064518622167094)) (node (node (lf 96217938911367) (lf 105564659515436) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669491) (lf 130855843618926) (lf 135802102669491) (lf 135802102669491)) (node (lf 6376054815) (lf 9076626843361478115376) (lf 6376054815) (lf 6376054815)) (lf 8389599297)) (node (node (lf 188425) (lf 131955757547606) (lf 188425) (lf 188425)) (node (lf 8389140541) (lf 9076536749378697986056) (lf 8389140541) (lf 8389140541)) (lf 9076870068535266164902) (lf 3178821)) (node (node (lf 126455515504774) (lf 1071941932861472780) (lf 126455515504774) (lf 126455515504774)) (node (lf 40136939708425) (lf 8781325796003048243212) (lf 40136939708425) (lf 40136939708425)) (lf 62129856946225) (lf 1277980))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849709) (lf 891809493645049904) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553853078) (lf 8781478922788425629716) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1112522164304265398)) (node (node (lf 1204243) (lf 105564793733166) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 5239505895649074839560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 9076689898154307928120) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 698139315229851656) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 9002839845076273135624) (lf 16980091037) (lf 16980091037)) (lf 9150666052579048063176) (lf 3408207)) (node (node (lf 59926403915789) (lf 1130512367651176462) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 936845488911941644) (lf 128106595131529) (lf 128106595131529)) (lf 132507057660081) (lf 7822320292945868685340))) (node (node (node (lf 13422895238) (lf 117661166649416) (lf 13422895238) (lf 13422895238)) (node (lf 1482805) (lf 1130512370469748792) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 8560081966206000955414) (lf 1810635) (lf 1810635)) (lf 991337)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532897460) (lf 936826796945555464) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906709733) (lf 9076861041537218084932) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 14966579351) (lf 114359612276744) (lf 14966579351) (lf 14966579351)) (node (lf 11806208975238779568176) (lf 8707908112678497615880) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8389501035) (lf 3162479)) (node (node (lf 6936768500368374268044) (lf 1130504671472320532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375923727) (lf 1062963870664851468) (lf 6375923727) (lf 6375923727)) (lf 2007157) (lf 1294366)))) (node (node (node (node (lf 2483134469) (lf 9298239963929923944478) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 1062934734277804054) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 6789194530728616263694) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525)) (node (node (lf 85771370446980) (lf 2031736) (lf 85771370446980) (lf 85771370446980)) (node (lf 9002857885867424759956) (lf 1130538759554515012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761885) (lf 1044949473765949476) (lf 761885) (lf 761885)) (lf 2056427)) (node (node (lf 118208171532423) (lf 138551351017536) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 7305586267904576503816) (lf 2056383) (lf 2056383)) (lf 7986798631) (lf 3424565)) (node (node (lf 125355869642884) (lf 1130500272888872972) (lf 125355869642884) (lf 125355869642884)) (node (lf 127008023060679) (lf 7305577262904345001996) (lf 127008023060679) (lf 127008023060679)) (lf 13503521126143666995246) (lf 3244417))) (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 138002669289510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667543) (lf 936831195797438484) (lf 7986667543) (lf 7986667543)) (lf 136905775538391)) (node (node (lf 95668115988618) (lf 116559775957036) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107859607) (lf 1062977065811017832) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038111) (lf 8707746005082144538672) (lf 14967038111) (lf 14967038111)) (lf 8121098337)) (node (node (lf 466965) (lf 138553498501216) (lf 466965) (lf 466965)) (node (lf 4094009373) (lf 6789194527430081380360) (lf 4094009373) (lf 4094009373)) (lf 13282196226605860044900) (lf 3342661)) (node (node (lf 11745468587) (lf 1130538755796418572) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 7305649320498383061004) (lf 7047028805) (lf 7047028805)) (lf 7584194665) (lf 94568469331996))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (node (lf 131953275027628) (lf 1044931880975925296) (lf 131953275027628) (lf 131953275027628)) (node (lf 712777) (lf 9076689878363098628116) (lf 712777) (lf 712777)) (lf 8121147509)) (node (node (lf 14161191059) (lf 116559910174766) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 6493884492663606050824) (lf 1515577) (lf 1515577)) (node (lf 133056612319460) (lf 1098992670636671032) (lf 133056612319460) (lf 133056612319460)) (lf 3490065)) (node (node (lf 12684861589) (lf 738675560167014408) (lf 12684861589) (lf 12684861589)) (node (lf 4362592287) (lf 8560172030501967134728) (lf 4362592287) (lf 4362592287)) (lf 1117024664621465800) (lf 3391835)) (node (node (lf 130304007577771) (lf 1062934733740933134) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 7231952416195958210572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8892402629997261095088) (lf 131951865233436))) (node (node (node (lf 11476770955) (lf 1638472) (lf 11476770955) (lf 11476770955)) (node (lf 93089501971846011145191444) (lf 1062950677531951160) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827019) (lf 8560117995003019984918) (lf 1827019) (lf 1827019)) (lf 136905775554793)) (node (node (lf 117110136283269) (lf 9150449851752004452406) (lf 117110136283269) (lf 117110136283269)) (node (lf 136352328261812) (lf 9076437670186895654920) (lf 136352328261812) (lf 136352328261812)) (node (lf 16443613413) (lf 9076843028238220197958) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 15101075615) (lf 1062934733338279944) (lf 15101075615) (lf 15101075615)) (node (lf 12953559225) (lf 9003083039456151584776) (lf 12953559225) (lf 12953559225)) (lf 110016824881924623630630956) (lf 3195253)) (node (node (lf 8707709974640019669132) (lf 114359612375060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353737) (lf 9003074034455920082956) (lf 132506252353737) (lf 132506252353737)) (lf 68727329169461) (lf 7379481342685233922078))))) (node (node (node (node (node (lf 1204357) (lf 6715425577628246376478) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 1130533258775068692) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 8781316789903305113614) (lf 1728595) (lf 1728595)) (lf 139104933028083)) (node (node (lf 7453250302387237781643) (lf 138552693194836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 891820488761327684) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 936857584211116054) (lf 1728667) (lf 1728667)) (lf 1121531563521933496)) (node (node (lf 7822230220957683957892) (lf 8855401025763917086774) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 7305577260705321746440) (lf 417835) (lf 417835)) (node (lf 15369543845) (lf 9076870070726705397868) (lf 15369543845) (lf 15369543845)) (lf 3326247)) (node (node (lf 15033958558) (lf 1130537656016338952) (lf 15033958558) (lf 15033958558)) (node (lf 5704851525) (lf 6493893502061884063756) (lf 5704851525) (lf 5704851525)) (lf 132507057823917) (lf 3252619))) (node (node (node (lf 9463472261) (lf 95669054717996) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 891802896575283236) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330671253) (lf 936856484162600974) (lf 121510330671253) (lf 121510330671253)) (lf 9298276040563618382004)) (node (node (lf 1171471) (lf 9150395803058917769260) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1071965573368102982) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353237) (lf 9076861023945032040484) (lf 16980353237) (lf 16980353237)) (lf 1139548161054703836)) (node (node (lf 963870386419851410) (lf 138551887888456) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 9002686722688942260232) (lf 2056363) (lf 2056363)) (lf 15638257831) (lf 3350935)) (node (node (lf 1324114369164140550) (lf 114359612309516) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 117661167575174) (lf 6493929530858903093260) (lf 117661167575174) (lf 117661167575174)) (lf 1080995317913796782) (lf 94568469331996))) (node (node (node (lf 1543626759) (lf 100067638165556) (lf 1543626759) (lf 1543626759)) (node (lf 4362477615) (lf 1130534359494672422) (lf 4362477615) (lf 4362477615)) (node (lf 135804653068487) (lf 6789194534027151147028) (lf 135804653068487) (lf 135804653068487)) (lf 135805995245751)) (node (node (lf 3288457225) (lf 9298276000423524368428) (lf 3288457225) (lf 3288457225)) (node (lf 135801968418967) (lf 1099008061853302892) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709958095056) (lf 9076843016143592292400) (lf 123709958095056) (lf 123709958095056)) (lf 1729448235124916288)) (node (node (lf 1286299) (lf 85221681618958) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 8707655911099364409352) (lf 12953559197) (lf 12953559197)) (lf 136905372803303) (lf 3342663)) (node (node (lf 15771984011) (lf 1130494775464869902) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 6494001588452941152268) (lf 128106595147973) (lf 128106595147973)) (lf 132507192107217) (lf 7896017197248293535772))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 1130534360165761072) (lf 3691421747) (lf 3691421747)) (node (lf 794697) (lf 936838892513165334) (lf 794697) (lf 794697)) (lf 66528440295481)) (node (node (lf 1220629) (lf 7084369478396991160372) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 8559919828922833928200) (lf 4362543157) (lf 4362543157)) (node (lf 7047258149) (lf 8707755023276515573828) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 1302559) (lf 1130500272620437512) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 8560181037701221892104) (lf 12953575599) (lf 12953575599)) (lf 15906726091) (lf 3195235)) (node (node (lf 97318390243469) (lf 1130485979774369812) (lf 97318390243469) (lf 97318390243469)) (node (lf 15705137290) (lf 936856484028383244) (lf 15705137290) (lf 15705137290)) (lf 16577896691) (lf 98966650126366)))) (node (node (node (node (lf 80273610948740) (lf 100066161770526) (lf 80273610948740) (lf 80273610948740)) (node (lf 61026049777679) (lf 828747553654112278) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 7305586271203111387150) (lf 16309199059) (lf 16309199059)) (lf 139104664576181)) (node (node (lf 3020136461) (lf 136353804124246) (lf 3020136461) (lf 3020136461)) (node (lf 101716973625493) (lf 1044942876092203076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 8781695096670051434518) (lf 1810525) (lf 1810525)) (lf 136905574121656)) (node (node (lf 3691241495) (lf 9150539929242110165056) (lf 3691241495) (lf 3691241495)) (node (lf 1548467) (lf 8781316786604770230280) (lf 1548467) (lf 1548467)) (lf 7986815079) (lf 3506477)) (node (node (lf 1315106070263537668) (lf 698139315498287116) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 125358554284229) (lf 936826797213990924) (lf 125358554284229) (lf 125358554284229)) (lf 9298240007368016167084) (lf 3449251))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 792724804284579878) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 9076689875064563744782) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023543)) (node (node (lf 385039) (lf 7379562415175108132908) (lf 385039) (lf 385039)) (node (lf 93696104730989123407855638) (lf 138004280246376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 9076861025044543668262) (lf 794719) (lf 794719)) (lf 9335178535360133824700)) (node (node (lf 3825393685) (lf 131955623329876) (lf 3825393685) (lf 3825393685)) (node (lf 4362575925) (lf 936838891573641224) (lf 4362575925) (lf 4362575925)) (lf 16577781959) (lf 3473729)) (node (node (lf 127005338427527) (lf 1062926485121359884) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 936831195260567564) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 109961632350236))) (node (node (node (lf 4764917767) (lf 131953475846196) (lf 4764917767) (lf 4764917767)) (node (lf 7583834161) (lf 1130504673351368752) (lf 7583834161) (lf 7583834161)) (node (lf 999917328870719638) (lf 7231952420594004721684) (lf 999917328870719638) (lf 999917328870719638)) (lf 1117028513516011702)) (node (node (lf 149536802717708) (lf 100067235512366) (lf 149536802717708) (lf 149536802717708)) (node (lf 135801968320663) (lf 1130537662861443182) (lf 135801968320663) (lf 135801968320663)) (node (lf 1594336947366314084) (lf 8781532985775163473976) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3350935)) (node (node (lf 1286173) (lf 1130480481410842632) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 8560117987306438590472) (lf 16980091061) (lf 16980091061)) (lf 132506789388489) (lf 3490125)) (node (node (lf 26941055082509) (lf 1130504671069667342) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 8707610877302113878028) (lf 128106595147913) (lf 128106595147913)) (lf 132507191877809) (lf 9150449837458353291292))) (node (node (node (lf 9195012228) (lf 138551351017536) (lf 9195012228) (lf 9195012228)) (node (lf 12282388627) (lf 1130538758212337712) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844770111514) (lf 8781397859094644441110) (lf 12765696389844770111514) (lf 12765696389844770111514)) (lf 8121131113)) (node (node (lf 46732801187861) (lf 7822320306140008218676) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297269) (lf 6789041405042750504968) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564549) (lf 1107999870696734788) (lf 7852564549) (lf 7852564549)) (lf 3440927)) (node (node (lf 10551960982613777399822) (lf 1130511267736879112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 1062963870396416008) (lf 12819226783) (lf 12819226783)) (lf 15772246187) (lf 3309929)) (node (node (lf 130304007577741) (lf 792718756500865044) (lf 130304007577741) (lf 130304007577741)) (node (lf 182525104783372) (lf 8560181039900245147660) (lf 182525104783372) (lf 182525104783372)) (lf 16577880243) (lf 131951999451166)))) (node (node (node (node (lf 2483101701) (lf 109961766567966) (lf 2483101701) (lf 2483101701)) (node (lf 97318524510351) (lf 1130512368188047382) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 936838891976294414) (lf 1744981) (lf 1744981)) (lf 136905641205973)) (node (node (lf 95118293049483) (lf 138554572243056) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 1071964473856475204) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369941) (lf 936849888569131044) (lf 8389369941) (lf 8389369941)) (lf 1007723)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 6493929528659879837704) (lf 1564851) (lf 1564851)) (lf 7449927751) (lf 3522863)) (node (node (lf 125905692565637) (lf 747682759690207244) (lf 125905692565637) (lf 125905692565637)) (node (lf 125358554259588) (lf 6051198665889813790732) (lf 125358554259588) (lf 125358554259588)) (lf 1135039063399366828) (lf 3416479))) (node (node (node (lf 13221666949) (lf 105564793733166) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 891803996086911014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 9076870019049658892302) (lf 1761367) (lf 1761367)) (lf 13798705064518622036022)) (node (node (lf 783713206178758790) (lf 7822320301741961707564) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015777091751) (lf 138004682899566) (lf 105015777091751) (lf 105015777091751)) (node (lf 778271) (lf 7305793455477668479024) (lf 778271) (lf 778271)) (lf 8389533793)) (node (node (lf 466967) (lf 136353804124246) (lf 466967) (lf 466967)) (node (lf 4094074925) (lf 7305658325498614562824) (lf 4094074925) (lf 4094074925)) (lf 1908841) (lf 3195205)) (node (node (lf 126456052375686) (lf 1130534357749841932) (lf 126456052375686) (lf 126456052375686)) (node (lf 7047028807) (lf 9076473701182937939980) (lf 7047028807) (lf 7047028807)) (lf 7584211049) (lf 7379472334386467536924))) (node (node (node (lf 11208302727) (lf 109963377180726) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607919) (lf 1130512369932877872) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 936856484565254164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 1543675923) (lf 7896107279136445759534) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 5460866824533992112136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925351) (lf 1044949475108126776) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 10478164998020038606860) (lf 1130484879457419272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 9076626821371245559816) (lf 1564735) (lf 1564735)) (lf 1117024664621465828) (lf 3457359)) (node (node (lf 90673421238059478307651596) (lf 114359612325902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 8560081960708442816524) (lf 128107132035209) (lf 128107132035209)) (lf 132506789224625) (lf 7896161312436369653788))) (node (node (node (lf 13422895236) (lf 123158724870216) (lf 13422895236) (lf 13422895236)) (node (lf 31339638464533) (lf 138002669436984) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 8781442895090918227990) (lf 2056413) (lf 2056413)) (lf 8121032761)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (node (lf 1116998273120780468) (lf 8559928836122088685576) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443580645) (lf 1044949476047650886) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 138002669043720) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389105) (lf 9076842994153359736840) (lf 106115691389105) (lf 106115691389105)) (lf 8389533805) (lf 3260783)) (node (node (lf 8707709976289488486564) (lf 882790749048438804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449665551) (lf 1098992667683880972) (lf 7449665551) (lf 7449665551)) (lf 68727597867123) (lf 8855211861385427648542)))) (node (node (node (node (lf 4630618117) (lf 131951999451166) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 1071941933532561430) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470319301) (lf 936845489046159374) (lf 134704470319301) (lf 134704470319301)) (lf 139104664461493)) (node (node (lf 94567463469188) (lf 2064508) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002839869819446395028) (lf 138002669551686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369885) (lf 1062963872275464228) (lf 8389369885) (lf 8389369885)) (lf 2072701)) (node (node (lf 118209782210711) (lf 8855392028460266979400) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 936831194992132104) (lf 1466539) (lf 1466539)) (lf 6912794663) (lf 3408183)) (node (node (lf 125356406513796) (lf 828747552983023628) (lf 125356406513796) (lf 125356406513796)) (node (lf 118210990497927) (lf 936830095748923404) (lf 118210990497927) (lf 118210990497927)) (lf 132507192090799) (lf 3277185))) (node (node (node (lf 1006706695) (lf 131953073193006) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 1130531060959739942) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 8559964871516177481748) (lf 65426780905495) (lf 65426780905495)) (lf 136905775538359)) (node (node (lf 95668115988614) (lf 123156845821996) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802102669479) (lf 1130533264412213352) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 936857585955946544) (lf 1843297) (lf 1843297)) (lf 8121098305)) (node (node (lf 466953) (lf 9298276037806919712880) (lf 466953) (lf 466953)) (node (lf 8389107757) (lf 7231916385199915925512) (lf 8389107757) (lf 8389107757)) (lf 13282160193960349040712) (lf 3162439)) (node (node (lf 11611234443) (lf 698139315632504846) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 936838891842076684) (lf 4899512329) (lf 4899512329)) (lf 62129722695729) (lf 7822203199355556839452))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564880044) (lf 1130531061630828592) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 991319) (lf 1044949472692207636) (lf 991319) (lf 991319)) (lf 8121147497)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 6789032397843495747592) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 1107999869891428408) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 12684861581) (lf 1130493675550572552) (lf 12684861581) (lf 12684861581)) (node (lf 4228309039) (lf 8707745983091911983112) (lf 4228309039) (lf 4228309039)) (lf 1117024664621449416) (lf 3473755)) (node (node (lf 95119232770189) (lf 1071941932995690510) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 936849886958518284) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1085498367919390896) (lf 136349911810076))) (node (node (node (lf 13624254603) (lf 117661971955796) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1071957876786708536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 8781478923887937257494) (lf 2056415) (lf 2056415)) (lf 136905775554745)) (node (node (lf 810733704834072708) (lf 105565330604086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516157) (lf 5534689829625983565832) (lf 516157) (lf 516157)) (node (lf 15906676933) (lf 9076861042636729712710) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 15101075613) (lf 1130533257969762312) (lf 15101075613) (lf 15101075613)) (node (lf 12953559217) (lf 9076870015751124008968) (lf 12953559217) (lf 12953559217)) (lf 139104396091627) (lf 3277173)) (node (node (lf 8707709976289488437388) (lf 138002669142036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034097864) (lf 9076861010750892507148) (lf 15034097864) (lf 15034097864)) (lf 112434676557187077582389332) (lf 7895990176750040891422))))))
set_option maxRecDepth 524288 in
private def p28079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106c622802f018e388c60b4e8d82b600bc04e4e8b8f261cdc7164e89808a392a165c5eb06550b1616282cb06553a1e2e985568ecf0f1c2ac42b385660ae419544cf8f261d9c2674e858ec21e2a3c0c7910f0138f609a8c67058238f2741c525078e3a0627c855a9cff38b46514e7d88520a4c3144e7b80f602ea73cc02f02b601f40ed809a9ca714947294e7789ea155a6f6c51d1bd939d62b285909ce70f1c2aa4e71857e06da737c019071139b62e285210b4d39ae21b8e69854a04a2733c5c51ac139962f3864c9cab149472a4e638dba1bb231dc1c5065518de64c83c70751133631d84cd0c6d398600c8e2c9cbf147c0d34e5d8a4e36ca72dce5b18ce397415f8133192d397629381b69cb7149c16781b69cb3081c0d24e578a4e39567278e539b66394609a8c669c9f04fc64b4e4d82b600bc0524e4b8a3610e41cd4e498cea1502723c7450ec21dbc33a853a9c4338843834e4582763112721c1eb03b60caa720c113073538fe6a287409c7b0e0417d4e3b8ec21c1271cc4e10a8138de29486551c6b136c2d64e3385823292718c209034938be26d86229c5b13bc20c838888ab05c4093445388a611ec22a4d5f80ca357a715c40d08a138a62f3850309b9389e20d83889c4b00bc711c15b1bf1388639387710a79387e1c081809c3b005c0098bbe9c37146c21f839a85b300bc006807d198e0caa16bc2d7062e0b6270cc0070006048a70bc003024919462f3867f0ca10a8e02f83a8853f0a8c187829e8eaf01943ab4783899e18cc3b387930f0538561e884f90aa922a619a832f066222a2709c8930fcb1aec44f412b804e01bc004809e824f04ac00581268c6b143c27185e50a761da43c887810c69066601881988c5b02b405787e48c4f036407f45978c5a135431345938b2e134c2c9470d8ef61c32388c7330e21384628885409c1f141c0d04421884212322d2c5650b49383603d809a9c13179c28186249a030dac1684cdd99ba34047044e0b81b20492704ccdd19ad34063398d009c0f335c66d85b119b1381600e81d50319337633d866f19b9380e2b285948ca701ec04f464f8c9e136432941b98a6206e2356c3670d59380605d81bf00f607f26ffc4a1072d1c863c787209bfb07dc0ff81bf013937ee326864b059e113a6fcc07b013937de0a68147013937d620785f29be71d043bec7930ef937c603d80b8998f0a0c07f4cb5996a331a6f7c1bf001d37b615481a69bd701441cd4de98df61dfe3bc877e9bcf09a41954de5806e04026f1c52d09b91e1e296805703691c663c387189bc314fc6efc1a51bbb16a43b44da38016368a6edc1bd0465376626e869b0bdb17b42464dd7803a139c0c84dd58a42155a6e9c7910e7d374615488569b9f0154038427784ee139c010818e9b9b13941de85409b97188435540a581b20402050c0a1000a02926e4c14506c2043c0b64dc7828a0d8c058816e9b8b187430684dc8d5b06f4129823882131a6435586ad0bce13f426e41038206001c0844dc38056370628286cd8522067a03bc077000601d2365c0370721000600086cd0d9536fe2b583e69b7b018c2258d50998f32cc3348cc6996b19ec3328cb49b7713e41c74db989f615626dbc5b90a1a150a6dac4e7031936ce15e81b6884b173c05f441f883e10942464db18a4e06d26d7c50d0b6e150a6d6c081044e02da1a3c347030536ae31c84cb0a8136a627b85569b4f05c46d2c1251b47003405c4da1830e12940c04d9f84e20caa6cec61b0d15366e13482d29b3300dc0824d97806e10a40824d958f221da26bac1471ae91eee04880930f75364e06c81289b2300e40074d8f89fe0e3a6c6c4ff072d1dd63c887749b17110c24649df93c2277c2464405898a10126c4c6f70ed5361e283803907251cee3b0873a9b0b05c4091800d016d360e2eb82608def1e4c37b4d8182e202f26bfc3cb1afb14941d44d6581b60caa37fc1711ac91b3e36786fe810f05340434d7b843608541954d798ef21d6a6bbc083017135d6246831502c935ce1d683de9ae314ac6b7c533046935b646486b3119535ae1b383829ad30fe46b3c6d10de1359605c8d63801a048a6b0c5650b45357e29983a89abb14c40db4d5b81be048a6acc0d90245355e07c80f3001d35560a781829aa706f411c4d518a5e0eb26a7c53307591e6e29981b88ea71e6c3a94d4d8bce188a3cec7870f39352e2518d49869e351e34c86ac9a8b1e4c39b47578a6606da368c6d10ead1c263cb87089a871cec3b086fc9a830d146954d3f8e3a1e3c3714d13899e344c39a4d3d8e6e1e4c3b54d3b8292053405c4d398a52168a69bc1bd0469157e268864c8abb1574268855e9a6b136426d85a29a67134426985a28f331b9c3cc4d318a521932697c2db1a5b0c7c11e4d2b837a07ea694c3110479349e00280b89a4b016c05c42af86b20aba370c72b0dbb1e5c37046d38da61b7238dc7970e35348e14087649a43018c1d44d1f84d21d960de834b06550abe13382ae8e2f140c1ca45ab8dea16a63c88700817f16a426b85aa817b02f400480be8dab1b5438b46c98d921d9426747138ef61c4a68ec0d9001d346e206842e8f2b1e5c3ca4d198e521bae3cd86ea8de71d8c3794d17861e0b4a68ac4cf0ed2344e3c887648dcf1b4c3734d118286023c0ab8d0f819e343637087970db1342e2b883250919) (q (ReplayFast.packedGroup 6 0xa9402181a70e0e1c9c3b88d9690eb01ac5148ca50a6e326c1f0843910e928ae7228b2e945338cc21a8175192a2cbc5158a2905823b1c62280d91b26049c004800300b605cc60b8bbf02b6331c721809a9d8f04ec59746e18dc20dd2213c135165d108621384209d8b16dc29f4e858a263a12758c5290b4936ae7268bbf81862efa0dcc061059e06e20bacb2f00d60f0c0ba84371d8e326c21a8ec51ca2324c09a8c6700c6112c6528665027631143c682a51ab205c4758478d8a26069c38387270ee21e346d54e519d863942765c67500d53b1e03583c30a2201141cd87450ec204fc09a813b0ede325c6338c4501b23ae4651829301922efc0178e3182b603fa0bac06b165e0f0c0ba84351d8a04d463380631d86324c2898e310e0e1c9c3b8813b188a03646c982c1194a19946cbcdcd0a8232642718ca30526365a718c06b0a263b1c71883ac82eb01ac597853719360f8421a806b078621d421c8ca50876319c160812708b6116443b817510e53b2621d839a9c6314cc2958c931c623282763c06b00ca017c6498ec1182d3b1602180411926319c761c2bd0ead3b062898e589d7f017c1d64ebd89ca14342dc853e9d77170c2a14eb989c619ac7084e7d8bce140c73e4e718a6239c271ec5670919353e0328d4e993b13842df853e80d7327471e852500d60ebc75c8eb5165d396e2238e5a9d73327471e852500d60ebc09a8d2118cd3ade031844b07553ad602c83a89d6710a41ca4e7386e2060271ece3d165e01ac729c3af00ed38f664d83b900d51dce3c987729c4705c40924d1d800a3a7a64fcc99089300b4038406b80d6112402c8b2f00c63942330c38104c511562928e72889301ac01e8c9d1936198422a805500ae014c6338c93182e147c64f844908760e6c3a287610e0a0e0417d82a5035208041078e3d04c1327e28f86570d021a0c6528ca30876392c2f282ab1ca5112602b8c9300a6305c64a8207007a0154633851f0006002421d839b0e821d143c987610e6e1c140d482a505560be46528523089232640988c450526328c716801f1c3a2efa22acc9d00d6198464d8b2f193e324c28f84550cae1a043418ca519463a2421c85e51c45115664e806b1936327c649851f165e198401e8e3300b6305c7598c9508aa04ec3a28c450ec20e043c582fd05f6347414982a5194a328c21c85e50cba18e2759c05b1d63031c60b44559936392c1fb8ca51942148c2e684549c6739445974da58bce192a64fcb2f00c23942330c435192e015409b8c66886b325c09f8b2e80eb13d42b285c50b2101ae64e806b165e3ab40358b2f193a326c753807500de0f5400380110052009c64c8c45177e106c7588e5d1c66324c028851f1b4a0e6c64a87410e8a1e4c3b087370f1610d41c48ca307d6132c26f8683193e174c2ab8523194a19843194eb180d62cbc757c06f0052311471dc13118cd369628f8051000a001c0138bbf018a305c0b880b70246369410082a51c761d12756c525079e0ea221ac011005a38b464c4431886211cc21a4eab805201c228dc0510a353aa632284529c6710dc21c8e3302513a9e64b813d1d3138ee71d81a89d4b148c2ab4e9d890611f42264e99988a3a4e014806e9d23009c0374e8189ee156a6f6c311046518de013807088930f54740406b993a11246f68525027e325c0358683194613bc31b4e85854e069a6f6c4490996132464d80451bda195c09f8c970d02329472584391c45395e01983929ca71d1474286389bdb3a4c64d4da785260bf268ec2c105f5147614582830655146e7258e951bd9112603586570a3a347409f8c970d021a0c6528ca30bca146c64d813b026a311463383811c9e2efc0618c1702e2369c0c38da10892131a727c02f02b602940c0818902eb12840ba84c68a37392c21c851b1c471d143b0878b0c653476021803f1d3a324a28ec06b192a031c0648c17177e01ec7278681194a395c64d8e531926010c28e8e7b0402069438187930e6e388c64c813b026a00cc6228d1d18cd39fe10488449caf01ac7278681194a32540648bbf018e305c0228e571d22324a49bc661126d344e2b18d129cab0a4c0814e3d8b9a328270ec15b013911562ab855d09f20f6a035c06b1d26326c22a8ca51caa324c71e8bbf1c3a03240618c95182e04d46338e990e061e4c39b813f0276325c62283811d060bf464c82931cfd3a6628e81a51d32069a71eca2b145238f460b80c7192a394409f813b192e31141c0802f02b6036473c82fb05fa331c15c8ea385160caa750c15b030139567498e55193538f671e8e509d3f05c405c4e9d982e3a6e10e8db09d27395c7498c929d330a941008d849b4b0e6c21b8da49d2f0aac70d8e5f1d2b38ec3a24e9388aa32947498c95008a392c09f8745192e1d841c0870505f60a9472f4e918a363a42749c51b008a031c0648c17177e3a4674887450ec21c1472f81a5054a0aac1008d8518cd3a4670d8c671c7b05c46f8445588aa04fc71e8c969ce713e47394e5b8882123222acc95018e305c72d8c9b1c9e04d4633844b0582115272dce5b19263a4c64a8043027e325c1c08e9105f53a4e02180c70192305c5df813f192e3a4428f80431cf608040d287070e4e1d1c1cd843b0dfe319a748c51f054a0b0472f8c670e0e10ec393874707353a3e10080ba9c4700640648bbf0712) (ReplayFast.packedGroup 6 0x147c7878077075e3b243a2876f0e8e1c1c1c081ff186a061c78685af03520a9417d82f50cae154c1498d051db634220d4c0470352083c68385cf1a053c3e09b8ce09e1b00a45148caf0a3e07fc61a8047159a2b2c749807700160ebc76487470e0e04dc670838104c20624131820106de06f41a8815b035208f40fe832b054a34d4147827283ff014c7878c6303fe34143198caf1aba33d4011841b0f1600140158ca709e601dc02983af079e0e247868cfe9abb00b41ea807283ff014c0ff8d5d19e907fe7878c6303fe3c4633a8c969e1f014c74941ff8a16144c0ff8cae9e1b3a3c39a4f0b801a0412784c3cd00e13c1e2db8d069e0b3a445ff4f03805601ba734c5a91d1e34740068e689d1f147c02885a91d1e06926dcc22f1b713c0620b827502053b260278ec88c73179471686390eba1ce20e4c1e30ad2072277fc36507053bf629881b49df7071426e4ef989fa1a3a77bcd3d09913bd621e86389de7186c30c83969de3135c2c641c980fa0722777c7331ddb34f429d4eeb8c3610aa774c52109ea17142ab4d1f85f6347c17e4ee783de1762772c4f70a4619f42ab4ee3821e06a2770c4bf03053b7e69a86549dbb128c3534edb89c614ea76cc52b07593b5e149842a9dab12842164ed389421232768c15b02053b3e27186710a81240627783889017202c40a810f1201202e089811110153b3618682da9d9700b4763c4f907253b0627486a10c093aee29186810ab539f60168e7c9d73008c7164eb788363a22757c47b098d3a9e291867d1b4938fe13780e48a8b38fc1cd454380ae372a264c5450992150a742ce8500021c0a74dc4290e2d3a6602c83a69a5f0dac6974e958b8a1562744ce5f09ca008c3b58d4507113a1e0248ec09cd7144c0d24e5f89ca14fa72ece951a39381634785e70d1937ee27186710a8937d627f83929b97087c6dcc52d036936ae29983aa85b3053416c4d858a6237ea688c5290f19342e19e8d10977f144c5df4cc78a2636aa3cfc5131d7518d632d86348f2f016c6c246ff80b61bfa3c7c69d1a151e2e029806e8f1301843c5477b876e3ae23bcc4f51d0d1d8e06d8cc68ec31a646e54155828605520b4c14502d105be0a2816e8d471a4c35141578286055a0acc14302b105460a1815082a7050c0a942af85be0aba0b6c14502d905ae0a2816a8e670ef473546e98e661ba23a7c7630e9d1d163b087448e9b1dec3a646db8ef61b6a38ec78f0e391c963cb87248e471e5c391474b8f2e1d2a3afc7790f3d1d763bc878888df1d7c23747258eba11ba185c72506151c8e391830a9b6714ac1d24dad80aa3a4268ec0511cbd32961dc8e8899471a6c6fa4c9b89da381264cc4b71b8d324e0308db298cf149c6dc4c4580ba36b2072c14b01c917ce34d85f282cb051c0b245718d3a15c2355c6990d551aa634c86a88d4f1a643534177829205da357c6990d5d1d6e030875a8f3714bc75b477180c23972319c05d1d3505d6032879a80d701ac64d863302ea311402a804b0ee1305e206844c80d7319c0ba8c4500aa01ac7618ea6945709d43134771982e3474037406b80d605d451583c919320ebc6498513188a01543b88e98992f0ef43b84c67988a01ac33d86650cde325c6528ca3089614bc16086508edb144c3b681a683ff015c10e81b483f307e418881fe988b05d462280571d5d31166338c9302623114026863302ea00a402c806e9d6716c429d4d97877a365a74bc52f075139f602c80709cd7008c6cb4e5180b2391629583a88c673b2c3194e418aca1632319c17500d614dc3198c6700aa01dc037802d07b138ee1668e3382e6048a6cac0291c351e462888e3b1b2a3842319c06b19360edc3198131026e1c0474b8c45192e138c2728ca51946391464c473f89fe395a380c5111c221da43c887010e7e39040d34e1b80aa01ba68fc26104c6327e1b58d1e945701dc0ba463380d6326c0ba8c9300ae18cc1d783b3193d18ce649863302ea31140148a2980ae01ba3c5c0d91c6518ce0ba8c9300ae01ac64d85111ca21c9c6528a290e8a1d843b7878b087228ac3194a2982ea1c9c652805700d6326c288839b1c3610dc63382bd1451394609e8c968e4f015c73847078e4e1c1a71dc7010e7e069c735839a9c670b3c0944ddf85620caa6d5cdb70412377a6aec02d00dd349e02980709943014c0378c95800a02ea5dfc2090b723782597c5c30a7d1e4e02a879294570af471d4633836e14b465085b70a76132c3194a2982ea1e4e094800700dd1e362f386548ee3008c6e68d3d1b2d1db66ee85408eb70b3c6ae47379a4e01ba21ac2bf084f14c40d94175965e01ac1e18b2f1c66324c021806b1c66324c2898a2b086a1dc421b8175192a2cbc7658ec7188a109c633844b00c632943c682a51ab21cdc64c8a290eda1de43ad838102e2305c5df8e4d02b6105c0c484bf08d91cde03584e5003237343b587930e6e05c41c48c17082e36aa722c67f1cf938ce51584351ca22cba6cbc4e51c4d28ae21a8771086e2cbc035853719360f84288804507361d043a287930ec21cdc3b78eb90276328c6228a2b1c22373426f8c99006e3aca515c13b188a01ac32b8665194a39f464c84e5003211941c44a29806e01ac2a084df09c6328c43ac429072d1dc6597806b086a3b2c7198a29194a143c51580d910ea018c7618d931926))) (q (q (ReplayFast.packedGroup 6 0x19ac380446f8da211ba670c76300b6324400184fb1e4a067a61ac05d1b712b361c48f01031d1d8e61a801b16f6031c664876307023cb23b1cc3500362dec0618bff1e6e031c6648e7902b600bc5668acb03023cf467087631e42189c0b98ea29ecf172c2ac4015802a0efc7134f6580620672086c50702193d8e01a8e429ec30cac7afc5eb04e53d760da8c9f036d3d6e01983909eb3170c2644f5789ce3c627aac50700720e5a7a9c07f1b7d3d4627c83969e3f374c7644e1d81ba1052683c4db09a618a2202c4e70a1a16e42368f1885b33c7c648801b16f60b6401e8043007e32bc61a817100362dec09d813f18c6338415e8d5885b3387400d8b7b05b22ffc2028d051a0e030c0648c3519923d443b48daf8cea36ba7a8cf1f1922341c2028d050a1a16a437f8d81054a08740d38cae9e5f00d414b8f16821b00e41ca408b8082004c3b587690dee374c6da839b021a022c0004e1d880a341400d83c316f50b662028d0500362dec1e18e1d19fe006c5bd82d91992031c61a807b00be3a7c79742d99c3a33fc78f82d919213d3e017815b1c9a189c20b8275008e0e2216cc01b16f62b34031813b027e318c670802f02b603641c080ff001e0604145817305b13d361078e6a9e0f0f1472b4e1d9a0e1014682850d1c3a00cc0178cf518c63adc2028f071a0938766838e1d07ee30d27a1c4e51e8d387603d801b1c3a2dea762c76b1d89101600d8b7b080a33247a180c917fe01ec09a8c911e4f016c74f4e1d9c3a3c9a7a5c4f3031a072c3294f4989f20f4472b4e9b806e3a6a7a3c389092a10247a2c3f10e9a11ba7a1c4051992006c5bd80c718693ce627c8f33806e0e4a721c4fb1b070a3c0cf463384f218ca42bc0631af91dbe2928f32880b1014681463389e2063a202c01b16f61014721876e880b18cc2eb801b16f621e442b8cf5080a04ec09f8c6319c200dc74d83810d4e218c35c887a90af175c42b8ca700362dec6c18bff002613cc79c873d0d9e063409f81cb0cc2338279cc6330bae157400d8b7b1b062ffc0098f288c67340c1d78857194e006c5bd8d8317fe004c79c8d0707a20f2c67a8cff09e6145c0618c350c6632bc72786f50126063242bc01b16f6360c5ff80131e72341c27d8f4310ae33d47a2850b0a4a149c67f8caf07ee30d47278735027638b409f8c631a12338401a8293033d3ca600d8f2916f53d1627d8d030bae156427d8d030bae155c42b8cf51e86006c5bd8d8317fe004c79c8d07079633fc28b80c3186a18cc6578e4f0e6a3ca6716813f1a121a0c6704e4f8b52374c0d28ec904023604648485789f6215c68185d707a2156242bc4fb0072067c7a18e4f03b2079468385250a4e33fc65783f7186a340c1e883950bae157430d8f29159a2b2c42b805b02e23d1414e832b01f635641b281809e8b09a46ad4f4389f61dba7a0c5250ab13cfe13482d49c9f13ec0ce80351e6d360e6c18e4e9e73006c5bd8043007e32bc3198c349c870efc79c4d838bae006c5bd8acd15963cf4670813b18c60e04017815b1b06098c0c0876306de390a79ec01b027e2dea727ce4f00363cb45bd4f3b82e2016c6f848578346338464882d7054e215a727c38100362dec09d8c63026a393c6484f3989f233d279bcf3118c53cd62eb82629e670f2c1514f31803604ec5bd4f2f826a3242796c13f19c11dbe1d7801b16f60ee467f8d030a4a1dba795c0611af13ca600d8b7b051e3c9e09d8c629e4b006c5bd8133025a33841478c629e4714cc0da4f2199223c7e00d813516f53c7625f8188992b32540384f1b8056067278cc01d039e063278bc505033d3c5623884509e2713441d44f05869634aa756c4fb033911b637b83778ed614fa023c73d0d9e063a00dc01b199211b467f8377194e011c008802d0052009c67a8c6317fe0ec420d81cf1db50dde015804680f300ac70d40479c36011c67f805900f23c12023cead00ee324421d8c35008e006c66483af06ee3414288839b0e8e1c1c7898e59195d3c4e1d78c91087630d402383771a0a14441cd87411a8a015c68183d319ea1ccc7498c629d5b01e45ff8e85804e1e2a03ccc911d0a30d475680789e1f00ac038407980a601e2786c02b03f13b6e279818d1a860e22756ce85186a014c64883af1a060f343a183d71d2633fc67a8d0518c6013c21d801f0a2215146cb4e85803603146644d798a4e13ec0db81b5033e327c0ce45438a0e067a03cc071005201e20ffc31903f5006e00d8caf03fe30d42a18d0708da0fdc67f476f8bae15623a1c02d07a601ca236cd03079a01da00dc01b1a0a01dc1bbc3d71a0506a60f3819c81af016475640798262318a00dc5131ca607fc61a80490352318c2368ca700560ddc670867b192e33d4283819d03ce2ffc03c801b1c36324406b8e8486ef07fc61a81a918c6394c2368ca70056144c29b8049159a2b2c6e18d090cde138c64b876d19ea0a94283819d033e07940ec828106560ddc34282fa88db144c024802109ce11b413b8db519c2072c72487690b520694100838104b511b628986f70ed639220d4c0290352386c64841a9805206a467f805900e20f3468141a9805228a4657851f1e1e01dc1d78ec90e8e1c1c3a18d79070210ec0ff8c35008e06a40d384bf00ee0ebc15282fb05ea195c149846d1a12106467a83d31a0506a60148a29195e) (ReplayFast.packedGroup 6 0x48c15282bd058228bc5368fa71f7a3ecc332876d1f72010c3b589651a8a3ed276bc14b028e11e424381011dae03fa7ddcfbb1f4d3ef61e183bd12ca00b45284fbb941a3edc014813113dd3ede7db8a0c9f73143c33285409f6f04d44b24fb5805a00a4528873313dd3ece27284e714a200e451147bf829605343df800e9f63184c3554fa585e206026cbc4d70b291efe00a84f5064a0c4c3df85c50aca365c4b2802b03ea16426cbc99b14b204ec7d289ee8f7f29643df89651336365c7d2c14b0902121c0a480c3139204fc09a876f149a28347118d59058211326cbcd970f7f3e94528801509ea266c192831308f2121c015802903ea27bc216841b14b217441eb87bf1f5b149c2ac47bf94ca0c940a3831b145e08d47d789c9041e228404787be9517184c21740159f4e00545458a511f4b00b44b280371935365e4b28c9b827627ba545c01513360fac5304015802a26c40628d3b13b928de01a81d289db25f40e9c13b140900567d38015146e074c6cb802d19360fac37c8a8b07ae0f3454784ed150d326e0e983eb005a1be45458e45150e13b473c8a8e89db13b42df8511076e11b464d4d979f4e005451b81d31a76247e062895083a700444a6802d005600a44d081d3132a263c6cb89ab1f5a263c4d08479090e0f5c2e58d7f134610b42e083b10836247a6cbcdb50dfa1cec6cb4fa38192269a51bc0c91a76031c4c6471993a61c6451b4e7386e622c24cbc14d02921c6611780c08df31be401c802d12b91be64b6802b14490056192831b002a34ec11c4251857a386200ac01504a205340a480c50df202dc4a846f9819200567d38015132e074c189832503f605340a48fa5104d09467d38015132e074c7d1899509da16d400881470292063437c87191f5e26341058e7304a13e8e7d3802d029a05241f580c5016e27424cbc9b5132e260401683eb152d265e06489b4802b3e9c0158015136a03244c04015829a052c6c88fa7006a00ac189832503f616d47d889a1129a263c2758015132e06d428585271f4626aa7d8c3eb019225b200ac2090a32010c0d287031a8a00527d2c20b018226320e9c1d31f4a26c20e9c1cf03a628b2522cfb10416081c5224fb18916120423c8487138a08244ef4faf829a05240604fad934e0fac5454fab9a7608ca7d4c46d1b693e9e0a5814d001d3e960e889949f4705340a58d91134200ac01a894d131e0f04744841d1372141409c8f9d133d3e86088816a8ec3129c1a787609f3f03ec17a4f9d8522066a7cdc491012a055c6818f8a9f3313fc27e842a9f2f12f4322811f08a13e561aa84ab1ef2351c3038f888e5b1c843964f9381fa186c2184f91822e04740074f8f881a10b20d0c29703413e360e182389f1712441f84f898b0a15fc26e4f8389263e0a7c3c549073a0f627c2c48308fa11427c1c33d1f03023c0ab4f7f8962204a73ac5c71ce93df625486131ef13dee2b383e69ef30d54355470989561c227bbc33104823dda11dc4db0c55068628281a0846f08ec18c82369eef06ec0eb4f758946351a7b9c41301c93dc61a48d469edf11cc2284dab8f3636ac16946d58a020672109c2130daa0fea7b6c5ef05b11bce37982128e3f14040cd47158e461c7c15646f38de61c52122c1bb048a075a38dc57b09361a8a384c3551a8d0c1e384871b03ae0c1c13f4f6b8c2a1aaa7b4c1ab1a013d9e2c3858109b93d2e2b284fd0b193cc61a98f309e7b0d4c79bc4a30d553cc62518ede9e5b140c1c94f2983f63c960fa8f218a02067a78cc40d089d3c0602e800e9dbf16246a34ea380c635626b3cd6707f5393e2948ede9c9314bc1d24e4381d205526dcc40d085536a618c81f69a130d9c11c41599a060562682cd330eb314842ac46d58daa1d62681c74d0dc933fe282819a99eb0f9c2464ce18e9a0fc2664cd8717fe07e2657c4ff194f07d40e0858c98c710bc2158bff806e37d25bdc4fb03352cde03183a6962b024c055824302de013e067804d8db61bc2020c041009a01440278b14809b010459b804d163901060208043008a31b23b3c4f31e311d8e27c876682c700bc083814702c61232380c51f03490b6606d827280370b643b18ce11922006c5bd8701194e005c61a8caf0086340c3b783c51a0a33d409d8c6319fe08041128e6b19921c0c06486f717fe00bc7a54cff85b21d8c61a8caf19c2340c3b78d050a2636e405f4ce199fe340c6848d051d460b643b18c35195e147c6708e4f0ed23922684c2d91c86338400d8b7b0e02329c00b85210b960f4467a8e4f0e6a38b47948da91a11393e16c8763186a32bc28f8ce100362dec0218e4e9d47390c3808ca709e6139c67a8d0507a2340a721ce431a0a340c16c8e798a42172c69985589c870b643b18c35195e147c68184011b731c0465384e719c2006c5bd801705b21d8c61a8caf008616bc2e7853f19921dac3b486f70b5206341218e6a99c31d8c16c801b16f60ebc64883b919fd324602f8e448e030b6400d8b7b0e0232441d78e4519fe0eec6828d030a4213ec7b34c919e62318c7978d0900362dec16c8763186a32bc6488d0509c6144c01a866f0a821dac6a28e6119ea141c0cf828f1e59324601a801b16f6390c7964901883a2402380c01b16f60b643b18c35195e010c001805f00b633fc6488ce11a0a0eec0968f2518c6067c79784df1a12)) (q (ReplayFast.packedGroup 6 0x39ce0a489eb116e00f424084871ce625f440ac05300ae016402a89dd14822a8c50e844f0a3e10ec76488150e8e02ac3838ee29ce7385470fc13f14f938560a481471c3d041e13a810693d727ac1df897c93d722dc02c83b1154522de4f58abd1ce62a4c1de8e15136234ec4ee88b7018625f245bce951ce62a4c23c8e1513620c941898147090e00a4015842d140a07f420d87d5012a22da74acd3b13ba38544d880c300e225f2739ce7312fa01c4016897d1ce738544d88d3b01862772736c5ab031938560a3814d013a009c01784ec958700cc6fb4a45864a0c4c0a3814d013a028401881f693d72ac46bf8aa31a7627741fb8e79158527a60a5814d00ca003a4d1c1470141030610e80c0934304d450e49958ee2149c240848700ca26524cdcec300ca14cc4cace7108a20eb2366c6cd033e0a3c217499389c214fa060c14d02920174060498f80ca3c8a4c6c14702920602466c5211d291ffe2968fb28f7f1594296831b064213d43b38ee91bc618fc16a46cf89ea15620e7c1cf0d9e1efc06280c712991efe36780150f7e25344c6805b026a264a3dfc6cf039e005401e80c912ea254402f805d00b625c44b089590a3e10ec3ff87470e0e1efa3ffc9610a3e0c9418d814907360ebc1db83b1017a25e44b6823509f21d662e587588f7f05240d2820101791b3e0e7801500aa016402987bf0d9e268c06289d28f7f264c06289c08d9f051c0a4818106360c4c21d8383002a12040a381490306015c0018479098e1efc367813113d51b3e00a8003028e05240c0818308f2120426387bf039e014c02a848700b2113c18d832500ae08cc3678131137d1efe76b83d300ed1b3e0a581470292031410387ff0262043c4c788cd05da03fa0e7c015064a120418d84870292266c0e789c90186259402a805700b228341198a55089e10ec202c0ad015e1ffa0e7c05300b63eda00ac015080a385436781ce8f4f043c04789928d9f13fc01683d30725073e1898325080a39b401581f5148a1efc4ca8029028e1b3c4c781cf0e7b02443d346cf890e11e4014842d09ce00ac008814713d22684399841b0e7a1ec436780e9031d27a60a3882f01d61e9a4cac029005601a40a38479090e1be44ca89e9085a106c417808f0f6139b60378404948b29144d587bf1a7603144ed4a459c2a10143df8015064a0c6c27a85d107ae15642908527046a3ebc52288449517139c23649a19516268272ac5651cd93856240814708f205242638182923f0c9418d891e9517073c51244058f7e10147d18974905309e441449a78aca14842e285a2922734ec4ef48db8c0e17ca3b3c4f50642121c2b28ee909ba1a0c34085f28c73181c3554405880a1efc7de8e550f7e0054192831309ea17443b381f5134e253446d8e1512e2260428b814d029636444b6801f064a0c4c18d8557018a25447d78235036e0a9431c89890eb61a043228959070625a421d85bb06e6244a31cc5570cae15641d784390c7226145458f2f12d204f44aa48db930205340a58d91064a0c6c29385250a463e9c4b08235006a08244aa898912e225b42408479090e1134216841b0872236a70ac3cb0ab1247e11a8fae8ecf005448f89a70ecd2dee189831b0705269e69d89a70f7d2a2e3418556923f174427a8479090e0f445ff838f0b22164c26b8a8b1c291d9e72a894d0f7e0c9418d8767046a3ebc48f47678f7e395400a84f50ba225343b3858f09ae0c9418d8d3b11a708e40da476792da26042e884f5064a0c6c23c84870ece2dec4b082350412234c7ce8f63130a2554219841d1075234e27a85d116f62584104896906260c6c1c185bb06e6234a5bdc3130642149c2ab8b7b1f4e06dc30a803511470bbc14e47679302174445185d112ba1d9c0e78fbf12d20c4c18d83830b7639ca7dfc481090e39c4649898912b2114421e8830914725740e78981064a0c6c4b08235041216ec451476792ba142c293852512c225c410480510ece16ac0d24e55802a15942e38e55080a1efc7dec9ab019225e20d0c03503413ece2e385a49cab14842d14d6f8a42171c6b04405802a0c940a58313029a10146b78fb31f6a36440fa8e549f6b0ebc72283c312e20ecc4b64fb3880a0f0c4ba4d6f880a0f0c20283af0f7e253406289511ade3d661db89709eaf0ef44b64d6f864a0c6c0a68149018235bc1514e9f8a56168a72ac4ff1ce9270e69d89c2939b136c2ca49a7818e03244c6499f80a22efa202c7bf029605344cf89a7129a25b46c8895d1eae101437b89810ed619d40a6814b1b2225742738e1112e227344ba49a78f7e19d44d380c91341269e3df814b028e05346c880c9132a139c00b89a70ed61bdc0c78275026a04ec4c9898f136b00dc31349a7829a052c6c8899509ce36dc70889b51346269c4e6c3c51c89267e3df8675133d26e6022839a933f3ed47d9899f1a8a3d624cfc01909ca053439983891c5a105c4dc899f018604d44e68e9f141d26e60648147131e39544dc4fbb8296051c01a81009f6b3ecc4a689691f6a143c28989891ce225827dac01f09ca052c0a38541192e1dac4aa8d450dee0e247168767082e26144ae8293006a041a7d9cfb31eb31dac7ac4fb3829605346a286f70e6604fc4a689550ece257401a800e945f15946f147bf8f7e0c4c0a3831b02920e0c0c047bf8f7e29740a581491f76) (ReplayFast.packedGroup 6 0x1c644b889e912260044017803112da3ed44aa895d0142106c0e58eda8e3300fc051807512f225940e783b70a2237dc019871880eb004c0a083250636094411c86fd007e028c0e7814b029a1d9c7a48d7f00ea25744b68971039600941d88edb08362554017800e84a31bf41288db104a200fc051814112a225940e7801312f21cec4c085b90a1a0fdc4b889e9122600bc4b68955077a3ada3b8c03307bd1cee12887ff0025094637e803f014605044a8896500262584103804904a225c438087050e8a1cec4bc83b707ee392c4c089890b8e3ac239dc03f0146004c37e814112a22584024825112e217441fb89810a421692128c961039e2594489873b12da26043b8825112f11dc627283bd177d1bf637e81ce8283073c37e81408147028c001802700291c6638c896c808f240413d80468e3313940a38df7014200c40e5895d0d9e1bdc3b58b2e8d9f0094279818c8ac3017c69d41a380ba37c201fc0a30346158452a803f0026094452c45618006005401781a313de00c45118013007e04e45268561134e299448f83f71391158673885608347000c01f83250636068c29386cf11a6000c0a0c14100291b3e01f81a30a4e0fce73380128347068c009803f134e000c48f80c71389068e001803f0026068c3678d6f123e000c00a802f07e51b3e001801500661b3c009803f09ea01a438c83db11991c660d18003123e1bd2367c003002a00fc0098251005e04ec4fe42518a4a17441e586ce807f00fc1e1803f039e004c1d7873f077e2a3a0f9c031001d00fe01f81cf14ba05246fb8003018e37c44ed403f807e073c12886fd03e61dc44f48033005e04ec4fb41f3839e00fc128871913d200cc017803114a22a5c2dc81f28e33073c01f82510dfa004c0a5814d126e3644489806b156a296451d84e70e3124de69d8a51018e2742489c4ff1e0d09460e782510dfb000c6fb42518dfa00fc12887718ee2244c69d86f49227004c39dc32506361cea3b8c013064a0c6c52c873b9f561dc2128c6fd09ca073c1288df7005e326a128cd3b018e2714128871980862efa37ec03f039e1bf40328325063634ec11c898e8dfb27a40178065132e0fce09d83f28deb031c4eb43f393de031c4df42518916120423c8487122507ce0a48a2513ee139c54b850d0a7e1dac37b8277025a29c41288a12828305246f840a39bee073a01fc1cf03e6028c01f80111bed00fe0a3814d013a268c018802f0006072c01f86f71b6a031c4e1403f807e052c0a48741018e0504288839b086e34ec09289bf025a27020a0cd3b13a500fe0a68149008a010c01f8718814729540228013028e05340518147029a0274288894b011205040a380330062294451180a1039636d437a86fd1ba61cec1cd84b31e8507ce0e781f314aa29940228df7002214444a580890282051c019803114a2288c05081cb1b6a1bd437e8dd30e760e6c1f98f4283e7122c2408479090e031c0f9894713be24dc6fb49478a22051c2dc89471bee028400880330062072c51284e71f51251e2888045011205040a480191d7a1dac3b48d451ba60e6c1f98df71e86000c6f8894683e7051c5538df7158602840088031150e072c5138ebd1b1236d2051c011002e288c0f980a2926f000c69d47af8f5e02544164783878a37d23b8c5650a56171c2d34767806225f22b0c76714ca1dc4506852709ea0c842438a6d132a24dc28a8a5514d217cc21f85e509e219642b047678a4e1d9a2b0c7830ac2137249bca6d0ee2283424084870d06114421e89368f7f10e449b41b38a4e372c10f80610f7e06ca500c03903a527ae060895093bb07bc05049b194f204e4500497d8a0207cc0ce48158d023a9236ac5d309ea1642276c5d309ea3d020e9c1e90da9004e40a8ab103a625f41e68aa307ae2af42888013152613b451684f3075e052c0a489b10e6a35146e9876b1d923ee47088a1d159619ec02a8a7d0582048a4d8c81503a625f40098a9309da28b42798025075e052c0a383891c4e105c50289a1805204020e9c9a103a6277446bc05b1a75074e06189b100262a4c2768a2d09e6009440a83af1e9e074a45bcd450dee2b32276c4ed005628dc4be44ed902a2ac445b8abd07ae25f42768f631c3d13b640a88b7157a2ac41eb84ec916f004c23c848711ae10ac7dd8ab1102a22dc4be801315260f34551851109ca0ebc0a5814d140a008c71387351ba63b2450e8055001d235e45b897d1b8629f446b813d1409235e0a58147052e03fa45bc14b029a22dc551800f00c6268245bc81500d214dc009808b87320f7a009ca41156220541e9897d03a6004c5168039156220541e9897d0296051c09f80ff051e29f2009c8b7140a00dc558881507a625f400988b7140a0f4455e84e7078a2a8c28883af028e235c563877b0ed6022c37b8a1d1456063a46bc8b7140a052c0a38429020122de558881507a604ec4be4815902a22dc4f58a1d00aa018c46b49eb826a27aa520cac31361235e55183b912f9205640a897d116e235c4ee805b1341235e40a897d11ae2a4c56180c3136120560a488b7007a1204243881493d701dc4be48d7916e235c02b897d1ce6298402e89ea91af39cc45b88d714c225f409a8a1d00b627ae06389dc91af29047398a6113d622dc19284810636121c029805900aa27741198aa3143a113c103843b11ad)))) (q (q (q (ReplayFast.packedGroup 6 0x151c34645f3882218f430585f2957b09a41684ab583c20caa2a2c545181d02de029806f000a02da558ce191c352a9e26a8556850f0a1c1954aa380aa04a254bc02703e92a4e11c82330a5a2a2e02b81b6950f002404e476586de1d924b2c58712c929f604c81f494f30ef459f49a78c8a047c16a44278952269a0bac42702ea06c4030845294e302b425b869690b30b8c42c4a6d9bd2180a534c5890d292996370815094c31854467404f82de02b40274a5d8b121c2252cce630a7129560488d0e94a30c640fe4a4d866614e2520c35d02dd28ee6af8452946f0fac6654a2d8d3a07041954a2b8696065430c829a8e1f171c0fb46d38da61c3a135c14b04d61d9250ec0b51439265605583631329289e7bb870d8e1a1b920dac06103692896311829c81ef03c407b800e944711c40b249a3893615ec4d14a1d8166003a2f9c26d0be5284e14d829d006a0672506c9c514020e5a502c26b001d1a1e30c86868de732641b186f28df3015c37c4a01938a000c01683ad07c11cc6369873093df08d44f7823893fb070c11e49f79df60caa4f7c05d036d27ae2a985e093d309b419549df8656070426e49c1869627024edc3e113af0f640168e1a93a734641ba49d180660e5a4e4c00d025127161f183d900b20eb24e1c1bd069600fc69181f482df02b425b816e938307dc4dfc2810655269e07d81649347024c1f84997881e10aa4b4c57b12d1265625a816e9327043c0b44985838215c249dc6b5127506a601881a892fb13744b881ad05a525d60fc81fd037a09824b8c63f0c8613724b4c09303ad1d3e3a7870e92cb0d2c12a8195037a07da4b0c59f0b421372276c36316290ece1d984ec84a30f0c128495d8a26264a4acc33d1f351de630d877892ab140c1c746fd89521bf2083c50d020d00f6271803c929b12d47d0494b8672390a4a3c05b1c4524de0218f4c8047008c71349258092396248fc33d116d1a561a786948b3b0d042ce41b380b206ca380c0510e01244e2828f9c8ec714943b14909877e398238dc33f0e35240627d819e8343140c0d048d386923dd2467c4ab1ef123361ea8eca916f12747c048a3893a1b847c048759b0e1cfc0fa47ff81f205923bcc26901f6228a39dc33104960dd229cc49d0a711c66297844107551bf607d861b085d1be602982368d2f05bc02680d082db12d4088816c8d2b1854354407b846a08e403d8f008b3b127c0ab45458872305229cc09102ad13b6288801909ca13b4708846508be15141c444ed80321dac3b48d451ba60e2421fc45913710fce2b1859c863712dc6b4816a85571a5434b86c884ef010c735425189ca39843378eec83670f3431b41a1806e21d2083c4e11d65030602a8d9281472104123886c80eb052c0a681f2808f159474f403d8a1e196c2a0401d807e004c00e85d512e9007603a8979020e25c47ac803d008e384400e876a808f01d44bc8013007e1394273896d1402257201ec10700ea25e47ac804709a2142c01e84e709c614e44ae898501823e7433b8968807b041c03a897901463d644b88047003a00f428587030e821dac1cd853f036626041fb859b12a2069402e89608147041c4b8807512f20edc03a8979008e3e9c128803f020e25c40d0850b003a1c0c3a0876b073615040d98d3b0145094627284e70df106ce296852912c226243188d1c803b011c26b84d1003a004a0d0c051009627ac4b04107808e041c2958981063614bc4c4853312c20c94190805f00c6254411e895905b6083c15588ce820f011c29589810a66258426b84d10a16004c69d8951041e01240d28703003b1bdc00e8590808f01d44bc8047020e3d5a0b1c0030751041e02383af002613fc1c9800300ea25e41db83a912e1011e0238974818301d44bc803f002607a400e8a8b12b9011e03a897901822604286803f0026011c0f4801d12ba1bdc2738ec4808f004c060898100ea25e40d98d450b261a7c3be86f70a1a0ca4245814b028e120424382510ed2374c08385b70cea011c2728c9712aa06844ae80250d9e0e240c7841704ea058c4a680950fb9011e03a8979002603044c081b31a8a164c37b877d008e1a7c12887691ba6041c33a85b70a1a25b421f80030df200dc4aa827712d20fcc4b883c5071e184c49243f39ba601d44bc850d029a3b241fb895912a2324c7478960820f01d44bc89850cde01d44bc898509c6004c286810712da0fcc21f8011006e063c13d8954887f3e9c3c189711d920fdc4ac805b12a1041e4c284e30296051c23c8487070a106464b8e2d085618144aa8011020d0fce4b6895d0df2383c7aa8275082e1812128c0751b5e25e20d9c07512f21dac6d7404780ea25e4286801309be13fc28084fd12da25744c280470ed605062db8e5e808f00940238955028e22da00ec07512f200fc00981cb03de07a44a6895d003a36d2060cd61002501d603a852107e501d60608075028206cc128868111ae25a44b0897109020c6c190848712b20b4422782a708762422128c52300261de401f41b3828203044b0807512e2120418d8321090e05340a489890172016c4ac82db08ae0aac21f89088283260403a897107ee2542060c07512e2004c01f80c10366028e4a883f7130101d601f801312ea0f2c276403f807e028c4ba8141007e028c0e78013064a051c18d86fd04a208cc11c807512f2) (ReplayFast.packedGroup 6 0xefc09f8ccc9bd32d445bc8b3116be106413c8025099637a40c7506b8d7221c20c8c025032121de446855110c641ac83484f50aa219f443d86a709461b0c43b506ba0d222342a886b9121941a62a6889896ab2d2420c8b54a0cf2d442d98b52a0cb2cfc1d88b40a0c712e478c505b89423abc215488d89f213d42a685510cfa223482d4f4f80163d3a830c06d10f12ad61a28ab4911b223444c905f8d6e224a446c87d08c6417c4468577080233b282fc3bf20be15dc446c88308ba1284215840d1119417e03b840116dd416e33e84f520b541762508db8a0b7415c44f50599bd2132a82bc3490d51415625281649f33128468d4e3d9f32163434e8e3ca0a714941d250518162359a827c05d1b612b3612c8acc9597127456543b3808a0eca1a0c333068140161a990048ef30d343bc4e69864a00fc2b9831303f51e460288790866f016c7344307866e0c1a451c33d114536ae0318daaa09b1914226504b88ce11844395049867a055a823c4b10fe9411618682d486830cf41a050438a5e19521daccb916860ed465f50418a060e5a0b6c35d02d940fe0308e0aa07b232c56387bca0772f5406380c515c9026e0048003013540e629984dc9173119c45c50378eb611320e3c1c70ae138360068007013d037606e81009a1712ac35748b38c0238321a0c3411165109e1a684268927124c68550358a021652717c4fd1c5e1652819c4f709f60a6a818c4f9072940be04887d2a05b11843ed502b88c22442814cae516de0fac5ad502788c22222812c1011d89273626a89cca04716141cb47a181221e8278dc5011e35365e2688d96852f361c14b501d851e407214bc42d052e10aa66ccf990b29277e1a589de946f28dc66c49d189fe2742810c317061a0a8280fca45002926fe02c8f0e85130a244df501b863e0c441504abd80b6017455e4e43a036390a80ecd87052210c2721c837048620aa512ce431449406e1258247104d406659e813b188d272600489c89eeb18247ba4fb7894e3eda122c0950af20912806c149201a05da80bc4a71b8a1aaa11dc4fd0476163280ac38b0855404e19582b1046540462828624a01f14143154eed801a001c776500d81be0caa153c2a71821037e16380dea0172b9409d8b9e855f0d64157473780a61cda804c0271bf136460028d90a00f001400180b8a00b162c30886a881bf037c801c5ef04e5089e11382daa00313f431547ff89520d4404c87fe9fff01846ad4ffd82ca3cbc0fa426581561a5a077c2650bea03ba7fdc4bd1c553fe667f871f0d513fde7498029001604127fac3491f630d947d84ff386923de27f8c32f04fd3fbe01a81f4914b0cbc19888a49fdb0c9c2464feb8c7a10442264fe9968a0edc5a04fe78c7a19047b3420384060ab27f2c41301ca0c8c2464dd98a5e3762351c33b0d453f8e26c8e348da71b4c0eb4fe185c209fa785c0051e153f7e04c81649fbb19143444a5994b205ba31cc3530c713f6e1a9832a855f0b7c1574fd983ea15947ebc5010b1903be19c80ef02a93f5604183e68177003400580ba9a7f34fc4a54fd3805e03fa7e8c5f1082609ca7e7c27105a53f361b58d368f1b1a343c6868e9f970034003809c9f93003404e44cf8bf6133a7e3c6450d193f160fd81c10b593f0e1b482f907053ec617883829ef3129c7d840ef81de3de27e0c4230205103e20786549f7f12741f84fbd86921aaa7ddc52509b93ede30986a69b23000c05d48b7814e1c361b68d90848b091438688b69f6b16642b985da9d5702b44a6430b9d562e720e6c1cd06153ece0fa872d8a021cb27d7c1ab04653eae16182329f5307dc7d3c03112013e8e138860919453e8634484f70d191cb6015819e855f0abc39683749f3b185c34741558672126407781549f3700a407f4f8181be09ca2a1c0390a8535ae12b8d6a9ef334fc13f4f77800e002c0374f758c2e13727acc1fb03ee18160188f168c0300c401782988997181426586009a332f7c5a680c3184530765e88d1918393d5e33a8be09e9f000c0804e5982b639627a6c0090006027a7a1ce1900e1216642c886893fb14a44fe800e9e47261c350897e9e0f0e741f04f0186b20dd2776c09f02c93b8e27e85949db7018411b4ed78a9a1a3a765c235038602e20d1c239034608d2762c2991c860672759c0531be1163e280858e8c7709a430c860b12f9046e34e863a822b046c08a800e9d6339cc03082329d4b0d0c6b54e9586c205ba4f4c69b13d139ce11c8233127b14b40db4917922e24f25eacb43183e030c5ea45f78bee1b22738ce931d220592735c5e70abe188a733c4130919269e1b689a69cc3186c713c4a91c4d39667218f650531390e14c8505053924ee1538ada922f24ec48b4e2781f6346a4b4c29b0a02284a19fc33f12d1388e2a9868c9c3f0e0c1b481829c231c340eb4ce199c21b92707c2e306e937de02d81229b6b12f40bb4daf8aa61a3a2b6c56d0655364625e811f02ed35be24284770859358605780ce9a1b34340694a879d22009c5434d238e12062268ec05300ae08ca68cc0c316792ad66d4838285030d2c1408ab499370e5c7aa803303e92efe1b38253070529f61a5819314f92a5e1a58193152d2cbe74980290016040258ac4bd023a05da30fc34b0c3e162c3544acd8b12176a553c523154e1932565c09102a52b1e1a085389587)) (q (ReplayFast.packedGroup 6 0x2922367c69b0d321b3a381c66f1b9903563378a9a815313941e08e6e811b2aac32d8aac8003144c021827714a6006427286f714d6000433785408003139400c876b1a8a39bc75c841713e200d4147810501aa0004054808d139638944ce46f789ca1a6c34c82910a0a18ac80884170cae0e2469e8b7c8d9f0a4480845ed8d3a0c9c18e852b192208cc2d6458f8d36192c3268437054a163a2d5cda3128d163e72e86fa8a7b1a7434d8fba88db175423644258d3a1224194847f08ee2a746ec8a888777016c3c84337827227ea0d2c3bb00861da42d48dd3034a0e6c1008437084a2a041fb8337139d11b634e869908d9137e34e8e9e88db07a42c74449889225bc1dc8a8888930ec41df89728813199433d8a8487eb28f40288a9e86171a7434d850709b9084e34e8213146629cc2898ebd1cbe2a042d78e9e84271a74244869b065211fc23b82131bb21374285852b06162a6454e86671b6d0c2e2728ebd0a82199c56842ab958a3af454a42138a0214141098513148629242df8dfa842732747678ac8831b14442898a388317062c4ea89c7133e27820c5c5a91d0e291c1fb8a3882b313942718a9a8097147c49285ab0d9d00962e580a1042600942598ae6804b084c05085c707fa16bc38180250096056456a8c910315056657484e102b2062e1db8ae282b3357c56d82070cea2722025c2130142171c0128ae909c21c0c1fe85af00962b8c6488d5f15aa012456d404b842602842e3802515d2138438185af0a22056456a804900962b6c0c586750a761da46e9839b1d92392c21b8ad915d60b3c093418b804a084c2f64159842602842e3802515d213842d7818b031a2b6c1178158831b0144599418b8426009410081598bda02f2012c0a104261c0c2e383fd0b5e3944012815900a611240c5818d17e22f3c5f5851109ca14fc1558768831b1384050818b00a611240c685130a7e1dac3b48d4505562f94011830a8557014c747800500e106365e582ab0a2206320c5c053089210220acc02507fa394405082130e06171c2d781590316102401683930a060fd426f8bfd17e22f3c33585111c423a1a204c3b7077a2f921fac4e11ca20edc5e585131d0e16a43b486750a79062e1db8b8c82b302841fe85af0316139c1558513009214fc5c9876b03a21bdc0ac42ab89ce2f3c5e581d10a2211b40ac418b87fa16bc0c58bcf17262f0c0248d8709ca2faa0c5c5af09c20aac5e58b8d009301240c542ab89c20ff42d7851105562e14015853f0ed2374c6e78ec917050aae28884e107fa16bc025818b031b2ee40158e471b9e3b245d2418b840e2cca012c3fd1ca2028410987030b8e16bc20487050e4a1d0c2888025170a2f0c02584e10cea14ec3b4818b1ba62eec764802d1b9e2e8a0c5c76b0ed235146e9839b086e3b24725802317462f143c48b96804b144405084e70a7e1dac3b48d450dee374c155815903a226bc5c9804b07360fd40c580251e8d062e02b844917d505663db818b031a1b3c24e8339004205641f747438e0a2fc45de81d110591c9602b83b7077a1d0c5f2470580ae3c3a381c5cf15ba12ce1fe80768813015c1178c94842702842e585c70b9e0ff42d787250e062f5c5e38bd9078616641098bd31c8a018c09a8ba68427144c021895d0ed216a40d38dd309c22ccc37d84b306be138405784090376084a381c7250b8e0ff43aa83b90e0602841d9882d04861c145e78bc903a2361c5dc47058e0216a43b486750f3d1c0e1fe85c70b9602843aa83b90e4a2fec5e6882d048607443808bc10e061c146c38d450e8a2fa437d84eb08b239ba3aac0a10b960ff43aa88af0a5639141d28009000612e46df83c3135a26ac1df8be907220e4c21088d18a063e62457c3c317dd1d5639280a10b96171c1fe85af018e1d545f88c9117251d56063875519223914031813517051d560638bcb17de2e3402184e1166608041218247017a05f445747258142173c1fe8d5f0e4a2f4c0638c3517191c962e785c70b9602842d78ccf0a220eec3928bd909c214fc3b48dd30eaa26e421b80451c963b2409d8bdb174e2e6415f80611b251d5609f8bd08e4b0ff42e785c70b9602842d78ccf077614442cc80c70e4a138429f87691ba626e4204824b03a2090c3aa8b850766361c5c5475587fa08bc05e817d11a11c9661a8b92881312cc29f87690f6e0aac24e83fb02861d5436e874b0e4a2b2c1f784091d11333e5eb8c35018e2e422f6c0a10b96171c2e783fd0b5e12ec56e8ae715d213840be84c50cea390c10089c90bda2b6a4e4c5130a7a1da42d489250e022b546488ae28bdb19d44a781491abe14b45718511076e38e43b48dd31d922b640b88ad500960e6c725843715d606e4167859f0caa27241f385ec999b0bcc6b54b7d8a2615025b0c28f03312cce2898de0965b0c7c7d5488d869e128c7b54877803213ac1c4460585221812223c4471c911bee28f8dea8c67154403b827990ee41a444684f909ea153427d84d309be1a0433e85230cae41ac6668ccf0df618cc59682790b46419a596c5b30b462cca319c5b30b462df213cc025083209e482c86328df7148c33e868109be134c27d854d09f22234834887709ea41ac32b8ccd199e2d245968b610b8209e459f8b5b1bd21bec3bf8463099537a60c581cb1e69333e1df813f0b66168c6674ccd9bd2) (ReplayFast.packedGroup 6 0x16fc29d87690f023bd2288c5b10c6901260118a9f087e2ae420d8a8d0a221e4455784e508920fac4d481e714b616fc0248e2513b114462888791155e144c33784e5089227fc75c8d450ed614ec08385af1a662ada288c791155e144c27284490d3a122434d832908fe11dc6ec858f09ba2aec4ff852b0bca3ae46898ab6887f008c54f8791155e2a3434e84890d360ca423f84770d3214147978dd909ba27fc2858921157629dc3338c9688372a3421f89a9083613be34e8699206910fe018819d0a0a1d9c5598ab9151a11dc34c848508561064417857b110d10ce32b8a3f0cd619dc52486cf1465056634e86991fad035634e86990a0207a42ca402380462a3427784fb02b203540738023089210cc6b7869b0d32188c341813d14ed10ce073869d0d3611dc34c848508662ae421f841d110e15dc2fb84dc89df056406a80e70046112423b8699090a13bc2828433155e144455c841d110e15dc74444ef80462abc0ac802309de15040ac80230732112452d85bf07b221e22fcc3830f7d15060ac85730046178c277c1a907670fac4d4415981aa008c224869d0d322acc280858d0b5e056455785111d6d056634e869b10fa152426e40d588ee121406a8f2f0856035401a802302b225dc1d989a907d62acc0e980c914b5106e1f58ab287673cbc0118ab909de112434e83270d360c7434c876715660ecc52d841b09f61a8426e85270a4228f411a8ab70412210a21fc6990d4221ea20dc3990d322abc1ee85110b7e21cc43d853f0bf215d468a43b380460e6422486990352079c27d83dd10f615ec416415981aa00d43a0802302b22acc7978ab90732112434c8a77083219cc4398887110a0f642bb85531105056601a850103a6163c18a847f063a11dc34c8383098e1efa06ac9ff00471124447851100463cbc494865701aa0ecc6e68c970ed2255c6e9802b0a22267a06ac0231e5e27e406a8131142903560118f2f13f201e409d896e8047223c2888023073211240ac841b01aa15043b48dd31d92285439c8079087e25ba39cc48508ee10ac224873910e5106e24284770856223c2888023073211241d9892b083621cc1ef802b0f3e24b43bd866f0ed2325c6e9899f9d92386c4f3492d8a223c44505441b8832106c4c3879f141524ae44783b30a22112449584191506261c33d80791b9a288478f87689257223c24284770856008c1cc844910e60f7c03c839908fe1214227887f0876284433d868f1109223e0118399089211fc23b84851522223c2158ac1083221cc1ef8079089e286c21d887e911f008c548839908921a6c34c85051e5e35bc501862b08360a44439888f07bd24a6282892892430a446b7862a915f10643508920911f223c03c8a1a911f04dc53d47bf9c2621c23dbc69b0a620afc326479f80561d061478f7702091ce603c83de8cb30e0c1b988628bff21f41fe88928b6b0b4c6e8458f806a360a274c65f0cb22b02011c663004617fc457847f07321214317844d087232943a08d450b1e13a4484813b14e63d8c4fc44e98bfe008c23f83990cc61214317844d115e13ec49484390b1e32943a08d4508922a6c54184e91ec6106c505458f8cd2223a274c8770f6e1ce2011c66309f61a7434d87bf09d217fc27d84490b1e008c2da8a6f00361d9c06489bc8b6b1a7434d879e8b1f0e6434d847f090a2a742918d850b1e28d2011c4fb09d21a7434d879f0ae6198c242847709f624a421585ff14de2b4c20c88d90a4217dc2da802291b31a7434d84dc8bef152444144e98bfe13ec23b8699090a11b42eb88d91baa155c2858523004624a421587390ac6267c27489ab153a2b4c20c8909125624b42fb873489d313ac2748a9a935711fc1cc84850a46113421c89348e73121423b842b08fe0e642268ac9152a1ce400d499f89f617fc23685d71baa155c29185b3004524a634d86991e5e35bc311402388922a645628ad1003213ac65287411a8a38b40118925959e3cbc50448d98cc622be27d869d0d361efe2a584dc8eff281c7978ac88cc7112443e45ff8cc617fc2e8846d0efe13ec34e869b09ba0e6423f84850a96148c4c5844d0f7d1dfe4b384fb08920c9c18e875918ce260c4b18235041223622ffc6630bfe25fa331c3d700ed17fe27d839908fe11dc242896f09d6198c49289870bfe155c291842b089a262c39cc4190cba10e449445ff89f61a7434d88af130e25bc22485e50bfe255c7b1862f0d1117fe32b89871d72107439c877f1e4617fa492c4fb0d361a6479789571ade188c341813d12d5198e4b784fb0d3a1a6c2eb83eb129e3e9c33188af93161e7e29184dc8cc725bc22484770d3212143318f63052210cc4ab89871e461074499466392ce0c5418e896b0706198c1b9890d0aa6246a224c3af0f3e394c6c384488f6f1a7434c85d10b191e7e1d7879f137e1eda3cfc79f0f220ebc1e18d871521196e32b86670cb629cc3678a9a85530aa442e47b78f3e0ebc6c3896e8f3f0ef43c883bf12f60ebc4df479189f614f22f6c69d0a5617b43c4c5cf0b451d5672689fa8e8b293c535867109923a2c3b547438d3a16bc2d885a314cd1c9634e869b207102a61e0869d09120ca423f84770152292c6ec85010a0a290c52485bf121219bc77b40a98782139400c869b0d32143c3328fb9192e1dac4f68d45051e02a47168417201e))) (q (q (ReplayFast.packedGroup 6 0x10ac20c888310e60c5418e86990b9e041a06ac69d0d3600f44c1852b09ba141406a40a9842602a401e80d5930e11dc24280d48153084c00f84e1004611244b98aab02b235143b5866f0a76143c0c687271559006600085370092007c011844900d20064054819904262aac23b8699090a0f7c21588ae8333008c55480690a6e112418a831d14ea0f7c43c85cf0cb2295a054c5bd003d00660008049003e138400c821301522b3c2de8199148e144c12841998eae0afc568850f04a102a634e852b0b5a168c0c582010b5e065c224808d015228c2046c043166500660008049003e00640c585bd08921a7434d808d0a0a3cbc26e8a090a163ada0c5c69d0a561e22046ca81159e242433d8ef68033012400f84490d3a1a6c0c5850b09ba141400c85bf03323514046419988921dac26481958cde19ec541401980321d0c3a2418b8a6e007c2708449011a35143b5853f1c7216fc3a1852f1969041e1fe85f8811b24240ce40018092062c0838001011a259c09f8a4e811b01240c58001020e143400f85b1011a06546a28199033b04fc5398a830e663cbc4fa41998092007c0c580010b621434083808d032a35140cc890914e506662fa85370d3219c4350868f1135065628685b109c211241bb408d803e1384224896b06ee25bc00f85730efa0fac4a781e7035206642828275130e19ec20c8f230995000604681070a1a007c2d88449032a1dac3b48d450b5200041098197033a25bc4c383eb1d72253c0d98956833b084c6a2801f0892067449b8a3514920fac75c899913da06ce0f38b60833b007c109819d149206cc100827684271a6c34c85051e5e24820d9ca9b13c60fac02f8e7b1375067634c86a1113d00062248967032e00045184195803e1384224853b0cae1b3c00f8449032a19ac569895d0f6e29220cac6570d9e14dc274408d8a1a007c2d884e1004611245448a57032a06746a2876b12ba14ec51c86570f6e1b3c046419d88920fac4d281e70c0a0664555828f1d7227ea0cac31506460fac4d281e7014239640cc4107803e008c224803d1512295c0ca8a750cf6041c3b58d450efa0fac39989a513f6079c7978199155609d420c8ec0832b007c01184491b8605645558d450cde1dac083407380561664224832708fe0c743828d2700e628e44ea823d00aa083c0bb80ad0ff9062e024818b007a01240c5850d003e16c42708449032a25bc29f87690b52067451a8197027e29ca0cec20904ed065e23f8485133506560ca84490a6e3af43b58d450092143400f85b10b3211dc24288771d12255c797842b047e15cc2ed8882832b112475e876b1a8a0654399841912ae3cbc4c3419588923af43b487750092062c286801f0b62158c27080230d220fa4063889907e61b242ff8201041212bc1fc840b131e2524237418b803e1664011844915120fac4d28ebd0ed61da46a2818b12e621dc20b8195082e11243028aab1d7227ec1478ed0832b112453a8133142e06545558eb90ea9065679783368317008c544801f09c211240c581950e663cbc4fd419595122aac75c8e9313f5062e0298057031505660118a89089211dc2428dc315563ae44fd842b0f3d007e011801f154a1d9c4d2846d14ae05644b9802b018a1e2c4ea41598ece269423680c914ad007e3c8801f157e1d9c23689ad14be03240a0c03d12f5007e34e869b08ee121400f852b09ba14042828a95159203562158419111101ee6af85ec803f007c2368a95158a143401e897f00322a54224807b15923cbc4948a070cae325a03dce2d1a7a1c0a01ec3cd137d007e03d803d003e13bc531401f803e13bc562401f889214342dc8ebd0ed6351427780d50032007c4bf81b313650356277844901aa06742828e2d1591035601580d480f7008c2248327063a2a5454c8a530a021c942128a35046a196c1048cc71072010c1e6896e807b112434e8489065211fc23b807b02820aac75e87670a0226dc3928dd9003e291c1098ad10dee00f456741418892299c286814080f71e44224869d09120ca423f847700f6298c3b38501133a1c946ec801f146229bc32f889d0d0a1bdc346407b8ed63514224807b158a1d9c4db801f0e6638b4492407b8ed63514224850d0b7201ec43c83cd02b203564bf873304a21dfa03dc5b90a1a1a7419384890d360ca418a847f08ee01ec2978dd91ece14140fd8ac9036609444bf407b81aa0c9c34d831508fe0c74242898f0a661d5c03287251ece065c1d681fb00f6046422840d5864e0c7411a8791089239fc219887d113a0f3434680a912c50126011869d064e1a6c18e8699153e106c0248ab30a02163406a8f670e4a296c2958a3d046a39fc55b40498836072c5468023153e1e4455784e508921a74244832908fe11dc2b9843f157219bc0248ab70ac616c428681070ed61da43b9857d07d626a40f385dd0d9217942fd8abb109e06546ec404980462a7c3c88aaf08362a3402485bf14b6079c1d9404988361a6c34e8023153e14ac26e81950f222abc0248a77087e2ae43378a8d089213243b58d451d7227fc26785130a1e28f455d80650eb628640998e9312ed133e55c8a8d155e139423b8699090a10ac20c8887109a15d4267404980462a7c3c88aaf087e2ae43378a8d09ca11240248a3d0eae019476182a5057e286455d85e50a1e144455b8dcb14b6) (ReplayFast.packedGroup 6 0xb523b2c4a70c263edc2c2857f0d561a141878547194613723acc6331f391d5625d81808ea710347cb474584aa34aa3a1c3551a1504a6003800302511ac615e82b101c918ee358886a89330bbc31d41e1800207820a9c49902a51d060a48764830b0ee40c2473d862e2cb239cc0011e551cd60008d78831b12840c64117897a045a399c345177d106e1b2841a89d300bc274419189e606421fac31507e91c961e68e508e0b0a2c0ae81028e070dac80946fb8a6227f237bc36b12f91bce1a88ffc8c770dac31d42af865e0aba140c00105010a2600082888d9f1af444c46cd8d323f6a249c243015e124a276c4b109d91b2620a8cf48d232954526467b86d60b6a33bc5c70baa08da339cf6f098d19c60fe85d503e905462d685d8811f023c0a8466b869a4152154c4ab055119a618a83828ccf0ff44f54665987604ec58c427f8bea09fa331c4a1098d197e0a284b71e891976195837b03e9196e1fe84c68cb3233c00c81808c6b27cc09b89e48c47043c5074605861a0b42301c4750ae118065ea903b15ea03245c7412f81261cf2096c12d163e31ec09c8c3c825b04b4584813318a104b6097812d169917ee11c8a2f046505060c581410bf306145ac45f78012000c04e45ed84d23da20d9c1b30a71022e36d874d0da203341f783f900d20e1404545dd89ee353208bc413022e11422dfc4b11b8d16f60478e111f0516e621789b5085507c625184b9098e3edc3098f991b723c6401b8782834f0d3c3554043a0a2326200bc017008639b40d341e183c207c419545b5a0d6227a2d8c3530c7240146a385a98b0613722bec5291a8e1594084457580be0e9a2b1c5650a5613722a0c5530d090c6e056831a8a7f12e460b4511806627441cb85030d5d143e2b3807f80fe0f9a286c1ef0ca5141e1d484d707cd13ee1778d9a89df00b41c844eb9dfa0b540d844e981b238c2270c00112d6257c2708829130d139634e869909ea1632271c52715151386000895f03a225fa26fc001064e0c540fa873f07e9133e46f859b1269132e34d85230c9511be268864a82a703ac0a9426b86d606f41348c9f04d605347348601001e2af47d742798aba148c13c855888db11b417482e710d911b642482eb10a10236054808c88931124440845b10fd11262308459111501d603a8014887f001c70b44338bce3f3a212c4611179102e1b2840a88370bb46cd440b85da3cfa1fac32707e9102600081f482db274c0b6429186860a421fac00103ed091619e824487d30004193831504a607da0cbc253032d0cde1a18336877709a476243b38e963e2a1bbc3531a8d0cde179838284cb0d8c132432986a61624354430b86a63b7a15bc241037602c437942ab8b123dc2154c35502c90a461768efe84ef0d0c13482ed0539094613482ed06ca0b42109c5530bc506ce1fd87530dbd06a64698180834b094c6a0419d8c561a3a0ccc4b9089d065e1b38dda832b128c0c6c4b9098d062e1dc83c3077e33920c2c3b1076e2d720acc3bd16cd05061d88b64821b095478241078686333207ac50f077a13943328eee81ab0adc6ef40c189a2135c2c840a981da03a43d8408d909a03ac3d4407393a206840b24039805a1c5a011cd470e12128c0c2401989463ef2000c0010032105c7aa40198072006453b8001061611fc18e8323090a008c55787910a46149c22682d3026e04f450c813f13fe03044bb40238072006453b80231e5e04f44ff40238072006453b80010616142c2248ab91d9e00e422480010616150c13a80731572138c18a801906460a7429b8a770ed61da43be8dd30c06179455d852f0a622a7c51e83f5026e1db437d8a19054a10dc060802280e700e4000830b0a86023453b8291157219bc32e8072811b19a433d80739576148c55740458c82113201cc0010a8600e47aa861b113a00042a180391e5e0a446c383d30cf200f64fa813b12d500e6000803d0a0e163c23b8485007100f6000803d021a0f4c1e8808d000200f408683d1032a1a3c44e403d80020c2c285854304ea112420b866307a60f441e2807312d629ec5418a750cde138c022803d150a14a42988a8114661dec6638769149e374c0d28ec9142101ce0008663078a0f441e983150a860c8c14e80f50616112405485290a6201cc0ca813f130e25cc4c1896309c604dc1fb895b0776254a054c0010cc60f441e985431b3a01cc204889c811b29ec039c13f12f501261e48e98807b17947258df30c0500e62178f548033000400c8f5480470f846c3401f8c361a3a00cc0010a0e00e423b84850d99000601180490002006400f81411541007e27d879112e60f5c3ac8073155100660008049003e008c224869d0d3600645448aa109d613ec01e8f63042627ec5558eb90e6a137428585210a462aa455685630bca1b2201ec023063a0c8c53a803d011a148c293854b155a28e416986690551023627d88d8807b13ec224869d0d36137453a831d0646148c2938aad0b6a28e200cc0010f22012400f801904262b0454884770d32121421584190d42221a00cc791027e29ea000c049003e008c224869d062a0c7434c84e1000200645448a9909be00f4295818b0b5e25bc03d85ad07fa08043df808d0706065c51a40198002012400c801f0b7a008c2248477090a02a406a8aa914ea19ec264876b1a8a1ccc4fd8f2f1556)) (q (ReplayFast.packedGroup 6 0x100c0bc8851028e0d14129837b070202f4219877b145a016402a8a9b08a61d644434a2d80de1ffc4434433828e191421986890d1a1ffc3048a19145a09bc4bb8121073e3aa24bbc1c1001e0f94550477b817a051c0ba89771c321dec1f083db0aa2152c1cb84a9156e002c54c86891ebe2aba55bcd591ab6346c557ca2d1ee925de09682a702b634623bdc39d073e051c0918d5b001a28b43bd888690a305e40a38345097e2abc7d88ab7037a0d9c03b885112ee0cac2c78da304e6136469a89ee8b1f0d9c0de8e730d5a002c2c74ab7817e02f443e806d00ee2aca153c2a70d6e242c17088fa854f200442d82a718312ace5a18af516e216ec4004aaf897e094c05e807710a22bd440086b7015e2392443c461110d2146036885120c12ab64b9868c886719142194aab9a3a3a423b4c1fb0a0207d2219c6890d1a13dc31584d9086606d43b44aa987021f92511c367068a1bfc35681971a6a34cc0308de31ab628b20f0c36704a606f41a286ad03461bfc6d181e1111e288a552c4851fa20caa550c00f137e021a54fc4111fa22a7651684dc9537002c02a805908a62a664b9900314592a4625f8884951b099c0748fe0951312fc3df47e58fca21c2540c3c3077a2d6a3f2ca810fca297478e4a7b86ba091c53d4a8395061b0c35d894295032a345408a8d151227245414a8d8d821b0c4a086bb0d862a244e48942951321c43618a8588c224ba541c9190d6e2472540c9190d7a246a53dc9d30b7d29de2068eea94e71f4c48e902f0b3929be234891a94db0f6401683e094d717842ef85471ecd299e30c8ed694cb38640524a638a5e148c1f04a61881a11340318e2a94bf093c123883e94b70e740224a59895e0fe252bcf73111529561a9847308221aac4ff8d468f0306f43c04a5389b21344320862b0d091f3e04887ce806300c46fc4a4f866a0ccc3f04a4b8296399a524c3e11ea20f6a507c1c103f5221e44386b7110523f65fc8b73018630ca473cfe3141e16b243dc5831a0e1d0a174c8e710f60ba447e48e790f6239a474c1210232003a473c2eb05ce23a2174c2e911cd0b961728854948f12ac32085b09413282470d4a4384e613640db48eb85de23aa51fc351028e0cac51681bd0b5928f62398f1494730e5c1ef487b85ca21ea51ac26905b528ce5168a188a8724042a183de94633d9c0fe4a2780ee00ea510cfe7143b1a14149868c850f00041434a1b9b3200a41ef4a198a96154426e488b86de222a50bc41108a128562a18f170855283e1398a2c83c306f41a88147111e34ac0fa816503c211cc22886452005282e6af8c911a6d282604c8a0780520aa2502c105001e025c1544a03801a104c67a49bf812e26fa4ffc58b0c5124c62348461126127f613786cc93f7016478449f987ce136c26b864c93eb06f412a81f487d33d9c1f449f3903e1adc41249f190461acc41249ed87a610aa4f3c0d5136e258411a49e5919e3e5434185a10bc1278e0058003020927864b8868c93ab094c0de86f2883b2fdc5f3841d173d19ee0d6867a939f0b9c0748a64939734bc0d689f693930d4c7bc49c7835634ba4dfc099001d26f670682a893770d545308f79020926e6049857903ad16a62c585a88b1f34d4139443184a606f41a281a503ea14042c78543086107962fb8df083b307640f2832a8f73024c04887b8811f03a419c808e936702444d949b78d36367a4c3c035033d23c635c89348d470d144c3449f958e1b943a68091093e15dc1f841b3896e02b40d945fd81d203ac4784497892e17f435149b587fa084a4d9cd0f0b3926be1ec852f138926b61378a1c9333094c4cc49ab8b4227124d2c9e90c9520f612c8336906320f41218830933f1754384440b881640fc20d41f39ece07ca4cec4ab0555080e37686ef0e461c841014043896e166c021499b85fa0b5a4ccc2f31d49261e12c8fb093070d2480b42778c3609da46dc27111b525f67db87650b0a15fc4b9c6410c7a13724b1c4bd1f2205da4afc1c1037e33d24aec52312b7155c4abc4f709ea1d0a4a5cb5b184e031c65c49498952346a49bc50f0e1114461aa84ab0a220aa401b81a1072e13fc3a1492d897238aa495c60712c107c6250840d111a07c430985b892530e941d384d100060e4a493c39320b9249625084c708f6184c7db905b17fe10ba491c52f054524861c8838f00063c4a48bc4d307cd242678582a891df141c00283928dc30ccc17386e112950abe08982ae8eab1d5426348eb84d2269a46fc4a3098d22be1998a58900302bc0568800911f056c7f78104910b245c44286bb0d822512442c917110a2472445ca1d02ed2216359891a90ff09a47b282a083e706f4187826f03ee07cc3a2487b85c20b8c475487989461aba3a7c02f1f92040219fc2430376268c3a7833e90ef0bcc7f9810290e710f421c8c7890a3248c35b8926908700d4480482f862e34b23eacc79087232023e2c7c501d203b43ea47c58f8a03ac47745b58b6a22620c7c27b14da063a414c4fd0ace1372165c2cb0d551ff67be81048f6f04c409e8c708f6304c409d8b168f3f12e41d647918ba61c223c4c095144e247a32dc4a10cb51e061b786cc8ef73dd43bd477f807e0caa3bec5390fc11dee2548d571a351dd63ab90368ee717842b285e28edb064c50242c985920b0c195476b84de3dca3b4c63f04e2) (ReplayFast.packedGroup 6 0x17c2294161817e178c21985870a56115c4f683dc82330ffc64884530a5210cc2d2407984e20b6a033c1f30fca0d140338e550a4201e414885ad03822aba03cc0670a4239540f98aa90b3201143f28345017e2b047f185ad038207dc0fd8fa700f21f941b48317008a0d1425f8379030626740ad816113e228947c78e83157501e61fa834513820e0a033c1f30fca0d1425f807906ca214405f838300ce2b2408c85c707ea2a7c2298649056a28fa08cc1f300f202fc03387e5068a0d943c384bf10a226747f18291008a178c21985870a521894396811902b62524813411983ea0c7c16d8e1b0ffe24c2033c079017e1f9425f834503e621441b283831fc60a4425483ff0b8e0fd43b881190ed60e7c033852d056228fa3b8c3f503f207ec18f8a3f09a2067c3ff90268953178c3008587145e158c08c876b00cd01e60f980450fca12fc05f8ac109522b243b88a8713ae171c0fc807908a5275e1a28e1f00ee060c1bc84bd13ae05da3b8c7e502f22ac422944a9897e12a40c181f31fc602fc3b885c70b0e158c30083e10e7e05023b8c7e506d212f40bb811d12c6011425f81f3068a12a470f82f9155202fc1fa85e313820ffc0e08def0b5a064c295877103f112a67f1804515821f940f980bf0b320d140bc899d157a025c25485e30b0e158c55d89f0895312fc1ff89f112622aec25483c5073e355c7c74ac98e4a2b162958432958334c42948e34957b166430085c713e20fd40fd831f063228fc2958529157712c4229810b015a359c0b54ab986ca26da55bcc21168a030c5eb46cf8d9e22720f9c7e504b202fa03ac1ab03e601d41954a53835a294a018c253037a0d140184ab3827a2c22554c03f039e29162b98a4483e709c40d681f2953b0ad454e45a7873a148c22945a58b4a169a552cc23018a2f7a54fcdad1e1a386a2afc4d50abd2a666118cb1018e2d3252dccc316da031c6184a538c920b5a51cc4110c99283e206899911ce01c24ccc02d005210b22d3ca0f0b4d239e02a80591e311dae0908118837306e422741198e1a060c04cc9bf02b604643b540479c3217dc51c40458fca12fc04c8045008e060a2c7c1770b42324a023c345037a094c7d8899906ce052455284bd008e163c37f84511fce00c60d2803103ed163e25e8367032e1dd40bb4047868a06f44cc836702922a9425e82530b1e1bfc228844f0c8227bc6998047153207dc003819e8283050443e40458fca011408bcff3204d011608b80990fca0d1425f8e1f148e1f9408b8099097e0bcc0229027030610342a983451f62052425e836912c6296c55488e692c7003400380bb12c5239e47385da808b1f941798a47068a045c7d88099097e01142a685470d02060c1a28149097a0da454f8a2d08a101161798ab314a610341ff85e10a56011425e818295670ffc2194aaf9f5207ea554c5811fce3dd43424aa18c061a3a54dc32b154a400c2284a399f92048a519cab11c3228e2301c3d90c060f82153c68d054e1a3a08bc11701323b82511c6410c661562354c487153d180e0169040822f1f9412c834506d22aa45118a9b017e180c2a581170c7a3b942d486a8822f152c2d884731f2e052434481170c2a181c7af8a3295371f9412c8a4791321adc44f4603a00a1a34702864112e616a42d881c10c05288e3f2807715520da425e8259068a412c2068a2304f23fec516c8570899288e2068f97097a0524346868f0c821d647ba861b0d3a070454c80bb2019163e129870d0b1d282678181f493db10341cb49d5a03204fc09e8b00910f134477848518e1a060a400c48715491c3e26c85588c6f2cf409b8b168b7f05c40c145439e82114a282cf5f20061a2a260c14b1ac910c665381f887db17dc31b41e180a6325204cc7e501323fcc46784ab0a221c2452386070b62160c0f08a19073a0f7c504845283c31f9404c8ff3209502663f281e102f2096435184310aa60fb408384c10dfe02647f3868508a628f44ea839f1be102661b381bd068a06940fb8099155637c402f854289830d9c0de8259068a39cc35680031a3a0e7c1f085430e1d0fb61f68e61204d0fb63f281e10862154c12c834507da0e0c711868f06323f9c7ac43ed8fca07840bc80bd0862154c12c902709521ffc282880110a20f7c1c284c1208e1fd442285bf01561bb4378874b0da20fec7da83ec90a31ffc254840d073e0e741e2842b085a3dd407989769003154c1f0839d0865141620685531c3601bc02c84531fce19fc4f685e2886717843b985ac88631f940f0825902f20d1425f84331ad602f482587ff00ee10c2219c7e503c209643518179097e01dc82587ff07fe10c405e83670dfe282c2298fe70d02178a218c4a9081a0ffc300815b085a3cb468d419d9c0a06720f0c1e11cc2221a153c50512e5078625f8403028e1f941a2817910a210cc7d882a7037a0d9c3998a23154a163c6d181e109522a84228845308fe0e7c1958df11ebe10c20f0c36702f2051c1a281e11a6a34cc1398a990c56046c50c86848b1f0d9c1a286ad032e163c69a8d330236378a153c7e5068a10cc7d884bf080605e44288147017e02f45168175110e3ddc25487ff1c3601bc153805908a62a846588c2315362002550c40d068a0de433f901515312a6e35b824911c928b63008ab302b61dee09d8c4b018e3012219c7e5097e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc4350829484d71a6425e8149094e1aec7b8857f1405061e1788fb1061e269a0c1c4ff0a06415a045c7f5097e022c0c3411790e21b0444e408b8306045c0458a4683071b3c045c043097e095c135834701163fcc1a481831ad61c247ca89e50b0a174432086e107fd022e25f804304ae09ac1a384b1006220d44308dc90dda1d2c4d180930962124442f8dc90de2119c43e8553011509ae021825715520a041a48d6b04d60be43b0893084d712fc0c188cf0e1215fc2c283491ad61a6412b836713ce0c7c0e1893104ae0d9c6e2826b0b42192416d8d25046d0d1e1a38fb089271fdc2bd881c867f0dac6f3426b8ec2260c0d682f8848b16842de420d835e08da03ac00100e906ee19888ca816306f44fa8e690ed200044f3408b815a022a021c043108902ae46286bd1191010e0558043037613b410682451fe61ed40bc80b0848b010c0dd84ed048a05e43044245841a11a43ef420d892606ee0188834815700c402184bf0156169410689f3067e06ec312905f02f21f720ddc1bb048a09ac257c57b12850cfe465905f1189083627688cb0d6e2312055c04301560834257852d067e05e4412452d808602ac10684af067e1f82257c0310a5a1fea106c49300620a040a7812f1172154c25740ab80621c8c25f804309621cc43b587710f0e372437686f10dde1b4439080ab1cc213b421240ab821e0d8c2588145006213b405588cb11561a4c19d82e104ce08341fd478789da22b23b8c64708ce21f23b5c4ed0f791cc60b38d548e4713b46b6471b8fba1af43ef46b38d66230c35e88c68d671adc35988c08ba7174c34646e1873a28cc22946d385e21a3235dc3490d3212f41b48149081a1d842538d470d5612342bf83e7010602143868f608c8f19141788e228c4b05e43f0452d82f21ef2257c491207a12bc057852c8c3f024c3d0460988d2208a2eec061024515be2b783e68aef15dc2bc87f8837306e422645bf99321e922dec5490bc116961218249118915be2b7832a8b1f103452a458182963f9221ac24d137105d621a81748957288c2ae429586722a32143c295050d0b0e1618ffe876718fc46d433d879239f2185c67d0bb90ab61298ea484d70cf42de425f869609aa120c35b06ba2012021c04304be1aec1d988e48087169402186bb0482209425f88850d76326437686dd08c224cc52687e11cc223ec173832f14f5090636186c1055a1b0c120830b12fa12ac3848a5d0ae6163a255c7e50b7e40b2185ca850c2627247db88cf118a15cc3c487dc84830d6c36186c1128224c42538761061623e446482e7065e09041ba87290dd63262156c823103e25f4058c4611031010e2d2804309563dfc409846108ce2a0c64c80b112221bb437886ef123a24343ca86d10e42154c1fd8a590b320e6415688ff0c8a3aa4342868d1d3a0af42fa86090c2e019c38d84dd116a07042c08570855b247434986dd06c605140878a731cc223b419d82e104ce0836156820d0e4512ae54880438c3e29bc02184ab1231187e40985a584be0ecc35d88e504be1aec1d9835b0fca232c19882410c3e23ec17383750e5e1b6c2d2461f8d760d6c25f888504ea187c17185a50e621cea30fc8fb11d6242a1d9c25f0d821b0c1d988e311c225f423088dc8767097c78e83550fca1c242b983b31ef2163e21283310376090404986d30b490ece2c785a501260ecc36c45bf89220d6c2128959048215cc37084610d2a23d212fc7e504be247446a833f1169169604982431ac1097e12f8a6f095725f4815425f8fca12fc05f840311aa097c2d284ab198916962cd89188b1f1b044644555918a15dc46544ab8492090c45843418be6186426e41c787ca071a013c027140d055e1a0815680eb06f403a44a9807e29147344435931e10d415e8452876b00b41cb432991ce26640374067873a152c03341b1937e056c7b941198c8e3f3a033c6410a69012e6c3887503ed01164ab8554806301143f28119006212fc033818280631f9402581190e66011425e8179065206c4018432986ce1ab42c7819683c706f468e81bd1556282205dc6990e1212ac05d4161971203245774079928a2b1c3ef404b897e012c0c187e5008a1b3c033c99d0501012e0b08aa90fca019c022834506d205e41c18119009605c419481e300f10ca608c816100ce011425f83ff0bbe06c62c4828080f30d141b483831f8601e44b18d911bf206c42ed89011bf906c62c38f21095219c418f8def00ba0b6a03cc5e10bbe413c27a8549095201e47b3404b82321f941a2816106d20e0c5548067008a1c347e1804b03c601da025c7e506d212f40bb811d0e1a06c41a28161008a3f0c1c18aa900ce12fc02583ff03c7078c140c89d0d66227a0f1c69906522b3430f860f050a15244ef404b839617842ef86010502078c4f48f670a92149439f806b129621f41da806d15ea2ce40258b648a5b022c37244a98c8e192454e42b19472114a0f9c0af015a200a0b0c7e504b2046602286ce81770b2c2d44067808a1f941a28067017a36440f981791bf202ec2908ee91f8902ee3f28067017a36440f980bf097e0d140bc85bf1bf2328425e811901760a440b085c703f637f40e0819f09a216b20b0c0bf086614a40b040bb897e1f941a2804500ce02f40f98d9102f237e42df8119017e328425e80bb158205842e381fb1bde) (ReplayFast.packedGroup 6 0x1ff6070812485433d5415085ff89fe17fa318c63110c11f6617582e310b909e634482790d1d1e9e2818878864b0c944af46c1881a048c70c8d59059610b426983928ccb0ccc4e74661909e03b43ec4623881a104c08245ed86d6272a0d3c4a3034d15e630d8f988ac300cc7634555a0ca0efc1dc8cb6895f3fa41dc83c3198112a622289f90919127644687fc86270d9c1a182690d820a6a136c215059108965d0813d17c5073e332813f027a2bfa0a6c5550af212ba04dc1110226203200ec01d095205340a480b9003a051c04d81ce803b094c12b86611a760874129801d06ce089424e8313028e0c8402d826d0bda17c4327861b142512766cd8149029637dc24e8313028e0c84459449d828e05243fa88350f6a1e9c430422591ae12042438561089d007612b8253043a0c840a6814906ce00743308d2505a1007612b82530cc2095c12982250296051c0a48d3b200e1bfc02980ff093a188c2db801c8c470524427885b0fde0b84311449d943e26040998a7e803b051c2d98013003a164c4d8849d1fe618d60468634910b0c8c0008298910305fc3d042658492099243ac4f909fe178a2ffc037072d0f561ea802d072900c601885fe90b300c442c46c780621b1a362c0310d8921a601888f290a300c4440484d806222fa3e8c0910fa120f64e2839f07b1209e031805507b9207635c886c822b045440e85aa822b02cc08a481d823e060240cc18d0205203e08a8d248e2310d438848058ae6161c01f8074900706f47ec8d2a8ff7113c74b84508ff3258477d82388fef13d472045b1894616c20ffc30d03fd116e151845a8fcb00c445247e3806221a23ebc98509b91f1e0ac88628e23251448d86b91281197e44f863b8d6a21c221ac4350d6a18ea21ac8970d7e21ba184c0930af212541f8865f0ea20c2438884348f7b00c447b47b18d72207a1adc24706b6274c4ca47a18062224a3b6c1bd069605e43b681f48f3b0dbc08a81ad1a5e26b416d4347849e2262072c347022a03944454227844e26da03ac1bd06d626dc4b08255037a0dac4db8787035a01d47b381f68f2b0d444df8d2a868f09bc1a347859d2a290447f42df85be1e123c4c2430fc51426124824d104d033e056804d819e01340b541bf80aa049204ec1f703f214240df803301391e1e12a8d368f0b0cbc78042a78b3e0a9a3c0c79d0f091dc618790448ed70e2c4e24765862227ba387c19d0e1e18aa278cf5b09e102ee1a880ba83b300040ec436386ba0d8a3a1c3491ad511a60a5846884e705243c040e381c609ca398c36b13cd1c8e44781028e43286c08240bb828e02ea165c14b1405063e34d82ca804300840c744eb89d620120c1c183071d0d8e1b188d484f72e7c13d8bf68e3714bc75f471598e610ec65f4703991a10ec67c46fb9df615c2377c79b0d191b9e02d8eda83a305340e846e18df6070c4d246cf9b2e1762233cf4d05510cfe1b581ab1469062e3ab8a8b0a62114a0c2c269067e000414d415988ce062c0c281588d773d5435d46c39ae23afa360c11b09311af612588328d7700dc1504425884a39ca35bc1c5047108362d0820c8c7f0f84536878a85630ac422745f189aa134432a44eb8b36207a1b4c2ef1f8d0946275825084e717c413942e585ca21b219acdbd0d1908161b4883c840718fc7d141bb866a06ea0a2c145021e080c0b48207040a1c520b6c35d02d91ace1878ecc897f2a0425f46af96da0edc5b2469594024102324c06302491896312813d027e2c3a312cc5502762d4a30ec0d91bc918563d88c39026a2c02307c52909b9182609486268c0b000c07f44f19b1e13c22c5c58b0c3a1d0a2fec56b1bc517e623083a88b930c3c302449d818239da198c9571ba909f620685b884db002c00190248287071469c409582860cc40748094839b0c5c18f826d0bf5025624e809520921b8c38e86e705be099c13e81cd11450fa612c84a9037a0d9c1a280b1157207940d187030b420fa22dec4a1085d16962a685870bc515ee3078f88896312c41d245759b1e36ec2f1452d893a15e404a8ce1123d13c67aa81fc89db0d4c2c584f70d5d12fe67583bf16d912f617e833f05f512c62ba84608923368c5024469837a0dac4fe4467831617e2230c52b08b7357c11b418f89e2063a1a7ca69069d10960e1800e88130b9c1978374880703dc0b2438385a609bc092434f869e185434a82ef04d225a2018c03108b622421a3c11511150a0617f853884d717f43e380ed0fad07460e1833e830f0cc419788aa82f30d2c0de84090e81045e2608104820f172438440ab82260444407408b9f6e1d942c2857f12e1010e34682d505a6151c0da4031808600c444c86c310e100c60458031008612fc20180ab020e05e47f980a1084a024c08b857312b21ed2083c043148d02ae02184bf0116100c018810702f20284055871b025e247c372874d022e15cc7c541179ee22fd425385791509041e359809302f2164c25f840301422fd42bc857b08d224fa021c043020e045c4be9026820f2a24021c0310116010c12b817901420dbc0c3828104d60d241c18931020e1ed443b8ff903a10a060bc87b5123e1b943a689a3113d074604a8461109a02a44ac8b9903a22e5a0c3c08b0086095c0bc803109221ef40978461117a09ac4658d6d207a061c08386e50dc622b4455874d0e3a)) (q (ReplayFast.packedGroup 6 0x56408a87c712060b8c076412d80e603943d083fd0d1e18441c7868d0116024c44681031e6215fc2ea8973096201dc04689d50f8e0dcc076408b80e6039401887a107fa3cc444688d302fa00640c185850afe1744303807709ba1a343208e4902b2022a072c6131f6e174434740938f4201cc1fe8f31111a040c07280770125039607287a11e6206a43468e050c823e2412d85da822b02843e2812f027a2f741de8be081cb01cc3d083fd00ee01cc01887a1111a040c79883fd0352024c34685f11c920e3c0ac892b039e1e5c0cd40938bae390c4ea408b82060284093880b0f8a1ebc5ca407380621e840ca888d0946131c25d812700e622e44928077011605fc081812c811700c43d081950946131c25d8073117201dc798888d035222440c08f9508ce151c1d385e10d1a12fc11f862f12061f1c157884a80e700c43d081950946131c25d812708f601cc09681a1006e3b746d78c63204501ce466833d00ee1a3c3098aa0808704d461f403181ca024c02185850afe25c42c4834f03521a6408a814702fe0d544678f950c0e151c2338031055238343468df100e6022c47f882f024a17b2045c1151f2a06a42a380430b0a15fc4b88699028e0d54049834f0b1200c4154868d00e614d4251850f08ce39c40bf8e4304b6178433386150986362c1d34073835a072406a40318126022c1a780430b0a15fc08a8f951e16162423388cf0c0e0d540bf814701ca25c40d48699017200c40d688ff105e382c2f6403181ca0d3c0218589022a024c7ca854708ce022c78584a3119e02e41aa8e7102b601cc0bf81a91c86096c2f08031156e01b453c4115808616142bf811501ca25c47d2868c822b0394021857f0b121b547fa818081cb024c2518043097603942e884c681cb010c049817b069e022c081817d0b1206a408a8e4304b6199c6c78077011a02846268b99189203945804115822a024c021858902f602841a7808b020616142bf8971035206243338d8f0e3e1a140c48149008616142bf897103521a6430386a51f121cc40e1879c8313010c04984bb094617542634115808616142bf89e081db02845cd8b0318a6313c072c3c10f5d024e021809305e216142bf89710ba63fd2049c0430b1221340218589069e15cc0c48f7d119e17d43f187e50496024c07283050606075c3de88510e160b9c076871d1fe10396125809301ca21a41f8872b0cb20dd2072c24b08121cac12582e7092a0c1a021c0431e621a8c691404380860394486861112e21b4c38481151a8e128c0c4411581ca0ecc486861109ba25c40d480430bb21c2405086951f6e0d3c187830d06220d240818189063e244c12d81ad047a1acc1fe838f00ee00ec08a431f8dee096a072c1a90086176407284a307fe039438484a31f6e0624323844881cb1c247b881890352351c7b880430bb21a543848fb7069e0ff4072419b8206028431281590f8a1ebc5c083f717390396269838f062215c423e8483038e066c12d80a1063e1c1403b81810076039218fc25b06220c34187868d063e087479382d0863f08f43ad891a80870ecc34a8709035215342eb854709ba010c12d81891df6128c3ec8570808715342a383b309ba1a540d48f7120ae095c1bd82f108ea19f4021831f0ae10ece30383b308e61a9a34ac7091fea06240d485db0a8e15342518edd1a8e181c341867d061e0c3418884dd05aa010c11c81c71e4d19663f182e70f79166634a89c4835306a43d042b7887e373a0d4c7550352247c25181951e6222342cc88b1124a36cc49f86af0cb2242c352857d0d1a0adc0bf88770f8a24c215bc4a3098e12ec3578817107220b415b88628cb3128c26384bb0cb124fe03b88b18eaa247c25184c709761964309860711623e223aac4a311a61c2448f87548353247c25184c70976151c2e28f95035124c63d780a1173d24ae48181131121249e1f58c56923f171c38487a11e6224760978024923705dc0c0490d8e12415c76e81889217184449548ff86d606540c0899f0e12119c7ca85c7035a3b2c11b48f98802065247bc2f50d1923ce29f8a611c891ade1f3856b0d6d23461c988d1072123ae26387a081c30384471c44d11bb12e43d0479980de01dc02c83d884a309a41b28250892f3c940ff415582aa1e6424b48db80be3b6246bc11f11ab116444848c983fe08ca3a5c5a512c229aa24ac0ed10a10216042832a88cf0d547bc89e308cd0a5669f829487e31d2c049849507e117f612a8d52810f070c7c68087046634cc69a85fc918f35c41d448c38b76323a237c4d508dd050e1198143046d230646c89f6917f2ea409a8ade91730ff42a983d90d1a381482148b3916604ec0988ad891672e5409a8ad69163154c1fe852b0a52180e30185408b5b15946cb85ac915b1a6438848a59136249a3dbc7b7187204dc62348a3973204c45d3489ba0ba00dc7cc4661909e03a43304893826a0f0c09d8c3e911f223c63281351655223e09b813f1625146628c8c79026a2d2a28cc137027e2c7228bc88f0a2e146463681371951223e447851f18de04dc655488f991204dc669418f8d56351c0c789fe81bf14fc06f8f1891170d447ef471f8e3e289a43cce3d03f9207663d8135169910d621a881d11351f6623e84c68d5f1abc1e183b919ed0b963ec82e490e728d44cd485d90e63352406c30d14a1) (ReplayFast.packedGroup 6 0xb9454c477f87fa21c4127885b0f661fbc1ac88ae8ecb30ac21d8c108eab2ddc1de8b628e631cc40638731077203245c6474b8cee06f446447318e3e0314395caf307622bc238fcae107622b8a284c1d70a111c2e38f824f0e151c7e05687ea8e1702b43f746f797160ef45c8457b8af6069a36ac5ef0c951b4e1db83b119e5142643282471075092652f82488487142441f82431065093635e824d049e20aa35ec6bd10d518c6318889c8d932dac1d88b628d5f00cc0a046a790ca093c44142099cba0e6a007c0d9005e13a4007807d0a3a082471946a582f61e82351c0e503310ae60ad81828417056c7a742098572147201dc03b001d081e35182090416081c63742099812082460946a398d231dc1078c0a8d2b1f5421d885c8d0f24e447889148ce71cdc549465f90ea34ca32cc3fd032912ce3cc83e28777073c0d083e284b3049c21f8e0b0775023e3f0808f1195095e3d0817d04b2220409780a104ae02f431687a10cb22b542598b8e8cb318b405e812f01422e3c1fe806c881f2e0409c8b88853b04dc5c142978d1e1a3430785e0840b1e8435182f304b20cdc18b8a2b063208141a2817f0aca01dc14e8ab503fe197c250861b0d1e1a242a388a5081e0a5a14ec077053a196430d8f2f0cbe07d232cc077053a2ffc34785d120b601dc32f81fb03ea0a7479786891fce182e1e18890853b0a740e7860b0cb2049a32fc0470e9e073a32ccfe715863d9a2b2c6671b5e26d42b2860f1c45191e0378e1b0f16271a307c5e70c1d18f62948e288c5f1174189890e8c1b1f9c2fa87a88c130c647d981fe8c0b20c43dc8b868c07393c11b45fb86a616a44ba45f5812202b406686d70db21bac36e8281850205ba2f6cbed08762eba29dcbb108762fba264c43d175910b625c842d1e3109264358249106d125e18c830d092d0ebe1d7853a87130ebc1c4439b875e0e6a235c3af09910efe1df887c87830f0443e43bd877a21f222ec46b10f90f0e22e887c87730ee443e43b7876e21f21d8c3b110f90bb61e1887c819f12dc0674165828e0592128c2ed04a1174e12a874a864b0c9c19245358b9a02fa21ac5af086902c612a80b081bf12e406f41f19efa07c2253c4a70a6917162e287f68aef0c5444243d589f20f520d3c1a70f410d7e44687a0828b0d7c0a2409586b20252058c36b016115c646c89de8adf0b9c17188468ad731844938b9e8aab3a6482983e28a37002c30244af887e189a216c4a1125a10347cc852f085a0ea40018f2c893321f42aa8dbb095d100e201881c88c738ac2068a2c864340cc343431388c621f213ec63d142d07a60de8345036b0d9c195416b8ade123207fc0ff1b2a05ac0da81d983420f7a0dac0d91b7a018c34682f102fa048a0b5c68f05e20bcc13e40ff82d615442a988150cfa05fc0da8645058e25c407f817d087d03fe1b280d901fe0d0c148829b142607a439981d9017e122c4c241b582fe06d40be812714ca12840c683d114ed05ae0b582f105e61a0c13ec17f036b040c30484a104f905ae0be817f036a146c052816b0e66154c1b3817f036a146c081888d0b260cdc34484b91e5e000c8038e19064212641898dcb090e11e4245878e8a3706341e5853e8643152c2a888d91f9e366c1698a1902063f04190882f0ad63b4a0dac43f0ae105ae2a581b50aa60364073817d02fe05ac1e580631ab204941b284fb103105ae08583af1b0202fc316851b09d61ed456586df0dd612dc0b5451b986e306c616851b184915c606c812702fe102c07f406d80da21f2249c57709250a1e63e8135169d073e0e7857082cb0d3414381648b1314cc032879e863f32c418f8b4c839f04dc0e74585980604c46064571839e04c409a8b028a6b18344cb4403827e100a233c467026204ec58f44bf89d604442674495961e04c45924467987a04d458443e3897e0f8c43e444988b22192212c6bf0fbd100e09b8b1e87e337d43d3839283531c240d443e187c2170c46143e198ee16dc63a43dd837a161c40280b30bf50ece1b78d71118e12c41518b14874721d41cb43878aa6180a1a7c24507590cf61b786ff1d610c7e0648bde861f197c44e43078c32182c3fc430587c21abc43e42af80c63b620a0c3dd0281089e2f5822683af0e1c43e41c7869a100a0d4cd490205066e25c8d3111e506260488fbe83073f2c7e9415983a23c2a077cf3d01de09ca07ac61b04f103962398eae811712e43394073874a136426b80e480631e840d4807302b200c41c08666806316bc01887a1094601cc0ac801911a6181c7c4808b1e62028433f86830afe15cc43b8ff3069205f444681a90d32060c03b871f031212e416583791ebe03d41c0819b0efd03d629a80f50746048a0cdc175188a06bc212418980ee049c07a415980e600c4096c7a1111a0bd208aca63140103d6081811501ea224c58583bd160903d6036813116422c6c07a8b28822b028408187af116503961d3800900161b22045c07300621e84446817f05e901ce3d0807307fa039404587091f2a14442e8868d0a5e03b603b809382b221f2045c07301ca022c04980ed00621e8425181a90ba2151c2eb8d47061a1d92076c07301ca022c04980310f4222340818f3101420ff425181a90d1e1a34308838f025a351c187807719fe00ec261818101da25cc0e38f9114ad03b603b81031c92))) (q (q (ReplayFast.packedGroup 6 0x196c1e140c9816a18ec43640b58d6a2272059c3dd07e9028e4388041848e2112017c96500e9003e0cd800f0f420ff4124824d037a08fc017804109760dca020c0a300820bec1af87a10336003c1fe85b48083003c0cd87a107fa0104044854d0e1602d475080b2816b01a406686d70dd61e12059c00f03361e841fe824d01460d2c020802f049206f411f84c5039e3ac418b82990ece351c2da40a3808200bc0cd800f0f420ff4124824d037a08fc17a856f09860ae41b9870b1806161409d8ab115dd0106017819b001e1e841fe8249049a06f411f804105ea15bc26183730e161dfc0b0835120aa2a4c01484968083066c00787a107fa092412681bd047e0d2c78281f50ed2064c0e681790e161dfc25286f320aa109c467828f01e21a9c1508803110e163411b8977151601840b0813f026500be0cd800f0f420ff439f819b001e1e841fe8249049a08fc051804103ae02d4059876d1d0a37e40178f3b039d0106051819b001e1e841fe8249049a06f411f817b14fa368c6fb878b09aa066c00787a107fa092412681bd047e29f43c5817b1b4637dc252834b04022aa437981f503f61da421384c3119e00047aa81651c821634353822d09b6159c2468415086e0834172868f0796146428b804107361d1c38380c9026709cc09b8b26819303240998701174909ce09b84191635083645f80c916a9028e0cd800f0f420ff4124824d037a08fc05190071b4637dc3c581d706a2135479441d7801e066c3bf87a08147066c00787a107fa0934124823f155212ec05984c501461a6413983531a8e160c0718cf48147066c00787a107fa15bc124817b06de02d405981710146093c44b884f10b61ecc24d8ac7052a1b94350874d0311028e3d0800f03360ff4124824d047e028c0e787ad1d1a024445f40a3837a0ff41eb90091e0607e444389ef1e9621ac3478434801f1e840cd823f001e3ddc0518891154608340378e91000a00b430b81d71942401c1b782b1049a06f43b686c305ea15bc536869509c6393c69b42b18aa626ac33341d78146003c1068e910c2e3a4c781806f1eee2a8c15881811b42222c33582f503ad0ac611f84bb02ee0c3418c836f03ea390a106c00f1eee028c55188910336000c02c820d05ea0bec14f85f10d0203944d78dff098e12ec0c086fd072d0a7e381843d0872321a118c575087a10e4607420d801e015c02c80531eee028c5518891033608fc10681d7053e092411b81bd1c9e0cf4385854d02221512106c0a311220b9430740a3801e066c11f84b9060e0e1c32c820d1c86328414f82e501462a94748805511ce016422982b11cd6169c66e420d870e0c1c25c819b001e08fc2cf82e5041a3a447498231062206f482a812f17bd08360298055041a01641584231870e066c007823f00de00b47c38a8b046208dc11a836f200d08c611f830703360e1c2cf82e5071a0dbc1188508871b003c0cd8387060e08fc2cf8e9305ca2a4c37f846b18a10e1e0ca85b4860f12e4007823f05ea0c1c1268249037a2a5c0378e1b00b203942274307871a0bec17a85f30972066c0078f77047e199c4da818d098e12946d089a1060e3f9c2d28563070d0c1e1af823f1c863c6c6cb836f067a0c1c80d438d85f60bd42f9800f033608fc65080530f163a147498005200e00b433585790eda093433389610c3204bc20e8888801f066c11f800f0f1e1b0417d8799049a092425c86630dfe06f417a834b05f612e40458681098e0f8c64d84a5071a37e43b447998aa626d437f818d01161dcc1f18973071a36323cbca630d023afc182478f847e066c00786c105f61e3c2a9866711b60c123c7c6c10e7f0bec3cb82f48d83003c37f84028c2f0b9417d88910c1f193c3188cde8aeb30bc21d8c1489ab056c0e7429f8aa6199c6d7868d0b4a1dcc30741d7833608fc721859f0499066e03b829f00da066c5a680770336135411f888905f60bd41af806d03ae2d6c2ba85b489ab1e840cd83c3031a22420cdc19b05f60ffc26a82f50c16407430d84a1047e15e42068e6114ee229479c828b18c60274126891d0bb51356189888883370c4c0cd888888c31dbc2e5823683370ffc03b84c5053e11741e18891080208fc206861701461184452905d18c6135427c819b0bb5118603b861700da08fc23085030d8111865a483b1077a2d2c5a7876f08c23a0230bc06d0986131439f86170d822d241de8b4f0cfa118a360c4c3098a01b44b583931cae00dc0018adf085a1b04062817102c11cfe3478d1b1e7241721b9c36f1d6205da14fc2e50ade216416e83730c361cfc6c3829f1e721a3a39fd05d0c150dce1b9831310c915be2b7885505c221222cfc0310cce154c6d78245136a167c3c68e0506823dd4800454d8fd6093c3f74509801e308c0628bdf0302056c6288dad08d704c463d400f8f3e1e642d7823f0f1e195c28485e3047e296c300800f060a0f8c3ab873f167211ac6ee8e868a131e6411f878f0a9a154c3008e570f4208fc300800f16b60ec45b283c3112212e40c684c70a1212942fb85f88f3f003c57a479d9eea3e623ccc23f001e1804124824d037a0cf40c0815b16121e6417a813d15311e6611f878f0f2f0d7c2da433d847e0dbc19e81770deb12ec3d0400f847e01a409f8a99018e276430086f5027604d46028c1102b617dc007478f85f6) (ReplayFast.packedGroup 6 0x1e8402280231102025c17b82e902f6072c064850b09a21494297839d1122049c00bc1cf130e0a1c447863109ce32045ab8cad0226005a064c7a1008a008c440809705ee1a640bd84a5019212e41cf818f10f60b2c091817e831f1e8425c8699094a051c2c5840d094e3e3c24684dd07ca355a064c7a11e62049c1d681cf0006278c2c584a7033e3a842fd40458f42008c440809705ee0ba479880c9031e011415c418f8f42032417b82e91e62149415c40c98f420d4428887ff07e1025e01180970f4216c42978525110223da04bc7a10b62135c7be8511094a18e4798802302f6025c04985231432032447c81268193114c30540978f4216c426b87091efa3cc4011888106a205ec04b82f500ee3fdc2a5840b20aa1a340f78602812f009c7be80530921008e3d081bd02f60dac04b80231efa16c428880c9004e401c11e85210a56024a064c7a10046025c2d88f7d0a221c24234836b06a206f424e8a0520aa07bc11a8d710192148404940238f42025c234836b028e06f4366888106a205ec16b818f20aa26fc02d873d03de008a0c7c7a106d6051c0de80970d9a0b5c16384691e620d4425281d912b60cc4292823d128e14fc0c741d98f420b5c04b888108d2051c0de836b06a226dc0bd83df0ffe162c0cf87a11b2a3cc475085fb0f4210742008f3703b20e74324441d8f420f8c18283f11e0e19221efc7a106a212940a3818e85af1e8404b836b06a206f4252814705ae222c07c818e85af1e8404b8f3111020bf416b895d08da0d4434c8147037a0dac4db82a502f6072c1ef81170b16067c20e85fb0a1614a4529823d11221e2c3fa811118d631f458c8c6509ce005a20ec7a1092e0f7e3d0809711020bf416b81bd06d60d4425283df0f1615f411e43df8f420d4426a9054812f1e841b5888106a206f4252841d20aa222c04b83df05fa13c412a82331d0a203c26a44f191021c441efc7a1083a0d4482a8097094a222c1b581bd07be12e404c88e90c8a114c530839f00b20ffc02f84f104aa08f42008d0507c50a6614c88128a1309542da43df91220d440a381bd06d626dc1ef85d301de0f0a1efc8810b69024e1ef809289c708d446d823289771a143218434893713d429e441d828e06f41b58351136e220424d841d0b69126e3d08497910205ec750446b90863cbc34743899a860e2221acd730756024a210c1bd1e4a34aa15cc401057110763c389610b0e1d1220cc7a106a212940a384b90c46285443c4179883205e465b441982f20efc5a0440b9df22ab21f4c0031d8d0f765528cb0842703bc109436185da3302170c9af0d190afe0368ae4853704ec601429780be35da13bce0d02450816036869683a734342ce41a3882606620bfc3531e6e351c2d485e7142d05a615f8a3a81fb080c178836502fa0d0c30d8269052209dc0d180fd08161a3c14d86430eb2074c75683dd12e21ccc24585351309059e22c87ec82c3095c1798a670ac905163b98296804b028412b80ef004a1c7c5738d09046e13e41c78f330a4e07142ad879d1121023e056817f01de05840368167028a05a406686d70dd6081417082670142023c1a488d300ee174456a8ae7200e0ef41f88ae084cf0fa4399408f84ae03bc036817f02d2033436b86eb040a0b8414886d90dba1ed42ce808f11f508161b0899282d305140bf808904ce04ba0a2c17f01de05840368167017a051479880a100ee2b5422e833a828b05fc077806d02ce051406686d70db21bac36e81690b3a326447241698b7e1f0a0a2c257028a10640bf80ef025e064c22e80910fbd05160bf80ef02c201b41b0810f02d21bb437886dd0db60344066845d067604bc03c820501221f843e187c90d26051219dcf3100621eea0a2c33b028910660bf80ef00da0b862fa87ca82ff05fc0b04267868a059c6b587450b8e00720a2c26705c205121ffc1bd141608ca1eeca2b0ae10f066a7830487671aec1cb41b9931e06e20b5c4231c390216042816a8737096c1b784c1042e05da1c6c5f71f9604921c3cbb3026e2f8a080c00d000a10343118101069a05621b9c30d1b510d1e1a38b5b0772338a1a3c3bf068d0d2e1df8af883af36ec0eb846716b6215c1a3c3b116c90cf67998421060f1344169c91700120ea215ccccb169a0f0466b42b1865e05b2150cdbd1a9e0b4a14cc7b110490a5626885510ed50a3e453876111750a2641186bf1025093612683b705da2da2139c4b90eae1dd40cc424d96ea0ee467d4247848e2d7c1de8b74848f0efc1768cf0810b0214246422d845a2da41d88b5e845b0efc1dc8ce6841b18c444841fb946e2f7a0ebc13b077e0bb462b8dbb18bd073632284fa83470bbc30d8fdc833703bc4f54117837a0dac64f8116803b094c1b381bd068a1ab40d1801d200e34ac0fa82891e41064e1a28fb082f30ee41d88b3e82cb0c346f6416181de0ffa0aacf670fad03be1fe87a081930dac0de8d1c816b12e482640b390e2092c41a40a390e2092c41a80a30292003c11f80b5193e02cc1a340b58f42028c0bd824f0192003c11f80b50f66213c173815501de225a0aac69f0b6902d60bd87b510a63cc40de88d7113e055422c8573016a22444da83b31d5102ce1b683150d3602ca099cd0303110326438824b106a03243d083471e62227a064c69f0f7e032434f800f097622243a985b51122)) (q (ReplayFast.packedGroup 6 0xc4c2928857036e2ca4098813716222d5c7b18b35080239e41d48d5f0ba2175c5bf820b1676006c0fc823715d6083c0ea88a0892f0efc09a8857190912461f4846b878601dc23583b90d9236ec0d7889088d72dac09d83bf18ba3ce4674446985fa28d417d445b881a037222bc3911d8e0c1222acf4f08cd113634c848c885b05e442b861487ff357c1ff4361885a0ee41b0442d96820edc5a24099813232ec1df8b44883b27d41868786883304f42b543e987d235f21c8c163007a24a20b1cdbb071e13bc1c884d102c60c121fec8dd020a283a1eac077068d0ec61d883f108010ec62918cf907720ec45b98cef07aa35740d7889100aa0a7a1f8c0770bae13441f88105071e0d1a1f8c5470bae23ac37a825703021e4418743e589ba258437d43df8aba12ac18b854287172374475433b8cf23d5a198c2351c850a060c487490ea21bac374828086471034161431b91ba107a18bc4f70c661a220d1c1a30f4105fe0bf87a081fb03f43d0416182c21e82012c0250f410bde19d87a084e709cc3d042e99a961e8216cd0630f410b5e35187a085ab19643d042c58aca1e820ccc1990f410b0e76a87a0816b02d43d042bd8b3e1e8215cc5890f4103fe07f87a0854f10b43d042878b7a1e82138cf370f41039607287a08437226c3d0420d91a21e8206fc0df0f4107f645287a08117022c3d041f78cc61e820f8c1f10f4106560ca87a083df237c3d041d98b621e820dbc92d0f4106c633587a0835f14fc3d0419fa0ba1e820c7cf990f41006600c87a0831b41543d0417d91a61e820bdcf310f41045e6ff87a0820b12843d040f982fa1e8206dc4c50f41035626187a0817712943d040b189461e8204cc2ed077a2cfa04bcebf1a9e08da01ec18d0f4100d6292845a80471a7434c8ee2802f1e84252814702f606f41a88881002e00d404b8e71004641544df809906d626dc0d6826f11820cac2428e3f0d621d6c01e8fa108d9026617a812709a9008e04c88810046025c1a88017037a02c41b581ad098226fc0c7825501761c42058c7a1013222040bd809706a2005c0de8147036e136416c8d7b1d42067a04cc7a11102008c0bd8351028e0c8c18e8ea1022d008e3d084a506a2025c7388035002e220401182f50f420d440de814701aa06b40bd8ea111b200040de8351016207f427284ff09fa12ea011c7a102f600d404b8e0b094a0d447388017110206f40a380990ade0dac4db81ad00460b1426089bf031e087406d846b03f9036e3d085b101b613744bb80f903b1036e27a84fd0d15008e191800111b20b54319802306a213fc02281fc81331e840bd8035012e382c1a88891002e06f40a38d4f0d2a14c40db82c514ea10ec50840978f42025c4408017035615bc17a81af00ae0184032800b006a22441a8817b028e011434a818f0caa3db434d8d7a812f1e84440801703560bd402b806106a205ec0229054806b1e8400b888106a205ec252803520aa222c51480970356018417a8044812f1e844df8099082609ca01ac7a1002e00d4001806500c2188c0cc40358f42025c00b888106a206f40bd8147137e063c12a821b036200d4082849d083100d63d0814702f60d444408017012e26fc0c78255043612e406d81b1037a03e401a81fd03de35ec36684850d3609cc228844d20020af424d868a83df06f40fe80db04aa0c8c521827101aa06b42fd81d9a0021a220d8c7a101b6045c5218271058606b44968105006a17ec388418f86a206f421080f90e45045e0de86cd065600040d840db837a14c40db82c50c8a00044fa88ac812f005c4408351028e001c005841301b603cc06c8117036e063c3228096836327d4388418f8f4212e422841178f4212e4298853308ad025e0de81b706d626dc08b88c1115a161c12a83f4808b3a840e740239a9e024a00bc023002e025a011c7a1004605ec1a88881002e01140ec81ef094a12e426385b50f4209541fe81f70dfe401c0e781b1031d07de3d083fd04aa06f433b823703ee39e415341ef8f4205ec011888103b2011400b8351024e073c75081cf08d627d42da41d98046220417a41b18f42130c750874b09621bfc491862308a1067e0fa80350841025e440830e80a731640988c82808b1e84011888106a205ec2528045012e067c12a8e7100a601642b782f511221a5472780ab18f231fc1fb8c0c833f1e844408023008a0d440de817b05ea19cc3048ea1001e1eda0cec0591db1025e3d08023008a129425c80970052188c22789fb098d025e00b88810a121e841a8905502f6129475984b90046011400b8881037a051c11b82331ea60c5c18e81b1091a0164473841108a634c417a80770f421a8c1eb83fd1a660672022c7a102f62ac200bc7a1004605ec04b8017008a1e840138ab100de01642c78198808b1e84013888105ee0ba40bd806f00b2032200bc7a1002e008c440809705ee0ba40bd80450191063e3d084b90346073c78c810481932244093864f0d2901163d08f3109720114553858f089901163d084b90d3212940a380930a2214fc83184a90012358a00bc7a10046220404b82f705d20d44798869902f6072c252814707320114064851108aa0e2c1e2801709720e7c206848d1aee063c0858d5920aa143c7a98e0706361fba0c7c4d51a31005e17b82e91122049c327820d002e0a1c2898cac8193) (ReplayFast.packedGroup 6 0x2ec23b803d11ba040c6f282d10e0a17fc0b0821307360602035c02d01de014c00888dd04fa174c1c580bb091e00c4053821303362584280806b01de00c4008802d00a60e2c24780bb11ba09f42e980a7057a04bc077808b0cfe0b5c03488dd04fa174c1c580bb01420e7c0ab80f906f20cdc749827b0c19055e077819b11ba09f42e9838b0176028423c8477007a06041b78db50456055c05188a282af147408140a780d208fc12b818106de36d4053812f01961b6436e81570f69072e38d878b060905463008151079217b4062876482a318041e4871480a7154c077801100a626bc2f880e5006205440b081cb0426066c12289611c06236450085ef072e1d0437e8180839705442a980ef0022014c4d785f101ca00c412a81910f1a194446c86551402273408b83970bb223ac21782230432120428e41918b421b3a0a8c55301de004402985f10062054412a81291b5e1e3468886ce82a3154c07789af0062084c0cd8aa90ee609142ca896111b2280400b85ef022e07a447586f50301014e2a980ef0a821a3408a8053140241047798f7502521dca0a2c145087213220a2cbb708762fca094c25705e9014e2a9803101de13642d08052822b154c01880ef07c60f644e2819d09b2014e2ec85d31b2d00b6008855301de00b409481270dea07dc0298541208212ca029c5f102a226ba016c55301de00b46de89da805b03bc07285530d1a1504471839d00a60f8c55880ef071611e4016405381de0394471839d0a82154c346838b08f200f48208e19005b03e41b782f506820a34142811a8023154c0778145022a15040088503005a0c14063825700a605441c5839d08f236840b982f50be60a142b8825a82a304a409381170dea23aa029c55301de0454008802d060a031c029803708cd031e2a980ef158a066a029c1150a8200440a282571de60bd2016c5410a0603bc07283c9005a238c08b889111d61bd4093829e802304542a081450aa6195c07785af07c60f6402c8dc302a2142c1ce852b1122031c0cd8e9100de3a4c12d82f50f2600447c9806b039609d422c819100a608b41c98baa832313cc1c48190845b139c6eb8d89075d05462a980ef07b20f8c02c81150a82051421983ad04ae38541c5808b1b42096c17a81730be618641428570822b154c07781150716190421982571b4205441f183d9107a3a446de8f031942096c6da8fe71019054608a86410aa603bc11684d309fe0542116c11501de00f47aa838b0aa6190421982571b42051433f83b5072e0c146c880371b7a36d481082f4822b154c07785f1135e08b437a81f7076a04541cb422d9c6e03bc2a980c7135e17c40a2867f01ca36840c0822d14c628041cb8f9f085d08b607282f50dfa0ed20a2c55301de36bc34683ab071623ac2f88e37135e1bd40a280c70302096c0f6c5d9018e08b40f681a103190eae2a9868d1b5e03bc05d8105154236f41dd8a870aa61a340778105154236f405d852f0866095c0c08daf0b320eac6da8319061a0eec02c8f031c0a28c412d43ab81de154c5508daf0d1a36f465083ba8727044c482434b83f23c14480433d92c20f9429383f1046d0c6e1a3856106090c1e46e87fa85db36f4049426f95be24ec13742e98d6a208a168c1a11b5d0ab632785290c9617bc16842ab8af60ba2087c6450115026e04d8907021e206a151c68702220a620eacc5f0b86312a00dc01b0f5a01b403b845d10da075404982a31d361a3a151c68f054603ac07488650c362122151cb0b076e2c1a0eac07708ba21b40ea86ef039d075603b806d05461174436801b131a0aac346845d10da14bc0ea886f06be07c428d83aa83ab1174436852f020a39241d484410006146c775861b03aa1e0c79142ab88ba21b400d8f4f1d2e1a32151c077060a0a8c3cd840285471a3422e886c84c32acc5a6401b8d4a01dc036845d10da098434680930fd61e6c137801b021e191442a426f96360ef4590426180ee1174436860b0d1a1a3c3228e9b039e3864796424d849a0bb41df8a8e849b25e41de896c83eb166c3e14001868a094c0de81f5000206942b9836713860ab2123c699061d08b67738260841f1924093826f1b5507f615580a0818f095c2f04021863a132c234401b90ce04443f5401380260934009822d1e72006c00983b90276316a00dc0210026093411684f916d236ec75d801b035e10e4448402196a2004c126822d027a3ce4586401380260e1412385250546004c1a58021018e10042eb83bf15d203145a340c7802635f40048857077e2c8c7468131161900861df8b6e80270084183820f002606dc6788525054630a467684010bae031c65e41b7925223740db820d000a000c1d4850709a20e3c20f81fc860f2afc54a84f90a79083e0108b5f07d22dd2010c01305da2d7c4bf802116f2140c4aa8393000a000c4948507063500864bf80130042006c0eac4470a5e39240db83a900060832010c5e50cde25fc0098d871662248420b8021161a24a446e81b7867a1b2a038c3c3036e0754107830719fa01c43694307876e0ef46748071805a01c402a84531121083e1078b6b076e2dda107c3b905da33f20eac3c3112201b403b88dd036e262c3aa898903aa04142068a61091a0c1c47741d5836e24843aa41b788d6035c0db846b0922125a0dbc46b16e6414c235876f15fa)))) (q (q (q (ReplayFast.packedGroup 6 0x121c03980990bf202e4080800e804701c406a810500ba016c0f680cd01de10ac0c08ea1028e03ec2468017004601b4009896f07d6253a038c0ef081a182a02ec15700b607b406680ef00ba01c404085d704aa024c1268d5f166e018c22183a911ba135c0c080bb01e6194c03f809f091a01f418e823c81e702ec0c68d75061a0c447ea823c810303340f6805b00ba01c40ab80ef0dce03cc05c8df11b4637dc2d5808106d60c8c4638499012617441a580b281e7017406681ed00b601c4373815701de08dc2fc80930ba2407c39c818101e60c341b5837304ee0632038c0ef0b961684690809280bb016c0f680cd01de035406d8181028e01c402e81690b96171c2d0809307520e946af807b001205946df818d091a3d34208801712ca0f920b4c05d03da01c430a818102ae03340b780f38bfa08e47c68311013e063202ec1ed00e218540c0814702ae016c06680ef01e6063c0b48d5f00ba024c6f887350ba207e4059418f83da01c430a80cd02df0dac0074169846a1e1c1888653031903ce0778c9102d101c60f68181039e055c02d80cd01de175c12a80931abe01c43298923031a06c4359812880e303bc0f6805b0bae024c6af80cd04aa173c0c081cf00e239240798f4d031a0c34694407181de07b402d85d70126357c2ea80130302267c06682550b9e08fc0e782dd02ae08042d78d2f05f60bd432b81b100da022404f8071092a034c03e851507e61b6c11e87770e5e0d5c3af81bb0d8d055e02d81ed019a080407785af000a000c803815702de073c06d818105ba222c0c7823f0bae173c2ea899f0126004c6af83a7075234bc21b850b05f60bd432b81c7011201b40698071092a1b6c1f9872f0eee1d743af84cd0d8e0d640ddc1bb06e9063e0f6816f01b6060444580b30c2905be8038003000a016c0f680cd01de10fc70c832306d6036c0c08147111605bc2fc80b3093105be46e80ef0bae173c0498d5f0a0e110c7f6823c82d3172c0494157a00e016c0f680cd01de037c0ab81cf1c320b3c3cd80931cf2175c11b4157a00e000c02d81ed019a03cc1608e1881e703bc18384830e3210440498e790ba2175c340833d046e05a42af40df81de182a02dc0ef0c1603bc02d820d006603bc02d820d000a060405d80d5028e07b40c681b105520c540db8061071e134c1f3848d01be11140e7815705f9037e0778dbb12aa1a141874061881a063c15381af1c3202d4704405b81aa060405d814701de03340ae8e9b0d963ccc713840d01e6134406f848d063a0c9c02d8e2b089e357c491807b0479016e193831d019a03bc0b7805b00c208f42e7823282df10341d48123016a091a06fc4d10912245c1698e9d0012070c78c80df1c760caa066c7f501de01b40478363019a390c53840cd811e0d8c077806d14e20704316808f06c603bc03680bd096e05bc37886db0da20334044820307320fe2101c23f01de0d440c68cc900ee1cc20e0c62d0381076e6ac8306838306040ed80bd011e07020f6c0ef00ed076e077806d017a17dc1f681db15e607b47a483b715ed07b607783ed00da02f42fb872b03b725444a980ef036e35fc57883bd15ed0706077806d0382075e04887a4838303bc03b8ad48343066c1e1889111ba00f44758dbb03ae02ec1a38f4f1af9066e1f183910609064646e860a82db24cc49786b91221055e32282f482ab060417a81710e19045e058817d09da098a08ac8b50fa614b448c40438276010a065cd97139a192a063cda10715029e1fb8c2280d73ddc0df40118022029c07780e500d6053c0c0836d1f2e031c6d7854105820862063c0c701de0044053806b029e060437a81f7022d031e2a980ef0022029c035814f03021bd40fb80e51f2e13442cc40a784ae0bc41098daf09fa0b12035c01101de0394035803d03ee0a54101847d08fe120437a8181018e36bc2a0828705760ad44b880a702ba15b2063c0ef03ee1bd40c080110ef200f44488203052a154c08a896102aa0d443ff84b303420634063863d0cfe1dcc0e0823f02ae0eec034862d01121bd442980cb0dae1b6c375872f129a1fac120840882af120423f82cd058e0caa063c6f503020d442a980ef096606840c6848108fe004434680c703b60acc23386f5017a0f2411886f50c59031e2a980ef018e0c1470d829e82ab00c412d85ad0425045607781f70dea06043bc847d040600f414a85530062066c2ec80a702ae005c0c8811502aa28040d0821d0b561434359818c82af096c3ff81ed096505562a9803101de0dac00b819114023bec32383c10479029e07785530bb2066c3218971140205542b481cb04b60dac11e8a29078101ae03580110aa600c407780a709a2055c6d7854105ba0bbc32282c105760ad44488219030236844e288eb10ea13fc23f823f0bb228fc454816d0fe908662a980ef0dea05dc38d863e82af029c268801101de03940ab86a51f2e22440b0c4590fb5055e2a980ef1b420e2c2cc40a78022154c01880ef022e368447580a709b2190c2a0868d05de18aa08bc0ef01ca154c01886f506da3e5c4758117140229b426c86431a9e150427d862a822f045c25940a791ba2832035c0ef00d602ec1c58449112101ae00880ef01ca06043e68f9711a9014e1ac8e0e805b368447540118aa603bc008802d00a6237413e85d300d60f8c23380ef0716) (ReplayFast.packedGroup 6 0x2c82047c08f01860bcc44080eb007a040c23340eb91020c141f184670206146c2148d510d09030e04780eb021e22440b7818107c6004423380371d4205741518b1f175e030c22c8c1102da1e5c214868482bb233c4dd867f1b4623f421e8b1f1822030c5d7412d830a2242087c0c701d70f8c1c2816f00221bd435281ef11d607dc0ae816d091e02440758acb0dca1d341f7408f811e043c04782f102de0044448812d0dea07bc0c7412d811e0bc40b7801103021cdc01382a3053202b460840d38166005c12440279eee3df40138709137612cc4e882a8811f05bc00880d3032a0d7c0f786f5025a0e044408ff310ee023c13581d51269023e440838102de0044047809b0222044c0ea880701d21e8a096c12d01a7039406988910332023c0d081f70dea060437e82f4834305bc0088184811f03940b7801105e60e04440808f150e3ddc7cd8c3d0cc204144cc82c30f160542069c16f00220b5c045839f071600f439380bb01a60bcc07c838106f23a4c39b81430c5a023460240d380d205bc008816d02ba03ac0488acb0dca1b6c00780d2833305bc008889101561bd407c818f83ee061622c816c82bb1f4c0ae87dc82f318ac20a844c82df01dc0bc816f0802066a0aac15508a505e60bb84010d02182c07288dd145a022a0bbc07702df004c0d04169863a19a20aec6b90fc1055e09a849481c3049c0708df682932bbc09e8aec8253116c0cc41238a3e0822086c46d014f33440538cda8203227435f887081f7396c6a840f385560c3a078c585027a04dc60040ef8512207a06fc0df01221f7206fc0dd0f9e024421240dd8d7e40ba064c2e505f6032206cc41304e503461b3834503c503367c28297028503161ed8346817332bc0fc40af91c622440df829e81332e7c60280c51895023e63985c31915020e1a182f306ca09a43228369039a0c847d6408185ce0ac203fc7ab05021fa203ec26d1b6101ee1e288e280e707d43ee405d8022004c02e40718022004c01e816300e201cc03b819a80e7004c6be80d710ae1152038c01100260f5202ec55507a9016e00883c280a73d3c0ed404b86be040a01ac0f9024d00ae1b28d171f61009679c818c80371004009c0ef00da004c35280ef00ee03bc00d80130bae08fc0a4845d005600d401282f7025e095402580af01a21b6436e8a4f0ef9012e04887c0804b03bc00981490036175c2ea845d005600d41e18891047e00942fb80a103ce07ac0bd82551c021c3406986db0e5e293c029885e806b095c01a8025014205ec437403585ee1f42015c01b047e00a40e987b4805302443da401b81de00a40f6802b06c2006c01a402b803603bc1e1889103da00a4009802b014605e2015c0ef1b763b1c27c81af0436148c33e855a8053036c00d80130dea0524077804b07da035c75a8e9907fa27ec39284d909a2135c002802b0052176c1f3805b091a110c038830d063219c402e8d9680e303bc74c80130dea27ec0028eb509ae0f9c0a483ed0056035c39285db00b61234221802909a213641fe8d5f02ee078420e82351b2e0c4402ec0310d5618a413a805d025e228a02ec03101de1174189862f04960a3a02dc699062a0c9c3388d96809703bc6af801b0026052402581b7063a0c9c26f807b0662259a025c0db0036004c37a814901de012c2e8807f1afe215c3b790530a4a002400185f702ee1c340ff831d00b6396c1f384db0c9a1a04721863680b7118c22880dd1c8610b2025c0ef0036026401ac0a30025006e07c801381de033400982571102023c00d806d155201dc1b38035037a0d141ff804b012500d6050861f004b2b9c4a783b7077a2b8c0db8ae08037004c04780cd110217440778e790046069430f825700da00d40f6853700363b1c80383c30049008e0f286ad0141006e0d2861f0e3d004e06681ed00b6004c2eb8071003602ca009c1ed01de033402d805d0046004c036898d012606046af80bb00e6173c04080df11ba123472d868d143a01f4094408192f60ef44b7407d8886188c8038d2e80e703bc0f6805b003602cc04c407181de39e42eb803502f1006e02e80cd0036060400b80fb01e2043410587948037008c02e805b03da033407785d1012606042588a21002d004e02e805b03da033407781811d420574039805d019a06040ae84750912122c241847d01de357c03e8297105e02141b58ea306ae08dc11f867703da004c750805b00fe01b400d8f9f062629c43f6401b80362184171826f07d62d22011c0cd01de01c46af802300fa0a5c11b823f105e19dc0c08489091611f423a848300ba0574384808506ae01b4538845d10420ba4408407d81de39140048dbe80e3008c241805d00b607b407780930bae05e475083c311221cc40cc80831e4d008e06d80ef00b607b403e80930bae05e42e88e7900e2008c02e80cd03520f0c448806d155223740cc88e3091a0364373812305820c2c0c0815d064e0fd40c284e080fb01c402d81ed019a03bc03f824d030202ec12380d5091901c6011805d00b607b406680ef03023a840ae807100fa357c02f8677002601fc03683130fda02b437b83eb15e101fe0778d5f0bae118203ec0ef00e501c60c0805d02ba3a8402d81ed019a03bc0388073812617442eb8745016605e2038c18100ba016c0f680cd01de35fc038899f061d01c6242847308f6)) (q (ReplayFast.packedGroup 6 0x2374096402181aa100a004c0d5004a002446e8ea7060a1bd40c080270041002646e889100120a7a016c08f0d19009637a8181119e00860108190801b00042da40098dea060446e86f500d6009400688dd0dea049c21f802d14920024820868505821a3a016c025001a03541ed400d91ba1bd421f82b7001a0354062400da0621c5c006402583223df4010c0110b6900762b9830304fe2432007c01310b500360b7868e80130f446dd40059c2a347a000c001006200141b3888104ae02842fb81bd0e6603e4133801d127a37c41194001800a03e4018800511020024006800f0e66099c00082f8801f0014440812f000a03e40128031000a095c009800f048a2204004800d00423ddc068802d0b2e38bc14885e31cca035c07280ae805b00240188005110200845978737004a095c009800f048a2aa400683670d3202c43a1817d069215fc16a82ab1f12042403582f90bd617a416d808505720514135809880430094018800504ae004c007824500422aa44408009001a0d9c3008679200e0c7c1be8dc113ea00b4058817d0afe0b541558f89021216ac11382f8805b004c3008aa90b2e38bc14285df045626a419540258042004c3368bf6804300144408009001a2272007c01300ee0afa006c01100e205ec02e40098012004c01e80110c150026009803d1122117c44e4005800a060437a801303de05740bb40058012001403b86a500260d541a6800d033635f41ea83c308ae058c79c806111210036002807701760032004c00500ee02ec004800d8006004c22b80c507161552004c00500ee004c0cd8d7d07aa0c6c012400580120014008800d05fa00c417d806307420e7c19f8da500e90026008800d05f60bf4134834d0062002412a80050d4a02ec03c83ad1aa219ec0758648801b001400886a500260034063803106d6353c00785ab055e20bc150400f9a9e00c41b588731a0214bc36a400d800a1d5c3528013001e00840068da31bee100a010c6a5017600c4009873700b239c4188823d07160672007c009000a02ec018830d0442003402c8e70801b004417286a5002601e409380451a31002600280bb006200240068005002200c403183a100ca0e7c04b800f06d60ab4439400d800a0044018801305f60dac006805f00b201941cf84e3037a06a2006c005006202ec004c01307160d3a002c0110d4a02ec0a3803100f200b40048057001a008417e834d1ce200146f88033014e00ba002c34d0026091405d81c7084e00140e881a500de2362019c01100420bf41a6800d006201e401680570176002473880130d4a37c4053809f00660312053c013048a3e340e888d90cbe01be2a78140804300c4009800d048a004403c8057005a002435280210192029c23680cb0ee216ac21f806f1531032e018802d00ae1a9406480a7002e224405d80f308da1a52053c6a5028e0d3479f8e0b04b215dc7ae40218062004c0068245002201e402b846f1b4a1b5446c8021069a097c5094021802200c403c8013001a09146d288cf0daa192c02b802d001222440a3801708da032c2ef80211a0208bc11489b702be05440fd40218d4a02ec01885ab024a382c3ad81651dd90036008807900ae00b400486a50062004c12a8021001a0bf423680a7043e0324156843f024a01bc706818e81930e0c439400d8062095402b802d0d4a02ec009834d1ce2003406480f3824a03ae7058eec819309a4018867b01e500361a6814708de003407b818d10fe027c75386ae801b001400686e08043004403c8057005a002435281470062004c39b8217043a16ac6f8887301d611bc06482fd05061474145842705260ecc01081408193004401880131a02298c36a40578d4a0322016c1470062004c1868319063a0dac25e82e5001e088411180a68013000c03c80110d4a00c4009800904aa3d340168057084e032417e846d035621cc7b482ad014e1b542a481ca80af00b40048011021a0c3c02b86a50e6e00c412a8f4d119e0aa40838da7105e3da40cc410d8006004c524402d8062002412a8f4d0006002c03c86a50b5606fc0164075919e0c3a016c01100260c1452485cd084e0bf40864009801601e400886a50062004c12281a1001e00b423f80750b5606fc39e8009147e3d3408740758d4a004c016847f0062003c0d5889110e61b5451f80b30e29002600181a50062004403c800f0356002c00486a5028e004c2d581bf104e05942a7807503533d3430041a580260e8a007c8910d4a0bec1728127001e02ac63841a180621be400985df048a000c03c80110d4a02ec07280c9149206ac7e682350622071480b8cd880f31a9403c419980260bec17280a6831f004c68c418d8176071a0bdc16f1b762554347403180621bd400981ef02f60616008817682f70c3c07c803082db0414206832882bb0044187403182ba004401880bd002618b40b6817b061d05b6721825b183d0576305803100f32374009802c8063220405e8013006218b403c8a8700522e3a03cc013007a095c300874f0ef62bd2018c88104ae02f40098079016205ec01881fd0c023ddc0df815d05ee07cc4208b8717061e24088883082bb02f40ae845f0c09057622f840480f3224402d88911102117c0f987f1129a1bb436e8078821f004c21382fd08da0c7a075c18d03620bf42e440c3964604ec62040438086) (ReplayFast.packedGroup 6 0x7140a182371d3e114a004c0f90c5a02f4009816f002202fc44082f3003e040c17880091562011c011807301222b5409d8b8080472bec09d8c068013004c0b78011017e2204179801f020600a4039809100462a1c2338003002605bc44082f3003e040c00880bf005201cc0488023014205d403382f10012114c22781a30cfe1a04242848707020df41bc8a9b03921aa40ef809c8053304c0988c0680472e0c0988b808013004c0b78011017e2204179801f02060f3400483810c2a16ec44c401f8006004c0b781f7003e38ac16c867f078a067a00fc003081a07dc082801305e605bc44080ff0b720c8c33f807a8027000c01481f7002600ac011801f006a02fc07c80bd1102100402380ff06460f4c312862d00e60524048840e803f000c015802901f202f40fb8013110200c402282d9017e0f341e581cf003e18b40c1800900e6024401c40459122000c01481f7002600ac05f80f9017a008c440862d0156304c07884eb00e6039c4a68e63159500c6001804480571ccc440802b014204bc0184045805207dc009888100ee03d413c81cf0a36108c183860a805700ac0018029004600d41fe80f91c3207dc009888104f203d43138f2d064500ae00180290e6607dc0098ff3110203fc0508060805300a4347802b0022220402280ff0096040c7a7874f1e5e03e41a186191d26013439984310c5a02f405f823f001201cc4d9889e808b00a4346868f004601140e780f91c3241040244045808a008c07c8ab1016e18b4078404985da073a022c02b11021ccc05080450022017a022c0291c0a1a34347802b0022008c440869902fa03e41a4835f0c2201147bb8a870e5a141402980570b2215a40da802b00521a34702802301f21a3c30880451eee2204543817d06be1cb4282805300ae2ac4008804880af000c1a480b10d3207643208415064a1972029c0f9004600a4346868f0c220114558835f110218d2024c25d04861eda022c1cf1b7a3864019c397012500a6001802b0022008c2a58033008a012401a805307963fac50c802902fa00641a4835f03b215a433e88e310020dec1b38058805300cc0118045009203e437f8881008e015c3168149053600a409c8b8080af00ac0198023008a004407c8881008e1ccc02f40538066008c022804901f2220402380292015012607c8ab0808b000c019802b0022220407c81cf07ae0f3c54381ef05ae00c40228733009100e614e88be806700ac07f88810e9e00a4018402b80462204015800100663d3c07c8d5907be182a019c023006600e4036840104c100e602a80f91e8500ce03b81ce80571a34347802301f200ac0938e4901da3a6c01c81ce8057220401180f90d1a1a3c03b802b039e014c74d8441012500ae70c844b0e2e024a011c0330c8a1a3418b8689086e0a9432b83710002008c04185590a4e149401581af07621c3c34f84cd0f021b12011c00300661914346803d0242000418b868901f20d9444080ff0a96236402d81f711d606540728479016a015c3b1862b0476046469a81b9004610640fd405b81f21fd400180330c8a1a3401e854b062e1a241e581af1fd6048446c88e3090e015c31581d91fea08fc0858881025e033a02bc343052201f420d403d8002114c04583cb07bd00ce01980f9007a220405085f70e6609447488183039d00ce07c803d110200cc0184049839e01a4440889103ae12d404887dd04ca1f0a018c057026201240188137117d015e5d4813f027a2b64024803180622cba026c593025e05341c3404b91023fcc0254049973604dc5ca40459122164c0978225092604445ca813d175100f61b28881007a16ac02b8011071a01240358045009a1ccc02d837f00ba01840be85910ad239d411e40619102017e2c9812f029a089202ec1ab035a085409288d902960b2202dc003009a012406d888100ae0e3400885ab06ca3ec45bd8169010e1adc0b2848d03561ff2026c06b00ae004401e804d0326016612189d4809b015c008803d00d602fc31284cf09d612d444080730122042c11f862d00990126035800303de07dc02b8011087e29240248063110e0eb202bc003087e0d9410782b7008a006c0fb839501890126440838d087e01141cb81fb027e40a2022c365062e1a3c3468503058e0a84049403d887e220425780fd014900be017811102cd00c600181f700ee3ddc1eb801f1f3500be3168c12804f16dc330400391ba22440008003004e117c44084590dea207c4a0892f0fba3aac7f986ed12861b7456340278006009c01781110062033c019c881005100c60138eab0de21b4405684ad0b760fea017c8dd112100b644087b4804f1bd43fa40038002000c0808898804b000407740218526069a004cafb026a304a001c8dd0dea11c423d8009000600940b780110042018c705842f0c2616d2010c021004a035404740258042002446e80251d3201241e682e0804b00840018009066a1a3c0e7842901aa0f8a010c00300122374238847b0a4a035c82983c7075a0f2c21580630d06100a001c00911ba0094001852501ae1a0c1d680630041000e004802511ba224437a818100b6120423f847d08e2009c07d8dbd0cfe002c0018059039e26ec2da402781aa009c01688dd0dea01aa013c02511ba1bd406a83e3004e10fc820402781aa00b2012c6f50302233c46e889100b6))) (q (q (ReplayFast.packedGroup 6 0x28c00885a700121edc001c003165d004600380a302e2047408f82e500220f5c00a401193aa3074726876109d10026002800d0162003c0a780530cf2006405088be8003003400480010b4e004a000c007000a003434c800f029e000400c833b01422774008401981ba0012004c0190011006e35f805880330034008800d0d3202c42c181dd009600140068353001e053c1388181131a05cc08f86cd1ebe1d8435f8465122100560038e9105f60b941ee400f8032003c00a4019800a001c00c8333029e00340058761008603a452686e30e3a016c17580b300ca007433240178052005c04882810b6617040d982ff009d005e0168017000e040200bc019000e001433c80ad096e0d7452086f10dd61c4c36887290e76005c022801f061e00ec34c8039008e0104102837507f20c04108845f0065005e00f8007000a19e41ae8a410dd61ca439d830f0076233c00780150c42010c00b804105bd004e003803100ba009a007c4650009001e32b8005801e03e40028823001e01b40be8573000e001414087de801f0014033400b801e0042003c007000a004a003c8810202001600386a50009001e005800700d60d7c47680590fa6004419c800f8ae60192002c00b00d6001c00281811efa1122005c06b06be006c005800f1f6e27242b9818700ca1ed2007c01b00160014007816108b214b445e400f8036002c0358007000a00442b98161012201a2005c24f00d60d7c0078005086e1a944678f7d0e1218443038023002e090400582a90112013c3fa400b80d61c240028437001e0d7c4678f7d0c22181c0118583028e1a640058f0b07ce00fa011c1470d320124414803f00c2002c4de401b80d60d7c002804300361a947be802b002e00bc0408022805701ac1af804305ce0cbc002804706b6059a00dc06b06be010c197800500363edc2b98065003d006e22c8014801f04144448459000b2274003889100da0d7c038802b000a006c050805703e20604081800f049e02a409780091731003e08180a100a204bc4c8801f00be00ec04a8691116e003a00dc0430f9214b44554005805601c444e806d00ae006c003889103e20d7c34c80b1028e1a941aa88cf00de00fc203800507ae1a0c33e8035001200f44ea815b00c63074173804c800b00141cc80710d4a1fd452080ad096e35a2026c0431156061c404830911e900160368699113a2244058806f009a00140158057003607c41af8721012604ac154402b913a01b402b801b112207c41af8699016200442c181d9200a00ac50c804b12e60e74229872100aa2274003889100da015c00d81d9073a00442c1835f00562864205900512e60552038c89d000e21c202ac0050552024c02a89be80df2274036889103e20d7c384893712123dea036c89d00d7001c006406980ca0624199875112221ba40a940678202004a01bc61d006e04a2032c1330a7100be127824b005d018e37f8f2702b202f2002cf7d0a21000600080048007000c0b64061800605e202fc0010d790176000811680b7000406f40598002045202bc00303dd014e001817e80a30004330404d8006292a025c0030595012600080c0808f000447040458002216a021c001109d00fe001848c807700044624039828e327c00b40358002034a019c051024500c60008e76805f0614419402b816218e2014c0011131009e0008556804700043f7401f80021eca00cc00110d5005600088828027000444a401181620dda005c5e902d500260008262800f03e400982f102de00440038ff30012224444080ab0f6a024400580150502033c2e08896802b2b1c36f86eb1d55002e3f7849f0fe5001e440801305e6040c00482f1024e05bc008801f0702185400388910016026c08985c100fd002e00488911102004c179810302de0e0430a8011001616ec2e185c10086030c04685c51885002e22c8882800f0054440801305e6040c00482f1024e05bc00f80db06f20df41c080110d3205f400c86070ae61a0c01f8023000e002c6d19041086a024c2958757046e009c1f08207107d009e25f81568047000c7af84150109007e011801f002605bc00488910e6e220454382f1024e004472780ab0c5a00bc5c1809100e5008e009801f0e4e0024448801502de0f341eb873711022a1c179810305e2049c00881971c9e02ac0978bb5172a009c29d401f8012224400a801302de0f3439b8881150e0bc40938231028a18b4097825301a10056001801300120bcc178888103ee03e40818891024e119c047868101ae0a7a004c0230012220400982f3003e040c17880f9002a09cc06c8485090e038c0f480a10bba00aa00ac00300260df41c080f9004600241b3801f02de004417982f1002a3fac014845311c6038470c8f81090e08dc08d8d33143200ca014c01500260df41c080f9004600241b3888105e6007c081816f00220bc433f86810286006404986ff03ca3d5405c802a802b004c1be838101f2008c004836711020bcc00f810302de0044178839f073a00540148143200e0794210802b825e22ca00ac6ff008e356c11b80150236168a014c003002605bc1cf837d070203e4011800906ce2204179801f020600441788467019a28f422883cb078a1604242848701c6200434281e90386244c050803a804700241b3801302de004417880f907022ac439b86730316) (ReplayFast.packedGroup 2 0x1422e8007029e06040048001023e0bea000c14f03020004001801101461852008c009001a001c01082fc8007053c001814f030200040518a870122228a004c007000a00440a781810002028c004811f05ca19d46594009829e0604051801100021edc0018009073a0b6401b80928023053c0c08001001a)) (q (ReplayFast.packedGroup 1 0x1c00b8025000a000435286bf003d000600080050006003a000c00100160032000c001112200341968339066609c447686210891000e0a7801a8003) (ReplayFast.packedGroup 0 0x2e1fd407c8001000e005c35280248003000c00087d28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28079 : (runProg 6 (evenMask 217) (s28079,get4 s28079 0) p28079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h44 h63 h64 h72 h76 h80 h84 h102 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u38 := (R (R (R (R (R Z5389 u20 20) u63 63) u84 84) u102 102) u127 127)
  have u39 := (R (R (R (R (R Z5396 u20 20) u63 63) u84 84) u103 103) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u40 := (R u39 (R u38 (R u8 Z2034 8) 38) 39)
  have good : Claims4 f s28079 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5231,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1148,Z6210,Z1148,Z1148⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z7037,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z2969⟩,⟨⟨(R u65 Z232 65),(R (R Z5398 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,Z6520,Z1335,Z1335⟩,⟨(R u109 Z2321 109),Z7351,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3087⟩,⟨⟨(R Z507 u76 76),Z5666,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1470 29),Z6752,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2555 113),(R Z7805 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3498⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6014,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u80 Z1649 80),Z6884,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2764,Z3850⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5310,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,Z6284,Z1182,Z1182⟩,⟨Z2171,Z7112,Z2171,Z2171⟩,Z2991⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5424,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1358,Z6580,Z1358,Z1358⟩,⟨(R u109 Z2356 109),(R Z7542 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z558,Z5772,Z558,Z558⟩,⟨(R u93 Z1494 93),Z6773,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2602 113),Z3575⟩,⟨⟨(R Z934 u81 81),Z6062,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1801,Z6912,Z1801,Z1801⟩,Z2820,Z5058⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5337 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z6430,Z1203,Z1203⟩,⟨Z2229,Z7183,Z2229,Z2229⟩,Z3033⟩,⟨⟨(R Z352 u103 103),Z5503,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1396,Z6664,Z1396,Z1396⟩,⟨(R u64 (R u44 Z2447 44) 64),Z7654,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,(R u64 Z3283 64)⟩,⟨⟨Z618,(R (R Z5870 u63 63) u127 127),Z618,Z618⟩,⟨(R u29 Z1510 29),Z6820,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R Z2652 u20 20),Z3644⟩,⟨⟨(R u93 Z1077 93),Z6106,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z6953,Z1834,Z1834⟩,(R u64 Z2855 64),Z5113⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6474,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z7267 u40 40),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,(R u64 (R u44 Z3058 44) 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z5583 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1416 12),Z6721,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2523 49),Z7725,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3452⟩,⟨⟨(R u80 Z712 80),Z5978,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1565 29),Z6845,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2681,Z3756⟩,⟨⟨Z1128,Z6156,Z1128,Z1128⟩,⟨(R Z1869 u108 108),Z6986,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2891 u128 128),(R (R Z5192 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5246 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,Z6220,Z1155,Z1155⟩,⟨(R u45 Z2084 45),Z7055,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2975⟩,⟨⟨Z247,(R (R (R (R Z5402 u20 20) u63 63) u84 84) u127 127),Z247,Z247⟩,⟨Z1344,Z6536,Z1344,Z1344⟩,⟨(R u109 Z2325 109),Z7366,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R Z511 u76 76),(R (R Z5697 u63 63) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1481 29),(R Z6756 u40 40),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2574,Z7846,Z2574,Z2574⟩,Z3528⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6022,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1736 u33 33),Z6890,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2775,Z3855⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5314 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R Z6370 u40 40),Z1187,Z1187⟩,⟨Z2182,Z7132,Z2182,Z2182⟩,Z2996⟩,⟨⟨(R u8 Z303 8),Z5441,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1369,Z6588,Z1369,Z1369⟩,⟨(R u109 Z2362 109),Z7579,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z562 u76 76),Z5840,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),Z6777,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2612 113),Z3614⟩,⟨⟨(R Z962 u17 17),(R Z6072 u40 40),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6921,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z5075 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5341 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1211 8),Z6440,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2233,Z7228,Z2233,Z2233⟩,Z3045⟩,⟨⟨(R u8 Z365 8),(R (R Z5507 u63 63) u127 127),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1403,Z6680,Z1403,Z1403⟩,⟨(R u49 Z2490 49),Z7680,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5902,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z6829,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2660,Z3671⟩,⟨⟨(R Z1091 u81 81),Z6122,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1848,Z6961,Z1848,Z1848⟩,Z2870,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5368 u20 20) u84 84),Z141,Z141⟩,⟨(R u93 Z1281 93),Z6482,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7320,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u12 Z471 12),Z5595,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1429 12),Z6726,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u49 Z2527 49),Z7739,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3458⟩,⟨⟨(R Z745 u16 16),Z5986,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),Z6851,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2714 113),Z3793⟩,⟨⟨Z1134,Z6178,Z1134,Z1134⟩,⟨(R u38 Z1941 38),Z6995,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u113 Z2927 113),(R (R Z5196 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5265,Z35,Z35⟩,⟨Z1169,Z6252,Z1169,Z1169⟩,⟨(R u109 Z2121 109),(R Z7060 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2983⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1348,Z6548,Z1348,Z1348⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7390,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3105⟩,⟨⟨(R u12 Z519 12),(R (R Z5737 u63 63) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1486 93),Z6762,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2578 49),Z3534⟩,⟨⟨(R Z908 u17 17),Z6035,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6895,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R Z2783 u102 102),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5321 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1194,Z6404,Z1194,Z1194⟩,⟨(R Z2186 u108 108),(R Z7146 u40 40),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3009⟩,⟨⟨(R u39 Z320 39),Z5460,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1388,(R Z6610 u40 40),Z1388,Z1388⟩,⟨(R u45 Z2386 45),(R Z7635 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5851 u63 63) u127 127),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1502 29),Z6801,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2616 113),Z3618⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6082,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u44 Z1820 44),Z6926,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2841,(R (R Z5081 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5349 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1223 u20 20),Z6454,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2238 u108 108),(R Z7240 u40 40),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3049⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z5532,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1407,Z6696,Z1407,Z1407⟩,⟨(R u113 Z2506 113),(R Z7697 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3335⟩,⟨⟨(R Z692 u16 16),Z5958,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),Z6834,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2668,Z3679⟩,⟨⟨Z1108,Z6130,Z1108,Z1108⟩,⟨Z1856,Z6971,Z1856,Z1856⟩,Z2878,Z5146⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),Z6494,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),Z7332,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3067⟩,⟨⟨Z491,Z5632,Z491,Z491⟩,⟨Z1446,Z6738,Z1446,Z1446⟩,⟨(R u49 Z2531 49),Z7754,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3464⟩,⟨⟨(R u80 Z755 80),Z5994,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,(R Z6859 u40 40),Z1606,Z1606⟩,Z2731,Z3800⟩,⟨⟨Z1139,Z6188,Z1139,Z1139⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),Z7004,(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,(R u113 Z2939 113),(R (R Z5205 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5297 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1178,(R Z6264 u40 40),Z1178,Z1178⟩,⟨(R u44 Z2150 44),(R Z7099 u40 40),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2987⟩,⟨⟨Z290,(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127),Z290,Z290⟩,⟨Z1354,Z6556,Z1354,Z1354⟩,⟨(R u45 Z2336 45),(R Z7523 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z554,(R (R Z5749 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1490 93),Z6768,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2588 49),Z3547⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6052,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1765,Z6905,Z1765,Z1765⟩,Z2787,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5330 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,Z6416,Z1198,Z1198⟩,⟨(R u44 Z2197 44),Z7176,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3023⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5472 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1392,(R Z6620 u40 40),Z1392,Z1392⟩,⟨(R u109 Z2409 109),(R Z7644 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u12 Z579 12),(R (R Z5862 u63 63) u127 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1506 29),(R Z6810 u40 40),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2639,Z3637⟩,⟨⟨(R Z988 u81 81),Z6090,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u44 Z1827 44),Z6946,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2847,Z5096⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5358 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1242,(R Z6462 u40 40),Z1242,Z1242⟩,⟨(R u44 (R u12 Z2246 12) 44),Z7251,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5550 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z6715,Z1411,Z1411⟩,⟨(R u113 Z2512 113),(R Z7707 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3393⟩,⟨⟨Z696,Z5966,Z696,Z696⟩,⟨(R u29 Z1554 29),Z6839,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2677 u84 84),Z3688⟩,⟨⟨Z1122,(R Z6140 u40 40),Z1122,Z1122⟩,⟨(R Z1865 u108 108),Z6977,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2887 u128 128),Z5174⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5378 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,Z6510,Z1322,Z1322⟩,⟨(R u109 Z2317 109),Z7344,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨Z503,(R (R Z5651 u63 63) u127 127),Z503,Z503⟩,⟨(R (R Z1463 u76 76) u84 84),Z6743,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u113 Z2551 113),(R Z7774 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3491⟩,⟨⟨(R u80 Z806 80),Z6006,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1638 80),Z6875,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u38 Z2750 38),Z3823⟩,⟨⟨Z1144,Z6196,Z1144,Z1144⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u40 40),(R Z7014 u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40)⟩,Z2952,Z5220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5232,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1149,Z6212,Z1149,Z1149⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z7042,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,Z2970⟩,⟨⟨(R u65 Z233 65),(R (R Z5399 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,Z6524,Z1336,Z1336⟩,⟨(R u109 Z2322 109),Z7356,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3093⟩,⟨⟨(R Z508 u76 76),(R (R Z5671 u63 63) u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1473 29),Z6753,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2556 113),(R Z7810 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3500⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6016,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1654 u128 128),Z6885,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2769,Z3852⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5311 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,Z6354,Z1183,Z1183⟩,⟨Z2172,(R Z7120 u40 40),Z2172,Z2172⟩,Z2993⟩,⟨⟨(R Z298 u102 102),Z5427,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1359,Z6582,Z1359,Z1359⟩,⟨(R u109 Z2358 109),(R Z7543 u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3183⟩,⟨⟨(R Z559 u76 76),(R (R Z5782 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),Z6774,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2603 113),Z3591⟩,⟨⟨Z936,Z6066,Z936,Z936⟩,⟨Z1811,Z6918,Z1811,Z1811⟩,(R (R Z2834 u103 103) u127 127),Z5061⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5338 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1204 8),Z6432,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2230,Z7184,Z2230,Z2230⟩,Z3034⟩,⟨⟨(R u8 Z354 8),Z5504,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1400,Z6674,Z1400,Z1400⟩,⟨(R u80 Z2470 80),(R Z7661 u40 40),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5871 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R Z6821 u40 40),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2653 u20 20),Z3647⟩,⟨⟨(R u93 Z1082 93),Z6114,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1838 44),Z6954,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u64 Z2858 64),(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5363 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6476,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7285,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u65 Z452 65),(R (R Z5585 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1419 12),Z6722,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2524 49),(R Z7733 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3454⟩,⟨⟨Z715,Z5980,Z715,Z715⟩,⟨(R u29 Z1567 29),Z6846,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2682 49),Z3763⟩,⟨⟨Z1131,Z6160,Z1131,Z1131⟩,⟨(R Z1870 u108 108),Z6987,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2892 u128 128),(R (R Z5193 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,Z6224,Z1158,Z1158⟩,⟨(R u45 Z2089 45),Z7056,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2976⟩,⟨⟨(R u8 Z250 8),(R (R Z5403 u20 20) u84 84),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1345,(R Z6538 u40 40),Z1345,Z1345⟩,⟨(R u109 Z2326 109),(R Z7371 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z512,(R (R Z5707 u63 63) u127 127),Z512,Z512⟩,⟨(R u29 Z1483 29),Z6758,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2575,Z3530⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6024,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1752,Z6891,Z1752,Z1752⟩,Z2778,Z3856⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5316 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1190,(R Z6372 u40 40),Z1190,Z1190⟩,⟨(R Z2183 u108 108),(R Z7137 u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2997⟩,⟨⟨(R u8 Z308 8),(R (R Z5442 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1380,Z6592,Z1380,Z1380⟩,⟨(R u109 Z2365 109),Z7584,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z563 u76 76),Z5847,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),Z6795,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2613 113),Z3615⟩,⟨⟨Z979,Z6078,Z979,Z979⟩,⟨(R Z1815 u97 97),Z6922,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2838 u103 103) u127 127),(R (R Z5076 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5342 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1215 8),Z6444,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2235,(R Z7230 u40 40),Z2235,Z2235⟩,(R Z3046 u127 127)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5508 u63 63) u127 127),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1404,Z6682,Z1404,Z1404⟩,⟨(R u49 Z2492 49),(R Z7689 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5907,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z6830,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2662,Z3672⟩,⟨⟨Z1095,Z6124,Z1095,Z1095⟩,⟨Z1850,Z6962,Z1850,Z1850⟩,Z2872,(R (R Z5137 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z5369 u20 20) u84 84),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1286 93),Z6484,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z7321,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u12 Z472 12),Z5605,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1432 12),Z6729,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u49 Z2528 49),(R Z7742 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩,⟨⟨(R Z746 u16 16),Z5988,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z6854,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2719 113),Z3794⟩,⟨⟨Z1135,Z6182,Z1135,Z1135⟩,⟨(R u38 Z1943 38),Z6996,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u113 Z2928 113),(R (R Z5197 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5267 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1172,Z6254,Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z7064,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2984⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1349,Z6550,Z1349,Z1349⟩,⟨(R u45 Z2333 45),(R Z7493 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z522 12),Z5739,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1487 93),Z6765,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2579 49),Z3540⟩,⟨⟨Z926,Z6038,Z926,Z926⟩,⟨(R (R Z1761 u97 97) u102 102),Z6896,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R Z2784 u102 102),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5323 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,Z6408,Z1195,Z1195⟩,⟨Z2187,(R Z7150 u40 40),Z2187,Z2187⟩,(R Z3020 u63 63)⟩,⟨⟨Z340,Z5462,Z340,Z340⟩,⟨Z1389,(R Z6612 u40 40),Z1389,Z1389⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7637,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u12 Z573 12),(R (R Z5852 u63 63) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1503 29),Z6802,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2617 113),Z3620⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6084,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1821,Z6927,Z1821,Z1821⟩,(R u64 Z2842 64),(R (R Z5084 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5351 u20 20) u63 63) u84 84) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,Z6456,Z1229,Z1229⟩,⟨(R Z2239 u108 108),Z7242,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3050 u127 127)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z5538,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1408,Z6704,Z1408,Z1408⟩,⟨(R u113 Z2507 113),Z7701,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩,⟨⟨(R Z693 u16 16),Z5960,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),Z6835,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2671,Z3680⟩,⟨⟨Z1111,Z6134,Z1111,Z1111⟩,⟨Z1857,Z6973,Z1857,Z1857⟩,Z2879,(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5375 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1304 u81 81),Z6496,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2314 109),(R Z7335 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u44 Z3068 44)⟩,⟨⟨Z492,Z5633,Z492,Z492⟩,⟨Z1452,Z6739,Z1452,Z1452⟩,⟨(R u49 Z2532 49),Z7757,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩,⟨⟨(R u80 Z756 80),Z5996,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u64 Z1624 64),(R Z6861 u40 40),(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2734,Z3811⟩,⟨⟨Z1140,Z6190,Z1140,Z1140⟩,⟨(R u39 Z1994 39),Z7007,(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z2942,(R (R Z5206 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5299,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1179,Z6272,Z1179,Z1179⟩,⟨(R u44 Z2151 44),Z7103,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2988⟩,⟨⟨(R Z294 u72 72),(R (R Z5415 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,Z6560,Z1355,Z1355⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7531 u40 40),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z555,(R (R Z5751 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1491 93),Z6769,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2589 49),Z3564⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6054,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z6906,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u39 Z2797 39),Z3881⟩⟩,⟨⟨⟨Z87,(R (R Z5333 u20 20) u84 84),Z87,Z87⟩,⟨Z1199,(R Z6418 u40 40),Z1199,Z1199⟩,⟨(R u44 Z2198 44),Z7177,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3024 u63 63)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5491,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1393,(R Z6624 u40 40),Z1393,Z1393⟩,⟨(R u109 Z2412 109),Z7646,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5867 u63 63) u127 127),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1507 29),Z6816,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2649,Z3639⟩,⟨⟨(R u29 Z1044 29),Z6092,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6949,Z1828,Z1828⟩,(R u64 Z2849 64),Z5099⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5359 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z6464 u40 40),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z7260,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3054⟩,⟨⟨(R u65 Z440 65),Z5566,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z6718,Z1412,Z1412⟩,⟨(R u113 Z2515 113),(R Z7708 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3395⟩,⟨⟨(R u80 Z708 80),Z5968,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1555 29),(R Z6840 u40 40),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2678 u84 84),Z3729⟩,⟨⟨Z1124,Z6146,Z1124,Z1124⟩,⟨(R Z1866 u108 108),Z6980,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2888 u128 128),(R (R Z5177 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5380 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z6512,Z1327,Z1327⟩,⟨(R u109 Z2318 109),(R Z7345 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u44 Z3072 44)⟩,⟨⟨Z504,(R (R Z5652 u63 63) u127 127),Z504,Z504⟩,⟨(R (R Z1464 u76 76) u84 84),Z6744,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u113 Z2552 113),Z7782,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3493⟩,⟨⟨(R u80 Z807 80),Z6008,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1640 80),Z6876,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u38 Z2754 38),Z3830⟩,⟨⟨Z1145,Z6200,Z1145,Z1145⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u40 40),Z7022,(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40)⟩,Z2953,(R (R Z5221 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5234 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,Z6214,Z1151,Z1151⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z7045 u40 40),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,Z2972⟩,⟨⟨(R u65 Z239 65),(R (R Z5400 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1337,Z6528,Z1337,Z1337⟩,⟨(R u109 Z2323 109),Z7360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z509 u76 76),(R (R Z5692 u63 63) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1474 29),Z6754,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2557 113),Z7835,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3505⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6018,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,Z2771,Z3853⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5312 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z6362,Z1184,Z1184⟩,⟨Z2179,Z7124,Z2179,Z2179⟩,Z2994⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z5438,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1360,Z6584,Z1360,Z1360⟩,⟨(R u109 Z2359 109),(R Z7544 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3202⟩,⟨⟨(R Z560 u76 76),Z5783,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),Z6775,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2604 113),Z3595⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6068,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6919,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2835 u127 127),(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5339 u20 20) u63 63) u84 84) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1205,Z6434,Z1205,Z1205⟩,⟨Z2231,(R Z7207 u40 40),Z2231,Z2231⟩,Z3035⟩,⟨⟨(R u8 Z356 8),(R (R Z5505 u63 63) u127 127),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1401,Z6676,Z1401,Z1401⟩,⟨(R u80 Z2476 80),(R Z7663 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u64 (R Z3287 u63 63) 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5872 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z6823,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2654 u20 20),Z3649⟩,⟨⟨(R u93 Z1083 93),Z6118,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6957,Z1845,Z1845⟩,Z2867,Z5117⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5366 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z6478,Z1254,Z1254⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7309,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,(R u44 Z3060 44)⟩,⟨⟨Z455,(R (R Z5586 u63 63) u127 127),Z455,Z455⟩,⟨(R u12 Z1423 12),(R Z6723 u40 40),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u49 Z2525 49),Z7735,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3455⟩,⟨⟨Z722,Z5982,Z722,Z722⟩,⟨(R u93 Z1580 93),(R Z6848 u40 40),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2708 113),Z3765⟩,⟨⟨Z1132,Z6170,Z1132,Z1132⟩,⟨(R u109 Z1917 109),Z6992,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2895 49),(R (R Z5194 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5254,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,Z6246,Z1161,Z1161⟩,⟨(R u109 Z2110 109),Z7057,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2978⟩,⟨⟨(R u38 (R u8 Z251 8) 38),(R (R Z5404 u20 20) u84 84),(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨Z1346,(R Z6540 u40 40),Z1346,Z1346⟩,⟨(R u109 Z2328 109),(R Z7375 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u12 Z516 12),(R (R Z5716 u63 63) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1484 93),Z6759,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2576 49),Z3531⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6030,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1754,Z6892,Z1754,Z1754⟩,(R Z2781 u102 102),Z3857⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5317 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1191,Z6382,Z1191,Z1191⟩,⟨(R Z2184 u108 108),Z7141,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2998⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z5453 u63 63) u127 127),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1381,Z6596,Z1381,Z1381⟩,⟨Z2382,Z7586,Z2382,Z2382⟩,(R Z3208 u128 128)⟩,⟨⟨(R u12 Z567 12),Z5848,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1500,Z6796,Z1500,Z1500⟩,(R u113 Z2614 113),Z3616⟩,⟨⟨Z980,Z6080,Z980,Z980⟩,⟨(R (R Z1817 u97 97) u103 103),Z6923,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z5077 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5345 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1217 8),Z6450,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2236 u108 108),Z7232,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3047 u127 127)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z5526,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1405,Z6684,Z1405,Z1405⟩,⟨(R u49 Z2496 49),Z7692,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5954,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R Z6831 u40 40),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2665,Z3675⟩,⟨⟨Z1096,Z6126,Z1096,Z1096⟩,⟨Z1851,Z6965,Z1851,Z1851⟩,Z2873,Z5141⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5370 u20 20) u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1287 93),Z6486,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2263 44),Z7323,(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R u64 (R u44 Z3064 44) 64)⟩,⟨⟨(R u12 Z475 12),(R (R Z5607 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1440,Z6731,Z1440,Z1440⟩,⟨(R u49 Z2529 49),(R Z7743 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3462⟩,⟨⟨(R Z747 u16 16),Z5990,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R Z6857 u40 40),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2720 113),Z3797⟩,⟨⟨Z1136,Z6184,Z1136,Z1136⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u40 40),(R Z7001 u40 40),(R (R u38 (R Z1945 u37 37) 38) u40 40),(R (R u38 (R Z1945 u37 37) 38) u40 40)⟩,(R u113 Z2933 113),(R (R Z5201 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5271,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1175,Z6256,Z1175,Z1175⟩,⟨(R Z2133 u97 97),Z7066,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2985⟩,⟨⟨(R u38 Z267 38),(R (R Z5412 u20 20) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1350,Z6552,Z1350,Z1350⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7504 u40 40),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z550,(R (R Z5742 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1488 93),Z6766,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2586 49),Z3542⟩,⟨⟨Z927,Z6046,Z927,Z927⟩,⟨(R Z1762 u97 97),Z6901,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2785 u102 102),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5326 u20 20) u63 63) u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,Z6412,Z1196,Z1196⟩,⟨(R Z2188 u108 108),Z7165,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3021 u63 63)⟩,⟨⟨Z343,(R (R Z5463 u63 63) u127 127),Z343,Z343⟩,⟨Z1390,(R Z6614 u40 40),Z1390,Z1390⟩,⟨(R u45 Z2395 45),Z7641,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5859 u63 63) u127 127),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1504 29),Z6804,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2626,Z3632⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6086,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1822,Z6928,Z1822,Z1822⟩,Z2844,(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5352 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1231,Z6458,Z1231,Z1231⟩,⟨(R Z2240 u108 108),Z7244,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3051 u127 127)⟩,⟨⟨Z406,(R (R Z5541 u63 63) u127 127),Z406,Z406⟩,⟨Z1409,Z6713,Z1409,Z1409⟩,⟨(R u113 Z2508 113),Z7703,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩,⟨⟨(R Z694 u16 16),Z5962,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),Z6836,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2675,Z3682⟩,⟨⟨Z1114,Z6136,Z1114,Z1114⟩,⟨Z1860,(R Z6974 u40 40),Z1860,Z1860⟩,Z2882,Z5150⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5376 u20 20) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1307,Z6500,Z1307,Z1307⟩,⟨(R u109 Z2315 109),Z7337,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨Z495,(R (R Z5637 u63 63) u127 127),Z495,Z495⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z6740 u40 40),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u113 Z2549 113),Z7761,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩,⟨⟨(R u80 Z757 80),(R Z5998 u40 40),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1627 u16 16),Z6869,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u38 Z2742 38),Z3818⟩,⟨⟨Z1142,Z6192,Z1142,Z1142⟩,⟨(R u39 Z1995 39),(R Z7011 u40 40),(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z2946,(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,Z6274,Z1180,Z1180⟩,⟨Z2156,Z7107,Z2156,Z2156⟩,Z2989⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R (R Z5416 u20 20) u63 63) u84 84) u127 127),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1356,Z6564,Z1356,Z1356⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7540 u40 40),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z556,(R (R Z5752 u63 63) u127 127),Z556,Z556⟩,⟨(R u93 Z1492 93),Z6770,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2590 49),Z3566⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6056,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1799,Z6908,Z1799,Z1799⟩,(R Z2809 u63 63),Z3889⟩⟩,⟨⟨⟨Z88,(R (R Z5334 u20 20) u84 84),Z88,Z88⟩,⟨Z1200,(R Z6420 u40 40),Z1200,Z1200⟩,⟨(R u44 Z2199 44),(R Z7180 u40 40),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3028⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5493 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1394,Z6654,Z1394,Z1394⟩,⟨(R u109 Z2421 109),Z7647,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5868 u63 63) u127 127),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1508 29),Z6818,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2650 u20 20),Z3641⟩,⟨⟨(R u93 Z1070 93),Z6096,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),Z6950,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u64 Z2851 64),(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5360 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6470,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7263,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u65 Z441 65),(R (R Z5571 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,Z6719,Z1413,Z1413⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7709 u40 40),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3397⟩,⟨⟨(R u80 Z709 80),Z5974,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1556 29),Z6842,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2679 u84 84),Z3735⟩,⟨⟨Z1125,Z6150,Z1125,Z1125⟩,⟨Z1867,Z6982,Z1867,Z1867⟩,Z2889,(R (R Z5189 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1328,Z6514,Z1328,Z1328⟩,⟨(R u109 Z2319 109),Z7347,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3080⟩,⟨⟨Z505,Z5660,Z505,Z505⟩,⟨(R (R Z1465 u76 76) u84 84),Z6746,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u113 Z2553 113),Z7785,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩,⟨⟨(R u80 Z813 80),Z6010,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1644 80),Z6878,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2756,Z3843⟩,⟨⟨Z1146,(R Z6202 u40 40),Z1146,Z1146⟩,⟨Z2073,Z7028,Z2073,Z2073⟩,Z2965,Z5225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5235,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,Z6216,Z1154,Z1154⟩,⟨Z2083,Z7049,Z2083,Z2083⟩,Z2973⟩,⟨⟨Z244,(R (R Z5401 u20 20) u84 84),Z244,Z244⟩,⟨Z1341,Z6534,Z1341,Z1341⟩,⟨(R u109 Z2324 109),(R Z7362 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z510,Z5694,Z510,Z510⟩,⟨(R u29 Z1477 29),Z6755,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2558 113),Z7844,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6020,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u38 Z1723 38),Z6889,(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2773,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5313 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,Z6366,Z1186,Z1186⟩,⟨Z2180,(R Z7129 u40 40),Z2180,Z2180⟩,Z2995⟩,⟨⟨Z300,Z5440,Z300,Z300⟩,⟨Z1368,Z6586,Z1368,Z1368⟩,⟨(R u109 Z2361 109),Z7559,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z561 u76 76),(R (R Z5788 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z6776,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2605 113),Z3613⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6070 u40 40),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6920,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2836 u103 103),(R (R Z5073 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5340 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1209 8),Z6436,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2232,Z7227,Z2232,Z2232⟩,Z3041⟩,⟨⟨(R u8 Z359 8),Z5506,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1402,Z6678,Z1402,Z1402⟩,⟨(R (R Z2482 u108 108) u128 128),Z7676,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u64 (R Z3289 u63 63) 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5883,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z6824,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2659,Z3651⟩,⟨⟨(R u93 Z1088 93),Z6120,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z6959,Z1847,Z1847⟩,Z2869,Z5121⟩⟩,⟨⟨⟨Z139,(R (R Z5367 u20 20) u84 84),Z139,Z139⟩,⟨(R u29 Z1255 29),Z6480,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z7312 u40 40),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3061⟩,⟨⟨Z459,Z5587,Z459,Z459⟩,⟨(R u12 Z1425 12),Z6725,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2526 49),Z7736,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3456⟩,⟨⟨Z724,Z5984,Z724,Z724⟩,⟨(R u93 Z1581 93),Z6850,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2713 113),Z3767⟩,⟨⟨Z1133,Z6172,Z1133,Z1133⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R Z6993 u40 40),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,(R u113 Z2921 113),(R (R Z5195 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5257 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1167,Z6250,Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z7059,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2979⟩,⟨⟨(R u8 Z261 8),(R (R Z5405 u20 20) u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1347,Z6546,Z1347,Z1347⟩,⟨Z2329,Z7384,Z2329,Z2329⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u12 Z518 12),Z5735,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1485 93),Z6760,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2577 49),Z3533⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6034,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6893 u40 40),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2782,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5320 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z6402,Z1193,Z1193⟩,⟨(R Z2185 u108 108),Z7143,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2999⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5454,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1383,(R Z6608 u40 40),Z1383,Z1383⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7625,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3209⟩,⟨⟨(R u12 Z568 12),(R (R Z5849 u63 63) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1501 29),(R Z6798 u40 40),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2615 113),Z3617⟩,⟨⟨Z981,Z6081,Z981,Z981⟩,⟨Z1818,(R Z6924 u40 40),Z1818,Z1818⟩,Z2840,(R (R Z5078 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5348 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1221 8),Z6452,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2237 u108 108),Z7238,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3048 u127 127)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z5531 u63 63) u127 127),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1406,Z6692,Z1406,Z1406⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7693,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3328⟩,⟨⟨Z671,Z5956,Z671,Z671⟩,⟨(R u93 Z1533 93),Z6833,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2666,Z3677⟩,⟨⟨Z1107,Z6128,Z1107,Z1107⟩,⟨Z1854,Z6966,Z1854,Z1854⟩,Z2876,Z5145⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5371 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),Z6488,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R Z2312 u37 37) 45),Z7328,(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,(R u44 Z3066 44)⟩,⟨⟨Z478,Z5610,Z478,Z478⟩,⟨Z1443,Z6737,Z1443,Z1443⟩,⟨(R u49 Z2530 49),(R Z7746 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3463⟩,⟨⟨(R Z748 u16 16),Z5992,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),(R Z6858 u40 40),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2726 113),Z3799⟩,⟨⟨Z1137,Z6186,Z1137,Z1137⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),Z7003,(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,(R u113 Z2934 113),(R (R Z5204 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5276 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1177,Z6260,Z1177,Z1177⟩,⟨Z2136,(R Z7087 u40 40),Z2136,Z2136⟩,Z2986⟩,⟨⟨Z281,(R (R Z5413 u20 20) u84 84),Z281,Z281⟩,⟨Z1353,Z6554,Z1353,Z1353⟩,⟨(R u45 Z2335 45),(R Z7514 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z551,(R (R Z5746 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1489 93),Z6767,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2587 49),Z3543⟩,⟨⟨Z928,Z6050,Z928,Z928⟩,⟨(R (R Z1763 u97 97) u102 102),Z6903,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R Z2786 u102 102),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5329 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,Z6414,Z1197,Z1197⟩,⟨Z2189,Z7168,Z2189,Z2189⟩,(R Z3022 u63 63)⟩,⟨⟨(R Z347 u72 72),Z5466,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1391,(R Z6616 u40 40),Z1391,Z1391⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7643,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z5861 u63 63) u127 127),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1505 29),Z6809,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2628,Z3633⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6088,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u44 Z1826 44),Z6930,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u64 Z2845 64),Z5092⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5353 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,Z6460,Z1236,Z1236⟩,⟨Z2241,(R Z7249 u40 40),Z2241,Z2241⟩,Z3052⟩,⟨⟨(R u1 Z408 1),Z5545,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z6714,Z1410,Z1410⟩,⟨(R u113 Z2511 113),(R Z7706 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3392⟩,⟨⟨(R Z695 u16 16),Z5964,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z6837,Z1553,Z1553⟩,(R Z2676 u84 84),Z3684⟩,⟨⟨Z1119,(R Z6138 u40 40),Z1119,Z1119⟩,⟨Z1863,Z6976,Z1863,Z1863⟩,Z2885,Z5172⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5377 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1321,(R Z6504 u40 40),Z1321,Z1321⟩,⟨(R u109 Z2316 109),Z7339,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3070 64)⟩,⟨⟨Z502,(R (R Z5646 u63 63) u127 127),Z502,Z502⟩,⟨(R Z1462 u76 76),Z6742,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2550 113),(R Z7770 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩,⟨⟨Z776,(R Z6000 u40 40),Z776,Z776⟩,⟨Z1637,Z6872,Z1637,Z1637⟩,(R u38 Z2748 38),Z3822⟩,⟨⟨Z1143,Z6194,Z1143,Z1143⟩,⟨(R u39 Z1996 39),(R Z7013 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2947,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5309 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,Z6278,Z1181,Z1181⟩,⟨Z2170,(R Z7110 u40 40),Z2170,Z2170⟩,Z2990⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R (R Z5417 u20 20) u63 63) u84 84) u127 127),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1357,(R Z6572 u40 40),Z1357,Z1357⟩,⟨(R u45 Z2339 45),(R Z7541 u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3158⟩,⟨⟨Z557,Z5770,Z557,Z557⟩,⟨(R u93 Z1493 93),(R Z6771 u40 40),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2591 49),Z3574⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6058,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1800,(R Z6909 u40 40),Z1800,Z1800⟩,Z2817,Z3890⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5336 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,Z6428,Z1201,Z1201⟩,⟨Z2209,Z7182,Z2209,Z2209⟩,Z3029⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5502 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1395,Z6656,Z1395,Z1395⟩,⟨Z2435,(R Z7652 u40 40),Z2435,Z2435⟩,(R u64 Z3282 64)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z5869,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1509 29),Z6819,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2651 u20 20),Z3642⟩,⟨⟨(R u93 Z1076 93),Z6102,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),(R Z6951 u40 40),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2853,Z5108⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5361 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1251 u72 72),Z6472,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z7266 u40 40),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R u64 Z3057 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5576 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z6720,Z1414,Z1414⟩,⟨Z2522,(R Z7710 u40 40),Z2522,Z2522⟩,Z3451⟩,⟨⟨(R u80 Z711 80),Z5976,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1564 29),Z6843,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2680 u84 84),Z3738⟩,⟨⟨Z1127,Z6154,Z1127,Z1127⟩,⟨(R Z1868 u108 108),(R Z6984 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2890 u128 128),(R (R Z5191 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5397 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,Z6518,Z1330,Z1330⟩,⟨(R u109 Z2320 109),Z7349,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3082⟩,⟨⟨(R Z506 u76 76),(R (R Z5662 u63 63) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),Z6748,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2554 113),Z7789,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3496⟩,⟨⟨(R u80 Z819 80),Z6012,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1646 80),Z6879,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2762,Z3847⟩,⟨⟨Z1147,(R Z6204 u40 40),Z1147,Z1147⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z7029,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z2967,Z5229⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28079 ok28079)
