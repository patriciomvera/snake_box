import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s19533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155906297886) (lf 57349) (lf 57349)) (node (lf 1515577) (lf 1130517868833275972) (lf 1515577) (lf 1515577)) (lf 15101321431) (lf 3424567)) (node (node (lf 46731190542357) (lf 7896161325630509187124) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 8560181039900245147660) (lf 8523341871) (lf 8523341871)) (lf 7047274535) (lf 3506557)) (node (node (lf 6510092313) (lf 1130511268005314572) (lf 6510092313) (lf 6510092313)) (node (lf 1679437) (lf 9445561718239270469668) (lf 1679437) (lf 1679437)) (lf 16980549845) (lf 12080930868)) (node (node (lf 34637904994343) (lf 882795697320525860) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804116066455) (lf 7674728341350577111096) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099734106334) (lf 1135007169977434136))) (node (node (node (lf 4764917767) (lf 105564659515436) (lf 4764917767) (lf 4764917767)) (node (lf 1515701) (lf 1071965573368102982) (lf 1515701) (lf 1515701)) (lf 140752589668560) (lf 3293509)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (node (lf 8657575993) (lf 7674728318260832927758) (lf 8657575993) (lf 8657575993)) (lf 1621353597059760200) (lf 107215269134360)) (node (node (lf 30239724199943) (lf 1130494775464869902) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912724033677) (lf 9445804912619148918820) (lf 114912724033677) (lf 114912724033677)) (lf 17114783975) (lf 15033983072)) (node (node (lf 35737416622125) (lf 882796796832153638) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549291054011318296) (lf 8707755023276515573828) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 17248821441) (lf 963886874261880856))) (node (node (node (lf 13758472331) (lf 8264961095818015064110) (lf 13758472331) (lf 13758472331)) (node (lf 2056363) (lf 1130533264412213352) (lf 2056363) (lf 2056363)) (lf 1892515) (lf 3490139)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7674737328758622568468) (lf 1613893) (lf 1613893)) (lf 68726792233005) (lf 1008895937198424092)) (node (node (lf 1515685) (lf 1130493676355878932) (lf 1515685) (lf 1515685)) (node (lf 6510223437) (lf 8560226090190170095654) (lf 6510223437) (lf 6510223437)) (lf 16443580601) (lf 864777994168942616)) (node (node (lf 64325255864371) (lf 828759096714264624) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728667) (lf 9445795929609149972560) (lf 1728667) (lf 1728667)) (lf 3391773) (lf 7084324429206577840156))) (node (node (node (lf 14026924173) (lf 9371954891426951331886) (lf 14026924173) (lf 14026924173)) (node (lf 12953559197) (lf 1153059509691744372) (lf 12953559197) (lf 12953559197)) (lf 7852564517) (lf 3195253)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 9445615753738217619478) (lf 44535120453701) (lf 44535120453701)) (lf 1144045712696983726) (lf 94568939323436)) (node (node (lf 59926403964965) (lf 792718756635082774) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470204565) (lf 9002893910262034235440) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672658288700) (lf 918829986595848216)) (node (node (lf 65424767508531) (lf 1107982275759226928) (lf 65424767508531) (lf 65424767508531)) (lf 14832804045) (lf 3326247) (lf 139648446742556)))) (node (node (node (node (lf 1335435) (lf 95669054717996) (lf 1335435) (lf 1335435)) (node (lf 35737953542169) (lf 1130533261996294212) (lf 35737953542169) (lf 35737953542169)) (lf 14967038111) (lf 3277113)) (node (node (lf 117108525670547) (lf 138550545711156) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575583) (lf 9445804899425009385484) (lf 12953575583) (lf 12953575583)) (lf 6912794663) (lf 3408255)) (node (node (lf 1368227) (lf 1044920335097200652) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 7674737337554715590692) (lf 59928820162573) (lf 59928820162573)) (lf 139104664330421) (lf 918839888039215168)) (node (node (lf 61026049777679) (lf 936838892849070116) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510272597) (lf 9445615772429915291704) (lf 6510272597) (lf 6510272597)) (lf 2105473) (lf 954868679756480536))) (node (node (node (lf 1006739467) (lf 1144008871808401452) (lf 1006739467) (lf 1006739467)) (node (lf 1564861) (lf 1153030366660919366) (lf 1564861) (lf 1564861)) (lf 827459) (lf 3293511)) (node (node (lf 117658348609682) (lf 1144019866924679232) (lf 117658348609682) (lf 117658348609682)) (node (lf 869299194305118384) (lf 9445624756539425865742) (lf 869299194305118384) (lf 869299194305118384)) (lf 197919140266056) (lf 123158389325848)) (node (node (lf 10847144912192639614982) (lf 1130511268139532302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8117504253868195217548) (lf 9445525690541763067942) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577781943) (lf 774704900767711256)) (node (node (lf 12953460911) (lf 1130517866820010022) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608356753915930) (lf 8781587035567761784900) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935) (lf 14362001432))) (node (node (node (lf 13758734477) (lf 8265006131814288850990) (lf 13758734477) (lf 13758734477)) (node (lf 4362575925) (lf 1130538761970434152) (lf 4362575925) (lf 4362575925)) (lf 1990851) (lf 3162467)) (node (node (lf 1302683) (lf 15033172040) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 9445669795834234535956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1135037413930598604) (lf 878296495940796446)) (node (node (lf 1908921) (lf 1130504671472320532) (lf 1908921) (lf 1908921)) (node (lf 5839167571) (lf 7231952435987167510576) (lf 5839167571) (lf 5839167571)) (lf 140753864818872) (lf 1144001175226662936)) (node (node (lf 64325255864357) (lf 891809493645049904) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321741) (lf 9445804952201567518828) (lf 6510321741) (lf 6510321741)) (lf 3490079) (lf 98966515908636))) (node (node (node (lf 1712269) (lf 9371765743541136310324) (lf 1712269) (lf 1712269)) (node (lf 16980091061) (lf 7305649320498383061004) (lf 16980091061) (lf 16980091061)) (lf 15638241477) (lf 3252619)) (node (node (lf 999886538786652302) (lf 137999849668635) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874311) (lf 9445831926520331796502) (lf 57729796874311) (lf 57729796874311)) (lf 1144045712696983726) (lf 11544059948)) (node (node (lf 59926403915789) (lf 1130512368188047382) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098995421161226388) (lf 8560181059691454447664) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445872513900345000124) (lf 1135002771930857496)) (node (node (lf 65424633258023) (lf 1130511270958104632) (lf 65424633258023) (lf 65424633258023)) (lf 14832738461) (lf 3506477) (lf 7084360459103108497438)))) (node (node (node (node (lf 2483134469) (lf 7822230229749414133804) (lf 2483134469) (lf 2483134469)) (node (lf 106115288719541) (lf 1130538759554515012) (lf 106115288719541) (lf 106115288719541)) (lf 1056865) (lf 3522875)) (node (node (lf 116560313360530) (lf 963870381587365942) (lf 116560313360530) (lf 116560313360530)) (node (lf 17114325175) (lf 8781325797102559870990) (lf 17114325175) (lf 17114325175)) (lf 15638257831) (lf 3539327)) (node (node (lf 10773348927599370608674) (lf 1071941932861472780) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 100344827885064449117683724) (lf 9445624768634053771300) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 69826975162423) (lf 1135012670153392192)) (node (node (lf 131403384971407) (lf 1130533259848810532) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839069209) (lf 9445624779629170049080) (lf 5839069209) (lf 5839069209)) (lf 70926889394241) (lf 1135012667535654936))) (node (node (node (lf 13624270987) (lf 116559775957036) (lf 13624270987) (lf 13624270987)) (node (lf 2056381) (lf 1062963871671484496) (lf 2056381) (lf 2056381)) (lf 106994141370981130044981282) (lf 3359055)) (node (node (lf 31337759301653) (lf 8265096213702441074752) (lf 31337759301653) (lf 31337759301653)) (node (lf 1153027620231119024) (lf 8707655917696434176020) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040960235) (lf 774708756574732316)) (node (node (lf 127005875364007) (lf 1130531059349127182) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436399631) (lf 9445561719338782097446) (lf 5436399631) (lf 5436399631)) (lf 17249001717) (lf 85766739034136)) (node (node (lf 12953460909) (lf 1130533259983028262) (lf 12953460909) (lf 12953460909)) (node (lf 2056413) (lf 9445831951809099235396) (lf 2056413) (lf 2056413)) (lf 3424519) (lf 16912449560))) (node (node (node (lf 9961448981879698046982) (lf 11677532206) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094074925) (lf 1130537662727225452) (lf 4094074925) (lf 4094074925)) (lf 7315726437) (lf 3211625)) (node (node (lf 1946329101) (lf 9298167931624653324364) (lf 1946329101) (lf 1946329101)) (node (lf 125358554259650) (lf 6494001593950499291158) (lf 125358554259650) (lf 125358554259650)) (lf 9298226494919463764140) (lf 878307491057238046)) (node (node (lf 11745468587) (lf 1130533258775068692) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 9002839867066505691184) (lf 1744981) (lf 1744981)) (lf 2072827) (lf 954857684640038936)) (node (node (lf 93091568025198314593337380) (lf 1044931880975925296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389369941) (lf 3260709) (lf 105563585773596))) (node (node (node (lf 10134659219) (lf 8265006135112823734324) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 7231916387398939181068) (lf 4362592311) (lf 4362592311)) (lf 16443547845) (lf 3449251)) (node (node (lf 4362330141) (lf 738675560435449868) (lf 4362330141) (lf 4362330141)) (node (lf 7047028805) (lf 7231916400593078714404) (lf 7047028805) (lf 7047028805)) (lf 16577880275) (lf 107214061240366)) (node (node (lf 6936768500368374268044) (lf 1130537656955863062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7986667603) (lf 9076689893756261417008) (lf 7986667603) (lf 7986667603)) (lf 70927023792239) (lf 963869282075574296)) (node (node (lf 93696104730988573316399126) (lf 1130533261190987832) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8523620447) (lf 3178801) (lf 7896071241543333707806)))) (node (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (node (lf 12953526455) (lf 1044943975603830854) (lf 12953526455) (lf 12953526455)) (lf 1153045214564942032) (lf 3522881)) (node (node (lf 30238650343447) (lf 112162400469046) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581121) (lf 7231952417295469838350) (lf 1581121) (lf 1581121)) (lf 16577781959) (lf 107212987154456)) (node (node (lf 15369347237) (lf 1153059502712422412) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871749) (lf 9002947946860493013028) (lf 130305886871749) (lf 130305886871749)) (lf 13798732086115580952630) (lf 1597512)) (node (node (lf 8781505959783715651726) (lf 1153059504323035172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1549291054145634376) (lf 9445804923614265196600) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 17249067201) (lf 963882476215304216))) (node (node (node (lf 9887652997285959254020) (lf 139649520484396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466539) (lf 1130538760359821392) (lf 1466539) (lf 1466539)) (lf 1876131) (lf 3277145)) (node (node (lf 3825410069) (lf 123158187999296) (lf 3825410069) (lf 3825410069)) (node (lf 1614019) (lf 9445561709443177447444) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 878307490923020316)) (node (node (lf 1450151) (lf 1130534357884059662) (lf 1450151) (lf 1450151)) (node (lf 12322920488879407054862) (lf 9445615762534310641702) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17249001657) (lf 10469212184)) (node (node (lf 12282405043) (lf 1130538757541249062) (lf 12282405043) (lf 12282405043)) (node (lf 2056415) (lf 9445777909713082318918) (lf 2056415) (lf 2056415)) (lf 3162383) (lf 7084261378811794538524))) (node (node (node (lf 96217938911371) (lf 116559910174766) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107757) (lf 1130537662861443182) (lf 8389107757) (lf 8389107757)) (lf 7852630117) (lf 3195245)) (node (node (lf 990878240020267148) (lf 123159530176596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 8781478923887937257494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523735087) (lf 783720904101576748)) (node (node (lf 15772016811) (lf 1153059503249293332) (lf 15772016811) (lf 15772016811)) (node (lf 7852433429) (lf 7674728336952530599984) (lf 7852433429) (lf 7852433429)) (lf 2072701) (lf 1144008871808172056)) (node (node (lf 9002857885867424759956) (lf 1071953478740197424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101305045) (lf 3211559) (lf 116558702215196))) (node (node (node (lf 14161207443) (lf 12080185396) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 8707691942095406694412) (lf 4228309039) (lf 4228309039)) (lf 1892455) (lf 3391869)) (node (node (lf 6510092319) (lf 792718755963994124) (lf 6510092319) (lf 6510092319)) (node (lf 15772262603) (lf 7231952429390097743908) (lf 15772262603) (lf 15772262603)) (lf 16980549875) (lf 13087653934)) (node (node (lf 8707709976289488437388) (lf 1130494776941264932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65426780905495) (lf 8781713125362212110384) (lf 65426780905495) (lf 65426780905495)) (lf 115457101795695841518534718) (lf 864791188308672536)) (node (node (lf 7010591510958326464662) (lf 1153059505665212472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376054815) (lf 3424565) (lf 10603790366))))) (node (node (node (node (node (lf 155653) (lf 138549069316126) (lf 155653) (lf 155653)) (node (lf 35737953558581) (lf 1044942876092203076) (lf 35737953558581) (lf 35737953558581)) (lf 17114603743) (lf 3473719)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 8707754992490189996044) (lf 8523341855) (lf 8523341855)) (lf 7449927719) (lf 3539325)) (node (node (lf 303139) (lf 891797947766325260) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 7305793448880598712356) (lf 42336231399437) (lf 42336231399437)) (lf 16980549813) (lf 864791194952532022)) (node (node (lf 26941189316623) (lf 1130511269615927332) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568553951430) (lf 8560172056890246201400) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099733975230) (lf 1144014369366392856))) (node (node (node (lf 4765048839) (lf 918828887084433452) (lf 4765048839) (lf 4765048839)) (node (lf 1581241) (lf 1130534361642156102) (lf 1581241) (lf 1581241)) (lf 140752589652176) (lf 3342661)) (node (node (lf 118208171532435) (lf 139650191573046) (lf 118208171532435) (lf 118208171532435)) (node (lf 8657575985) (lf 8560172033800502018062) (lf 8657575985) (lf 8657575985)) (lf 197919140266084) (lf 10939334680)) (node (node (lf 10846928735012479320070) (lf 792718756098211854) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306960629957) (lf 6789194543922755797030) (lf 130306960629957) (lf 130306960629957)) (lf 17114783959) (lf 16912769148)) (node (node (lf 167129056133164) (lf 1130511269750145062) (lf 167129056133164) (lf 167129056133164)) (node (lf 761931) (lf 9445624786226239815748) (lf 761931) (lf 761931)) (lf 1157564759124213952) (lf 14227767320))) (node (node (node (lf 95118293049483) (lf 100067235512366) (lf 95118293049483) (lf 95118293049483)) (node (lf 2056347) (lf 1071984265065775208) (lf 2056347) (lf 2056347)) (lf 1990891) (lf 3539291)) (node (node (lf 237595) (lf 14227767368) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 8560181044298291658772) (lf 46734412161093) (lf 46734412161093)) (lf 13429720636300764741676) (lf 10940022812)) (node (node (lf 1908901) (lf 1130494775867523092) (lf 1908901) (lf 1908901)) (node (lf 6510223433) (lf 9445669805729839185958) (lf 6510223433) (lf 6510223433)) (lf 17248886969) (lf 1008893184392282136)) (node (node (lf 64324987412517) (lf 1130504673351368752) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 9445804936808404729936) (lf 2056395) (lf 2056395)) (lf 3490077) (lf 94568469331996))) (node (node (node (lf 1450127) (lf 138550143057966) (lf 1450127) (lf 1450127)) (node (lf 16980123837) (lf 1153059509825962102) (lf 16980123837) (lf 16980123837)) (lf 6778560549) (lf 3277173)) (node (node (lf 86441664369572064459407374) (lf 138553498501216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4899528773) (lf 9445624760937472376854) (lf 4899528773) (lf 4899528773)) (lf 131407344877742) (lf 107213927022636)) (node (node (lf 26941055082509) (lf 1130500273559961622) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364932) (lf 9076680886557006659632) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852675792889672121417788) (lf 954858784151683096)) (node (node (lf 31339772698647) (lf 1130538758212337712) (lf 31339772698647) (lf 31339772698647)) (lf 16980353237) (lf 3375405) (lf 7084324430306089467934)))) (node (node (node (node (lf 1335443) (lf 9297942734051098345516) (lf 1335443) (lf 1335443)) (node (lf 1405154423445291032) (lf 1071964473856475204) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 17114587295) (lf 3359035)) (node (node (lf 117110136348821) (lf 139650057355316) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114341567) (lf 9445831921022773657612) (lf 17114341567) (lf 17114341567)) (lf 16040927463) (lf 3441023)) (node (node (lf 1400995) (lf 1130531059214909452) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 8560181053094384680996) (lf 59928551661581) (lf 59928551661581)) (lf 9298262528114529304756) (lf 1008911880586788928)) (node (node (lf 91277957943850287122169894) (lf 1130517866685792292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167561) (lf 7674737348549831868472) (lf 5839167561) (lf 5839167561)) (lf 70927023841377) (lf 963875879145439256))) (node (node (node (lf 9597722763) (lf 8265060173910305767468) (lf 9597722763) (lf 9597722763)) (node (lf 1548467) (lf 1153059506604736582) (lf 1548467) (lf 1548467)) (lf 827427) (lf 3391821)) (node (node (lf 117659959222418) (lf 8265060184905422045248) (lf 117659959222418) (lf 117659959222418)) (node (lf 9445602264933595545776) (lf 8707908115977032499214) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 197919140249672) (lf 1335320)) (node (node (lf 12282355879) (lf 891797947900542990) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132620) (lf 7231952430489609371686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577650871) (lf 783712100156669976)) (node (node (lf 1450159) (lf 1044926383417786406) (lf 1450159) (lf 1450159)) (node (lf 1827037) (lf 9445669822222513602628) (lf 1827037) (lf 1827037)) (lf 3482023) (lf 1135024762163740696))) (node (node (node (lf 112711552966797) (lf 105564793733166) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362575917) (lf 1153059508886437992) (lf 4362575917) (lf 4362575917)) (lf 1990819) (lf 3195235)) (node (node (lf 1269907) (lf 16912449608) (lf 1269907) (lf 1269907)) (node (lf 1026937276964839618) (lf 7674584207470803320854) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1135037413930598572) (lf 878297595452440606)) (node (node (lf 1044936280432230564) (lf 1130511268542185492) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430150867) (lf 7305739412282139934768) (lf 14430150867) (lf 14430150867)) (lf 2056315) (lf 783720896249823256)) (node (node (lf 64325255864341) (lf 1130512369932877872) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 9445831973799331790956) (lf 8389402717) (lf 8389402717)) (lf 3178789) (lf 100066027552796))) (node (node (node (lf 14027202701) (lf 864790089333997620) (lf 14027202701) (lf 14027202701)) (node (lf 12684992669) (lf 7674584201973245181964) (lf 12684992669) (lf 12684992669)) (lf 16443613413) (lf 3277175)) (node (node (lf 999903581552459926) (lf 129752774959212) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7047028807) (lf 7674593222366639472676) (lf 7047028807) (lf 7047028807)) (lf 7986913395) (lf 13087637548)) (node (node (lf 90673421238059478307651620) (lf 1130531059885998102) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1098999269653250196) (lf 8707755012281399296048) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445872513899808129212) (lf 1144009971319816216)) (node (node (lf 65424633159703) (lf 1130512370469748792) (lf 65424633159703) (lf 65424633159703)) (lf 16980353181) (lf 3359023) (lf 98966650126366)))) (node (node (node (node (lf 4630618117) (lf 98967589650476) (lf 4630618117) (lf 4630618117)) (node (lf 12416639157) (lf 1153059506470518852) (lf 12416639157) (lf 12416639157)) (lf 8657838161) (lf 3350935)) (node (node (lf 954862087519248530) (lf 12214403126) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226783) (lf 7674584203072756809742) (lf 12819226783) (lf 12819226783)) (lf 16577847527) (lf 89620666875928)) (node (node (lf 10773348923200854310916) (lf 1130534357749841932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947084) (lf 8560226089090658467876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 112161125400648)) (node (node (lf 7010555477762724118670) (lf 1130534359360454692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510256153) (lf 8560226100085774745656) (lf 6510256153) (lf 6510256153)) (lf 17249067261) (lf 1144019866924613656))) (node (node (node (lf 7453250302387237781643) (lf 117659287601196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564843) (lf 1130533262801600592) (lf 1564843) (lf 1564843)) (lf 1892581) (lf 3408207)) (node (node (lf 3825410071) (lf 116561118134336) (lf 3825410071) (lf 3825410071)) (node (lf 1153027620096901296) (lf 7231952420594004721684) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15906726091) (lf 878296495806578716)) (node (node (lf 1035927981531652258) (lf 1062934733740933134) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449747471) (lf 7305793449980110340134) (lf 7449747471) (lf 7449747471)) (lf 16577896681) (lf 918820090991050776)) (node (node (lf 1581233) (lf 1071947981182058534) (lf 1581233) (lf 1581233)) (node (lf 1810587) (lf 8560226107782356140102) (lf 1810587) (lf 1810587)) (lf 3195149) (lf 17046683672))) (node (node (node (lf 10671480971) (lf 8265060175009817395246) (lf 10671480971) (lf 10671480971)) (node (lf 4094074909) (lf 1153051255569743899) (lf 4094074909) (lf 4094074909)) (lf 7852597349) (lf 3260777)) (node (node (lf 85837127663780156267462668) (lf 139651667968076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276964839618) (lf 8781397859094644441110) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1135037413527748780) (lf 918841536971112478)) (node (node (lf 11611234443) (lf 1130534358286712852) (lf 11611234443) (lf 11611234443)) (node (lf 64327135158293) (lf 9076626843361478115376) (lf 64327135158293) (lf 64327135158293)) (lf 2089211) (lf 963864884028997656)) (node (node (lf 93091568025198314593337364) (lf 1130531061630828592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389369933) (lf 3309861) (lf 10469572636))) (node (node (node (lf 12013707411) (lf 105565196386356) (lf 12013707411) (lf 12013707411)) (node (lf 4362592303) (lf 7305703363693911605260) (lf 4362592303) (lf 4362592303)) (lf 16443547813) (lf 3187075)) (node (node (lf 6509813789) (lf 1130493675819008012) (lf 6509813789) (lf 6509813789)) (node (lf 7047094345) (lf 7305703376888051138596) (lf 7047094345) (lf 7047094345)) (lf 2007157) (lf 918841538044854318)) (node (node (lf 8707709976289488486564) (lf 1130538756467507222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7986667591) (lf 9445624775231123537968) (lf 7986667591) (lf 7986667591)) (lf 115457138711704186634747966) (lf 12080021528)) (node (node (lf 135802102669463) (lf 1130534360702631992) (lf 135802102669463) (lf 135802102669463)) (lf 6510338079) (lf 3211569) (lf 8265006123018195828766)))) (node (node (node (node (lf 2617368583) (lf 864785691287486508) (lf 2617368583) (lf 2617368583)) (node (lf 1515703) (lf 1130531063107223622) (lf 1515703) (lf 1515703)) (lf 123709958095056) (lf 3547567)) (node (node (lf 47832447000599) (lf 116560447045686) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738222010417) (lf 8707691943194918322190) (lf 35738222010417) (lf 35738222010417)) (lf 16577781927) (lf 94568939094040)) (node (node (lf 15369412773) (lf 738675560569667598) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 9076734923155465437220) (lf 112713566560397) (lf 112713566560397)) (lf 17114783987) (lf 13691543628)) (node (node (lf 8781505959783715618958) (lf 792724804284579878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1549291054145634328) (lf 9445831945212029468728) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304358772929) (lf 13690830872))) (node (node (node (lf 9887797121270128132100) (lf 98967723868206) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466523) (lf 1153035864219058256) (lf 1466523) (lf 1466523)) (lf 1925351) (lf 3342681)) (node (node (lf 204821) (lf 9298167925027583557696) (lf 204821) (lf 204821)) (node (lf 1630403) (lf 7305793440084505690132) (lf 1630403) (lf 1630403)) (lf 9224444023324234301610) (lf 89620667236380)) (node (node (lf 1515687) (lf 1130538755930636302) (lf 1515687) (lf 1515687)) (node (lf 12322920488879004368910) (lf 7674737338654227218470) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577798329) (lf 1134992876326060056)) (node (node (lf 12148170899) (lf 1153059504457252902) (lf 12148170899) (lf 12148170899)) (node (lf 1826971) (lf 9445795924111591833670) (lf 1826971) (lf 1826971)) (lf 3244303) (lf 7895918118056491204636))) (node (node (node (lf 95668115988618) (lf 117659421818926) (lf 95668115988618) (lf 95668115988618)) (node (lf 8389107741) (lf 1130538762373087342) (lf 8389107741) (lf 8389107741)) (lf 7315693637) (lf 3244397)) (node (node (lf 990895282651873428) (lf 139652204838996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14362927298) (lf 9445561710542689075222) (lf 14362927298) (lf 14362927298)) (lf 140203773485231) (lf 783720897659125804)) (node (node (lf 15771984011) (lf 738675561106538518) (lf 15771984011) (lf 15771984011)) (node (lf 64327135043605) (lf 8560172052492199690288) (lf 64327135043605) (lf 64327135043605)) (lf 70926889558125) (lf 810743593928343576)) (node (node (lf 9002839869819446395028) (lf 1130534360165761072) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101305037) (lf 3227943) (lf 117658213859356))) (node (node (node (lf 7748434236364146507923) (lf 1135006070465953844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 9445561705045130936332) (lf 4228309023) (lf 4228309023)) (lf 7449944167) (lf 3416479)) (node (node (lf 4362313753) (lf 1130500272888872972) (lf 4362313753) (lf 4362313753)) (node (lf 13758980235) (lf 7305739405685070168100) (lf 13758980235) (lf 13758980235)) (lf 16443662549) (lf 819754099167117364)) (node (node (lf 1433647) (lf 792723704772952100) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 9445795912016963928112) (lf 118211661586583) (lf 118211661586583)) (lf 141304358953199) (lf 918834384642424856)) (node (node (lf 9076653869361651925158) (lf 891820488761327684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1040479) (lf 3473717) (lf 112160789856286))))) (node (node (node (node (node (lf 548871) (lf 139648580960286) (lf 548871) (lf 548871)) (node (lf 31339772813337) (lf 1130531062973005892) (lf 31339772813337) (lf 31339772813337)) (lf 15101321375) (lf 3178809)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575607) (lf 9445624755439914237964) (lf 12953575607) (lf 12953575607)) (lf 7986798663) (lf 3359103)) (node (node (lf 319523) (lf 1130512367516958732) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 7674728330355460833316) (lf 59928820162629) (lf 59928820162629)) (lf 16443547861) (lf 100066497462326)) (node (node (lf 61026184060967) (lf 891802896575283236) (lf 61026184060967) (lf 61026184060967)) (node (lf 999917328870719638) (lf 8707746009480191049784) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099197104318) (lf 105557948629016))) (node (node (node (lf 9666409167489918418951) (lf 963864884029227052) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 417835) (lf 1130537660177088582) (lf 417835) (lf 417835)) (lf 843877) (lf 3162439)) (node (node (lf 118209782210711) (lf 918839882200711232) (lf 118209782210711) (lf 118209782210711)) (node (lf 96718788228421268288241712) (lf 9445615749340171108366) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1621353597059760200) (lf 112163272884248)) (node (node (lf 10847144912193109418018) (lf 1130500273023090702) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130305886822541) (lf 7231916401692590342182) (lf 130305886822541) (lf 130305886822541)) (lf 17114783927) (lf 17046986878)) (node (node (lf 11879702701) (lf 891803996086911014) (lf 11879702701) (lf 11879702701)) (node (lf 761883) (lf 8560226106682844512324) (lf 761883) (lf 761883)) (lf 3187075) (lf 1135023662652096536))) (node (node (node (lf 11611119757) (lf 9371765740242601426990) (lf 11611119757) (lf 11611119757)) (node (lf 9224227824150015983770) (lf 1130534363923857512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925315) (lf 3318163)) (node (node (lf 253979) (lf 1135024762163740744) (lf 253979) (lf 253979)) (node (lf 97926681115943860034904130) (lf 9445624759837960749076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 130307900154029) (lf 1134996726765027356)) (node (node (lf 1515697) (lf 792718756500865044) (lf 1515697) (lf 1515697)) (node (lf 15101206733) (lf 9445795906519405789222) (lf 15101206733) (lf 15101206733)) (lf 135256306679992) (lf 10603446296)) (node (node (lf 64324987412501) (lf 882802294390292528) (lf 64324987412501) (lf 64324987412501)) (node (lf 1663131) (lf 9445831958406169002064) (lf 1663131) (lf 1663131)) (lf 3522845) (lf 95667980976156))) (node (node (node (lf 1712271) (lf 139649654702126) (lf 1712271) (lf 1712271)) (node (lf 12685058221) (lf 7674512144379207122956) (lf 12685058221) (lf 12685058221)) (lf 15906709733) (lf 3342709)) (node (node (lf 122606218043535) (lf 139653010145376) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259987013) (lf 8560226081394077073430) (lf 57729259987013) (lf 57729259987013)) (lf 139654017663150) (lf 918828892922937388)) (node (node (lf 59926672416805) (lf 1130504671606538262) (lf 59926672416805) (lf 59926672416805)) (node (lf 990909030104334484) (lf 9445615768031868780592) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304224719085) (lf 963865983540641816)) (node (node (lf 65424767508519) (lf 1153059505128341552) (lf 65424767508519) (lf 65424767508519)) (lf 14832803997) (lf 3391789) (lf 94568603549726)))) (node (node (node (node (lf 1597587) (lf 7084360466799689891884) (lf 1597587) (lf 1597587)) (node (lf 1405158271937331224) (lf 1130534361507938372) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1843297) (lf 3391803)) (node (node (lf 98966516703378) (lf 7896071254737473241142) (lf 98966516703378) (lf 98966516703378)) (node (lf 12819292335) (lf 6124994650483552600078) (lf 12819292335) (lf 12819292335)) (lf 16577798375) (lf 3473791)) (node (node (lf 1466531) (lf 1062934733606715404) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 8707755005684329529380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023543) (lf 12886237248)) (node (node (lf 91277957943850287122169870) (lf 1130531060825522212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167513) (lf 8560181064089500958776) (lf 5839167513) (lf 5839167513)) (lf 70927023841345) (lf 1008911876090232856))) (node (node (node (lf 13624254603) (lf 112161729380396) (lf 13624254603) (lf 13624254603)) (node (lf 1548459) (lf 1044949473161969744) (lf 1548459) (lf 1548459)) (lf 942183) (lf 3457357)) (node (node (lf 117659959279767) (lf 112163071557696) (lf 117659959279767) (lf 117659959279767)) (node (lf 1153027620231151800) (lf 9445831922122285285390) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1908965) (lf 1597464)) (node (node (lf 15503581351) (lf 1130517865209397262) (lf 15503581351) (lf 15503581351)) (node (lf 8707854107422429315212) (lf 8707691956389057855526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805189939383) (lf 810733698323546136)) (node (node (lf 12953460911) (lf 1130531060959739942) (lf 12953460911) (lf 12953460911)) (node (lf 1810643) (lf 8707908145663846449220) (lf 1810643) (lf 1810643)) (lf 3514795) (lf 1144031961552699416))) (node (node (node (lf 1171471) (lf 954858784151896110) (lf 1171471) (lf 1171471)) (node (lf 4362575901) (lf 1071986464089030764) (lf 4362575901) (lf 4362575901)) (lf 8929278100447367282850) (lf 3342691)) (node (node (lf 1269899) (lf 17046683720) (lf 1269899) (lf 1269899)) (node (lf 116561924366530) (lf 9076536757075279380502) (lf 116561924366530) (lf 116561924366530)) (lf 1067481769849749676) (lf 819744752982736926)) (node (node (lf 1400875) (lf 1130512368053829652) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 8707691961886615994416) (lf 14295916691) (lf 14295916691)) (lf 1024123) (lf 864785690750451736)) (node (node (lf 64324987297813) (lf 936845489918836784) (lf 64324987297813) (lf 64324987297813)) (lf 6510321693) (lf 3195173) (lf 7896071240443822080028))) (node (node (node (lf 1712305) (lf 7822284277342989189172) (lf 1712305) (lf 1712305)) (node (lf 16980091053) (lf 9445471633052583362572) (lf 16980091053) (lf 16980091053)) (lf 15906676933) (lf 3309943)) (node (node (lf 999903581552459918) (lf 138004682096667) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5436416069) (lf 9445480653445977653284) (lf 5436416069) (lf 5436416069)) (lf 7986896947) (lf 819750800632234030)) (node (node (lf 90673421238059478307651596) (lf 1130533258909286422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761367) (lf 8781541988576371720240) (lf 1761367) (lf 1761367)) (lf 9335178535360133824700) (lf 864790088797028376)) (node (node (lf 93694038668630720082395158) (lf 1130517868027969592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510338135) (lf 3408175) (lf 100066161770526)))) (node (node (node (node (lf 2483200005) (lf 7084369473998944649260) (lf 2483200005) (lf 2483200005)) (node (lf 12416639157) (lf 936857584546742342) (lf 12416639157) (lf 12416639157)) (lf 141302345490641) (lf 3375425)) (node (node (lf 116560313417877) (lf 1135007169977581622) (lf 116560313417877) (lf 116560313417877)) (node (lf 17114325167) (lf 9445471634152094990350) (lf 17114325167) (lf 17114325167)) (lf 16040911047) (lf 107212852920344)) (node (node (lf 10773348927598900822020) (lf 1130537656284774412) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344827939107644646129676) (lf 8707800041680603316260) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13798732086116386258998) (lf 112163272884296)) (node (node (lf 8781505959783715651750) (lf 1130537657895387172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704851481) (lf 9445669815625443835960) (lf 5704851481) (lf 5704851481)) (lf 141304359002337) (lf 589848))) (node (node (node (lf 1155085) (lf 123156845821996) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 1130534362313244752) (lf 1564827) (lf 1564827)) (lf 1925349) (lf 3457359)) (node (node (lf 204823) (lf 8265105220901695832128) (lf 204823) (lf 204823)) (node (lf 565315) (lf 7305739396888977145876) (lf 565315) (lf 565315)) (lf 15906726059) (lf 878297595318222876)) (node (node (lf 12416508069) (lf 1130533258372415502) (lf 12416508069) (lf 12416508069)) (node (lf 7449665551) (lf 7674728331454972461094) (lf 7449665551) (lf 7449665551)) (lf 16577896633) (lf 963856087935844376)) (node (node (lf 3691421747) (lf 1130534359494672422) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 9445669823322025230406) (lf 1827027) (lf 1827027)) (lf 3244301) (lf 1144052852273938456))) (node (node (node (lf 11745222795) (lf 112161863598126) (lf 11745222795) (lf 11745222795)) (node (lf 8389107765) (lf 1153051255569866860) (lf 8389107765) (lf 8389107765)) (lf 7047258181) (lf 3309929)) (node (node (lf 103914386137229) (lf 117661971955796) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 9445480645749396258838) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 1008895937332641822)) (node (node (lf 15772000427) (lf 1130537656821645332) (lf 15772000427) (lf 15772000427)) (node (lf 7852433477) (lf 9445561724836340236336) (lf 7852433477) (lf 7852433477)) (lf 2056435) (lf 11543085080)) (node (node (lf 6936804533563976614036) (lf 1062946279485440048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6241755165) (lf 3326245) (lf 112160655638556))) (node (node (node (lf 14161191059) (lf 954862082686779444) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 9445525676248111906828) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 3219847)) (node (node (lf 4362330137) (lf 747682759690207244) (lf 4362330137) (lf 4362330137)) (node (lf 1663051) (lf 7674638258362913259556) (lf 1663051) (lf 1663051)) (lf 68727329169461) (lf 1008913530592428078)) (node (node (lf 8707655931444491223180) (lf 1153059503383511062) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839052823) (lf 8560226095687728234544) (lf 5839052823) (lf 5839052823)) (lf 115457138711704186634616894) (lf 1135006070465789976)) (node (node (lf 105015642742935) (lf 1130537659237564472) (lf 105015642742935) (lf 105015642742935)) (lf 778327) (lf 3375413) (lf 105563719991326)))) (node (node (node (node (lf 4764852231) (lf 7527136367765052981292) (lf 4764852231) (lf 4764852231)) (node (lf 12953526453) (lf 1062958374113345606) (lf 12953526453) (lf 12953526453)) (lf 140752589668572) (lf 3178821)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543153) (lf 9445561706144642564110) (lf 4362543153) (lf 4362543153)) (lf 15503777959) (lf 107213926793240)) (node (node (lf 1026919682631049378) (lf 1130493675953225742) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130305886871693) (lf 9445669804630327558180) (lf 130305886871693) (lf 130305886871693)) (lf 16577880279) (lf 13691805772)) (node (node (lf 8781505959233624260750) (lf 1130500274633703462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549285556453179416) (lf 7674737355146901635140) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 17249050849) (lf 1135019264605519896))) (node (node (node (lf 10537246859) (lf 7084369475098456277038) (lf 10537246859) (lf 10537246859)) (node (lf 2056371) (lf 1153059507275825232) (lf 2056371) (lf 2056371)) (lf 1990887) (lf 3359067)) (node (node (lf 3825410069) (lf 9371954901322555981888) (lf 3825410069) (lf 3825410069)) (node (lf 1663171) (lf 7674728321559367811092) (lf 1663171) (lf 1663171)) (lf 1941613) (lf 918841536836894748)) (node (node (lf 1908903) (lf 1153059502846640142) (lf 1908903) (lf 1908903)) (node (lf 1712209) (lf 8560181054193896308774) (lf 1712209) (lf 1712209)) (lf 17248985321) (lf 1144000075715018776)) (node (node (lf 1482805) (lf 828759092217905179) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 9445831952908610863174) (lf 1728715) (lf 1728715)) (lf 3162391) (lf 8264852999531353325596))) (node (node (node (lf 1171597) (lf 9371909855430677545006) (lf 1171597) (lf 1171597)) (node (lf 12953559221) (lf 1153059509289091182) (lf 12953559221) (lf 12953559221)) (lf 7315693605) (lf 3285391)) (node (node (lf 990895282651873420) (lf 123159664394326) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15436669122) (lf 7674728322658879438870) (lf 15436669122) (lf 15436669122)) (lf 140203773452463) (lf 878297596391964716)) (node (node (lf 8633859947400709554314) (lf 1130493676490096662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 8707746005082144538672) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672658419804) (lf 819750793317302296)) (node (node (lf 9002857885867424645268) (lf 1098975076504469552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980386013) (lf 3260711) (lf 123155772080156))) (node (node (node (lf 1220629) (lf 1144013269854912564) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 7305793435686459179020) (lf 8523341879) (lf 8523341879)) (lf 7986815079) (lf 3441021)) (node (node (lf 6509797401) (lf 1130504670935449612) (lf 6509797401) (lf 6509797401)) (node (lf 15772246155) (lf 7674674287159932289060) (lf 15772246155) (lf 15772246155)) (lf 16443662517) (lf 98960878764067)) (node (node (lf 26941189349415) (lf 1130500274499485732) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609976533143) (lf 9445831940813982957616) (lf 122609976533143) (lf 122609976533143)) (lf 140204310388959) (lf 963870381587218456)) (node (node (lf 9076653869361651925142) (lf 1130512371275055172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778271) (lf 3522869) (lf 116558836432926))))) (node (node (node (node (node (lf 1204363) (lf 783720897994670124) (lf 1204363) (lf 1204363)) (node (lf 35737953558553) (lf 1062957274601717828) (lf 35737953558553) (lf 35737953558553)) (lf 17114587351) (lf 3211577)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575599) (lf 9445795892225754628108) (lf 12953575599) (lf 12953575599)) (lf 7986798631) (lf 3383707)) (node (node (lf 1351843) (lf 936833944040112140) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 9445615761434799013924) (lf 44535388872717) (lf 44535388872717)) (lf 16443416757) (lf 12215148598)) (node (node (lf 61026184060943) (lf 1130512369127571492) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553951382) (lf 9002893914660080746552) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9408965512754617893054) (lf 918839882200645656))) (node (node (node (lf 1138699) (lf 11543314476) (lf 1138699) (lf 1138699)) (node (lf 94905178124558540946620442) (lf 1130538759688732742) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 942181) (lf 3260743)) (node (node (lf 100066162565266) (lf 12885491776) (lf 100066162565266) (lf 100066162565266)) (node (lf 141300197695665) (lf 8560181040999756775438) (lf 141300197695665) (lf 141300197695665)) (lf 1621353597059760200) (lf 123156241842200)) (node (node (lf 10847144907794593103878) (lf 882790748645785614) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132676) (lf 7305703377987562766374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577781975) (lf 711654505045000216)) (node (node (lf 106114751783085) (lf 1130512369261789222) (lf 106114751783085) (lf 106114751783085)) (node (lf 778267) (lf 8707800059272789360708) (lf 778267) (lf 778267)) (lf 3285391) (lf 1144030862041055256))) (node (node (node (lf 13758603405) (lf 864786790799114286) (lf 13758603405) (lf 13758603405)) (node (lf 1548349) (lf 1130537662458789992) (lf 1548349) (lf 1548349)) (lf 1925283) (lf 3514795)) (node (node (lf 1286299) (lf 1144031961552699464) (lf 1286299) (lf 1286299)) (node (lf 97926681079912863791333380) (lf 8560226080294565445652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127393965) (lf 774708756708950046)) (node (node (lf 1908913) (lf 1130500273425743892) (lf 1908913) (lf 1908913)) (node (lf 1728595) (lf 9445831935316424818726) (lf 1728595) (lf 1728595)) (lf 140753999036600) (lf 1134993975837704216)) (node (node (lf 31339638464533) (lf 1130511270421233712) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956932425629850) (lf 8781713156148537688168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159) (lf 7896017197248293535772))) (node (node (node (lf 14027202703) (lf 819754093060210740) (lf 14027202703) (lf 14027202703)) (node (lf 12685058205) (lf 6789140486433576091660) (lf 12685058205) (lf 12685058205)) (lf 16443580645) (lf 3162487)) (node (node (lf 855771350710796430) (lf 139654889193596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5436416071) (lf 9445669796933746163734) (lf 5436416071) (lf 5436416071)) (lf 139654017630382) (lf 918841537910636588)) (node (node (lf 59926672416781) (lf 1130511268676403222) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098999269653364884) (lf 7674737344151785357360) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513900345131228) (lf 11677319192)) (node (node (lf 65424767508503) (lf 882806692436803640) (lf 65424767508503) (lf 65424767508503)) (lf 16980353229) (lf 3457325) (lf 95668115193886)))) (node (node (node (node (lf 106663500726410) (lf 810742495758942252) (lf 106663500726410) (lf 106663500726410)) (node (lf 1405158271937314840) (lf 1130537660042870852) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 794705) (lf 3440955)) (node (node (lf 116558702747794) (lf 105565330604086) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819292319) (lf 6493929531958414721038) (lf 12819292319) (lf 12819292319)) (lf 15638257863) (lf 3506559)) (node (node (lf 1351717) (lf 1130533258238197772) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 9076689887159191650340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826975260727) (lf 13087801408)) (node (node (lf 131403519221927) (lf 1062939682415673380) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272537) (lf 8707755016679445807160) (lf 6510272537) (lf 6510272537)) (lf 70927023611969) (lf 12885426200))) (node (node (node (lf 11476787339) (lf 9298077842039919706156) (lf 11476787339) (lf 11476787339)) (node (lf 1548443) (lf 1130531063778312272) (lf 1548443) (lf 1548443)) (lf 942187) (lf 3490125)) (node (node (lf 1677910037) (lf 7896161332227578953792) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231151792) (lf 7674584206371291693076) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7449976939) (lf 734173611149213724)) (node (node (lf 15503646887) (lf 1044920335231418382) (lf 15503646887) (lf 15503646887)) (node (lf 7449747527) (lf 8781478932684030279718) (lf 7449747527) (lf 7449747527)) (lf 9372058511608756486326) (lf 864776894657298456)) (node (node (lf 1450157) (lf 1062940781927301158) (lf 1450157) (lf 1450157)) (node (lf 1810635) (lf 9445777908613570691140) (lf 1810635) (lf 1810635)) (lf 3547567) (lf 15033171992))) (node (node (node (lf 3154370575) (lf 963865983540854830) (lf 3154370575) (lf 3154370575)) (node (lf 8389140541) (lf 1130534364192292972) (lf 8389140541) (lf 8389140541)) (lf 1876069) (lf 3178857)) (node (node (lf 1286173) (lf 123158993305676) (lf 1286173) (lf 1286173)) (node (lf 125358017388738) (lf 9445471638550141501462) (lf 125358017388738) (lf 125358017388738)) (lf 1135037413930401964) (lf 864780749256523806)) (node (node (lf 3154485291) (lf 1130531059751780372) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 8781478938181588418608) (lf 14430134419) (lf 14430134419)) (lf 1040507) (lf 918828887084204056)) (node (node (lf 93089501971846011145191444) (lf 1130517867491098672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241820749) (lf 3227941) (lf 8265006121918684200988))) (node (node (node (lf 1543675923) (lf 7896071253637961613364) (lf 1543675923) (lf 1543675923)) (node (lf 16980091037) (lf 6789194529629104635916) (lf 16980091037) (lf 16980091037)) (lf 15906676901) (lf 3342711)) (node (node (lf 2080612377) (lf 698136016963354636) (lf 2080612377) (lf 2080612377)) (node (lf 57729796874309) (lf 6789194542823244169252) (lf 57729796874309) (lf 57729796874309)) (lf 16577896691) (lf 864786796906020910)) (node (node (lf 130304007577741) (lf 1130534358420930582) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151175) (lf 9002902917461288992816) (lf 5839151175) (lf 5839151175)) (lf 2089087) (lf 918833285130780696)) (node (node (lf 93696104730989123407855638) (lf 1130531062167699512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 794719) (lf 3457327) (lf 7822284265248361283614)))) (node (node (node (node (lf 4630683653) (lf 819749695013699628) (lf 4630683653) (lf 4630683653)) (node (lf 12953526455) (lf 1130517868967493702) (lf 12953526455) (lf 12953526455)) (lf 141302345474257) (lf 3408193)) (node (node (lf 1237015) (lf 1144014369366540342) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 9445525677347623534606) (lf 17114325151) (lf 17114325151)) (lf 16040911015) (lf 89620801110040)) (node (node (lf 12148121765) (lf 1130538755796418572) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114897932) (lf 8781587017975575740452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13798700558169410289718) (lf 116561319460936)) (node (node (lf 8781442908838841073806) (lf 1130538757407031332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510157849) (lf 9445795916415010439224) (lf 6510157849) (lf 6510157849)) (lf 17249067233) (lf 954875276826345496))) (node (node (node (lf 42334217805837) (lf 138550008840236) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056383) (lf 1130537660848177232) (lf 2056383) (lf 2056383)) (lf 1876163) (lf 3178841)) (node (node (lf 3825410071) (lf 117660629778496) (lf 3825410071) (lf 3825410071)) (node (lf 581699) (lf 8560117993903508357140) (lf 581699) (lf 581699)) (lf 16040943819) (lf 864780749122306076)) (node (node (lf 1368229) (lf 1071941932995690510) (lf 1368229) (lf 1368229)) (node (lf 12322920488879407054918) (lf 8560172046994641551398) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 17249001705) (lf 1008892084880637976)) (node (node (lf 7717969971) (lf 1130537658029604902) (lf 7717969971) (lf 7717969971)) (node (lf 1827019) (lf 8707908146763358076998) (lf 1827019) (lf 1827019)) (lf 3293453) (lf 6641539521041959993372))) (node (node (node (lf 11745353871) (lf 9371864819434403758126) (lf 11745353871) (lf 11745353871)) (node (lf 4094009373) (lf 1153059509154873452) (lf 4094009373) (lf 4094009373)) (lf 7047258149) (lf 3342697)) (node (node (lf 846763051944411276) (lf 9298122900026426048596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5839069255) (lf 8781442895090918227990) (lf 5839069255) (lf 5839069255)) (lf 8523735147) (lf 10940039198)) (node (node (lf 11745452171) (lf 1130538756333289492) (lf 11745452171) (lf 11745452171)) (node (lf 5704818709) (lf 7305793455477668479024) (lf 5704818709) (lf 5704818709)) (lf 2056427) (lf 1135001672419213336)) (node (node (lf 9002857885867424759972) (lf 1130533260654116912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8389369885) (lf 3162407) (lf 7896161312436369653788))) (node (node (node (lf 12013723795) (lf 963869282075738164) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 7231952416195958210572) (lf 8523358271) (lf 8523358271)) (lf 9003074085041038983332) (lf 3375485)) (node (node (lf 6509813785) (lf 1130494775330652172) (lf 6509813785) (lf 6509813785)) (node (lf 630859) (lf 9445525689442251440164) (lf 630859) (lf 630859)) (lf 13724904574675183108148) (lf 11678277678)) (node (node (lf 8707709976289488486540) (lf 747687708499165220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7986667543) (lf 9445669811227397324848) (lf 7986667543) (lf 7986667543)) (lf 115457138711704186097745982) (lf 1144013269854748696)) (node (node (lf 135801968320663) (lf 1130538758749208632) (lf 135801968320663) (lf 135801968320663)) (lf 8523604055) (lf 3391797) (lf 9371810767442782191646)))) (node (node (node (node (lf 2617434119) (lf 8265006130714777223212) (lf 2617434119) (lf 2617434119)) (node (lf 12953526453) (lf 1130533262130511942) (lf 12953526453) (lf 12953526453)) (lf 1153045214564942032) (lf 3195205)) (node (node (lf 84023517546404981246148614) (lf 123157516910646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 70922862534705) (lf 7305793436785970806798) (lf 70922862534705) (lf 70922862534705)) (lf 1908841) (lf 105564055535640)) (node (node (lf 1368103) (lf 747682759824424974) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 9445795905419894161444) (lf 130306155323589) (lf 130306155323589)) (lf 16577880247) (lf 15033720928)) (node (node (lf 1450033) (lf 1130504672680280102) (lf 1450033) (lf 1450033)) (node (lf 1549291054145536024) (lf 8560181070686570725444) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 17249050817) (lf 1144026463994478616))) (node (node (node (lf 11610988683) (lf 819750794525327406) (lf 11610988683) (lf 11610988683)) (node (lf 1400987) (lf 1062977065811017832) (lf 1400987) (lf 1400987)) (lf 1892547) (lf 3391835)) (node (node (lf 466969) (lf 138551351017536) (lf 466969) (lf 466969)) (node (lf 1728707) (lf 8560172037099036901396) (lf 1728707) (lf 1728707)) (lf 68726792478765) (lf 954852741669879836)) (node (node (lf 1450149) (lf 738675560972320788) (lf 1450149) (lf 1450149)) (node (lf 5436448841) (lf 9445624769733565399078) (lf 5436448841) (lf 5436448841)) (lf 17248985273) (lf 810734797835190296)) (node (node (lf 31339638579237) (lf 828759098861748272) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056403) (lf 9076843033735778336848) (lf 2056403) (lf 2056403)) (lf 3277079) (lf 86871887822876))) (node (node (node (lf 11879440525) (lf 123156980039726) (lf 11879440525) (lf 11879440525)) (node (lf 12953559213) (lf 1130538762775740532) (lf 12953559213) (lf 12953559213)) (lf 7852564549) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 138552827412566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126458200121538) (lf 8560172038198548529174) (lf 126458200121538) (lf 126458200121538)) (lf 139654017663206) (lf 864785697394393132)) (node (node (lf 1417261) (lf 1130494776001740822) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 8781532981377116962864) (lf 121510330671253) (lf 121510330671253)) (lf 114852675792889672658419772) (lf 864786790262095896)) (node (node (lf 1499191) (lf 1130537658700693552) (lf 1499191) (lf 1499191)) (lf 15101304989) (lf 3309863) (lf 138548935098396))) (node (node (node (lf 29139004497941) (lf 112162266251316) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 8560172032700990390284) (lf 4228243487) (lf 4228243487)) (lf 7047274567) (lf 3473789)) (node (node (lf 6510092317) (lf 882790748511567884) (lf 6510092317) (lf 6510092317)) (node (lf 1053954476615417994) (lf 8707691955289546227748) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16980549861) (lf 954862087988478004)) (node (node (lf 61026184060971) (lf 1130504672546062372) (lf 61026184060971) (lf 61026184060971)) (node (lf 135804653068439) (lf 7305793459875714990136) (lf 135804653068439) (lf 135804653068439)) (lf 140204310388927) (lf 12214255640)) (node (node (lf 9076653868811560468630) (lf 936856485035114564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8523603999) (lf 3408183) (lf 117658348077086))))))
set_option maxRecDepth 524288 in
private def p19533 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c24589814715ea0dac1718b0505722c4c23482d115fa04f457580230912156c58d837303ca31bc2f085d70c2619cc33786050a2e13ac58c853d06c22c74557829f017a08322adcafd16260dac1718b0508d20ae416782d115ea04f45758cb715960f8429b853310e20d741718b0500e22bd458e829f16320ae44c5898919b2077c055837f078e0bec18d8319001e29ac58a85670216059c2ad8175106d33660118cb50bae19cc3028cd7817e0832438caf515fa2c7414f8b19155e0d9c0ed81cb076a1064158841110e116e633985b899ab317c0d14cb78046078c05b8cc70bae19cc3028cb68c171a1c3058226996304146584cd381360b62668c4651975331e0f18cb486d72c4c2ea8b130292331a1b4c369075a0daa663cb09027a2bac57e8147197e2c6c29b80bf15ea2bf458e829f05621e1265fc023198d15fe0f1848900420adc1ba8cbf05b115f605d8aae83e70db41b981f3015503b62bf857d01d9333e0b38b14999b0ae41684ca999520b62665c3e501b1332657e8af5053a1e141548bcd04c21cc426980d1155d317e62f85d6997b08b40c945bd8ce616f2215c42b084a199e0f1812888530ae465e43798852109c21283790b7e079c31486670a2d331e2428ca918df0414637451983ca078c28c8b1a998b10fc661c441001d330615b81eb0b7e32fe65a8ca9995218a265ec325059d0e7e208839e8cdb146c226464b8cea192c21846678c8a19b204fc6730ccd000e001809e98df121c6374cbb8962133265cc4b109c532de14e820c8a330e0456545158a3210b428a4cb5820a12240944cb380e22aba658c183024d32be0bd805a890b0adc242837305b132b614b8cab881603aa654c6450bbd329e22884a68887124c297844309d13296629864e83e707cc58d4ca3830a049a650c2b508be0d541644c9f85760b4264ec4ef08e21132623c35705912f6615c8bd88cd307ac05845bf890a0de416c45bb8206311a058c105016107760828183024e01442ed86690b7502c6240801f025101be082806f0162078c094809f0bba19742df41db83ba08ac0ed4c9b87b23266200841a89a701c404644cf87b2106a21ac4d3086a133a64bc16d192b19fc2f3c65f0bcd324e23f84a6992314c458e4c8f829e0632646c35d078d322e1178229080a03b2644c28f052604ca643c28d03f13216225800e990701c4054462b89b20ce4315867b0c6532062a984e497a706342a78bd28227040c0088169022531fe038809098b3089c62c867697cf03245f383c698ef022463b4c7d893604ca18bc287062d108e11182b08843108c1d584208c231a44113861b0c2131ee0f78c798d161806338860098ef0f9406d40dd818e037263ac223055131ce202841a8cc319d43304c718216054c0074c6f83ca04a2636c17b09c531ae15b802305b131a62e886638cba198a633c109092e1132632c14102e1318e252812718c3139c3274c5f8ce617c262ec1510325316e4fa81c712a913c6226855509e20f1a62cc6870c15315e13982a498ab093c2af42c7856a0b1a629c6730c4931461d983c50651313e45387f901ea1e52626c1030225157e2a6855e9897064c271455d8a9a1572624c2b508aa0bbc1634c47838e115c00a8114988b115417884a69887082c2eb86730c0914262848568988301c4047430f85ee0f241874c3f88160a5c2c24c3d84b213042b140eb819203aa18bc151034e0662188c31107460c5a61dc55107c614042b6456b917223942c688e2856715442b4856b09de11ac22642b1856608a41584c39896e0bfa5f9c1a717e530de15d838105bf126416f4c3588ae044a619c47b0951306e28b8427094d00160028001183530c62838544985f06e40fd4c2d8b9a181a615c6730c9d169e2d38639073930a603880aa8b0f154c2c346098cba1822613c2b9184b041c0074c2386960f1a169c46d06460b4a610cc1f094d24de49c8937078d307e2e68650983b11d416746218c8a18822e6c6750b9917562478c148b5316a42ea4033819a00ca60dc455094e30041644c198cba18e260bc2bb05b5305615d82dc982712740ca4c0f8576303a5eac46f099918d65ea8634982312c426f46318c6219da607c49d05b9303603880a6981702240074c0785760b7a32dc0c7180d16d633485b48c631a1c31845fd8cd2196a2d7c5af0bf930262a8856a8c3f19d430f45ab8b5618d22f2c67b0bc92ffe0638bfe980f0fa413080dc980b188432285d280970fa40254bff87d62ffa601c4a71803187c33a865097ff09bc06e4bfd8bf219c433e4bfb8926137a5fcc151032910f621e844309bd2fde219843509bd2fd6342867697e7097c1544bf1821604341224bef82a205da5f6c2fb078d131e2a8826d098e15b25edc54d17b52f761388bdc8b8319ec2e04beb97c20a925f4c11704ca05c25f3c07901d517de33d85f697cb0aec24a82dc97c70544132824497c319e430b4bdf81ba0364133809097bb06d40f74bdb87ae15825ecc47105a12f5e2e584e78ce6175a272c4e50876139a324c691054a18662d786188b4b1694324843097a72f4c2bb4bd58cbe1a325e9c68d0bdf197c2f745eb8d0e17aa5e8c071001d2f3e06480ec8d1f0d2c1b346798cf619e22e4c68f0c8e1722342c6870d092f3610e85c384ba0aa2025c0c7009609ac06e45ad8b5a170a06dc0c701b5) (ReplayFast.packedGroup 6 0x32722dfc2b70b7d17160118cc68b6f040c61a45b38a9a30f2284c5510a110c3e1a0830e8223040c088411582060452069c0c301a50b1615a82c48b63080c5ee40e3818a038a091c10502450b6615b82d8824f04140934125820a04922b9c54f0ae515e62a785788aeb153c2ba45618a9a15822b1c54d0ac515de2a785768b0b186c2e2455b8c8e156a2c1c6470c5d160632286288afb19142db45718cbe18b2012c671004915be33885f88a3319ec28c45158cf614522b3c6870acd15b632e866a8ad319d42d943a98c860ea22b3c63d0751156e32083a88a3318fc1d442278c1e089a28ac60d044d00962d8802489fb031c66544ef87be31ca263c023196911760848c888227117408944bb857a30e21cdc28717e501ee065807a82bb042c0ae437d8aa61602192c5530b050c862a9858485ff0af417f40d7818e035a06cc0c701b1037e06380de823b041c08e42cd85720b3216ec55709750b6e2a8856885a315442b340e9819203a2073c0c901cd0b3e2a8856c8597096c5ed420d85720b3a0fac2b9059505e62a98c3e82670ae460e40d187ce131a058c321059d00360bc8b09001a008c5758109003a2a4c058805d041a07d40688071181a014c02b800f087e04ca068ca6b02f22c24006802315d604ec57e81390162262455780b901a23324398822901ad07d60bc8b09001a008c575813b041a04e457e801d1526017453580b103ea02fc664420d82f22c2417582d083e70d2c1c1417982f2083409d81f2841b2bac0bc82bb01620b6c16e837b06fa11042198495162e02fc57e82d109020aec058820d15260c940bc82bb016226244c582cf193e0f841e382fb017632cc0074179981e0aec05882d115d6120416d82dd06f60df42208433092a2c5c0bc8afd041a2a4c1cd8325960a0bc4192821b155e01c4606839f80a6003a1cdc2bb1312262c64f82cf028a0f8457a805d078e29ac18c8b1502ea059c3aa420d85a2120408282bb1312262c00d8189024e17842eb86130ce6195c2f88c45160a327c16783e1028a0f1c57a831b0632156c0d1417985a22bac24f820102f2006c1cf8a9282f32bac15d80b105b6146416882dd092a2c5c219836d186e2c6c2408c6f183617842eb82f10c2619cc582863b0cde181464f85170a2a08341a884eb0ade15c414c839b16322c74206817888530bc4192439f80c6052a0bcc5010b4504a6240810519c204a2058c0b1159605e40108c0f161105e61cf80b082eb05d4116817881632b2c0588aea875b120425240b1803e003405881eb16360b7e24c8c148163007c00682df05a2120405885e10c26195c3378c1505a212646238b1a85bf0aec1b6837705be2c6a1cfcc0f00190de625884c885a711fc1bc8c2b19250036006857d05a60b441cf8acb161211fc175807106f219cc32784a8873f0b4458482eb05a6003405b839f1982336457e43a188da10a21cfc10508fe0adc649864f0ce6175c3128cd302510b4e575813b001a07ce05f8afc80df06f4048400d85a22c24175847f056e300400682d116120bac037847f056e01c40f982d90c4a19cc31b839d06a20884048416f875a0e0a006c00d05a22c24175847f056e2bf40b78acb06ea32a4333416f96120b44175800d00de11fc4c48071073e2bd41bc86730c9e31146498871194e2c142278b19162a0ae40b7836105a62f7c6204379820a0adc2eb862506f204a21cfc2d1001a047c24f819f02950de616c835983be0db4055400d95d604ec584806f15fa0d6456582d108fe0adc175837505b218a4322865502120e7c6198c451926003458b8b0506f2125c6718b1a86b32c2403883590c52191432a839f85a20bac23f8c45192621c46538c33160a113c58c8b15162e0ae41b084b1012213f4633435985a20bac23f82b705b212141b68b1b03ee02aa037cb0900de2abc1cf8b1b0a7214d458e8b1906b20b44175847f0952194c32e863908220e821cfc2d105d60dcc24286250ce618dc1ce8359163214fc1cf8b1c81db04140c28c6280df2c2457e8aaf05a211fc2778aeb01da2b2c1ba806e81db0b4423f8aaf05d62bf42778aeb064a2c1465f8b1b093e052c07686730c6e193c2538871089e2c6466683510742104464840ed820a0b4423f82b70bae1894094812705b2077c0bd836d015a03b40318a9281db26240268335162e03b422144ef85a20bac23f82b709de3006565837505b218a4322865519b513be5578ce71636126c08482d105d611fc15b8c7d03ee0c945828cdb0c9e19cc31282d906da02b42778b17066a015c54944ef95fa2abc67282b909de327426d852e864b005c6228c010649339e16882eb06e6121431286730c6e0e741a8835906ae2c645ec8b0499cb2c640e581db0ee5338663084a6988f145c21384a2864b0ad422a8c4682df0b440b7832519c2133266cc453163614d458c4c8d856e33621afc35f1919338e16884a7194e114c58a8b19193a33862588c33162d337e0828189024d0b2615a82c899bb04140944667820a12043334c7d821207dc63e4c1b8902041409485e10c26195c3378c1a99b712a41684cd986ea0b62651c1051945333e2408cb0996f00b41e34b1388aa11ec252487188a6324a326c4b3078d10c62f084310c26193241bc01f00dd19661f0836685a30b442ea8b128ab7333c535436b8cea1962168cb130292)) (q (ReplayFast.packedGroup 6 0xf141dd83b30782247c363c185126d1a7606680c900b50c2e060822f047e05dc1e280cb046a0ecc06680c913aa23e44ec897b061605a419682b9001e04240ca899b1a5a062402d8922818308bc11f8177078a032c1d980cd019203044ea88f90dba25ec0b4830b065a0ae4007810908821b1c4cd8c15022627242e584890046139c093817b00b6013c491430b92f605a406580cd0d3a0c2c4e282b9001e10e410646dd91f227541e280cb076603340838c27001e0cb44e282bb0616272438a82e502862742364c9a10306249a32ac8f511de23c40c181651a590306060822f047e05dc69983c501960ecc06686b302ca059c4788107184e003c19686c90caa1c72364c065088a10fc11f823518951ace117823f02ee1292358c6eb001d1a7606580cd0dca1b9c00746558caa0c2418288fe8cab241c18589fe894b032c06380cd01920ce619c800f0d921acc077869c8673031c06486c70d6203bc34d430381921b9c364804f124e0c2c47740c18196033448680c1001e041c4c78163045e08fc0bb86e8818308bc11f81771a6626bc48684d5019a032415c82bb140e28740098489004603044c7816308c6313418185ca818303040a18a3e8607139c6588127195e24ca060c9af0576287401184890572281c00988eb047e0304063823505ca115425286210b020b24163863f05b20f3c181834907ea14643198339009a060c0c986b5006e1b72252c4890bbe195432084a5126601945184d3381960334084800f1a66243469a8137131d34d60b186e38dc604f451f46e38576287415c8a0705ca1b8a699cd2f02ca1baa698cacd0b6d34be69781670dd534be09b88f09a5b032c06686dd0db2003a695c16511e114261f182690a1134a6236846b06c500c61f2803100560f1c11880dc9a4f028c00743cd87e2153c06183cd0a3133e61e48cf8814b0a3c20480a501d51fde14084d917a50fce1f883f30fed34961f2859d0a02313a691c267006a30aa68fc4b305fd313e13782da8ff31fe46274d0387d6340a68ac3eb1a2916ce12581a11a3d156e2ad85b29a4311cc08e419b8a46101c1924197833608cc0cb4d1f829e05b22adc2f70ab534761a485669a37100c2cb8295064134660238bfe9a2f16742104d1584de036a689c04701b1344627a81d281c70ffc141851301c5166e1ef859b1a19343e14183ff0aed3436201841c8b9306fc3054579850e06b415440e3813a15e42e480e28ff31fe461985a1119203dc3ca42ad843e0ab2619c2231865342e1ec8c3e9a1301f406b4d0782560652682c22d045208ac09581950af607ea2f4c5e90b5a034a32dc0470cb5340e1378c089a03100c2cb841c99ff0f4c2d942258bca17dc1124cfd89ea2ff267dc4730a8933e617b8312844b05b411281d299ef16746364cf584ee15d2679c25509ea1582678c34507b6106a08bc11703a900fe01f800e8ab7156c3404cef854a2f842b14ced87ba0b6a675c583061933a60f78c7998f215d2673c2f706193396201859508392ff612a8bfd0ac1336e1358cda99c7100c20d407b869a01ea66dc3df185933261fe8cc899b301145ff4cd3808a035a667c3dd187d332e17b83389993013c07141ed830607b2663c28504320aa264acc9502d518462a78513036a1842660c28504320ab261cc293187132d61fd82f7195132ce26c85769923324419b4bfd97fa074a654c5770c6a0ce2651c34b06c53276160807d06c9324631a85788117022c06d4c8d89821f7a644c21f186531b628182da98c7140416d46118c2215e2624c1ad050e0aba623c5130ae930fe200841c987b09441e78037010a034a61cc0570c5d30d61ec841c986706cc15844238366168421145838b061a02616c04501b9170e0aa84c884230a1410885c298570f7c06e4c2188c62c3a58bcb1903922c5a60ec019163230146504c1b8912049a603c40901d519c6201832486b70d6c3384c0398da049a600c475199901be231806e97e710245e74bdf86821eba5eec457161d12e601684ba82bb12e40ae4bdb88d202c25ecc461161d2c761b68c069637120c6514b198392118408a4b17985a082a252c2e909492c5660182c6961f00440b18c4c9613007c0f18cdc960b006417281150b9a19446494afd8032118c57e81c70c4616a408a4afd86ae0b2257ac463189a30141644aeb984216da313c23302ed169e55783750b4e189a566c5cd0ca2128a565c457094d01be00c82c9022a0d4403745ff8bfe07ba1cfc071073e320a557c021191905660ac844c95270ddc28b4a6b887613224c5c289055d26262458cb890e30ed41b2474386c6024239bc22d01b9199e00f86668e6312546034687816e079c1bb877c8cf70a5c33ac40b179d19ce30f8651188918fe009863e8ce3117c164466f88d20832335c26101b5197e14480e68cbb06ec03d44ab86ea0ddc58744a9841a0b342388366884b12ac21284a88caf101407444a18c9e1282323c36117b119164c28987078d190e0f181e51599190600d8cce8c7f0c1c624463d88da083231dc28d03f518e601e800e8c6f0a3c317c405179d18b62458c108c530f7c13380dc8c4b0f7c06c461b88a2128a309c78d0e8603c439b460f8e7203fc3c7460d8a7a0ac22fcc49d180d17c62478c0683bb006c0ee45e1818e2f7a076c48101d902c615c80b08857007c21545d78572) (ReplayFast.packedGroup 6 0x210608681ba874f155c0aa824483170e9c0c54675852e013433a472f810e003a11cc239045a08fc0ac4721847208b40eb405980b2003a38ec0eb17ce02aa38ac7210e3e11320ddc1bb001d05665f8815904891bfe139827110811bd600380aa85c3195417081788de3102c14b858689bb137422646a587ca1a92375c28f04891b9e2f385b28117099c045451f8a3e14a42264031818e00c2231c463160919b6144866c8afb11842be46d9868233e2369c01915e91b4600d8cb08aeb0ffc2ba469584fa1a521d9c10107651b2e0118c1a86b70f446794017802e0d6a364c26b1859022e1f2808a8d7b0f7467245bf804216fa35cc2890c5d1ad61f58c4e8d63101420e46a581b603740158c0a8aeb0a0c2ba469d8256321a34ac3f7188d15ce201829106490e9e34285770ae60e9c0f4c1e90c1519b60d882ae8cab102c14b832487530bdc1e783a88c7f2f3c3fc462187d203722f9c5210cd90c8e26c884e86330c6419183c680df187c2e6806e8ba7125426f457d839a0452262cce1024d030606084a58be6016c32a8069074230542528a1505da27ea252c2e305ce27fa1e2c04909910f06244802309ce300a1ddc01908c631321d9c0c701920ce607f80f90e4d0c2e079872e860707ac1bb889c85c3124c27140c186060304170806d14610c0e170806914610b8618182e112650c0e181805d12190c0e1708933006a018c06042e186660cc45268be5143908d61eb825b0ac508be34f80ef0d9d068e5ee830b034504660c288428127061466a8b1a80b703041708093047e08bc063823501920c0c02d81710232131408381370caa1ac419c844c80b70c0c06082e10126032c066805b020e04dc0078655047e031c11a80c9067301941a2819319721b9c37a86b501e61b2a02dc3030126032402d87f90672129432a8c1505c60eea19cc09306020304170823b13020ce40328011047e08d4493832d0afa174c5ee8a03027a064c4d081831a590b1e00c8463058e308202dc2e101921fe402d806511de030432a8cb9182a244419a890280b70304170823b047e08d41e08199032a016c1d943c181820b8411d823f046a01945f28193076704f447f890905ca240a181c0cb019a0c0c21b8439001d0c0e060823f019608bc06683b3001e111418181430e390c0e06680cb0766003c22280c1099a033406583b3001e0aec32a80c105c208ec049823f045e057c0b8813707820c0c4fd83c51416019437543c1847e08d41e082bb1432290c0328335125d0c0e15d823f046a18840ca80650dce1bc417289a5125628843208c5f0605188632a83c5847e08d41e0c065032632e21d9c0c1047e08bc08384470e390b1e60282c685c30f1417083b302121b4c194822f047e04dc0b880c1019603340078437088a133219cc69511fd0b8619c869d01260b84117823f02e21ae42528be507770f141dd83b30782240c0b1864486731ae411f82e10672024c060823503261b4435286e713121b6400881630dfe2f742e785d30b6a188435e863f0d911af6236820d06020cb435e892a8dff24bc0c189aa8db325dc0c1891a8d4b024c3688235047e064c35c822f05c205c435284410db2058c60a89848d4b0ce435c83c501960ecc06686d306521a9400746d38196033415c800e8da31ae448186bd8caa305235cc33905ce17ca34ec23f046a1a7234ac16313010b8619c80cd0196309c1e283b30652041c00786a50126032434a88ff05c21fe234ac0cd0196041c0078c270d7a050411780c7046a032415489e7053a1b4435c80ef0d291af618382e10e291a9615d80c70192240c4fd83070d7a1b4c07786a48673032c06686ff142a0aec61283388dff032c0668339184e27fc06486fe8673241c049823f019608bc06380cd019205c4006816306711c760b884cc8dff050c51682e50ff11be60b884348d3b065434e46f3832a0614404405b847e08d406680c900b6304c60a46eb866a249a371c46d063e32ea350c4b118cd1a6608381090295024e04989d101821b8c2f94695818e032434a869901e21a82371c2f105e627144e6823b88da08ea36ec43b09991ace23e84a68d63032c0668449190908ee18f820c812703340658093001e0ae44e282bb13920b8c2f94093818204244cd810712f608bc11f8171088e119406580c7046a0ecc11d86b1099a132c18f86b305b6150429985010a0626fc0fd89e1012607944a281c70df51ace4e2810712f608bc1d9823b078214f42a189dd06c626fc0eb835503921bfa358c1091336041c4bd822f047e05c42238465046a0ecc11d84cd09963144666850113ba0b6c2a18537137e07ec0eb89e10392079437d46558196033466245f381921fe2196c02900750c2e2e685f28607061c0d140c1845e08fc0bb80cb046a03340608303020e043c61386dd001e1acc18581671a5e244447a8195030a1be2185c3b3078a0cb411f80c7046a24345268137032a26bc0c286f3006e1ad2181c0c1045e08fc0bb80cb046a033418586550dd60c0c0ca81090d610c0e37580cb019a34b41818a4d030a26bc08486e3001d0c0e69680cd0192016c06580cd0dce042400782b906051bae3758d2b1219195618580c1045e08fc0bb83c5019608d41d980cd065a0ae40078109032a1a743738d2d0dd6195448646eb82c6059c4c746e78dce061c0c189b28dcf))) (q (q (ReplayFast.packedGroup 6 0x28c457181c9085503962468c1480070cf432c8143027a17c461b836d01ca0bb45d88b0715d22b8430281e3003e02dc2de8003162d03961768b38807714dc01d80e506320b9c2ea813d167d0c6609e8b4281cb144401d82b906b212b429d8533091a14dc2ea8143028e19bc66683510bb603945e2800d14862ed45bb834306ba10ac57385a70a3a0dfc1af831906360be45e08175089a0594374442b816e10aa2d3cc2903be02fc53d4343978a2b2405e8a9d0af9039601d85370baa19bc2568ccd07c20d440a381430a220d6429982e7177a169c58881c908c217f42e585d109ce198c27b842d16122b8c072837f06861a3a072c2e716222ef40e484610bfa174430480e5158a02f410740e59622072423085fd199a0d4407283428bfb04445878165150a0e845dd40e58b961744273866309ee10b458486d115c62aa40728c82868733341ae8b110bb60f841af841906320c6c5dd817502ca0d0c41a45db94760b9c514442b83c6082c30285db09ce10aa2edc6070c0a19842738c048a2300ec15c8359095a14ec299848d0a6e08c42aa855714c228f422682e7020e04244848a2b133226ec2f88c37039214ac4ba81e30df500ee2ea8bdb06b212b429985370286051c11d866f199a0c041a8803b151629b453a8a87039211840b285fd022100ee2568ccd06a219bc180823b0286051c29b853306b204f401d8b4716522bb45a281c908c2249a01dc359017e2f6c11d8143028e05d41ac853b0a6e00ec0088b1f15ee059c158829d0e9900ee33783010476051c29b853306b2144401d8bbd17962df424481690bb60194556403b9632173c2da8ab916f605a4032803b00522a5a55cc1c916322a762e88a958c12083a288c66f060208ec0a181470a6e144458f8af70912059c2ed80651529083e14e820e8bb71b4419685b50bb529ee62184c6924f044c0b185fd8b9e17442fe866309ee10bc26146598cb22ed41768ba28da72dcc1718b648cb30b541738c028b4f17545b945118baa2c421acc3590a2214ec29b85d50286051c09e8b9116022d5459882e709122e5411d8bdb172e29ec08985cb09ce1b440328a9c86b3144429d85330a6e2e6c256866f0baa33345c885a715b6050c0a3813d16022d5459884610cb201c43698a7b161e172c2738c53098e0d6431146d38baa2e445ed805d124e2e5232cc3e117362ae432c868f0afa0d3405585cb03be139c26345a78a6e14ec28885d5172212b4369813d1662122405a85a68da70d4466645118a6e14ec288814716a9188e2448c6a8a2314dc29d8c23172a2be42998b9b171212342888b9702862c0400c8ca10c3a188c27385a9027a2cc43698b99065e2c6c5c8801f186e2b3a369c4b107822f945c845118a6e14ec61285370a6614ec2888b8915f21b4c0b28c2582862c02611caf90a6e14cc29d85111712050c58086d302c601a453d4af98a7614dc5c4848d15f1306e5c882e31711304e5c582e31701300e5d582e317692ba65c48bb1160e2b846098b38959f2ba456d8c03159d304e05b81e30392082a602c4f7085a2c22601c01916312f866348114960b0a5c0754afb87b63402288c51117352be61718c1517212bd657c82e315f529be59f82e31671273613089cc876b0ed420c4a4d8f361d5401b8738948700345e281c9172928fe1ec8ca294632c441718b06945b167435a464d9a5213242ab864c930306d44c049ff8a0627fa4dfc59f137d23ae14088ea8afb00542be466d84be19b2169c02305a5089612882248c2309f43084a2184fa20f250ec52b0705211613b827304e2211250cc64703a9285612c85609417040434b49d981f22762503c49d0899056e0ad82dc9407185c15249ff84d20b3a4f0c10713c127ee1f582ce8dd7032437549e78e5e036a4f0c10b02e5235e13e81f198f207c2457c8d70f120e3c45748d787260e243c547a593c21e941c788d693c30e4c1c487aa93bb099c42081d903ae041c39747b98872111c26845878452161a19cc33906160ce43a080fd0f710ce60808338861703dc18541bb84ce031c5f881bb04891886023862093b303dc34f450587ca1b2227dc4fb0a090b461f182d093ab2fd42b149d1836a26ba4e6c3e501b9272614b88f1033602aa324c6490d2927165f08c56813b02744bb49bf84c6263a0e9c24903a510c60828431024926ce127856289e3126427849af829e094428a498b84c2262a34ec21b0d3926ae0488d14838704f42a3416b8bca14540e1816a9257238c4958834934b09b412241ef840a07ba4d0c441088e137a4cdc4f507a2020c5fe41cf840a073a4c7c3e318c5262647284d910bd2616144825f18e9260604d897692f7086c0fd46759a42052a168c50105a1064633a818c805f0644017497784fa144c63d8694926f06a41584933810a3442282c505089924be1db83288a3f147c15f82b906c513761348c6c89b7136c26e492b8982233a493c3311539248e23584ca923f2d34577816914dd246e050800e82bb0f84611402f805e0572488c5030b261ad2486c34f078d2426083810d03ad1bae0dc86ea83170a042f5818a920f166447841a585122f3a0a8c151034a05ca481c3fb1951138624b84e091ff06e40fc48f98cee23d6342869491e3149432a451186aa2e22287c3d30612158a250c50f0a22169425048ef897a05b2475c3fb1965) (ReplayFast.packedGroup 6 0x110c5224025828604dc09f8141002e274c24682bb053e139c4f789ad003e25ac2ab82410786090c1dc82370762041c0108195148a120c0c28125004a07942788a48804b28141d883bf08e6291c1b1835510b1008661b836a803f155c2a9801f1612078c58d8479024614445224017853e139c0a0813f026e155c11b8553047a0ad400b81f90042120401285550772154c1df8965013e25cc16f8969070a008c2978b1b092625ba04fc3b9077e14340f28cbf070e04944b481850e6225ba012c01f161219a40938b1b13e627dc0bd8458804304dc11e82370282005c0fc813f053e0ad462985550aa6257c012842d134e00842df82d913720db42978493044d009600b813712be05044cf823d046e07e414f84250ca6306404f83b9077e009424c89b9070e1a1a012c0b70576155c2aa8107086211344d18473136e00944dc81e709d62a4a012c5550aa6009429740b78576155c2aa8553020e11e423e8431089a26e44d184730a5e26dc012c36d06aa02dc1ce4017826e1094328861f004a11e424080170859009609b813f02820a7c15a84e70aaa154c012811b19ba077c14d812109320e04297412198a6139c58d8cdd03be0b54093817b0aaa08c411b855303c230a4297849312a60aa414e812083c3155c2a9836d05b2078216ac5550aa627cc249852f06da0e0416c89ea8537077c14f84e71636314c0a0829b13ee27cc1b5848513d50a6e14f84e71636314c0a0813f046208dc6378a5b06d60aa4513829d0c460db46148957024302e43c2411b804a04dc09f8141053e0ad4629811b134e0a6c09085570aa62fea14dc9a7044f0e9c4da8921065e01944d44121890a26e208dc1370282267c012813f053e0ad421286531832194430f85b9046e08f40838c3703f6005c219811b128610a44d18c9f06a2305c1b680bd0739046e24a89b5057630a46068d2701c2009c0298921030e014200bc1370576155c2aa83b1077e041c218844d134611cc08d89b7002e13144a14025804a30dc09041e188b2288a0bfc29d108d048609b8141027e0a7c09082b4804b04dc09f8141053e0ad40128121824208dc118817d85520a7405f8784824327ac011899e804b08dc09b8141012e04fc14f82b50462152c16a817d067601341b583a3024209e44cf88e9137200944da81e102fe089c14d82a9114d0e8e11b8241032a21421b5c1410576050c2ab8555020e125467d844c86770ee411b863e82fb08f411b8137028207ec09f829f056a139c2ab82410aa605f40c9883f067619040c2818112710cee2ab85531242061c0c089b482fb08f411b8137028207ec09f824102fa20fc5f2819482fb04dc09f8141053e0ad42ab855302f605f44dc818514b6060624a84e882fb08f411b8137028207ec2a9817d17ca225c26c89b482fb050c09b813f02820a7c15a817d0302061411e823703f6013416a84250ca20dac04f854b0aa2154c5f28895112e23b42a385450b1213cc60b83fb11d60db4344868d0a2e19e42d5842f084e13b419d851507460bdc12c84c30ab90ad62738237047a26744e18481056a07ec4f181e5098e04944e5855317ca225c26c89da856b139c4e1866712c6314c15a8c3713950ad62a986cb098e188c0bd81df06da110c4ed8335065e249403289ce853f04fc0a1864f053e10944e9429f8c9e18740a08137028610944f789ad056a286c65f8143026e05043278425135a187415a8a1b0912008c0838a4908be049c2ef85810c460db428f84930862281428e829e8a3f291419a832f12620194517429f8c0a155c2aa83b10aa614bc22681df053e14c428f8a4706aa1c5a14fc9ef14960a7c66b451d828604dc0a0864f084a28144d6861d056a286c244802308be049c2ef85810c460db45248555046e0ec42a9823d077e10cc239811b0a5e291c0fc8017129e1316038874288bf050c5248137135a155c2a9817b030a291422cc49309d110c62ab8555020e0ae423a844c858b11641aa830505890ad60a18137135a050409f855704820f0c12183b9046e0ec41df81070576123450282b5149213c42398363148e0d546508013121601740c989310306213215ac143026e04fc0a0848d140a0ad415d89ad13de155c2aa82370aa608f4083850d090e07940fd845f089a113c23784731482291c2758431148a1314288c17b09d113164d681e5090e04942ee856d163a145a218c185095e10c222fc9ad03ca090411b849508bd123615d89ad13de155c12083c30aaa090c1dc8237076208f4083847509e2113452481fb092a079422fc195148a061441f442d88fe12044d3442b943e08ec50b43a789ce19044da8335134d0dfe24486d117ae0eea18dc02306350d7e00d818306350d762c78cf486870d5422f84f686371204262431981d61fe2107c26907ba33da072c405051203aa01dc26517c60e9c271400386b214cc29b803b0006050c0a3813d16722d1c5768b2914de00640e48b19186e174456a8609016e083a001c5370a6614ec1ac803b01ca051c0018bab16ca01945528183017e2ec40a18b0703920c642ea8ba286331b2c54a85dc81cb14dc299835900760b8c0728c370cb22ef40a1814708be0d5451886d30032072458c85cb0ba2139c33184f7085a1b440328aa881cb0c640a180e4863314dc29982e30baa2ef2072c53706b200ec171835501ca)) (q (ReplayFast.packedGroup 6 0xe8c092811914b916d603689f90b6a051c52585470b7204e44dd45b9802e266422b8481094e194432785cd09ce16ec333895912ea01c461b82d3145516d651e814705e6292a03ac07517ce08a406d41a382c6068a2d3c0130c71161601e808c8abb22bc45888b5071a1e322a5c68511d514ee20482be8a53100c1be4527808a05c228fc58b19fd14760d484c68a23005c4c18355132913c600b800d02ca273a0d3c241034d13b622a801916290afe02b82be89c3275468741a7802e05ca028c1a700a1131e13082a8898b015c33d44c3841210da24bc9c9160911ce16b833688bf0a5c0cd44498a06167c35a44458c42336422242b98cf60ae40bc40df87d2011c06f4445899a340a21fc3e91a2510de12a8beb06b50d761f18364855b0a2415642bd8cf20d6a15dc3f106b90ae602b84e28027004c38c42a385122fca009c013084610da02dcb6b15e605a4539401380261c3a028c28718b9004e151805105ce004c02d844905720aec2a18c13028e0a745ac405b80a20bac00982a3057201b4034805b057a14f414e80bf0a6e2d845388b63028604f45788b250022111215ec29d16b5016e036806900b6019402882eb00260a8c15c843f029204ec5028b5b154629fc59b82bd005212240ee80f501f21aa221fc06900ca01b415d82b908be29dc54c8b49028604f429e8af516562e1c24486d117ae2f62028c2b900260aec0288b9f08e6125c5bf8145028204ec5ab8b03166612040328069153e10fc53e4497802611cc15d82b900da0a745ab405180260aec15c8147029201445ab44738572004c15d82a30892051c5ab854300a30a745bf401380260bb417882e30576051c0368bb280270a8c17182f105da0aec028847300d20a7405f8b6914e6004c29e8143027a14dc5b78af3164e11145b84473853a2d9a028c2ed05e20b8c15182bb00a22ecc2a18b8a80a301a402d805105e20b8c15d8b4b02922da2028c06900ca0bc417182a3057611cc0a48a81154e004c014814102762c2c59e81631842006c0c185cb0b9e16e42da805101e200e2239c2e3057627ac15e843685470aec23981450292125c26182e305e20a8c5b444c385760ae426182eb05462d5a261c2a316b5125e15c84c288e70aec15c8473092e0a7436981470987130c17182eb175d130e15d82b917460bc45dc449785760ae460d448d880a11d61ef841c88e70aec150845f028e11cc1518b4a88e7117c0a382b905c60a8c5a4445f8572117c17182eb1705117e15d82b9171a0bc45bf444985760ae42248b9f05e62e72224c2eb05ce2e9221fc43f0da111160f28b16887f2f5c5ee4437888a10fc21b84490e2a0e5c35643438a620e0a15fc293179d0af615e82bf082a105c1e341b989d60d0a08bc1b904ca045a221c3d719d608d2108c1ad042110c62c283a8885f03dc213c0f30e7110963f3885f01f203cc425865b0f890e9e21986dc874707940c281248687118400c8be10685082e05e820a858f0c1c163439d82ce024a164c01905910e0624d854486d72abc4b243618836168a19dc9cb06e6278a199c33312690b1619d82c4823305ec08c433b8c3e194465342e5803e283216ac673194106062ab848b03010ad62ab8241046e154c26f84e5092e064a0c7c5570aa6063c270429f89b2233204fc195013d0a6e17989ce8487006c0494227830e20220f3c5570aaa0aec50341818aa6137a09fc3551185049e2aa8553093607dc29741198aae154c0c0409f830a214200fc5570aa6174a00bc137027e050400b801f013e049c16f823d046e07e412085550772154c1df83850a5e124c0ca81e105d6272c4d389691446078c08c41e185d627aa093c09f003e005c0a081370286049c21680b705d630044f589a712d2289c1bb8837129a0d842a24127813e0ee41df8387182d046e17882f3140102c619c8613016203d407787ce81631fcc07d87bc813f02c400b809f186e0aec00f8141027e04dc0a185570aaa041c2a28473089a12541788241046e065411e81fb1422268c4f489c7024e2832058c241027e04dc04f8431092a005c23a8c9f028230dc00f814304620bcc0f0823b016205dc08d41e1848208dc0ca823d03f628e44e789a913da28d4093c1e50231046e618811c813f04fc09b8141002e007c04f80b708620ee41df85270705027e04f811a8247048c17482ef13f9048e50b82e5140104861dc823700ca2f3a08dc23d046e07ec1208231016e11d417589eb1396269c51381e505e6285c11d80b10552287c0bb8905053a059c40a409f816e027c21840b785d60bc44fe409f848208c41d883bf08660bac17882f30a5227f450b8c29180208ec058836702ee141c08e40258476294200fc017028204fc09b814313de26b400f8a1b004a0794524809f0926147a012c02513dd027e21882e3140900964d68a1b098e177430489d300430a7466b401f827e050c4e98137135a050400f8021030a2f945224021935a27bc4b581e3047a08dc0fc824117ca06544e989ef046208dc012401f803e050c09b89ad028227bc61b8a4903ca08f411b81fb027e274c120823100420654012c2a9053a20f200fc13f0286274c09b89ad030a008452240178286005c00f80251435007e00b8143053e139c0a089ef026e26b409f89d3003e25ac629855300461b2c2638623163605ec0ef829b06da) (q (ReplayFast.packedGroup 6 0x28c661400d80420484002815f001a274a0afc021000a003414d413f801a274c4e782f3001a274c00b897d08ae2674240853f0a72129c4ef89e30ca2193c2e684e70afa19a44a3896300e20b4c5f289ca824b005c22b84531329046e1d684a708fa26e2006c3b9076215442a982a706c100162ab8551033e001400c811b0019048e5ee84811599027e0c381251241008e606821309a50036002800d00460ee411b8bcf0026067c00c8557078615541dc82370762154c02b805d00a60cac08c80eb041a1b844148807123610cc69384d9102e13a4412852f0a26296a011c7f9001b00840908005001a088c00983b10772106c1188237077e14e410d8383004630a407580b10c42037401e820d059a10e4605402387620ee420d83c3046208dc01180db065602c402e8bce80470ec41df84a8801b00340cf8019048208dc09d8023148226b40b28be50de62912011c13b00460bcc4d44023801a04ec0cf8019048208dc04f819317ca048c092880900460594199412587860ee41d883bf03061b1a091c19f024628d4113892c813f067c120823717ca065402e83c307620cac08c882d101206145278a350612244a006c19f0032005c006898d05e60efc1e1801707720ec44c6813f0c8a2644228819f048208dc09d897906be24745f28125013e008a09fc017001a0ba4198891d024a017408c4125802e264400683c30762017419588f30612208a091c4f11465046600b812302322642091c16502c6243a08dc46d0995006600b8241046205c41d081a6800b04840028a2f140a0064120819f0462005c0b883b9046e0174076c2ed0c7d00660908005140a28bc1768121000a28140928557076215441df84cb124634a409f8a46800b04940cf80170aae1544002800d140200640768a3508f6048c08d84ed0602134423582d5146d048e00b800d140200640af85b70b9a194408d8b1281db03b400b8241078608c41d8855103450016092819f0042005c12083c304620ec42a88123000a068c076c05d05690016177800502fe0ee411b81de800b070c23d82ef08aa005c29f8511000a04ec0768978838711ec1778557077208dc2a882c709da2b2c18086510b9a0eec0af84d108d6070c0efc05d0c7d070e00c82d51229068e19486f882ff005c4c982c71225048e00b89830246058c480813b1346005c4c1845702360d7c02e8928824709040cf8231002e05fc0b88123141a04ec4d1805d048624a2091cc810276268c00b898308ae05ec5f289fd02460c6a0bfc82702462f946078a0d002e260c4d181850486068c494805d120104960908125140a046c00b898314120594120819f046205cc413412587620f0c193819f0242008400b812508b605fc23b81c303be079400684f1003234c20f2c1df002e0bbc09482c51329077e00b8241033e08c40b9898d145e0594182882c8387004c1d883c3064e005c120819f046205cc2ab855508f211340e1898d145e059418286e483870424240811b13520c14389417f8a7e0082094c45b00320594575412594662904177853f0026290400b85570aaa11dc528812508f2120422681091361049600b899100320b52090c543004104660b388f282070a7c4284023802e264c0b28a4e8043008c52581490041008e08c8a2b056e008400b899902060ee42a983bf08ae0bac0118a5d0242298c1c18373118e086c26b84a11121048608c8a2b00420bac23f80171332115c29a84a714c2194432785cd18a615f4557895912ea01c416981208047046451580210046048609d89ba80470bac00b899908ae008c0908a630d66329424241218046005c4cc82eb08fe115c1d681290c9e077c629812482330b7c53183b9046e08f41df8119142604844ba838706ee17e44dd81ff03d6224417885f11495048608c82df14c604842ea8a4a8243005c4cc8a1308fa0bc42148c4512b21944037c07100dd04660108241046e3054219849d091e12544dd8a4b14ba04641798a3d182e327c0a2820d1a1627940ca8121030a109208cc2df182a123c00b89991496115c53186b30c9e139c32885cd0042005c4cc813b137605144f2864117ba24f402e8918804300844dd8c0f0026042400b899913f216d44f28231046e0aac2ab82410aaa0ee41df8a2b023205fc0e18383093607dc226813d0a9211ac2388a4b14ae05cc509816508c6205c101881a838728ac08c817f024e070a0bfc3b9046e0c6208cc0130212155c2aa82eb05c6292c509849108d21132010c9f90b6a00844ba8119145617142bf85d90b9a0e8a08cc01312ea27e40f18237047a047c0fc85570aaa046424c817f000612b4382844c82ff047c00b814a8233047c00b83b9077e0e1c2f8814a8043047c4fc85b513ca08c411b82ab047a04642ee856d004230dc53181fb090e07942a380130aae15542f8848f06da145c2758a6108ce113414e8702804327e42da89e50232177c2c085dd0c1217642e6811f046208dc15582411456082c0108a5d032a06140bf83a3802e266417382eb05c628f45258a1317b608ec48c811314ad082e08f89f9002e26641dc8237047a0efc53181fb070607946148959038e082a010c0230912279409281df0041049624985550aa614bc1b682d905d6000c52541198aae154c08c8a2b00461b2c58d8c6f02f6297422c8a62823330dc531848703ca) (ReplayFast.packedGroup 6 0x144c4ab4001802600e422b8005001a00642aa85570212004400f8471089a11e425386531832193c62986510b9a154400b823d0462191c0ea850b06a20efc1dc849b070613cc2a98021004a12141b98001118e23141cc85b7025a0f2c50a884f0053152c33b402593d6071c4a64021812627da00fc0130072001400680110212127c2ab8555003e11b41c0844c803f001401c8457001a006424f801f13e2287c528847f19260724328864f0b9a314c2a28115155e00044b682d906da049a00fc013002e08f4118800503ae00e422b800d003204241dc8237003e03b4059847f1926194432785cd18a6044c557802111fa259403880288043004c08481c9122a25c40388585001d007e00b823d046200140eb801910f100460098019001a042401c800500420ee411b8025013e115c00f89e913fa11fc64986510c9e173462985bb155e252c4b380710272003c4e38bdd0022240200fc01f13d611fc22b8c9308521944327894900de314c1b5401f983a115c00f8a25016e19443598531144d02de57e80b71299007e57e8c1d08ae15542a88463192606f4328861f05920d4405b89550a62142c09c846b003d02de1dc823700de0c6204fc017013e04e44be409f802e25fc1188237033e05f2012cc0f0019007e4a8894712ae11f40944019801a00e408180050072003400f84f3002e08f411881d708a60bac1798c0f130e027c50b823b143e0064511847b0c3619442e6811102ca04e44e54019802e261c0c789cb00320594409401f8212007c0f089f505e2079c23889e8803f042417582f305e2007c08280250232079c21580b6823311c42358a08804b28dc0128a0e803f0bc417581090232079c1728471003e296208cc0130aae155405b8a25144611c4633410585d6005c23d8c0f016e28944c38647129a186c60f85ba8207303c05b400d8072127c0028017001a052a04fc2eb01d900e601c8147013d03b651281c913d502e64448813098221fa04fc039000a008400b8231047a027c29e81d6813f00840028039013e14f411883b1077e02e4234866f199a0d9c31084d2817314dc29e80b9077e0ec41b180ed02060464082829d13e9046614e89e8820b0d5443a82e30baa0a744f54103802e25f44ef89e30372271a076c3bf07620d8c11b8231055221b411b8231055221ac1dc83bf0baa0e0c1c5886e813f15440108005017208dc11882a907720ec42a983bf0a6e0e1c2d1841b01da22141df853d07620d8c00b824104620d140818173020a01a404f4105901e0e2c40841038aae154423284c881db2f6c00c823b013e204a05cc1bd0a7a02cc11883b1077e14dc05c807109a60244310866f06c502e629e83b9077e0e1c2f8813d077e0ee41c3823d046e07f405c82310552005c08180ed12ba25e4255829d0c862232081c3bf07720e1c11e823703fa25944cf830313ed03b61df83b9070e07244b889b714be0a740f18377111902e600b89c312fa07244ef40b3802e02cc4bf899503962502059cc5b039207344a4409f802e04644be88fb02d2275a049c017132e071c4ab4039800a003401c8093129e005c11e823103aa274c4f7823705520a7405c876c812700e44e989ef053a08dc11882a9002e263412083b90762024c04f806900ca242c0b880dd179e058c3e0874d01de1f8a04fca0513a627bc14e823704620aa400b898d04820f0c1d88a2f013e017448581710652058c183881c813f28bc50283b9046e03b2049c9d313de0a7411b82310552005c4c6823d0032191c0eb880d013e05940814039802e26344f78699029606f40e3894f0072281404982e3181e286a04fc9d3053a005c4c6824104620ec4485817101ba058c269874d016625aa049c231077208dc1d8831900e2134c2d380dc8073005c4c681c9038e291c323894e8053003c008c02b0c7d003601083b9076215442a9806d03660d82002c121000a0034008814500ca274c50d8017131a090411b855312620074034890b02c604ec4d68193012613945224011828a0034090800500ca24c400f8a45067a090411b89d3181e065404f89ad00d2274c24186d10bb217342b4801b002e263412082310aa2242c0b880110052058c196839d18420bdc01c84431015040e1d08a40801b04ec00680050042046c00b853f0a7204940348103122e26e409189968207007c092819f048208dc0ca801708fa128c32881050b9a040c4bc410588fa09040cf8231002e05c4092801f0ca2193c2e684e702be046409f810517ba31344898001163504160828017132626540c284af09d61b6c325415f8482067c118801702e2155c2a884cb0866305209fc01713222f74034890e8237003409d80050042046c29f8125085a005c1758987094619442e6815e8237003409d8005004214fc29c81250236193c273813f13721904032893a827f005c08d86510c9e173409f898702bf2f740348904827f314c00b83730c4625e4034810397ba23da006c00500420514006813b1339003609f8481001a057c253864f0206314c2ab801f13960f0431184930675040e09f815f023e090411b855313b60654081415f89020bc44e3823b13ae186c32885cd022601a447d413f802e05144be400d8a7e0492002c00d00420484002813b027e0ee411b863f077208dc18c8063139e276c19789cb0ff2004c0298c17182a))))) (q (q (q (ReplayFast.packedGroup 6 0x336431084cd02220b3a0f9c1b5013907ae0f981eb03f1082e1148245048e075404741f98d5e03d434941f3845e1ada047c08f03e61a7a0eac59f04c6091c0fc86d703aa1b0a0fbc58904d207dc386826303f2091c10586d684d3111c2208439089609a4122871484d30a642c4823d04d203e436b4269888e110415c4247888e10e422241d3840606d40e940d18a0603420fbc24503ed08f611e870c848b083c0f241f9819215440fc42398b221c8a0f5c0fb01e21a5a0cac4a513c10426084810b033e089c4d0819483d323ac37b41db880a33c20e5c1cb0b45058635580fb0d85000e0f5808d0006072c04741118a7a14fc34c408f83e61a4c07f86a6800707ac11086990472111c21c81c304d2132c1238229037a04240058107000614f429b81db185e023c1228351053e2d445a682a5137a2bbc59189c116a6118430a84eb09ee19942d481110e0e05840f44003838609a4114808d0212002c5aa829f11fe30bc295800301521a8c138811303e50a7e38382070d5508e622381c30452023422081090216089c10d819509be02c414e859708060d6419241eb811a002c004829f0442099c34c81030c4214f4299850304e2089c0f5821b014e1ee414e8b9715b608e405a869a84e31ee45aa8b7b017e08e434d424584e209cc122821b0dd90a9e0da899a85230424086829112f50a7e04681cb05371c7c08086aa84630324118424584ea09c4366421b8212042c149821a84870fc42bb423d8b1e1c92118c553052e2fc2113c6f703ff1ba40d0870c811b0434083808d0452089c10f81d70c1a07fa113c08d0512089c36b40e389b2013c071422783ca1aac22384410872112c07b8714843b053c62c420b81e603dc349408d8446023411882a883ff087434c40af84721ba2046c1ff0dd2089c105810b021a091410f8107018e0234064800b0432029c355823d02ca24fc057895a847b25140578960811b002c0464227844e0aa211cc72309821c6a113c2610562111c220843908961b0c2d0871501fa1aaa10dc0570325082e0608bf103ff098412e81e5088e110421c844b0e2a1aac07e86c283fb2bfc5a6816314f107e6144826317e107de22384410872112c38a41f383e6040407e86b683e71b0407d870a83cb108c0e541e193c20f140b841cb8d5607c438680f503961c04104824907be340406781e50dae07843928c390dee068409f41f18d561b0c07d870c83df165c0058405092d073638681cd0e45079e2238439009609ac26489e083c310142c481e103cd07ae084810d0c75079e23a86c4827f04fc62b41e599b61ba20f1c3d91a0107862c481cd024e1b0a0efc59708bd07362c687248397072c692800b1355072e0e581cd03ab03bc35541cd801602340e6869303aa1afa0e6c59d07ba14041b381cd076907561ca86ba839b16740ea859d039907561688501063e0da20e6c4470872263c168826d0999072e1ee859d0d621b5a0e4c59d199d071e1c183850a1a025c67441c38016043408381d703aa141c04741bb818e15441378bf0837314cc0fd41b7836a07ba0afc40d17be1e6a089c405022504be097889f02be223c080877e834f0a4c02b80e68273068462b412f87be04bc68088a2825f1dfc097889d0722224a097c15f111e0f7c09c859d1142069c3bf8cdb103232641a2889919fe19dc34288eb108630e409741a787be057c44785890273107420281388347165c093418f8b3a10720bfc02919fd057e0af87ed0efe03dc211889e82bf1c1c072815e82fb014c00940e584c20f7c61580e501b5057e44f877f05120984383815f113605cc204838f113905ce01c8bce82bf0e4c3bf415984461472072c0e502461ae20a2c4d306cd04fe2a5861482770b0c18641398fda03d43bf412f81ea1fb2096c405002603aa094c40108e9004620183dd064a0044190412787be3432092c40309c9048e015801282432f3c08dc22901b900462498c090962004208cc5250ae5045620081f282270f6c1a2841e805b12cc01682fe8027004c5e841058026279a081c01313b903b60098840816f004c0dd40b380261cba04fc01309f5024e009891a80df004c26d40598026056201fc013047100e600986a4804b004c2f9402180261a8200fc0131a4d00760098c0a8033004c01f401780260e7a00ac01318e1004600982b2801f004c007400d982a10ec17f4005880e148c1be4001801a303c0098011003200340848039093e001400b8557078615541dc83b1077e0004322847f002a007c010849b089a175c22780b31926193c6298aaf05b2257400e8c7d03ee01c448e80591819008600983bf0786005c1dc83b10c8a005408485570aaa154c1c188c70a8a11c4633844d132604b4191401f801a00041df83c3002e0ee41d88645002a001401c80110032127c118823d003e14341c188771432151200fc013001a00041df83c3002e0ee41d88645002a00e423f82b7000a004400c8109023e155c2aa82310aa2154c11e8997093611342eb844f08da075c64989910dfa21ec43e88770c9e0fec1c2852b012e31f4433815104fa203c0f884bf036e169200ac01706da0dcc1ba8997024e2572000c013000a00e400680110032042400b85570aaa08c41dc8553047a0efc22b801f08e2191c22681d508f2126c25383830ca21734000887d10ee0454097801510ce) (ReplayFast.packedGroup 6 0x117c021831b014a117c0f782d503ee0e5c42341f785ee102426c8903063e013401e81f6863f102417b84d912060134074831d859e007218dc00505bd07be1cb88a881ab10240f780d5007a07ac0fbc01d01d1035620481ef023600740f582ce8087029420487870ebe1de43c8879304f20fbc2c584d90aee08dc344804d0cf22f3c0748cff0452028c3a680af01aa010c06b878901260d6c3b64075802e05da002c00500ea07dc2c4831b05fb03dc3fa41f786722ffc01a826f1a06263c25e81f701ee0e4c3f741f787e61e1c3af87410f261b6417b804f0c5501d62a8840905ca00b61f58bff05fa00f40fb801d00ea0d3c01682b70a620e1a132c409131e0d2c1f185090a0208a40a280ea800b15442c98407000a117c19c83eb17fe345425c80cb04c90c6e3c3875f0e820b143c942fd8812154468183eb17fe00b403a81f6859f2f3c11982cf0241056e29f8674811f0f941b18365011e006417e815a86330fbc665430d86960d72183c15300650c1611a856304aa1f22181c43314d50bbe1e583c90f390ba60bb846f02e1010e0a9804285bf0b7c2c7859111cd0b963e880fd0f1d0b7e460858b117d0b6645983930f1d032e065890c83b314c429c81d885ab0a0451042d385a61e0c101877685a7081c104886885a300341e342cf875e00ca163cc0f17ca2fe2162c27f009e08da15cc17102ea11942e142a7850208da14dc7b301b7162c3d840d584d60f9409180d501b5010e0218033075e048a148c205054d09c63d4839311a900e628d803884cb09bc4888271012108f613b823c848f1634470424580fe0204440416b8cf215344d98c55074a05aa11ec27310b9058607e87da805730ac1478161005618ba11cc5830db108de26c8341196908c61428217098d00461368010845f1674246422783d62f3a06ac0d5004a082a10dc06f01cd041e14b8106841710241a583e5018e03a45e78121003a08dc65b41ff809a053c04641f984d6334a0fbc40903d603a40fb8120820b1024151828917fe345408280ea83ef00f400e41f199fe06844e241ef869e028c043865c8237046c0f5c053001507a614783e501ce2f3c05083b7015e05a40f041e780be331a0f2c1cd0cf5078600c84fc81cb098414480e483af32b45ff8d15020a19ea0eac59d0d6107360298019087d044e2cb8112839700041e341c3841a28fa0c7c3dd031d06ee656871d0dea12ea0cac4d50b2e05e20c6c0c30a3105f61ef841a82e70f741674169815e1cdc0194161880a01bc0754075818e01d41e3412d897a1624681412384d60372088c1b519f9043666c8d19074e340a085c5970a51000e00182c48213000c15c4107800605f2082c0030245040e001812c8023000c00840e5800605ca059c00301c902be00185a68027000c009409f80060412049c0030165023e001809e80df000c0494039800601ba012c0030071007e0018024803b000c00f40198006007200bc0030031003e00180168017000c00740098a461bc2001c00b011e02bc004840d0005002e005808e811b0a045e9400b811a1c32004c0af0012023c08183df011a002c086810703ca08bc13381d7046204440848c72820702343858003811a002c0f38239000502be0b0808e8013023c0b080090016042c0478107048e111c22084390206132c0b48345041a02bc60a8b5d16d60b8c3fc4169811e063408183df19c5040e047808d02d10026047818d011a05a4005810b020e091c2a9808d0012040c113418d8016023c0f38161011a0734001870c821301a4084416982d20b52084c439088e002c0f38161099607341a28c2b015e08a40848b7a82c3002c0c6408d8016079c046408f8016023c0ca808d0415023e04781eb00160582047c00b011e05860f0808c811f002c10d81610dde023c0f781e503b608bc0e18265039a07fc16982d0831b07540dd416985b21b5416a89d901ea1a9a093c2670c41002e0d9870d053609140054103852a0b1a005c70d024e067c2238441035e06ac37484e30dee053c13981f1020602bc005872503d2136434685ef031a01340b48161191618820b4c70d020e07e42d18047164205a454441038356111c22084e3087206bc265812700161bdc3868723049e002439281e909b21a245e486790b46072c2af8161045e13cc081400b83e232b422384410356138c378800b0522148c05541f18e1a1b5c07a86aa824f049c0d9823d048a0732093c1f70366162411c812703e108f622384410872112c11e87148473111c2208439089608e438a42d993b2282a16ac6cf13b21c2a169c6df0d6e00dc38442d18dde1b7c3888709029e09642608c9719fd0b2612c8cff0982325211cc2390e19070e0e181e4858f02dc0f242c5813e0ae61f2801d0d1d0ade13789fa823703a407383ab0235079e0ca81e682b30a1c0ac42ad84ba0ab215ac20513010ace23d861a85231494148403f846600fa155c12f0f9504662cb8118805b0c74016416b84a205aa0c5c54f03150a7e1fb8610820b099c082428b84b624ca01fc241007d09c62c9898e83370a2c2cc819a82fb32ac0be867a84d30d341b240118b2a00420cac26d032a042c08681d50aa226920f0c25f03c1091e135852683c3111c21c810b020e0782117c22103c907e638f80ff0d8507560ea81f90417091404741f9841608a4223843907d6)) (q (ReplayFast.packedGroup 6 0x153401d80590ee617d40da8203051501661fa8d1c809f336c14d874480531ebc02780590ab230e43cd878f0ece001404787b3037600a4168408f98721d9c139879b07a61d542ac854d080a19ec14b804d05ee023c16885890ce20c84292852309aa30d404987a9191e1e8c39c83f50bda0d240c6408f8cf6013413987550cee17ac0ca8c8e80b31ec41ee87550f36101435e87b30a9e08bc2ce820f0e7230fc61a87730f5201643d140738232024a02cc3f704c9013e3cd804f0ab210d43d780590f1e1d543a2829b0ece0f7c0398d01037501ce1ef8745018a130412783d30a9a33fc33b867d0cfe1a142b7857105ee0ff42b3834700e60cf41898ce70ff200d416082c301ba18943d18229045a099c03e812f0ee634041b187b309e613840e984d50efe0674098808e80e7338c64c87b30f520dc42ba40598ab215340028059050203b43c787550e8a0a6c168824f0982053c1648109018a19dc33f860b037e179c3b98d230b6501663a287b303460a6a027c79b0f621ebc148854f009e15441ee878f0e8a0a6c3b380c507fe03c4063826f1a2a01f42ce820f187e3494516810d0ee626ac3d487a309e613fc27c8073069201641d4828d0b5e074c155404f85221ec40028745054e1d54107859d05021e3c14d8773054213640278bff1a2a28b46818c8f006a01f427984bd044a17b2002c0050f1d0a9e3aa82a387fe053c046c4d901190a6e3c780f10e710a463d986bd0f6109c61fa82f7067e11ca132c0c3187a0d2421841d98eba144c3b240938b2e05e40ef83df0125042e291810a83771ecc076c78f0b1a1ec205bc3530f45024e20582970aa606ea017c2670aa60a5c1188cad0cf61bd407680b7012600bc0bc81d90de107a6656867b014207aa057c261189101ee12e8cc0804b07a4029802503c2006411580af00de01ea118c26b008a08c2122c5991865020e12287c701061f5a118ccad0cf6003c06b42158362131a028c10100a105a61f5855104ce0852091c057057e069c1d583b7014205a404f4015808a09ac09180d70762021c00a86ea842b140c4ff86eb042a12d45ea872082c30e34459405180a200040a8c38f116d0146028800101ca0e3c1384135836608c2028c38f00020582010c05704be0e6c18b8051087a2fdc010813502a1098e1478bcf01ce0eac0f480a1015e178211cc7b30b1e1e3a082c58908be00b2000c10508120afc0004105847204143a2423981f204143c78001020a056421341f78f6226cc3c741c78fca13044014105820203dc082412f8112015400541058fea00040ac831881cb09844e68c77015d017e07b87be800300040cd805e81b7130411c405f80be00041518289081203ac05181ea811b013c046405f81b6017c3cd40db80be03dc3fd405f80be219402f80010ece03f407b87c50fce102408280a501ca035417f886310862164148883a80bf000402f812f01b60414151829b009a0a9c3d940db825e1ecc097800100be09840fb858901b633041f584490e8a1dfc3648773018a013c3aa82ef09b218cc0e341f7825e0b143a2412f8002017c0978263081203940fb4263864a16240d9898a825f03dc4028001063604bc18f8000825f03dc097802905a904be07b88030002017c13081b1008a141466387fd025e0a443f5821f098e02161198be880bf000418e87b300020c8c1518289064e098c18e83290b12104c1568265055e1ce43b980950f4606c402f8067010a29345324329864a0002191c31d06450c9e18e829b06461ecc192c2a3009a0a9a191c73901e61d1218fc59f18650c7618c82a3009a03f43f082a706371624619431981ee0c3e07e87be85ff162c43142fd8982239a177c2810a9e274216fc25f0362331a16cc4d910090b564018cff0fc90b463aa8cff0f6108de0d98bcc83ef1ecc1c988da83e31f1426c87e083a3092c127882e838f0d0418c402d85be15aa000c02d000204040af4155840e22620a9c033001504e6139827710ad00b60008341115900360a9815505fd00160d087548003001407c810100021d12004c0f902021d12000c1f1000a0ecc0808409014a00b417781f70012211400687690ec21dac3ae83ef01aa1d6c10181b502721d8c1a583e50416071c029800105a104e6127843709ea0d6c0cf8bfd0cfa19fc1ab856f0ae2339c18781d1097a130401a810f02ea1d2a006c009000a04040f8802d03ee0294006879f0ef61e7406a88eb0ede1a2434882030cf218641ad80610f2e14143a7400d800a02940048845020207c401681f705de029420480d5001a04e41058053004a08a400e80ea8273035405284090272013407480a3015e0c7209cc139046e0b4a09cc109046e1e0c3bb87a70eb213d40da826b008a34245fe400d8f021dd43da8203049206d411b88eb009a1a2c34880e90c02186404b81388013001408081f1005a07dc22f80090cf6003426a804d01aa1e6c3d887730f460c64318835a83ef16242c7859108be1ed2016c4090aa200b20f8c00503df04040f6c0ff0e7104e60f68c5680c3092c09c403188120d2c105803100c20782084c24f03e10016002804385fa1e3a002c2e5000a103402181ef0b4500362c48409018e0d2c1f28001078e082c029800d068604220f7c67b195a014c05180af03c20b62021c2e5000a117c02181ef072e22920f7c00505ca) (ReplayFast.packedGroup 6 0xb42027c74b009e1d72086c135013d00860728505004103962178004810f014404381f30efd036e04f805103f226fc0b4409f800a01440ff4005800a000402887a9004301440b4400580a2001404f874501ca26fc02884c500421e6c3d887b3149a036c3aa4021898a008204fc00500a21d1402884c5034e025c04f80cf011600943b9800100a202de3d4878f0f66080c155400580a21d140288225000a0394002824500a2000408d818f0f5201440af873903661e6a002c0050cf6014c04f805d03c1001604f8505004a02dc08681df00a21ecc028800500a2075c3b040b78a0a077c012800100a22ffc68a803500fa02dc3b28753025a1df205bc50503be009402880b70f65077e028878e816f1d9c002c005016e1dfa0ecc72b01fe1d7a0ebc00100a21d7c3b4874b03b2075c67f410d800201443b2878b0ea61eac0ef823d0efa053c26081a1021906ce26c81b311d508960e8802f0e7d087616c87e683671a2434685ab0365086e26c884a83ef10bc0fb411187a204420efc00103bd057e0af8010841709842bc41d1837a074208ecbf70239080e0da820312ed07be26088be83670fb40d940b7849202da096c14f03420924101812d00c2074c30b84f30bca23bc15b40b7840602da091c1b50439034606887c4813f014430740558416014402a8745041601440de81d10082027c091860e813f082c02880410f1e06f40e881a70416000437a82bf0756027c0f7420b8082049c104c1ef05c9055e64687d480ab03e40208055024e022c00088ae81b7036c28f405581f203cc3e88041837a097410f857903a100ce0ab805505f6010401941f980a200043d441d797ea0aea0e8c1d7005e07e407981d10e720744045816883ff03e43c741f98e8a074607b81f703a2196c02841d1881a074402841d783ae00bc3ff80f70f51075e0fc81d70002196c21741f983ae00bc000865b03ef0c3c3a241df80a21e620ebc02f03ae22dc07c87fe83af000401781d701f2075c09380ff0f7d075e00087f5024e0c2a0e8c12701610656409887f19fe2222017c02f032a074432d808683a31dcc07e87c8805f06540178872837f0a242634195805e06540c6878f00a2049c3e841b385ee0f341b78336832b00bc07e878f031b0a2411b416987121e8a043c0510ee500be01781010ee500be0178087023701443b34087805e03fc09387c4805f021c0ca8001005e01440f6402f83d200ba068c1a10f85021e043811b19b203fc06880510e71046e14c811b0b12063411c411b823605a40c7c0510f6505a607f8d190fc1046e07f850302360144000873902d20adc5ff84bd006a1d542d987a9055623d42f1411b9a320642043c0ff0202063c0d980010e7200540fc8045010e02ac08d41b380961ce20c7c101031e163c2c887b4831f03fc080818f0e7a035404587ad07121e9a0c7c0ff0202063c0d9872901aa022c3a983890ea106ce0808195000206cc04588eb0d1219e467f879907121e5a0d9c0ff020205fc3994195824e07ba0c8c1010e71063e39d80d501161e920c6c05107ce13720bcc1b504f226bc2ff416b84fe3322014c1b31172221c00e88e3035605e40b58029033e063410487ae831b0654124885f04e6315c21b861511b21a140f288eb11c905e60ef87ae82d7221c00e802d0b12067c0d781ab02d632b40bc865511e2025c26a850d0dfe20d442f889f029e16c430185ef032105ae0eb87ae8273073410540298366221c0d581f7003a00b42d18011033e06bc0c6892b14aa294c09c8209103e22ac42488bd117606fc1288cff029e0a040144139803a24ac01681ff1056234445581d110a604e40c7814f02d6185a0ffc01d125600b4471825507a6158c3418619031e22e20dfc81f037e22aa0fbc1f700c7018c33d41f7836600440efc8b903af03d440041bf909222ec0a782c8831b06bc21a4093849e0824049401d803a063466c87af0b3e19b40df87dc831b063445c400d801a0f1a0c6c7af031a336400e412f84a2053c0974193829a064a00ec01d063e22e20dfc0ef100105161a5814483770a3c10d419d83662d3a00ec01d119e34640cac7dd01f61eba0c7c2a518ae09dc430401d8602004400e818d81f61f7200ec83504960c0400883eb04de063c4008d1517fe01f401a8195113e081c00e85890d6a13744c784f3110e31fc0e981a7025a217a00ec195113e063c40081d711ca0c04008801d11ba0ad4443808b071a236200ecbff007a20d429d8409003a217c07483fb09b206340ff4195831e20041808011004a029446c838d11b9063e18080f5002106360d08834826318d4138412f89b20a7a096c14f034217ec2fb85e70c2e05b40968060823313945e4410d849e080c0b58a02816f09dc324409d836a080c04e409387a633ba008c01108461eba047c589187d02360a781a10fed00ee260803b19fd01d60a781a107fe0232027c8f919fd00ee373867e8053172433b40118f361e3c3d78029009e101461c8cdb0ece1ce413980c307aa093417b80110f66153c26c83fb031e06ec3d888eb0d121a342e086790a3216ac0fb82cb097a00ec3d481af00b20134481833d0a1e133c05b80d280b318bc64586570466028c03a403b84e21e52008ccdb0e72030c20280c90aa632b414b85970232077c00881790caa30d44e4877f0f521ec429087a300ee))) (q (q (ReplayFast.packedGroup 6 0x3d4008411b802203dc08d807301f61f5208dc01101ea1fea089c42301ed0446093801080670074019410d8b3a263a080c1010006167c01941018b42167445f40e380ca19ea06fc83301be1f94080875501c60e34012883081c7038c3aa41018082037c3f28405020230d441888330716209a080c819106601042d0882102021f0c07d875482031624020859710721a5434586010b42208413b87550a26026c0db838d005e022c41840df8eaa010407a80de80e7044c03940e381c61f0a072c0fb1041038e07d804101bf108c410407d80fa044206ec2570bd205b2059c00109c1014e41c82fd11a500f60e387fa8027055c3e1400f801e02cc06a80290079003e00780530026197a029c013034a0eac614866a807b088c0df401380ba0a2413080d701ba0eac0d280eb00a6004a007c28904c200f406b80dd0756069400780ea807b098401e81e70375033e0da807f039d02e642c80e3055500be01780b911120f7406f81d50fd502e601780df0fd6101405c8885019e0f6461c81db107630d4680887f0b12222c26c8879026223aa067c0b9110a220c1c687728173040405c87c901f61dca05cc0e5005e037c3f580cf0f920f7c64c80b90062220a05cc0cf0f9215642c4802f07be037c3f584050d9202e2067c773005e03ec067410190e6108c017400180022622014c00100510076000801c8023000400840ff800224aa07ec00111b903e600087ae81ef000446740f38002227a073c001119103960008129110d037e3b98001110e03d42118872819f168443940b98002221c44483d119e2106c43f819501720cf417b867f10f215c409d40c781f603bc3fa40b78fa203d43df409f9196229c2c688cc812311941bc408787ba167420c40398b2e00e414a8670807300e468d405f8452189a02ac19f03fa05940b38a6680a300043ee404f87ae00dc67f84c105ee19fc34085710b5a0c5464e80d2809322cc021c38b114d0106000883480670004471402f8002221a010c00110010066000885e8013000446c400580022392001c8b90003006407f8191004210440008019020203e40938003044a03cc39f40038042006408080f901ce001420880010042006408080090066000c09c87a88007104400083e90096011c00183f10042006408087630f421d44204802e8067000c00c8101053210441ad84f50cee19f4342856f11d60392004c00900310016208800107d2012c023808700060fc4010801902020a6400287ab0eae14ec2048769005f0484026808c8007008420880010032040407c80ff00061cf43a487ad010e049c21f8139014a1ed43bb807d0f4e1e0c16981108043104400c810101f200843a240198066104400c80fd005e008406f4033803203f43b3802f003203f4208802100661ea40528041019e013c06188eb0d121dfc1778754806700cc01781b1130900be0178018806700cc00c40418006006407e87b28067033c104402f819e07da00cc10d0032010c01780410f9100be017804900a214ec3ed841101220ad4155841100660002028c05f009300bc20880550a76008439a402f8e7203dc024802f013d01263e28739018e0244024825500a207441e5841111d61a2433c835b0ac213cc3ed80b1016e1f62063c05f0e7102de1f0814480ab10bc39340438fa2006605b8159016e010c29d88b700aa21cc3c78043003210441c682b51166009444740b7816e031c00c8043021a212c207802f08220a0426c82430d1219e41ad800309ca10342ac85a3178622cc0188150818f00642088001008600bc0868021018e1d7a086c10d0fbe0c7c3e8810d816e021c45f40f38a761dc2073c74501bf14ec3d440c78f1623ac09c8689057a1e22024c4110091024600187e080332304001c05500060064262802e8033000c00c80f902021cfa00cc003048a1fa407b876c8007000c122820880071044000843f020e00240de8411000203cc00180e7195a10fc05180908007148c20380c70aa60d2c0ae838305f20bec0018019092a161c06f40f388220004122840d01ce07942ae40e7848a010a043c411010d03962088021000207643b2843f014a01f40e9875c81b706a410b8d05198d02de208865b000102c61448c0680df26bc2e3816a80930e3c010c02100aa1dca010c001004201240f281688093008426281ed00420a5c205855306da00043c783890f460f84483871d05f216641704021809200041c4865b06da008403781a68043012400083890c4208a4025865b07da0db401080e700df025c06787a3004a02da024c1ed016209542a683ed00021ce40618049034e025c02b82930f1e1ecc0d680330efe06d413e86950a26235c344811f03261452019c1a7006601ba024c0b103da1ce427280c304aa0f2c2a681bd00021e3c3d9876709b20a0447586890b8219e41828561097a01243aa812f135e1dfc0e281c10432034c0b3819c8093097c0d882df009205dc3bf814d053d02c600080b11a321ec2058c60f063e1ec204fc40d016201043db40879a320002027c1d1044a03cc3964021809a07343a887890ec602343d340058f2203e43a34001813e091400080510f52027c0728261004206b41058cc7043e08040028051010e1eca010c05103a21dcc028879b01ca014401087b301b6001406280510a9e0a0c3d88255021a013c3bf87550246) (ReplayFast.packedGroup 6 0x8405140b1845232f2057c401143902b60568a9f00422a9a056c09701362a8a033c00107be10140358067024102ae05580ad030e060c56940ad951a061454840ab95a22b5c0c48a8e8107020c45b40818102037200cc3af003102a65ad809716d1028e04d8b5680430bc4010409f8722008204dc2eb004102661738020812f0b8c010408585e60082006c241001901ee1a2807a8037006c0944059835e0162041c24711bd01fe07a88b680fb0bb4010405b8002042c2cb852317ca016a03bc395004101be210800080b7100408d405787b6000200ec01d00ae072460b4057803a09b4086801d00ae336c107809480af00740e4801d00ae04c4030841d080a09b416d8c090d7a019418f834519b606bc008805b00de04f42a0807d0c5a065a037c01d00ae0d14008826d00de01440108cdb041e01fa02dc01d00ae0d14008813100c21074202826d05b601bc02880650042336c03980ad00ee045c02d823300fe052409e81b880ff048c1c8808280b7015c13681af00d200840b8805b0286047a03ec4e5016501be00e80570d7a09b41a2805100ca01a418f8cdb026206bc037836904d20c3420a856517de017c0ba801100e613940758141016501ce0558637015101be604841d047621c2030c59d0039016e0d7806918c9015e68b801c80a318f4042820c808b0ef41a783070015010e032806902a5010616b80208067016c0198a6902ca2a0a019c16302ce2c32010c0210846039a018c5a10001008601088a6805b108c000402b83c60002014c3db0b121ac2010c00105321fe43ca80c707be31cc00087f905321e54063822f00e6027c46688cb0042101415f8851068a05fc01540258062326a010ccdb104d00661db841c802f1fc407787cc802b106c000400988020002002cc390001000e09e8196800300cc0028041002a03cc07c80030042026413d80c50002010c0da854d001203bc02880af00de0062004c54d008600140208251002a03cc001802104f6031400080f9036a162407780510cb6023467f86770c16053c0ac8018800b03e40018021000a03bc0284005800a162400a80f301f2010c1028008800b30cc00040038002000c002866d0081000e0018599000100160018001001e0144061801501e603e402182050caa14340198045098a15340bc80188007000418d801501e6001413e854f00860004007805104a6030c14481b5037a03e415a80fd0812000c00c88eb0d1217dc28a82ef019e0534020810f04be03ac0518017005205c2001c005008603e400a805701e5000602180f9002a03cc000801900060094002802d00af0ad429d80fc804b000400c84c50007000c08080f88003000c000812b0042015c016801501e603e402182050049015e000801501e6000c07c8043040a015c00e8105004b03ec012405781f208c407b40018006010c0de80f9008203d40108057000203ec0288cad087e079463f400180060054079804301f206840a7817b04920814002802d00c21854000818a80af0104046805700fa00b600e802c80fb000c00a80f3008603e410281090065015e00180f90082068407a8021008606f407c801d01fe10d40834043805e03e4021800301f6014407a802101aa02e407e404381f200bc021818d0041011607c801501e6025c04c809b004202c407e402580a20026019801501e60114282826b01ae01f4004401581f2005400180fb01ea01440128020802b00cc00a802f04aa00a42a680f902260a1415882df0b32036c26385890082001400c80510502030c03f83d709ca000447586890b8219e44d780d3046a0b2c0b381c1169d005607c801d025a000c07d80f500a200840f4812700ae00540168118825b0a1411b404381de010c32d8050822703e40898219000603ec0288025804a0294004838d01f9044e07c8219022504ae07a80f8823b02fc09740db8256036c08e412b842e24da08ec217025604b41088287035a0aa41cd822d1a0e14dc08e814a82630f7400e412d843204b2097c055123d04b61468579045604ac0fd41298906337a091c12315760bc4561412385d60b8c55f411f817602fc55a82eb156d046e0b7841c823303fc21a85a300020462083c0290176041c55841178426045a02bc05704c5044e001810181ea008207bc0fb00a1031e3e980fb114d02de10d88c0816702dc10e80f5016502de05f80b515b102ce06387d08117031c05b408588e205ca006c23f001901ee1ed892f19e1010e07a807b00863224001404380f6010c07a80ef08461f4409488b680f7010c07a80ef011a162403d87d1000622dc0458267185622cc01a80850ab20402042c0f5000603bc3e88cdb10420f7c45f81ef19fe19fc2b88085067a0c4416188a6810b3264001407b808603bc2d0858901fa014410f807b042a06c4022808480f7066c002825d043e15e4046803307a6007407f804104b202ca021c0f501de0234021807b00a202e6045838d001101ee2d0858907f203143e880030116336c459882106920f3c080854d0ab5010e07a80ef0172010c03d40b98116014421187d080f7002445987d90b36097403d8c490172236a021c0f51912010a046c02b022622b2015c01101ee046c46983fb023e1fec61c885502461f542468cdb0b1220b4475824b03420234348804d0c32322c62b802b02a9048e07d8010823f)) (q (ReplayFast.packedGroup 6 0x1c0018be5001a22cc03b8010801b029406e8537001d001e0018055000e0834166843317ee029460a857b01b9001e02a8011005a01fa001c019005a00a4006802501f600b401280050006001c02a813300d200dc032823b059a038c064807902ea007c028814b01a21f143f087df0402024a006c003000e30540148055026600b40348037011603540068bff007a0194019882101ea1f92019c03301362f1c19a8aaa803f034c044803a8033001c60a8007000600b40348037014600a403280ad001e001401280e30192035c07d829d01b208cc01a87c503e201e40b8818302822cba007c055005200b40348019001a022a003c007181e015402784330006003c1068019805200b403480190095003e0038c0f00aa00a424d804f086600b40348037000a1bc4012800f03ea019409b80fb019205d406c8034801f303c06e80c3016e015403280e9008a01cc1068268800f0154027802d011a01a401b800702f600a40328077013e02d4055800f019219ec06b802501b2017c07d80d103e21f643e18b7918763232007c029005a01a404580d301b2003c606822b045214b44bd400780ca001a00cc08b17fe00f2003c037032e10cc016884b0052000c02a803700ee027c42c885b01de002428380fb0f8a03540ad80e6800701a402a8003017202a407283210a6612b400f8229046603c400c800705b9011e08e80de8007000c02a8065029204f42ea866f028600a40168069006e011c06480d7004a0364119817101f600d60f880d10069011e01b802d00d20154045800d17fe00f4023400380ca00dc001407988ba035a01ec055007a03540454061803a32ec0988c08802f003c00b4045990630a414780a1044d003606a809c800f10d40a181470571000625e80370182033407e800700c210d4034806500e60114066806501fa12f401b80c1000e01cc0348061011e03e40408435000202bc00684b3014e132406482e8800f020400380791a3e000207ec0cd01020194074801100c210d406a8031011503e61818c14819b01841818c150c7a019c232820d00eb150c01780bf005100f601e80f500e9019e03380850199019e033809900fa2e7a033c067174903ce0798b8081ef01f40428bad061229fa079c0211725019e04b8bb280372ea45d38ba5019a303c033801a819b026c0108b9c80af015c0668bec80b3150c037402f805e026402c402f9702025c5c54001805e000201dc03b0001003e0078000815f02bc000407380e60002028c051000103c667680008033006400040ef83860002076c17d000101ee03d8000807300e400040eb99e20002073c47500010396294800081bb045400040db824a000206ccc2b0001035e317800081ab336c00040d38c4a0002067cc9b000103266458000818f31cc00040c387b2000205cc403000102de20280008153165c000408f882e0002040c4150001016e1ef800080b301f45bf404f874e0074181402580b600040278081004a342c03088be809f00a40008161116e013c0e488be809f00940148077116500960008005109623041408559080a03241ec8c9b1a160d2c012808f067a0d1401787d1016e023432682f504b6240c027804d00b2208202dc05b0101020e35e8000810300a403fc09f116d01b6032800119b620841a2808d006e01a45ff8c2b03de10d4114822d0332014c166820d03c62fda035c06b00fa00845ba406b96b202145ad406798c20aca029c05300020d1409e814317ca01a4032803702920044023c0bf008d01561a2800080a72f94025c04b00ce026c5d0401b966a2ea400d8aa0808f2cb45c78b8515fe2d3454d805506fd00d65b6809716bd00be2c484170395003e02987ff045e0f7c364883300a61ffc00788b7000a216c0d081a3047a011c46a87a911be020c01a84c3005d00d60d180530ffe003c04188df116e0f7c36488330f5200d431440538f52108c03f404787be1b2441981a30f52349446f8423116e020c01a80d9011201b401dcc2b04520f7c06c840503d60b3c0814035806a011c046803b10b603d400287fe806f014c0438029006e01ac036c0f50ffd01ae043802d00a622da00bc01701ea03ec3dd40538002014c04083df011d014e02d802d00a623040d78821006e1fd40cf82a30356212a029c0a900b600042008029006e06bc0cf808107be05f4678808f00d618a402980f51005014e05c880500a609d403640b984ee01b407a803c8153072400040a59a16000204ecbff0869024e127858d027d021e04f8028810300a401b80a880db00bc049808c80cf012c5d64063807a03c40094037805201b40318001080a133c033808701f6018c059808d006e0f54002802d033e212c459809d029e0202033c063005a06bc0724063835e018c3e1806700020f7c64c80de80c700042028cf1000a018c05c87c50fc200b43e8808d0002030c05281c905561f7c2c68109040e1ce2061c0b90e7202e404f87da8173000403384ee815300b4045409d805a06bc03ac82103de0232025c021012e2eda014c0a90022012c016878f01da00a43a280f11a321ce2014c001002200a4025c00108460044061873900020d14088802f0c4208ac0258755087e1e3c1ed8c9901721ea46418745013a1dfc03a869d0ecd030e3c780f10e8a02e600880b383b60002054c7b300022bec00840a38152) (q (ReplayFast.packedGroup 4 0x2c013800d009a28045d2848103ba03846418c1517ca00241bd801b00ae013a00cc003002600a400c80b515b900660018013002a00a401080b515c900562ea802900060052009c0290006004c2ea8015829202fc01740138026021403e800300ce00a400280b500b6030c6208ade8027021403e8029002602ec55f4013805202fc03e800f8052003c05d8ab2801f000c02c400d801a003c03e808501322cdc2ea8b32801f000c59a8021012e2d042ea8b3a801b000c09e8c0f00cd001e55e8021158d001600180150012305a001c00500060154166820d00562fda002c01f00320074002800f000612b4006800700d2015401b806500a604f40a180b102ea00a406c806101f6004a00fc00300320074002800f091612b401c84df096e10f401f8181001a01a401b8081011e150c0a1804302ea00a40658046803b000c27280e30006139406d8019001e02a4073801d0006003400380550106018c029401d801a01a401b814302e900665f28002801b000c02a804f197200140068cd10dc62f94007400d80aa000c0278cb918220a540028037003a02441bc846d058e003a003c02d004a1fd41fe833d00aa023417b800309aa001c45b8041066e18cc062800d118213942a78283192201b41b887d107aa1462006c02b0091001e02a802d004a) (ReplayFast.packedGroup 3 0xc0008007059a030c0638011000a0022003c00300de02cc00280070051002603780078062021c00b40058002002400280eb0599001600180ce8003000c037800100ea1754000c00b0006001403e808515460174037807b000203dc0464005800600a4033800500b6030c05f80bb01e6001c11080948017004c005800d0052000c00a8abd017a003a00ac0130016003404b80290176000c2ea8ac0801b002c0098029000602ec003400b802600340018037002a019c0358019186e01c40058027003600845df848703ba0384641800901da310426980231861006e001806700e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19533 : (runProg 6 (evenMask 217) (s19533,get4 s19533 0) p19533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h68 h72 h80 h84 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5303 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1413,Z6540,Z1413,Z1413⟩,(R u109 Z2409 109),Z3575⟩,⟨⟨Z472,Z5632,Z472,Z472⟩,⟨(R u29 Z1568 29),Z7003,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2579 49),Z3878⟩,⟨⟨(R u16 Z796 16),Z6064,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1924,Z7521,Z1924,Z1924⟩,(R u124 Z2984 124),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨Z1153,Z6362,Z1153,Z1153⟩,⟨Z2235,Z7689,Z2235,Z2235⟩,Z3258,(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5460 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6586,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R (R Z2486 u80 80) u108 108),Z3639⟩,⟨⟨Z550,(R (R Z5703 u56 56) u120 120),Z550,Z550⟩,⟨(R u16 Z1625 16),Z7129,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R (R Z2649 u56 56) u60 60),(R Z4080 u76 76)⟩,⟨⟨Z953,Z6120,Z953,Z953⟩,⟨Z1963,Z7563,Z1963,Z1963⟩,(R u124 Z3030 124),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z1203,Z6410,Z1203,Z1203⟩,⟨(R (R u44 Z2268 44) u60 60),Z7736,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,(R u124 Z3309 124),(R Z5036 u76 76)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z5527,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1497 93),Z6656,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2514 113),Z3739⟩,⟨⟨Z618,(R (R Z5749 u56 56) u120 120),Z618,Z618⟩,⟨Z1712,Z7257,Z1712,Z1712⟩,Z2754,Z4170⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z6180,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u39 Z2032 39),Z7606,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3093 124),(R Z4926 u76 76)⟩,⟨⟨Z1311,Z6451,Z1311,Z1311⟩,⟨(R u109 Z2324 109),Z7811,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452,Z5091⟩⟩,⟨⟨⟨(R u72 Z383 72),Z5580,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1529 93),Z6708,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2531 49),Z3843⟩,⟨⟨Z724,(R (R Z5859 u56 56) u120 120),Z724,Z724⟩,⟨Z1819,Z7361,Z1819,Z1819⟩,(R Z2835 u120 120),(R Z4330 u100 100)⟩,⟨⟨Z1102,Z6246,Z1102,Z1102⟩,⟨Z2182,Z7649,Z2182,Z2182⟩,Z3181,(R Z4970 u76 76)⟩,⟨⟨Z1364,Z6486,Z1364,Z1364⟩,(R u109 Z2360 109),Z3506,(R (R Z5189 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5427 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1425,Z6552,Z1425,Z1425⟩,(R u109 Z2421 109),Z3585⟩,⟨⟨Z492,(R (R Z5648 u56 56) u120 120),Z492,Z492⟩,⟨(R u93 Z1582 93),Z7033,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2591 49),Z3882⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6078,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,Z7531,Z1940,Z1940⟩,Z2991,Z4518⟩,⟨⟨Z1167,Z6370,Z1167,Z1167⟩,⟨(R u44 Z2243 44),Z7696,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3264,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5472 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1484 93),Z6598,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2493 49),Z3649⟩,⟨⟨(R (R Z560 u67 67) u76 76),(R Z5716 u100 100),(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨(R Z1653 u80 80),Z7144,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4104 u76 76)⟩,⟨⟨(R Z960 u20 20),Z6132,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1972,Z7577,Z1972,Z1972⟩,(R u124 Z3034 124),(R Z4906 u76 76)⟩,⟨⟨(R u84 Z1232 84),Z6420,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2312 45),Z7744,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3328,(R (R (R Z5043 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5537,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1501 29),Z6668,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2518 113),Z3765⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5779 u56 56) u100 100) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,Z7271,Z1736,Z1736⟩,(R Z2781 u120 120),Z4196⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z6192,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u45 Z2084 45),Z7633,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R Z3104 u108 108) 124),(R Z4936 u76 76)⟩,⟨⟨Z1322,Z6458,Z1322,Z1322⟩,⟨(R u45 Z2331 45),Z7845,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3465,(R (R Z5123 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z5597,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u93 Z1533 93),Z6950,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2551 113),Z3854⟩,⟨⟨(R Z772 u80 80),Z5902,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1824,Z7396,Z1824,Z1824⟩,(R Z2839 u103 103),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z1114,Z6260,Z1114,Z1114⟩,⟨(R Z2186 u108 108),Z7654,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3207,(R Z4977 u76 76)⟩,⟨⟨Z1375,Z6496,Z1375,Z1375⟩,(R u109 Z2364 109),Z3533,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5436,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1440,Z6564,Z1440,Z1440⟩,(R u44 (R u16 Z2454 16) 44),Z3596⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z5666 u100 100),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1592 93),Z7064,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨(R Z905 u20 20),Z6086,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1947,Z7538,Z1947,Z1947⟩,Z3017,Z4546⟩,⟨⟨Z1190,Z6384,Z1190,Z1190⟩,⟨(R u44 Z2251 44),Z7704,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3280,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5490 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1488 93),Z6610,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2505 49),Z3680⟩,⟨⟨Z568,Z5733,Z568,Z568⟩,⟨(R Z1657 u80 80),Z7233,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2708 113),Z4130⟩,⟨⟨Z980,Z6148,Z980,Z980⟩,⟨(R u39 Z1984 39),Z7587,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3079 124),(R (R Z4911 u76 76) u100 100)⟩,⟨⟨(R u72 Z1241 72),Z6432,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2316 109),Z7767,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3343,(R (R (R Z5052 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R (R Z5547 u56 56) u100 100) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1505 29),Z6680,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2523 49),Z3794⟩,⟨⟨(R u16 Z682 16),Z5809,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1762 u66 66) u100 100),Z7320,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2785,Z4212⟩,⟨⟨(R u93 Z1070 93),Z6216,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2136,Z7640,Z2136,Z2136⟩,(R u109 (R u93 Z3141 93) 109),(R Z4959 u76 76)⟩,⟨⟨Z1329,Z6470,Z1329,Z1329⟩,(R u45 Z2335 45),Z3493,(R (R Z5144 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5603,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1554 29),Z6972,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨(R u16 Z780 16),Z6046,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u44 Z1832 44),Z7502,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2933 113),(R Z4384 u100 100)⟩,⟨⟨Z1142,Z6284,Z1142,Z1142⟩,⟨(R u44 Z2192 44),Z7658,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3216,(R Z4985 u76 76)⟩,⟨⟨Z1386,Z6516,Z1386,Z1386⟩,(R u45 Z2385 45),Z3545,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5450 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u124 Z1446 124),Z6578,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R Z2482 u108 108),Z3619⟩,⟨⟨Z518,(R (R Z5676 u56 56) u120 120),Z518,Z518⟩,⟨Z1606,Z7118,Z1606,Z1606⟩,(R u113 Z2615 113),(R Z4056 u76 76)⟩,⟨⟨(R u84 Z922 84),Z6100,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1956,Z7543,Z1956,Z1956⟩,(R Z3024 u60 60),(R (R (R Z4576 u56 56) u100 100) u120 120)⟩,⟨⟨Z1198,Z6400,Z1198,Z1198⟩,⟨(R (R u44 Z2263 44) u60 60),Z7729,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,(R u124 Z3297 124),(R Z5023 u76 76)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5505 u56 56) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1493 93),Z6624,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2510 113),Z3729⟩,⟨⟨(R u16 Z577 16),(R (R Z5743 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7247,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2720 113),Z4148⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z6156,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u39 Z2001 39),Z7596,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3085 124),(R (R (R Z4917 u56 56) u76 76) u120 120)⟩,⟨⟨(R u93 Z1281 93),Z6444,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2320 109),Z7786,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3382,Z5062⟩⟩,⟨⟨⟨Z340,(R (R Z5568 u56 56) u120 120),Z340,Z340⟩,⟨(R u29 Z1509 29),Z6692,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2527 49),Z3811⟩,⟨⟨(R Z719 u80 80),(R (R Z5843 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1789,Z7349,Z1789,Z1789⟩,(R u39 Z2807 39),Z4314⟩,⟨⟨(R u93 Z1083 93),Z6232,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2152 44),Z7644,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3158,(R Z4965 u76 76)⟩,⟨⟨Z1356,Z6478,Z1356,Z1356⟩,(R u109 Z2356 109),Z3500,(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),Z6987,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2575,Z3874⟩,⟨⟨(R u16 Z787 16),Z6054,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u109 Z1905 109),Z7512,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z2973 124),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z1147,Z6352,Z1147,Z1147⟩,⟨Z2209,Z7678,Z2209,Z2209⟩,Z3237,(R Z4991 u76 76)⟩,⟨⟨Z1407,Z6532,Z1407,Z1407⟩,(R u45 Z2395 45),Z3566,(R (R (R Z5273 u56 56) u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5308 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1414,Z6546,Z1414,Z1414⟩,(R u109 Z2411 109),Z3577⟩,⟨⟨Z475,(R (R Z5634 u56 56) u120 120),Z475,Z475⟩,⟨(R u29 Z1569 29),Z7004,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2588 49),Z3879⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6066,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1931,Z7522,Z1931,Z1931⟩,(R u124 Z2985 124),Z4470⟩,⟨⟨Z1154,Z6364,Z1154,Z1154⟩,⟨(R Z2236 u108 108),Z7691,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3260,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5464 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6588,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R (R Z2487 u80 80) u108 108),Z3641⟩,⟨⟨Z551,(R (R Z5704 u56 56) u120 120),Z551,Z551⟩,⟨(R u16 Z1626 16),Z7131,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4082 u76 76) u100 100)⟩,⟨⟨(R Z957 u20 20),Z6122,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1967,Z7567,Z1967,Z1967⟩,(R u124 Z3031 124),(R (R Z4714 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z6412,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2299 45),Z7740,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3314 u120 120),(R (R (R Z5038 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z281,(R (R Z5528 u56 56) u120 120),Z281,Z281⟩,⟨(R u93 Z1498 93),Z6658,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2515 113),Z3741⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,Z7259,Z1723,Z1723⟩,(R Z2757 u56 56),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z6184,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u39 Z2035 39),Z7611,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3096 124),(R Z4932 u76 76)⟩,⟨⟨Z1316,Z6452,Z1316,Z1316⟩,⟨(R u109 Z2325 109),Z7814,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456,(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),(R (R Z5582 u56 56) u120 120),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u93 Z1530 93),Z6712,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2532 49),Z3847⟩,⟨⟨Z750,(R (R Z5864 u56 56) u120 120),Z750,Z750⟩,⟨(R u44 Z1820 44),Z7369,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2836 u103 103) u120 120),(R Z4332 u100 100)⟩,⟨⟨Z1107,Z6248,Z1107,Z1107⟩,⟨(R Z2183 u108 108),Z7650,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3182,(R Z4972 u76 76)⟩,⟨⟨Z1368,Z6488,Z1368,Z1368⟩,(R u109 Z2361 109),Z3527,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5429,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6554,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2424 109),Z3589⟩,⟨⟨Z504,(R (R Z5649 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1583 93),Z7035,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2602 113),Z3883⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6080,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z7533,Z1943,Z1943⟩,Z2997,Z4534⟩,⟨⟨Z1170,Z6372,Z1170,Z1170⟩,⟨(R u44 Z2244 44),Z7697,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3267,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5476,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1485 93),Z6600,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2494 49),Z3672⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z5720,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨Z1654,Z7158,Z1654,Z1654⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z4106 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z967 84),Z6134,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1974,Z7578,Z1974,Z1974⟩,(R u124 Z3035 124),(R Z4907 u76 76)⟩,⟨⟨(R u84 (R u72 Z1233 72) 84),Z6426,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u109 Z2313 109),Z7747,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3335,(R Z5045 u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z5538 u56 56) u120 120),Z293,Z293⟩,⟨(R u29 Z1502 29),Z6672,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2519 113),Z3767⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5784 u56 56) u100 100) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1759 u100 100),Z7312,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2782 u120 120),Z4200⟩,⟨⟨(R u84 Z1037 84),Z6196,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z2110 109),Z7634,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3105,(R Z4952 u76 76)⟩,⟨⟨Z1323,Z6460,Z1323,Z1323⟩,⟨(R u45 Z2332 45),Z7847,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3488,(R (R Z5134 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z395 72),(R Z5598 u100 100),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u93 Z1534 93),Z6951,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2553 113),Z3855⟩,⟨⟨(R Z773 u80 80),Z5935,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u44 Z1826 44),Z7493,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u49 Z2895 49),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z1117,Z6272,Z1117,Z1117⟩,⟨(R Z2188 u108 108),Z7655,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3208,(R Z4978 u76 76)⟩,⟨⟨Z1380,Z6500,Z1380,Z1380⟩,(R u109 Z2365 109),Z3536,(R (R Z5243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5439 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1441 84),Z6568,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u16 Z2455 16),Z3613⟩,⟨⟨(R Z510 u66 66),(R (R (R Z5668 u56 56) u100 100) u120 120),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u93 Z1593 93),Z7087,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2612 113),(R Z4050 u76 76)⟩,⟨⟨(R Z906 u20 20),Z6088,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1948,Z7540,Z1948,Z1948⟩,Z3018,(R Z4554 u100 100)⟩,⟨⟨Z1195,Z6388,Z1195,Z1195⟩,⟨(R u44 Z2255 44),Z7706,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u124 Z3291 124),(R Z5011 u76 76)⟩⟩,⟨⟨⟨Z244,(R (R Z5495 u56 56) u120 120),Z244,Z244⟩,⟨(R u93 Z1490 93),Z6612,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2506 113),Z3682⟩,⟨⟨(R u16 Z571 16),(R (R Z5734 u56 56) u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1658 u80 80),Z7238,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2713 113),Z4132⟩,⟨⟨(R Z988 u67 67),Z6150,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u39 Z1987 39),Z7588,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3080 124),(R Z4912 u76 76)⟩,⟨⟨(R u84 (R u72 Z1244 72) 84),Z6434,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u109 Z2317 109),Z7770,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373,(R (R (R Z5053 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u72 Z328 72),Z5554,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1506 29),Z6685,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2524 49),Z3797⟩,⟨⟨Z696,(R (R Z5813 u56 56) u120 120),Z696,Z696⟩,⟨(R Z1763 u66 66),Z7328,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R Z2786 u120 120),Z4220⟩,⟨⟨(R u93 Z1076 93),Z6220,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2146,Z7641,Z2146,Z2146⟩,(R u109 (R u93 Z3147 93) 109),(R Z4960 u76 76)⟩,⟨⟨Z1330,Z6472,Z1330,Z1330⟩,(R u45 Z2337 45),Z3495,(R (R (R Z5153 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z5604 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1555 29),Z6973,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2557 113),Z3866⟩,⟨⟨(R u16 Z781 16),Z6048,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u44 Z1835 44),Z7503,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2946,Z4388⟩,⟨⟨Z1143,Z6288,Z1143,Z1143⟩,⟨(R u44 Z2197 44),Z7659,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3233,(R (R (R Z4987 u56 56) u76 76) u120 120)⟩,⟨⟨Z1396,Z6520,Z1396,Z1396⟩,(R u45 Z2386 45),Z3546,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5454 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6580,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R (R Z2483 u80 80) u108 108),Z3620⟩,⟨⟨Z522,(R (R Z5689 u56 56) u120 120),Z522,Z522⟩,⟨Z1617,Z7123,Z1617,Z1617⟩,(R u113 Z2616 113),(R Z4062 u76 76)⟩,⟨⟨(R u84 Z924 84),Z6114,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1957,Z7544,Z1957,Z1957⟩,(R u124 Z3026 124),(R (R Z4606 u56 56) u120 120)⟩,⟨⟨Z1199,Z6402,Z1199,Z1199⟩,⟨(R (R u44 Z2265 44) u60 60),Z7731,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3300,(R (R (R Z5025 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5517 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1494 93),Z6626,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2511 113),Z3732⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z5745,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7248,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2731,(R Z4150 u100 100)⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z6164,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u39 Z2003 39),Z7597,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3087 124),(R Z4919 u76 76)⟩,⟨⟨(R u93 Z1286 93),Z6448,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2321 109),Z7790,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3385,Z5067⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),(R (R Z5573 u56 56) u120 120),(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u29 Z1510 29),Z6696,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2528 49),Z3813⟩,⟨⟨(R Z720 u80 80),(R (R Z5849 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z7352,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z2828,Z4315⟩,⟨⟨(R u93 Z1088 93),Z6238,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2156,Z7646,Z2156,Z2156⟩,Z3169,(R Z4966 u76 76)⟩,⟨⟨Z1357,Z6480,Z1357,Z1357⟩,(R u109 Z2357 109),Z3501,(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨Z455,(R Z5615 u100 100),Z455,Z455⟩,⟨(R u29 Z1565 29),Z6991,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2576 49),Z3875⟩,⟨⟨(R u16 Z789 16),Z6056,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u109 Z1906 109),Z7513,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2975 124),Z4422⟩,⟨⟨Z1148,Z6354,Z1148,Z1148⟩,⟨Z2230,Z7681,Z2230,Z2230⟩,Z3242,(R Z4993 u76 76)⟩,⟨⟨Z1408,Z6534,Z1408,Z1408⟩,(R u45 (R u39 Z2396 39) 45),Z3568,(R (R Z5281 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5309 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1416,Z6548,Z1416,Z1416⟩,(R u109 Z2412 109),Z3581⟩,⟨⟨Z478,(R (R Z5639 u56 56) u120 120),Z478,Z478⟩,⟨(R u93 Z1580 93),Z7008,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2589 49),Z3880⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6068,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1936,Z7523,Z1936,Z1936⟩,(R u124 Z2986 124),(R Z4474 u100 100)⟩,⟨⟨Z1155,Z6366,Z1155,Z1155⟩,⟨(R Z2237 u108 108),Z7692,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3261,(R (R Z5002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z5467 u100 100),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u29 Z1477 29),Z6592,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2490 49),Z3642⟩,⟨⟨Z557,(R Z5708 u100 100),Z557,Z557⟩,⟨Z1628,Z7136,Z1628,Z1628⟩,(R (R Z2651 u20 20) u56 56),(R Z4088 u76 76)⟩,⟨⟨(R Z958 u20 20),Z6124,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1969,Z7568,Z1969,Z1969⟩,(R u124 Z3032 124),(R (R Z4718 u56 56) u120 120)⟩,⟨⟨(R u84 Z1228 84),Z6414,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2301 45),Z7742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3318,(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5531,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1499 93),Z6660,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5777 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1733,Z7264,Z1733,Z1733⟩,Z2770,Z4182⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z6186,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u72 Z2071 72),Z7626,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u124 (R Z3102 u108 108) 124),(R (R (R Z4933 u56 56) u76 76) u120 120)⟩,⟨⟨Z1317,Z6454,Z1317,Z1317⟩,⟨(R u109 Z2326 109),Z7816,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458,(R (R Z5111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z5583 u56 56) u120 120),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u93 Z1531 93),Z6909,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2549 113),Z3849⟩,⟨⟨Z768,(R (R Z5865 u56 56) u120 120),Z768,Z768⟩,⟨Z1821,Z7371,Z1821,Z1821⟩,(R (R Z2837 u103 103) u120 120),Z4334⟩,⟨⟨Z1108,Z6252,Z1108,Z1108⟩,⟨(R Z2184 u108 108),Z7651,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3195,(R Z4973 u76 76)⟩,⟨⟨Z1369,Z6492,Z1369,Z1369⟩,(R u109 Z2362 109),Z3528,(R (R Z5218 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6556,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,Z2435,Z3591⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z5657,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1590 93),Z7055,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2603 113),Z3884⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6082,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1945,Z7534,Z1945,Z1945⟩,Z2999,(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z1172,Z6380,Z1172,Z1172⟩,⟨(R u44 Z2246 44),Z7699,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3268,(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5477 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1486 93),Z6606,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2496 49),Z3675⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R (R Z5721 u56 56) u120 120),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R Z1655 u80 80),Z7171,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u124 (R u84 Z2669 84) 124),(R (R (R Z4108 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z969 84),Z6140,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1975,Z7583,Z1975,Z1975⟩,Z3045,(R Z4908 u76 76)⟩,⟨⟨(R u72 Z1235 72),Z6428,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2314 109),Z7754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337,(R Z5046 u76 76)⟩⟩,⟨⟨⟨Z300,(R Z5544 u100 100),Z300,Z300⟩,⟨(R u29 Z1503 29),Z6674,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2521 113),Z3774⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5785 u56 56) u100 100) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1760 u66 66) u100 100),Z7318,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R Z2783 u120 120),Z4206⟩,⟨⟨Z1042,Z6200,Z1042,Z1042⟩,⟨(R u109 Z2116 109),Z7638,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4955 u76 76)⟩,⟨⟨Z1327,Z6462,Z1327,Z1327⟩,(R u45 Z2333 45),Z3489,Z5142⟩⟩,⟨⟨⟨(R u72 (R u68 Z398 68) 72),Z5601,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨(R u93 Z1535 93),Z6958,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2554 113),Z3856⟩,⟨⟨(R Z774 u80 80),Z5938,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u44 Z1829 44),Z7500,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u49 Z2908 49),Z4374⟩,⟨⟨Z1119,Z6276,Z1119,Z1119⟩,⟨Z2189,Z7656,Z2189,Z2189⟩,Z3209,(R Z4980 u76 76)⟩,⟨⟨Z1381,Z6504,Z1381,Z1381⟩,(R u45 Z2383 45),Z3538,(R (R Z5254 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5443,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u124 Z1443 124),Z6570,(R u124 Z1443 124),(R u124 Z1443 124)⟩,Z2469,Z3614⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z5670 u100 100),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1594 93),Z7094,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2613 113),(R Z4052 u76 76)⟩,⟨⟨(R Z907 u20 20),Z6092,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1949,Z7541,Z1949,Z1949⟩,(R Z3022 u60 60),(R Z4556 u100 100)⟩,⟨⟨Z1196,Z6392,Z1196,Z1196⟩,⟨(R u44 Z2257 44),Z7711,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3293,(R (R (R (R Z5017 u56 56) u76 76) u100 100) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5499 u56 56) u120 120),Z247,Z247⟩,⟨(R u93 Z1491 93),Z6616,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2507 113),Z3684⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z5738,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7239,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2714 113),Z4136⟩,⟨⟨(R u84 Z1017 84),Z6152,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u39 Z1996 39),Z7589,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3082 124),(R Z4915 u76 76)⟩,⟨⟨(R u29 Z1255 29),Z6436,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),Z7775,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3375,(R Z5056 u76 76)⟩⟩,⟨⟨⟨(R u72 Z329 72),(R (R Z5555 u56 56) u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1507 29),Z6687,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2525 49),Z3799⟩,⟨⟨Z714,(R (R Z5839 u56 56) u120 120),Z714,Z714⟩,⟨Z1765,Z7331,Z1765,Z1765⟩,Z2787,Z4234⟩,⟨⟨(R u93 Z1077 93),Z6224,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z2150 44),Z7642,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4962 u56 56) u76 76) u120 120)⟩,⟨⟨Z1354,Z6474,Z1354,Z1354⟩,(R u45 Z2338 45),Z3496,(R (R Z5161 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5610 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1556 29),Z6981,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2558 113),Z3868⟩,⟨⟨(R u16 Z783 16),Z6050,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1871,Z7504,Z1871,Z1871⟩,Z2965,Z4404⟩,⟨⟨Z1144,Z6292,Z1144,Z1144⟩,⟨(R u44 Z2198 44),Z7661,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3234,(R Z4989 u76 76)⟩,⟨⟨Z1403,Z6524,Z1403,Z1403⟩,(R u45 (R u39 Z2393 39) 45),Z3563,(R (R Z5264 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5455,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1450 84),Z6582,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R (R Z2484 u80 80) u108 108),Z3632⟩,⟨⟨Z531,(R (R Z5694 u56 56) u120 120),Z531,Z531⟩,⟨(R u16 Z1623 16),Z7127,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2617 113),(R Z4064 u76 76)⟩,⟨⟨(R Z934 u66 66),Z6116,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1960,Z7545,Z1960,Z1960⟩,(R u124 Z3028 124),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨Z1200,Z6404,Z1200,Z1200⟩,⟨(R (R u44 Z2266 44) u60 60),Z7733,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R u124 Z3302 124),(R Z5027 u76 76)⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5521,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1495 93),Z6628,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2512 113),Z3733⟩,⟨⟨(R u44 Z581 44),Z5746,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7249,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2734,Z4156⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z6168,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z2030,Z7599,Z2030,Z2030⟩,(R u124 Z3089 124),(R Z4920 u76 76)⟩,⟨⟨Z1307,Z6449,Z1307,Z1307⟩,⟨(R u109 Z2322 109),Z7795,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422,Z5068⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z5576,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u93 Z1527 93),Z6700,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2529 49),Z3823⟩,⟨⟨(R Z721 u80 80),(R (R Z5853 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7354,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z2831,Z4316⟩,⟨⟨Z1091,Z6240,Z1091,Z1091⟩,⟨Z2171,Z7647,Z2171,Z2171⟩,Z3179,(R Z4967 u76 76)⟩,⟨⟨Z1359,Z6482,Z1359,Z1359⟩,(R u109 Z2358 109),Z3503,(R (R Z5183 u56 56) u120 120)⟩⟩,⟨⟨⟨Z459,(R Z5616 u100 100),Z459,Z459⟩,⟨(R u29 Z1566 29),Z6992,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2577 49),Z3876⟩,⟨⟨(R u16 Z790 16),Z6060,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u109 Z1917 109),Z7514,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z2976 124),(R Z4429 u100 100)⟩,⟨⟨Z1149,Z6356,Z1149,Z1149⟩,⟨Z2233,Z7686,Z2233,Z2233⟩,Z3254,(R Z4996 u76 76)⟩,⟨⟨Z1409,Z6536,Z1409,Z1409⟩,(R u45 (R u39 Z2397 39) 45),Z3570,(R (R Z5294 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z5421 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1419,Z6550,Z1419,Z1419⟩,(R u109 Z2420 109),Z3582⟩,⟨⟨Z491,(R (R Z5643 u56 56) u120 120),Z491,Z491⟩,⟨(R u93 Z1581 93),Z7030,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2590 49),Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6070,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,Z7530,Z1937,Z1937⟩,(R u124 Z2988 124),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨Z1158,Z6368,Z1158,Z1158⟩,⟨(R Z2238 u108 108),Z7694,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3263,(R Z5003 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5469 u56 56) u100 100) u120 120),Z194,Z194⟩,⟨(R u29 Z1483 29),Z6596,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2492 49),Z3647⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R (R (R Z5713 u56 56) u100 100) u120 120),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨Z1650,Z7139,Z1650,Z1650⟩,(R (R Z2652 u20 20) u60 60),(R Z4102 u76 76)⟩,⟨⟨(R Z959 u20 20),Z6130,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1971,Z7569,Z1971,Z1971⟩,(R u124 Z3033 124),(R Z4904 u76 76)⟩,⟨⟨Z1229,Z6416,Z1229,Z1229⟩,⟨(R u45 Z2305 45),Z7743,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3324,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z5532 u100 100),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1500,Z6664,Z1500,Z1500⟩,(R u113 Z2517 113),Z3763⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5778 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1735,Z7266,Z1735,Z1735⟩,Z2780,Z4194⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z6188,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z2083,Z7631,Z2083,Z2083⟩,(R u124 (R Z3103 u108 108) 124),(R Z4935 u76 76)⟩,⟨⟨Z1321,Z6456,Z1321,Z1321⟩,⟨(R u109 Z2328 109),Z7833,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462,Z5121⟩⟩,⟨⟨⟨(R u72 Z389 72),(R Z5588 u100 100),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u93 Z1532 93),Z6948,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2550 113),Z3850⟩,⟨⟨(R Z771 u80 80),(R (R Z5871 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u44 Z1823 44),Z7376,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R Z2838 u103 103) u120 120),Z4336⟩,⟨⟨Z1111,Z6256,Z1111,Z1111⟩,⟨(R Z2185 u108 108),Z7652,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3205,(R (R (R Z4975 u56 56) u76 76) u120 120)⟩,⟨⟨Z1370,Z6494,Z1370,Z1370⟩,(R u109 Z2363 109),Z3531,(R (R Z5231 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z5433 u100 100),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6560,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u44 (R u16 Z2453 16) 44),Z3593⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R (R Z5659 u56 56) u120 120),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1591 93),Z7056,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨Z883,Z6084,Z883,Z883⟩,⟨Z1946,Z7537,Z1946,Z1946⟩,Z3012,(R (R Z4540 u56 56) u120 120)⟩,⟨⟨Z1181,Z6382,Z1181,Z1181⟩,⟨(R u44 Z2249 44),Z7700,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3274,(R (R (R Z5008 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5479,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1487 93),Z6608,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2499 49),Z3677⟩,⟨⟨(R u16 Z566 16),Z5732,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1656 u80 80),Z7207,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2682 49),Z4122⟩,⟨⟨(R u84 Z971 84),Z6146,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u39 Z1983 39),Z7584,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3051,(R Z4910 u76 76)⟩,⟨⟨(R u84 (R u72 Z1239 72) 84),Z6430,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u109 Z2315 109),Z7758,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339,(R (R (R Z5047 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u39 Z320 39),(R Z5545 u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1504 29),Z6676,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2522,Z3793⟩,⟨⟨Z671,(R (R Z5807 u56 56) u120 120),Z671,Z671⟩,⟨(R (R Z1761 u66 66) u100 100),Z7319,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R Z2784 u120 120),Z4210⟩,⟨⟨(R u29 Z1044 29),Z6212,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),Z7639,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4957 u76 76)⟩,⟨⟨Z1328,Z6464,Z1328,Z1328⟩,(R u45 Z2334 45),Z3491,Z5143⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5602,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1536 93),Z6971,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2555 113),Z3857⟩,⟨⟨(R u16 Z778 16),Z6030,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1830,Z7501,Z1830,Z1830⟩,(R u113 Z2921 113),Z4378⟩,⟨⟨Z1137,Z6280,Z1137,Z1137⟩,⟨(R u44 Z2191 44),Z7657,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3211,(R Z4982 u76 76)⟩,⟨⟨Z1383,Z6512,Z1383,Z1383⟩,(R u45 (R u39 Z2384 39) 45),Z3540,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5444 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1444 84),Z6572,(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2475,Z3615⟩,⟨⟨Z512,(R Z5671 u100 100),Z512,Z512⟩,⟨(R u93 Z1595 93),Z7117,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2614 113),(R Z4054 u76 76)⟩,⟨⟨(R u84 Z920 84),Z6096,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1950,Z7542,Z1950,Z1950⟩,(R Z3023 u60 60),(R Z4564 u100 100)⟩,⟨⟨Z1197,Z6396,Z1197,Z1197⟩,⟨(R u44 Z2260 44),Z7726,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u124 Z3296 124),(R Z5022 u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5504 u56 56) u120 120),Z267,Z267⟩,⟨(R u93 Z1492 93),Z6620,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2509 113),Z3725⟩,⟨⟨(R u44 Z575 44),(R (R Z5739 u56 56) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2719 113),Z4146⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z6154,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u39 Z1998 39),Z7591,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3083 124),(R Z4916 u76 76)⟩,⟨⟨(R u29 Z1267 29),Z6440,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2319 109),Z7782,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3378,Z5060⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5558,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1508 29),Z6688,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2526 49),Z3800⟩,⟨⟨(R Z718 u80 80),Z5841,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u39 Z1770 39),Z7339,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u39 Z2801 39),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u93 Z1082 93),Z6228,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z2151 44),Z7643,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4964 u76 76)⟩,⟨⟨Z1355,Z6476,Z1355,Z1355⟩,(R u45 Z2339 45),Z3498,Z5172⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5611 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1557 29),Z6982,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2574,Z3873⟩,⟨⟨(R u16 Z784 16),Z6052,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7511,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2970 u60 60),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z1145,Z6350,Z1145,Z1145⟩,⟨(R u44 Z2199 44),Z7666,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3235,(R Z4990 u76 76)⟩,⟨⟨Z1406,Z6528,Z1406,Z1406⟩,(R u45 Z2394 45),Z3564,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5459,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u124 Z1452 124),Z6584,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R Z2485 u80 80),Z3633⟩,⟨⟨Z536,(R (R Z5698 u56 56) u120 120),Z536,Z536⟩,⟨Z1624,Z7128,Z1624,Z1624⟩,Z2628,(R Z4078 u76 76)⟩,⟨⟨Z936,Z6118,Z936,Z936⟩,⟨Z1962,Z7560,Z1962,Z1962⟩,(R u124 Z3029 124),(R (R Z4694 u56 56) u120 120)⟩,⟨⟨Z1201,Z6408,Z1201,Z1201⟩,⟨(R (R u44 Z2267 44) u60 60),Z7735,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R u124 Z3303 124),(R Z5028 u76 76)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z5522 u100 100),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1496 93),Z6654,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2513 113),Z3735⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z5748 u56 56) u120 120),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7251,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2743,Z4162⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z6178,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u39 Z2031 39),Z7604,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3091 124),(R Z4924 u76 76)⟩,⟨⟨Z1309,Z6450,Z1309,Z1309⟩,⟨(R u109 Z2323 109),Z7806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3427,(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z382 72),(R (R Z5577 u56 56) u120 120),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1528 93),Z6704,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2530 49),Z3830⟩,⟨⟨Z722,(R (R Z5858 u56 56) u120 120),Z722,Z722⟩,⟨(R (R Z1817 u67 67) u103 103),Z7356,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R Z2834 u103 103) u120 120),Z4326⟩,⟨⟨Z1095,Z6244,Z1095,Z1095⟩,⟨Z2180,Z7648,Z2180,Z2180⟩,Z3180,(R Z4968 u76 76)⟩,⟨⟨Z1360,Z6484,Z1360,Z1360⟩,(R u109 Z2359 109),Z3505,(R (R Z5188 u56 56) u120 120)⟩⟩,⟨⟨⟨Z471,(R (R Z5621 u56 56) u120 120),Z471,Z471⟩,⟨(R u29 Z1567 29),Z6995,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2578 49),Z3877⟩,⟨⟨(R u16 Z793 16),Z6062,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1920 u103 103),Z7517,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z2983 124),Z4442⟩,⟨⟨Z1152,Z6360,Z1152,Z1152⟩,⟨Z2234,Z7688,Z2234,Z2234⟩,Z3255,(R (R (R Z4998 u56 56) u76 76) u120 120)⟩,⟨⟨Z1412,Z6538,Z1412,Z1412⟩,(R u45 Z2398 45),Z3574,(R (R Z5299 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19533 ok19533)
