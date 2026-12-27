import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s21028 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087801408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 117661435084876) (lf 3288653861) (lf 3288653861)) (node (lf 59928551661581) (lf 1044953870872936470) (lf 59928551661581) (lf 59928551661581)) (lf 139104664461525)) (node (node (lf 11476770955) (lf 117657408552976) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 138003205947404) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415315) (lf 794689)) (node (node (lf 97316510998665) (lf 9371954882630858309662) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802102669463) (lf 891809493645049904) (lf 135802102669463) (lf 135802102669463)) (lf 9298167940976408625308) (lf 3375425)) (node (node (lf 10478164980977407000588) (lf 8265042163909842763828) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325167) (lf 972855593964519432) (lf 17114325167) (lf 17114325167)) (lf 15638257831) (lf 900827137522073616))) (node (node (node (lf 1089541) (lf 14227767363) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 9372081019704308629600) (lf 15772016811) (lf 15772016811)) (node (lf 1958111) (lf 118759605190694) (lf 1958111) (lf 1958111)) (lf 140204310421687)) (node (node (lf 95117487743109) (lf 8264961085922410414108) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 118757658886164) (lf 106114751783085) (lf 106114751783085)) (lf 123709622509769) (lf 3408145)) (node (node (lf 1946329107) (lf 7822320301741961707564) (lf 1946329107) (lf 1946329107)) (node (lf 516157) (lf 16846094520) (lf 516157) (lf 516157)) (lf 17114587295) (lf 3539273)) (node (node (lf 10671595665) (lf 7822338321638029361206) (lf 10671595665) (lf 10671595665)) (node (lf 1613893) (lf 7231916385199915925512) (lf 1613893) (lf 1613893)) (lf 7315742795) (lf 1008892084880957468))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 1130500272620437512) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309199059) (lf 1044953874094161990) (lf 16309199059) (lf 16309199059)) (lf 1040507)) (node (node (lf 9961448974183116652550) (lf 9298167905236374257692) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 792723704772952100) (lf 64324987297813) (lf 64324987297813)) (lf 2056413) (lf 3408159)) (node (node (lf 954862087519248516) (lf 138550008840236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1400987) (lf 1130538759554515012) (lf 1400987) (lf 1400987)) (lf 1925315) (lf 3391835)) (node (node (lf 303139) (lf 9371846814931498893376) (lf 303139) (lf 303139)) (node (lf 14430036103) (lf 6494001588452941152268) (lf 14430036103) (lf 14430036103)) (lf 1135037413930598604) (lf 783720904101576748))) (node (node (node (lf 13356032135) (lf 94567664025616) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 1130537656016338952) (lf 61026184060943) (lf 61026184060943)) (lf 121510599237781) (lf 2089087)) (node (node (lf 9346855575561) (lf 8265006123018195828766) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098977826827436180) (lf 101166211096614) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510321693) (lf 3506477)) (node (node (lf 963870385950048390) (lf 116559910174766) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 1062977065811017832) (lf 4362592303) (lf 4362592303)) (lf 15906676933) (lf 3342701)) (node (node (lf 1026919682631049378) (lf 112163608428616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638012101) (lf 828752501322055700) (lf 15638012101) (lf 15638012101)) (lf 7986913395) (lf 1008905279020490804)))) (node (node (node (node (lf 1335429) (lf 1008916274136809539) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 139651667968076) (lf 7046832167) (lf 7046832167)) (node (lf 12249124504285601103884) (lf 828759099465662500) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1135041812513980628)) (node (node (lf 24740957888523) (lf 86871887822876) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 1130533258238197772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 135804116164807) (lf 3219847)) (node (node (lf 11879456909) (lf 6715398563727063498796) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 1130531061630828592) (lf 135801968320663) (lf 135801968320663)) (lf 6510338079) (lf 3547567)) (node (node (lf 14832345237) (lf 7822338320538517733428) (lf 14832345237) (lf 14832345237)) (node (lf 12953575609) (lf 828744803935240200) (lf 12953575609) (lf 12953575609)) (lf 16577781959) (lf 10939924496))) (node (node (node (lf 4630683653) (lf 1144030862041055299) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 1130480481410842632) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843405) (lf 1044936280431722544) (lf 1843405) (lf 1843405)) (lf 140204310192311)) (node (node (lf 95118293049477) (lf 7527172387765978988572) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 1062934734143586324) (lf 97318457409680) (lf 97318457409680)) (lf 778333) (lf 3358995)) (node (node (lf 5704687637) (lf 9371846803936382615596) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 138004548485228) (lf 516147) (lf 516147)) (lf 843811) (lf 3457357)) (node (node (lf 15100797073) (lf 116560447045686) (lf 15100797073) (lf 15100797073)) (node (lf 97926681115943859833552900) (lf 9076590792574226530312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943787) (lf 1134996726765027356))) (node (node (node (lf 4764852231) (lf 17046683715) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 1130511267736879112) (lf 130304007577741) (lf 130304007577741)) (lf 1744981) (lf 2089211)) (node (node (lf 96217938927759) (lf 7379472335485979164702) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950764670996) (lf 891802896575283236) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 2056415) (lf 3522847)) (node (node (lf 5838921751) (lf 7527091332868290822190) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 1130531063107223622) (lf 4362575925) (lf 4362575925)) (lf 8929278100447367282850) (lf 3318163)) (node (node (lf 1400995) (lf 116561118134336) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1062968268711362572) (lf 57729259987013) (lf 57729259987013)) (lf 1135037413527748780) (lf 918841537910636588))) (node (node (node (lf 139273) (lf 7379517363785671557136) (lf 139273) (lf 139273)) (node (lf 91277957943850287122169894) (lf 666609718919331852) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 134705007206597) (lf 1148555360443547838)) (node (node (lf 10035244958226898321416) (lf 7896107270340352737310) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11437260579116744491030) (lf 118758397141030) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8389369933) (lf 3375413)) (node (node (lf 18790662152) (lf 9298167915131978907694) (lf 18790662152) (lf 18790662152)) (node (lf 8523341879) (lf 1130537662458789992) (lf 8523341879) (lf 8523341879)) (lf 15369543845) (lf 3252619)) (node (node (lf 1368103) (lf 9298113886230101524552) (lf 1368103) (lf 1368103)) (node (lf 14564270217) (lf 1044936278552674324) (lf 14564270217) (lf 14564270217)) (lf 16577880275) (lf 864791188510081078)))) (node (node (node (node (lf 1335431) (lf 954875276826345507) (lf 1335431) (lf 1335431)) (node (lf 7046733833) (lf 9371954912317672259668) (lf 7046733833) (lf 7046733833)) (node (lf 15906480269) (lf 118759605174308) (lf 15906480269) (lf 15906480269)) (lf 1135041811574325428)) (node (node (lf 42334217805837) (lf 8264916049926136627228) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 118757658837006) (lf 3288719405) (lf 3288719405)) (lf 9076798002144061571270) (lf 3449251)) (node (node (lf 1450129) (lf 7822230229749414133804) (lf 1450129) (lf 1450129)) (node (lf 9076626847213796245654) (lf 1098975076504469552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321431) (lf 3293509)) (node (node (lf 10551816850382935736334) (lf 117659824472116) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 828752500516749320) (lf 565315) (lf 565315)) (lf 860233) (lf 1134986279256612880))) (node (node (node (lf 13221568645) (lf 1144031961552699459) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 1130484879457419272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1843345) (lf 8560181059691454447664) (lf 1843345) (lf 1843345)) (lf 1144050111280234678)) (node (node (lf 7526974222789667537028) (lf 8265060165114212745244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 792718756635082774) (lf 3691421747) (lf 3691421747)) (lf 778315) (lf 3473689)) (node (node (lf 117108525670547) (lf 112161729380396) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558540946620442) (lf 138005219573878) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990885) (lf 3490133)) (node (node (lf 15101075613) (lf 123157516910646) (lf 15101075613) (lf 15101075613)) (node (lf 8412670172895966150788) (lf 1107986672530669576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13429720636300764741676) (lf 774708756708950046))) (node (node (node (lf 10134560903) (lf 6420169578360718196752) (lf 10134560903) (lf 10134560903)) (node (lf 1062946280693907596) (lf 138003205914632) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12544308438262509879316) (lf 8389566573)) (node (node (lf 10671480971) (lf 8264925058224903012382) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 1130531060825522212) (lf 134702322573461) (lf 134702322573461)) (lf 1728667) (lf 3326245)) (node (node (lf 118209782145171) (lf 7527136368864564609070) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 1130538759688732742) (lf 4094074925) (lf 4094074925)) (lf 7315693637) (lf 3473761)) (node (node (lf 29140078338053) (lf 123158187999296) (lf 29140078338053) (lf 29140078338053)) (node (lf 1477220814650114056) (lf 6494001589552452780046) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 140203773485231) (lf 1144008874291871788))) (node (node (node (lf 79174032212100) (lf 7822320286348798918672) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318524510375) (lf 747682759690207244) (lf 97318524510375) (lf 97318524510375)) (lf 8117540287063797563540) (lf 8523849825)) (node (node (lf 1225005488064790536) (lf 112160789856286) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 11437512784544503480342) (lf 1062940781927301158) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16980386013) (lf 3359031)) (node (node (lf 253979) (lf 100067638165556) (lf 253979) (lf 253979)) (node (lf 12953575607) (lf 1130538762373087342) (lf 12953575607) (lf 12953575607)) (lf 7047274535) (lf 3219847)) (node (node (lf 100617059360903) (lf 9298122893429356281928) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328511995280900106) (lf 9076536757075279380502) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2007157) (lf 918839882200670272)))) (node (node (node (node (lf 1597579) (lf 13691805772) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 138552827412566) (lf 11745468587) (lf 11745468587)) (node (lf 1663119) (lf 972874287675736102) (lf 1663119) (lf 1663119)) (lf 7986667575)) (node (node (lf 112709673787531) (lf 95667980976156) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719377) (lf 792718756500865044) (lf 3288719377) (lf 3288719377)) (lf 9076798002144061472918) (lf 3244301)) (node (node (lf 12013723795) (lf 9371765739143089799212) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 107764488822852) (lf 105565532897460) (lf 105565532897460)) (lf 17114587351) (lf 3293511)) (node (node (lf 10671546511) (lf 8265006136212335362102) (lf 10671546511) (lf 10671546511)) (node (lf 1614019) (lf 828753600028393480) (lf 1614019) (lf 1614019)) (lf 128108541542600) (lf 864776894858919964))) (node (node (node (lf 11074183301) (lf 1135030262339436640) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1130493675550572552) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 972886384317087812) (lf 1728595) (lf 1728595)) (lf 7986913385)) (node (node (lf 1171471) (lf 8265096193911231774748) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 1130531059885998102) (lf 12282388627) (lf 12282388627)) (lf 104576584825608356753915930) (lf 3440925)) (node (node (lf 810733704834072708) (lf 117659287601196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 138003206406212) (lf 2056383) (lf 2056383)) (lf 1990887) (lf 3424599)) (node (node (lf 123158188507292) (lf 139650191573046) (lf 123158188507292) (lf 123158188507292)) (node (lf 12027736550504384708614) (lf 972855594232954892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104127590605) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 1130533257969762312) (lf 26941189349415) (lf 26941189349415)) (lf 119311307530389) (lf 139105000128748)) (node (node (lf 11745222791) (lf 7379517371482252951582) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 1107975678689460260) (lf 134702322458773) (lf 134702322458773)) (lf 1810525) (lf 3375405)) (node (node (lf 118209782145159) (lf 7527172397661583638574) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 138004548747372) (lf 8389107757) (lf 8389107757)) (lf 16443580645) (lf 3309923)) (node (node (lf 125906229502117) (lf 139650862661696) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 8560081961807954444302) (lf 13490512009) (lf 13490512009)) (lf 16040911023) (lf 11678277678))) (node (node (node (lf 109960827576454) (lf 9371846788543219826704) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318524477583) (lf 138001058463756) (lf 97318524477583) (lf 97318524477583)) (lf 65426780905495) (lf 8523620417)) (node (node (lf 9731956873) (lf 117658348077086) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091751) (lf 1130538757541249062) (lf 105015777091751) (lf 105015777091751)) (lf 14832803997) (lf 3359035)) (node (node (lf 1269907) (lf 105565196386356) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 8559919828922833928200) (lf 12819292335) (lf 12819292335)) (lf 6912794663) (lf 3383707)) (node (node (lf 1035927981531652258) (lf 139651399532616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1925323) (lf 828759098526138390) (lf 1925323) (lf 1925323)) (lf 68727329169461) (lf 1008911876090257472))))) (node (node (node (node (node (lf 1106053) (lf 1135012667535679552) (lf 1106053) (lf 1106053)) (node (lf 2617548809) (lf 123158993305676) (lf 2617548809) (lf 2617548809)) (node (lf 12249052438445024641036) (lf 6494001601647080685604) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 139104664461493)) (node (node (lf 11476787339) (lf 123154966773776) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 1044920335097200652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804250415303) (lf 3162371)) (node (node (lf 9731940489) (lf 138549069316126) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 1130512369932877872) (lf 100617327796375) (lf 100617327796375)) (lf 1826911) (lf 3408193)) (node (node (lf 10478164998020038606868) (lf 109963242962996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325151) (lf 8559928836122088685576) (lf 17114325151) (lf 17114325151)) (lf 16577847527) (lf 918813493921603600))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 139654889193596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1958031) (lf 1044936279760633894) (lf 1958031) (lf 1958031)) (lf 135805995245751)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524526737) (lf 138003206012948) (lf 97318524526737) (lf 97318524526737)) (lf 1008925627905638600) (lf 3457297)) (node (node (lf 29139004465171) (lf 7896107278036934131756) (lf 29139004465171) (lf 29139004465171)) (node (lf 499763) (lf 127555698122856) (lf 499763) (lf 499763)) (lf 1843297) (lf 3162443)) (node (node (lf 12953313437) (lf 8265060179407863906358) (lf 12953313437) (lf 12953313437)) (node (lf 46734412161093) (lf 7305703361494888349704) (lf 46734412161093) (lf 46734412161093)) (lf 16040960235) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 16912449603) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 101165472743432) (lf 130303739125901) (lf 130303739125901)) (lf 16309215443) (lf 1007731)) (node (node (lf 96216999387275) (lf 9371954881531346681884) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363464594523139899412) (lf 1130500274499485732) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1810587) (lf 3440927)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 118760544624710) (lf 2056363) (lf 2056363)) (lf 1925283) (lf 3440987)) (node (node (lf 319523) (lf 7822338327135587500096) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 972874285930905612) (lf 15503777927) (lf 15503777927)) (lf 1135037413930598572) (lf 878297596391964716))) (node (node (node (lf 7305658333200028598407) (lf 95667175669776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 1107970729612066824) (lf 25841409253391) (lf 25841409253391)) (lf 134704738771141) (lf 8523800687)) (node (node (lf 26939175854093) (lf 105563719991326) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098979476296204436) (lf 138001058676774) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6241820749) (lf 3359023)) (node (node (lf 963870386419851398) (lf 8265105211006091182126) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592287) (lf 1130533264412213352) (lf 4362592287) (lf 4362592287)) (lf 15906676901) (lf 3162479)) (node (node (lf 1026915284114751620) (lf 9298077857433082495048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 828753600833699860) (lf 13490495625) (lf 13490495625)) (lf 16577896691) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 13422362691) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 9372081008709192351820) (lf 7046750217) (lf 7046750217)) (node (lf 15906480331) (lf 972874287541518372) (lf 15906480331) (lf 15906480331)) (lf 1135041812513980596)) (node (node (lf 24740957921293) (lf 6420241642551826022428) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 1098963530625744908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 118211661586583) (lf 3293443)) (node (node (lf 11879456905) (lf 8264925065921484406828) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 1062946279485440048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8523604055) (lf 3178821)) (node (node (lf 14832345229) (lf 112162266251316) (lf 14832345229) (lf 14832345229)) (node (lf 12953575601) (lf 9076473698983914684424) (lf 12953575601) (lf 12953575601)) (lf 16577781927) (lf 9664225296))) (node (node (node (lf 9463472261) (lf 1008923970718318659) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 698136016694919176) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679505) (lf 1107986675215024176) (lf 1679505) (lf 1679505)) (lf 135805189939383)) (node (node (lf 112710479093893) (lf 7822320292945868685340) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 1107970730417373204) (lf 864788446912544912) (lf 864788446912544912)) (lf 761939) (lf 3375385)) (node (node (lf 29139004465157) (lf 7822338316140471222316) (lf 29139004465157) (lf 29139004465157)) (node (lf 516139) (lf 130854233006190) (lf 516139) (lf 516139)) (lf 106994141370981130044981282) (lf 3539277)) (node (node (lf 15101075615) (lf 9371900852629469298742) (lf 15101075615) (lf 15101075615)) (node (lf 7822338331541218279556) (lf 118759604944904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9224444023324234301610) (lf 1134992876326379548))) (node (node (node (lf 4764917767) (lf 17047249022) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 891797947497889800) (lf 130303739076749) (lf 130303739076749)) (lf 64327135043605) (lf 2056435)) (node (node (lf 10671497359) (lf 7527046288075924013086) (lf 10671497359) (lf 10671497359)) (node (lf 101716973740197) (lf 1130512369127571492) (lf 101716973740197) (lf 101716973740197)) (lf 1826971) (lf 3178789)) (node (node (lf 47832447049751) (lf 7896026214343152943150) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 1130533262130511942) (lf 4362575917) (lf 4362575917)) (lf 1876069) (lf 3375457)) (node (node (lf 1466531) (lf 9298113881832055013440) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 6493929531958414721038) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 11544059948))) (node (node (node (lf 4899086345) (lf 100065222246416) (lf 4899086345) (lf 4899086345)) (node (lf 91277957880799342247591950) (lf 1130484879725854732) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 134705007206549) (lf 1148555359906676926)) (node (node (lf 1224988445433233416) (lf 109961766567966) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437512784544503578662) (lf 138003206160422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6241755165) (lf 3391797)) (node (node (lf 18790645768) (lf 9371954891426951331886) (lf 18790645768) (lf 18790645768)) (node (lf 4228243487) (lf 1108013062084804712) (lf 4228243487) (lf 4228243487)) (lf 1892455) (lf 3309943)) (node (node (lf 3691372583) (lf 9371900862525073948744) (lf 3691372583) (lf 3691372583)) (node (lf 15638012041) (lf 7305793440084505690132) (lf 15638012041) (lf 15638012041)) (lf 16577880243) (lf 1008906378532118582)))) (node (node (node (node (lf 1597575) (lf 954875276826345539) (lf 1597575) (lf 1597575)) (node (lf 7046832137) (lf 138552693194836) (lf 7046832137) (lf 7046832137)) (node (lf 130305886822541) (lf 1044936279626416164) (lf 130305886822541) (lf 130305886822541)) (lf 2023543)) (node (node (lf 80999653353768227677749252) (lf 94568469331996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 1044920335231418382) (lf 35737416622125) (lf 35737416622125)) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1130537658700693552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843423) (lf 3162439)) (node (node (lf 10551960965571011592206) (lf 123157382692916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 972867688592605192) (lf 581699) (lf 581699)) (lf 128108541542600) (lf 1144003925214478352))) (node (node (node (lf 10000375941) (lf 15033720928) (lf 10000375941) (lf 10000375941)) (node (lf 90673421184014633310388236) (lf 698140414741495816) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101173961) (lf 1044953872617766960) (lf 15101173961) (lf 15101173961)) (lf 1112522164304265398)) (node (node (lf 7527046280383705464964) (lf 112160655638556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 138001058545686) (lf 12282405043) (lf 12282405043)) (lf 1007711) (lf 3522841)) (node (node (lf 99516339626117) (lf 9298077842039919706156) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 891820488761327684) (lf 1564851) (lf 1564851)) (lf 1876163) (lf 3539285)) (node (node (lf 15101075601) (lf 9298167919530025418806) (lf 15101075601) (lf 15101075601)) (node (lf 1630279) (lf 972885280778911752) (lf 1630279) (lf 1630279)) (lf 139104127639757) (lf 783715955963707422))) (node (node (node (lf 11208302727) (lf 7379400270195359711248) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 1044920334828765192) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12544308434414017740820) (lf 8389501021)) (node (node (lf 11745222795) (lf 95668115193886) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 1062939682415673380) (lf 101716973625493) (lf 101716973625493)) (lf 2056395) (lf 3211559)) (node (node (lf 100615985488007) (lf 8265006131814288850990) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 127557845606504) (lf 4094074909) (lf 4094074909)) (lf 7315693605) (lf 3514795)) (node (node (lf 55528894341157) (lf 9298167925027583557696) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532526851584983048) (lf 828753600431046670) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 16040943791) (lf 864786790463569966))) (node (node (node (lf 900799099506311300) (lf 8265042144118633463824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318524510351) (lf 792718755963994124) (lf 97318524510351) (lf 97318524510351)) (lf 9003002018649834406036) (lf 8523849793)) (node (node (lf 79724190736521) (lf 9371864810638310735902) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 1130533259983028262) (lf 101717107957927) (lf 101717107957927)) (lf 15101304989) (lf 3408183)) (node (node (lf 221203) (lf 9371765743541136310324) (lf 221203) (lf 221203)) (node (lf 12953575599) (lf 1130538762775740532) (lf 12953575599) (lf 12953575599)) (lf 7986864231) (lf 3416479)) (node (node (lf 127005875364007) (lf 123158724870216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679563) (lf 6494001593950499291158) (lf 1679563) (lf 1679563)) (lf 8389566549) (lf 954868679756505152)))) (node (node (node (node (lf 1335443) (lf 1135019264605519939) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 139652339056726) (lf 11611234443) (lf 11611234443)) (node (lf 1827015) (lf 8560081975002093977638) (lf 1827015) (lf 1827015)) (lf 69826975031351)) (node (node (lf 95118293049483) (lf 7379508363183486566428) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622097) (lf 101165472841748) (lf 35737416622097) (lf 35737416622097)) (lf 9076798001593970114710) (lf 3211535)) (node (node (lf 14161207443) (lf 8265006130714777223212) (lf 14161207443) (lf 14161207443)) (node (lf 12416630964) (lf 138001864130628) (lf 12416630964) (lf 12416630964)) (lf 14967038111) (lf 3342663)) (node (node (lf 14966579351) (lf 105565330604086) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 972868788104249352) (lf 1630403) (lf 1630403)) (lf 15638249672) (lf 918820090991370268))) (node (node (node (lf 13221666949) (lf 1135030259721961539) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 747682759421771784) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 8560181070686570725444) (lf 5839167571) (lf 5839167571)) (lf 974953)) (node (node (lf 25839664226315) (lf 116558702215196) (lf 25839664226315) (lf 25839664226315)) (node (lf 16308953267) (lf 1062934734277804054) (lf 16308953267) (lf 16308953267)) (lf 1827037) (lf 3473693)) (node (node (lf 954848892909928580) (lf 123156845821996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 1044942876092203076) (lf 1466539) (lf 1466539)) (lf 1892547) (lf 3473751)) (node (node (lf 1008911880251736208) (lf 8265042170506912530496) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14430052551) (lf 6493920523659648335884) (lf 14430052551) (lf 14430052551)) (lf 139104127590573) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 6420241635954756255760) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 1071941932593037320) (lf 26941189349391) (lf 26941189349391)) (lf 134704470319301) (lf 139105000128732)) (node (node (lf 11745353871) (lf 7527091324072197799966) (lf 11745353871) (lf 11745353871)) (node (lf 828761849185206420) (lf 1130538757407031332) (lf 828761849185206420) (lf 828761849185206420)) (lf 6510321749) (lf 3391789)) (node (node (lf 819742003734659206) (lf 109962840309806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107741) (lf 130856380489838) (lf 8389107741) (lf 8389107741)) (lf 15638241477) (lf 3342691)) (node (node (lf 125905692565637) (lf 9372081002112122585152) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906183) (lf 972885281181564942) (lf 128107668906183) (lf 128107668906183)) (lf 17114718383) (lf 11677491246))) (node (node (node (lf 109960827576452) (lf 112159850332176) (lf 109960827576452) (lf 109960827576452)) (node (lf 131403519221927) (lf 882790748511567884) (lf 131403519221927) (lf 131403519221927)) (lf 12618104422856248672326) (lf 1024097)) (node (node (lf 11879456911) (lf 9371909846634584522782) (lf 11879456911) (lf 11879456911)) (node (lf 135802505339063) (lf 101166882185264) (lf 135802505339063) (lf 135802505339063)) (lf 16980353229) (lf 3391803)) (node (node (lf 1269899) (lf 9298023803242437673012) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 6124958618387998687240) (lf 12819292319) (lf 12819292319)) (lf 16040927463) (lf 702640711203520528)) (node (node (lf 1035923583015338118) (lf 9372081006510169096264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663115) (lf 972874286601994262) (lf 1663115) (lf 1663115)) (lf 139104664576213) (lf 1008913531800387648))))) (node (node (node (node (node (lf 1138821) (lf 1144019869408149568) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 9371954907919625748556) (lf 7046750245) (lf 7046750245)) (node (lf 12249124496039062568972) (lf 828753601907441700) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104664330421)) (node (node (lf 7453250302387237781643) (lf 138548129792016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 1130531059214909452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311441649815) (lf 3187075)) (node (node (lf 11879456909) (lf 139648580960286) (lf 11879456909) (lf 11879456909)) (node (lf 135801968418967) (lf 118759068229680) (lf 135801968418967) (lf 135801968418967)) (lf 6510338135) (lf 3440961)) (node (node (lf 10478164998020038606860) (lf 9298059832039456702516) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 9002677715489687502856) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 1008895936393117712))) (node (node (node (lf 2483134469) (lf 1135023662652096579) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 85221278965768) (lf 1417261) (lf 1417261)) (node (lf 1071978770662473870) (lf 1044953871946678310) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 140204310323415)) (node (node (lf 112710479126669) (lf 8265006121918684200988) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783057) (lf 1044920335634071572) (lf 106114751783057) (lf 106114751783057)) (lf 123159866687700) (lf 3490065)) (node (node (lf 3557007381) (lf 109962706092076) (lf 3557007381) (lf 3557007381)) (node (lf 499755) (lf 138004280049768) (lf 499755) (lf 499755)) (lf 193520556818524) (lf 3375437)) (node (node (lf 15100797085) (lf 112162400469046) (lf 15100797085) (lf 15100797085)) (node (lf 97926681079912863791333380) (lf 972874285662470152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726091) (lf 10469531676))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 138001058430984) (lf 97318390243469) (lf 97318390243469)) (lf 14430134419) (lf 1007723)) (node (node (lf 9731956875) (lf 138548935098396) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950764785700) (lf 101166076878884) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1827027) (lf 3473695)) (node (node (lf 3691241495) (lf 98967723868206) (lf 3691241495) (lf 3691241495)) (node (lf 2056347) (lf 138003206422598) (lf 2056347) (lf 2056347)) (lf 1990851) (lf 3473755)) (node (node (lf 1351843) (lf 8265060184905422045248) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 1044936278015803404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1067481769849749676) (lf 918828887084204067))) (node (node (node (lf 1122313) (lf 7379508356586416799760) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 1130538755527983112) (lf 61026049777679) (lf 61026049777679)) (lf 119311307415701) (lf 1148555360443678942)) (node (node (lf 26939175854089) (lf 7527172388865490616350) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 882796796832153638) (lf 1499191) (lf 1499191)) (lf 8389369941) (lf 3457327)) (node (node (lf 1543675913) (lf 117659421818926) (lf 1543675913) (lf 1543675913)) (node (lf 4228309039) (lf 1071984265065775208) (lf 4228309039) (lf 4228309039)) (lf 16443547845) (lf 3211631)) (node (node (lf 1026919682161262724) (lf 9371864833728054919240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906181) (lf 972874286467776532) (lf 128107668906181) (lf 128107668906181)) (lf 16443662547) (lf 1135006073083625524)))) (node (node (node (node (lf 1138823) (lf 13423370312) (lf 1138823) (lf 1138823)) (node (lf 3288637449) (lf 117661971955796) (lf 3288637449) (lf 3288637449)) (node (lf 15906480325) (lf 8560081973902582349860) (lf 15906480325) (lf 15906480325)) (lf 1135041812513849524)) (node (node (lf 42333143965709) (lf 7379472334386467536924) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 792718756098211854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135804116164759) (lf 3326211)) (node (node (lf 1187977) (lf 7379508371979579588652) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925158) (lf 1130533260654116912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376054815) (lf 3195205)) (node (node (lf 990878240020267148) (lf 8265096207105371308084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526449) (lf 6125057697579801018376) (lf 12953526449) (lf 12953526449)) (lf 15503777959) (lf 13087408144))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1130481580922486792) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843401) (lf 7305793455477668479024) (lf 1843401) (lf 1843401)) (lf 1144050111280365782)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995960976) (lf 738675561106538518) (lf 105564995960976) (lf 105564995960976)) (lf 761931) (lf 3408153)) (node (node (lf 46732801187861) (lf 7896125292435443646508) (lf 46732801187861) (lf 46732801187861)) (node (lf 1007679) (lf 138004682702958) (lf 1007679) (lf 1007679)) (lf 1892581) (lf 3391829)) (node (node (lf 12953297041) (lf 8265105215404137693238) (lf 12953297041) (lf 12953297041)) (node (lf 8412634141899923931268) (lf 1044936277747367944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 1144000075715338268))) (node (node (node (lf 4765048839) (lf 1144052854756982908) (lf 4765048839) (lf 4765048839)) (node (lf 792728653582860428) (lf 1130512367248523272) (lf 792728653582860428) (lf 792728653582860428)) (lf 12544308438262509879364) (lf 2056427)) (node (node (lf 11745239183) (lf 94568603549726) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025331) (lf 118758262923300) (lf 134702591025331) (lf 134702591025331)) (lf 1728715) (lf 3227941)) (node (node (lf 100615985488019) (lf 8264961095818015064110) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 1130534361642156102) (lf 4362575901) (lf 4362575901)) (lf 7315726437) (lf 3408225)) (node (node (lf 1351717) (lf 8265105220901695832128) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 828744804337893390) (lf 57729259986953) (lf 57729259986953)) (lf 1648378493627318318) (lf 13087637548))) (node (node (node (lf 4899086345) (lf 105562780467216) (lf 4899086345) (lf 4899086345)) (node (lf 91277957943850287122169870) (lf 738675560435449868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 134704470204565) (lf 9408965512754617893054)) (node (node (lf 1225005488064806924) (lf 9298059819944828796958) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11437512784544503578646) (lf 1044926383417786406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8389369885) (lf 3424565)) (node (node (lf 1269787) (lf 138550143057966) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 1130538761970434152) (lf 8523341871) (lf 8523341871)) (lf 7449944167) (lf 3449251)) (node (node (lf 56628540203047) (lf 8265105225299742343240) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 828752501456273430) (lf 128107668906121) (lf 128107668906121)) (lf 16309182643) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 1008918473160097859) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1044953871812460580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800663)) (node (node (lf 81000834017446539126980612) (lf 6715398554930970476572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 1130531059349127182) (lf 26941189365777) (lf 26941189365777)) (lf 9076798002144061571222) (lf 3383707)) (node (node (lf 82814444134824463330082835) (lf 8264961094718503436332) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 1107982275759226928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114603743) (lf 3211591)) (node (node (lf 10551960982613777399830) (lf 138550545711156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 8560027915313891016712) (lf 614467) (lf 614467)) (lf 15638249700) (lf 711654507528044572))) (node (node (node (lf 11074117765) (lf 15033172035) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 1130485978969063432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758963857) (lf 127557845844072) (lf 13758963857) (lf 13758963857)) (lf 1144050110474928310)) (node (node (lf 7527046286980976582794) (lf 9298077833243826683932) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170899) (lf 118757658902550) (lf 12148170899) (lf 12148170899)) (lf 1007699) (lf 3375389)) (node (node (lf 117108525670533) (lf 9371864818334892130348) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 1130512371275055172) (lf 1564843) (lf 1564843)) (lf 1876131) (lf 3359063)) (node (node (lf 105563720745104) (lf 9371954895824997842998) (lf 105563720745104) (lf 105563720745104)) (node (lf 12027736542807803314182) (lf 972886380290555912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104127639725) (lf 1008893184392585246))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (node (lf 1062946280693858444) (lf 1130531058946473992) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12544308438262509764628) (lf 114852565098911132447113276)) (node (node (lf 96217938911367) (lf 7379508364282998194206) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 1130533259848810532) (lf 134702591025317) (lf 134702591025317)) (lf 1663131) (lf 3227943)) (node (node (lf 118208171532423) (lf 105564793733166) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 138004280311912) (lf 8389107765) (lf 8389107765)) (lf 7852564549) (lf 3162467)) (node (node (lf 88255274414894044026257412) (lf 9371954901322555981888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14564270279) (lf 8560036925811680657422) (lf 14564270279) (lf 14564270279)) (lf 17114718439) (lf 1008901984982138926))) (node (node (node (lf 900799099506311300) (lf 109960827043856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403519221931) (lf 1130500272888872972) (lf 131403519221931) (lf 131403519221931)) (lf 9003002017000365523092) (lf 1040481)) (node (node (lf 9731956877) (lf 116558836432926) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 1130534359494672422) (lf 101717107957911) (lf 101717107957911)) (lf 14832804045) (lf 3424567)) (node (node (lf 1286299) (lf 7822284277342989189172) (lf 1286299) (lf 1286299)) (node (lf 12953575583) (lf 6124949611188743929864) (lf 12953575583) (lf 12953575583)) (lf 7449927751) (lf 3473789)) (node (node (lf 127005338427527) (lf 9298167929425630068808) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772262603) (lf 828753600967917590) (lf 15772262603) (lf 15772262603)) (lf 8389566517) (lf 963875879145463872)))) (node (node (node (node (lf 1597587) (lf 1135019269370642508) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 138553498501216) (lf 15772000427) (lf 15772000427)) (node (lf 1958087) (lf 9002803832771928522790) (lf 1958087) (lf 1958087)) (lf 113039213249465437307715638)) (node (node (lf 112710479093899) (lf 8264952078723155656732) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288702993) (lf 138001058529300) (lf 3288702993) (lf 3288702993)) (lf 123709622509781) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 138001998348358) (lf 12886417590) (lf 12886417590)) (lf 2089183) (lf 3375433)) (node (node (lf 12819095695) (lf 7896107283534492270646) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 8560036922513145774088) (lf 1663171) (lf 1663171)) (lf 15638233288) (lf 918841536836894748))) (node (node (node (lf 13221798021) (lf 1144037461594194016) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 1130494775062216712) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 9002902928456405270596) (lf 5704933395) (lf 5704933395)) (lf 958569)) (node (node (lf 25839664226311) (lf 117658213859356) (lf 25839664226311) (lf 25839664226311)) (node (lf 8929043885775664726162) (lf 747687708499165220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810643) (lf 3522845)) (node (node (lf 954862087519248530) (lf 9298167914032467279916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466523) (lf 1130531062973005892) (lf 1466523) (lf 1466523)) (lf 1892515) (lf 3539287)) (node (node (lf 123158188507280) (lf 109964048269376) (lf 123158188507280) (lf 123158188507280)) (node (lf 127008023060679) (lf 972858892767887372) (lf 127008023060679) (lf 127008023060679)) (lf 130307497500845) (lf 1134993975838007326))) (node (node (node (lf 11208417415) (lf 7379472327789397770256) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 1130534357481406472) (lf 26941189316623) (lf 26941189316623)) (lf 134704470319253) (lf 139105000063196)) (node (node (lf 6420178585566483398790) (lf 8264961087021922041886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098979476296319140) (lf 792724804284579878) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 6510321741) (lf 3440941)) (node (node (lf 963857191810515078) (lf 112161863598126) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 138005085618292) (lf 1564735) (lf 1564735)) (lf 15638241445) (lf 3178861)) (node (node (lf 125906229436549) (lf 7822338331533634011208) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125705) (lf 1062968268845580302) (lf 119310502125705) (lf 119310502125705)) (lf 1144045712696983726) (lf 13087653934))) (node (node (node (lf 1006739467) (lf 9371864802941729341456) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 1130512367516958732) (lf 131403519221903) (lf 131403519221903)) (lf 12617996332616565440534) (lf 1024065)) (node (node (lf 1187983) (lf 123155906297886) (lf 1187983) (lf 1187983)) (node (lf 101717107859607) (lf 138001058758704) (lf 101717107859607) (lf 101717107859607)) (lf 14832738461) (lf 3506491)) (node (node (lf 1286173) (lf 7527172400960118521908) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 6493893499862860808200) (lf 17114325175) (lf 17114325175)) (lf 16577798375) (lf 819734301515366416)) (node (node (lf 1035927981061849222) (lf 9298113888429124780108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 9076590800270807924758) (lf 1679437) (lf 1679437)) (lf 139104664576181) (lf 12886237248))))) (node (node (node (node (node (lf 1204357) (lf 918844280247222307) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 138552156323916) (lf 3288653833) (lf 3288653833)) (node (lf 12249124504285601153036) (lf 972868789983297572) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 134705544077493)) (node (node (lf 1155085) (lf 139647641436176) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 1062934733606715404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 135804250415255) (lf 3195139)) (node (node (lf 1187981) (lf 9372080983420424912926) (lf 1187981) (lf 1187981)) (node (lf 105015642742935) (lf 1044931880975925296) (lf 105015642742935) (lf 105015642742935)) (lf 8523620447) (lf 3473729)) (node (node (lf 10537312397) (lf 9371846808334429126708) (lf 10537312397) (lf 10537312397)) (node (lf 1441187619047702576) (lf 6493929528659879837704) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040911015) (lf 1008885487811190800))) (node (node (node (lf 4630618117) (lf 1135023667417153620) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 698134917183275016) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679561) (lf 118759605272624) (lf 1679561) (lf 1679561)) (lf 140204310323383)) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 1130531059751780372) (lf 106114751766673) (lf 106114751766673)) (lf 123159866671304) (lf 3522833)) (node (node (lf 5704491029) (lf 9298059827641410191404) (lf 5704491029) (lf 5704491029)) (node (lf 1007677) (lf 129754721378412) (lf 1007677) (lf 1007677)) (lf 1843417) (lf 3391821)) (node (node (lf 12953313425) (lf 8265096208204882935862) (lf 12953313425) (lf 12953313425)) (node (lf 97926681115941660810297348) (lf 8560081958509419560968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726059) (lf 13087506460))) (node (node (node (lf 1543626759) (lf 17046986878) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 882790748243132424) (lf 130304007577765) (lf 130304007577765)) (lf 8929188018558074372242) (lf 2072827)) (node (node (lf 96216999387271) (lf 139648446742556) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363716799950764785684) (lf 882795697320525860) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1827019) (lf 3490079)) (node (node (lf 5838725143) (lf 7084369475098456277038) (lf 5838725143) (lf 5838725143)) (node (lf 1126004372394033306) (lf 1044943975603830854) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1990819) (lf 3539291)) (node (node (lf 1368227) (lf 112163071557696) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1098979473544347660) (lf 1646665) (lf 1646665)) (lf 1135037413930401964) (lf 918828892922937388))) (node (node (node (lf 73735) (lf 98965710602256) (lf 73735) (lf 73735)) (node (lf 91276186993368266130636814) (lf 698139315498287116) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 134704738771093) (lf 1148555360443678910)) (node (node (lf 26939175837705) (lf 7822320294045380313118) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633159703) (lf 1130512369261789222) (lf 65424633159703) (lf 65424633159703)) (lf 6241820701) (lf 3506479)) (node (node (lf 18790662164) (lf 123156980039726) (lf 18790662164) (lf 18790662164)) (node (lf 4228309023) (lf 1130534363923857512) (lf 4228309023) (lf 4228309023)) (lf 16443547813) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 116561655005256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 118759605043220) (lf 15638143177) (lf 15638143177)) (lf 16443662515) (lf 1144013272338382900)))) (node (node (node (node (lf 1204359) (lf 1135017065582231619) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 123159530176596) (lf 7046832165) (lf 7046832165)) (node (lf 13758931085) (lf 891813892295540772) (lf 13758931085) (lf 13758931085)) (lf 1103514964915290292)) (node (node (lf 42334217707533) (lf 7527046286976412385308) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 101165472792590) (lf 1450033) (lf 1450033)) (lf 135804116066455) (lf 3350935)) (node (node (lf 11879456905) (lf 7527082324569524437036) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 1071953478740197424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8523603999) (lf 3227973)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 6493992579054663139336) (lf 106115624272048) (lf 106115624272048)) (lf 1908841) (lf 1134996725959720976))) (node (node (node (lf 11074084997) (lf 1135024762163740739) (lf 11074084997) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 698139315229851656) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646737) (lf 8560172052492199690288) (lf 1646737) (lf 1646737)) (lf 1144050111280365750)) (node (node (lf 6346382602072256233604) (lf 7822338307344378200092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 747682760361295894) (lf 1466419) (lf 1466419)) (lf 778323) (lf 3424537)) (node (node (lf 99516339626131) (lf 8265060173910305767468) (lf 99516339626131) (lf 99516339626131)) (node (lf 417835) (lf 138005085356148) (lf 417835) (lf 417835)) (lf 1925349) (lf 3424597)) (node (node (lf 15100780689) (lf 117659958689846) (lf 15100780689) (lf 15100780689)) (node (lf 8412670170696942895236) (lf 1098979473275912200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68726792233005) (lf 1144021518205829148))) (node (node (node (lf 9597689991) (lf 1144052852273938499) (lf 9597689991) (lf 9597689991)) (node (lf 1062946280693907620) (lf 118757658787848) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 96217938911371) (lf 7084333437505344225310) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 1044925283906158628) (lf 134702322573477) (lf 134702322573477)) (lf 2056403) (lf 3309861)) (node (node (lf 118208171532435) (lf 100067235512366) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 1130537660177088582) (lf 8389140541) (lf 8389140541)) (lf 7047258181) (lf 3440993)) (node (node (lf 3557138469) (lf 117660629778496) (lf 3557138469) (lf 3557138469)) (node (lf 57729259970569) (lf 6493992582353198022670) (lf 57729259970569) (lf 57729259970569)) (lf 17114718443) (lf 1135001675037114412))) (node (node (node (lf 598025) (lf 7527172381168909221904) (lf 598025) (lf 598025)) (node (lf 91277957943850287122137102) (lf 1130493675819008012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9003002018649834406084) (lf 1040509)) (node (node (lf 1225005488064806920) (lf 8265060166213724373022) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11437512780695877238806) (lf 1130531060959739942) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101305045) (lf 3506485)) (node (node (lf 237595) (lf 139649654702126) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 1130537662861443182) (lf 8523341855) (lf 8523341855)) (lf 7047274567) (lf 3187075)) (node (node (lf 88859811120685952352403462) (lf 117661166649416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262138234951729288) (lf 972867689532129302) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224480056519836713138) (lf 1135007172595253302)))) (node (node (node (node (lf 1335435) (lf 13690830915) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 123159664394326) (lf 3154485291) (lf 3154485291)) (node (lf 1663175) (lf 828759099599880230) (lf 1663175) (lf 1663175)) (lf 8523800631)) (node (node (lf 95117487743115) (lf 8264925057125391384604) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477615) (lf 738675560972320788) (lf 4362477615) (lf 4362477615)) (lf 9076770979996205891734) (lf 3178765)) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 1130538758212337712) (lf 106115288719541) (lf 106115288719541)) (lf 1827031) (lf 3227975)) (node (node (lf 10551960982613777399822) (lf 139650057355316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 6494001586253917896712) (lf 680003) (lf 680003)) (lf 128108541542600) (lf 819740898585133084))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 738675560167014408) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123158994157712) (lf 134154915610740) (lf 123158994157712) (lf 123158994157712)) (lf 974965)) (node (node (lf 7527046286980976582788) (lf 9371864809538799108124) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308936883) (lf 1044920335768289302) (lf 16308936883) (lf 16308936883)) (lf 679963) (lf 3391773)) (node (node (lf 117110136348821) (lf 116559775957036) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 118760410406980) (lf 1564827) (lf 1564827)) (lf 1925351) (lf 3408215)) (node (node (lf 123155906789520) (lf 138550679928886) (lf 123155906789520) (lf 123155906789520)) (node (lf 98531217821732469624815622) (lf 1044953869933412360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130307900154029) (lf 10940039198))) (node (node (node (lf 10134610055) (lf 7379409277394614468624) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1062934733338279944) (lf 1433647) (lf 1433647)) (lf 134704738771155) (lf 139104664527069)) (node (node (lf 10671480967) (lf 98966650126366) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025301) (lf 1071946881670430756) (lf 134702591025301) (lf 134702591025301)) (lf 9224371956932425629850) (lf 3326247)) (node (node (lf 118209782210711) (lf 9371810776238875213870) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 129756868862060) (lf 4094009373) (lf 4094009373)) (lf 15906709733) (lf 3195235)) (node (node (lf 99517413499013) (lf 138551351017536) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012103) (lf 828759097989267470) (lf 15638012103) (lf 15638012103)) (lf 140203773452463) (lf 1008901980485607470))) (node (node (node (lf 109960357789828) (lf 9298059812248247402512) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015240155303) (lf 101165472776204) (lf 105015240155303) (lf 105015240155303)) (lf 1761367) (lf 1040449)) (node (node (lf 9731956873) (lf 8265105202209998159902) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 1130537658029604902) (lf 135802102669491) (lf 135802102669491)) (lf 16980353237) (lf 3473719)) (node (node (lf 1302683) (lf 8265006135112823734324) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 6493884492663606050824) (lf 17114341567) (lf 17114341567)) (lf 7986798663) (lf 3539325)) (node (node (lf 819750800901554310) (lf 138551887888456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980235) (lf 9076545764274534137878) (lf 13758980235) (lf 13758980235)) (lf 7852433461) (lf 1008911880586788928)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008922871206674499) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 139653010145376) (lf 11745452171) (lf 11745452171)) (node (lf 1630351) (lf 9076590809066900946982) (lf 1630351) (lf 1630351)) (lf 140204310421719)) (node (node (lf 112711552835723) (lf 98966515908636) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416605713) (lf 1130512368053829652) (lf 35737416605713) (lf 35737416605713)) (lf 119311441764553) (lf 3375377)) (node (node (lf 1220629) (lf 7527172396562072010796) (lf 1220629) (lf 1220629)) (node (lf 12886417588) (lf 14497022107) (lf 12886417588) (lf 12886417588)) (lf 1826975) (lf 3457353)) (node (node (lf 8191210140077751713934) (lf 109963377180726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 828759097586614280) (lf 1728707) (lf 1728707)) (lf 7449976939) (lf 954848888547205148))) (node (node (node (lf 7231862348606289805445) (lf 1144037459110920259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 792718755695558664) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1044953873959944260) (lf 14430150867) (lf 14430150867)) (lf 1024123)) (node (node (lf 25840603766799) (lf 123155772080156) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 1130494776941264932) (lf 1482805) (lf 1482805)) (lf 1810635) (lf 3359007)) (node (node (lf 954862087049461892) (lf 9371954890327439704108) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 1130537660042870852) (lf 2056371) (lf 2056371)) (lf 1990891) (lf 3359067)) (node (node (lf 123158188490896) (lf 9298059838636526469184) (lf 123158188490896) (lf 123158188490896)) (node (lf 15503909063) (lf 972859992279531532) (lf 15503909063) (lf 15503909063)) (lf 139104127393965) (lf 1144003926154002462))) (node (node (node (lf 13355901063) (lf 7527046280379342618640) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 1098963530357309448) (lf 61026184060967) (lf 61026184060967)) (lf 134705007239381) (lf 1139548161054703836)) (node (node (lf 1187857) (lf 100066161770526) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 1130500274633703462) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 8389402717) (lf 3457325)) (node (node (lf 963870386419851410) (lf 8265096203806836424750) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592311) (lf 138005219836022) (lf 4362592311) (lf 4362592311)) (lf 16443613413) (lf 3309933)) (node (node (lf 810742502000967812) (lf 7896125307828606435400) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270277) (lf 6493992585651732906004) (lf 14564270277) (lf 14564270277)) (lf 1990771) (lf 1144009973803499566))) (node (node (node (lf 9597722763) (lf 116557896908816) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 118757658820620) (lf 131403384971407) (lf 131403384971407)) (lf 12618104422856248672278) (lf 8389402689)) (node (node (lf 9731940489) (lf 9298167906335885885470) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 882802294390292528) (lf 135802102669479) (lf 135802102669479)) (lf 16980353181) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 7822320306140008218676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 828740405888663560) (lf 12819226783) (lf 12819226783)) (lf 15638257863) (lf 900809545336029200)) (node (node (lf 8486322024707295297670) (lf 9371900864724097204300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 118759605059606) (lf 42336231399437) (lf 42336231399437)) (lf 134706483601589) (lf 12885450816))))))
set_option maxRecDepth 524288 in
private def p21028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e21f8c72307e10cc637e83308d071bec19841158d520452000c68300011a2e34580008d1b1a340004d018092340269fc0511a2932f60e38cbc998b013466246898c8e1a2264dc05d19351a3e02f868e993b160464e411d82f204722f7c64b0bdd088e0e482228ccb192433246698c9219a20fdc1c703f507e60e381f8831b05d40c641e7838a079a0f2c1c503c907860e281e083c707140f141f7838e07da1d5c39907550ec61cc83b08b5719342d5465b8c8e196a32cc6470cb10f161cd83c4857b072c15e4447873e111a0efc1c503bd067e0bb819e8cbf191c32f43ad87320eb263fc05d18fd34a628e8d2899e701746794d0980b23422656c37d195902de32480b698e301846384c878732321a207c40f075911ae21f849083130624235866a9a7b01f40604d078ac2341a69dc0530e591b5e37f86d69a730bcc1a34d378b06168c2a44c7f838e0c2463f4d35899a126a67cc1c705fe162c0fc472d838e33e235bc7730e59179635b83868237179426b811b088d34ce673862c874f0e441d34d3184f607fe02e81c7061207fa632c1c718c934be069801e98cb0bf46324cf199e21cb267cc58b19f134b62d284d69a57090c1a34d298bb6327a22cc45909ad349e1c281b49a4b042c03c4d0b845615442008d0a9a4700b403b46f98ef21be419849338ca224ca690c275068d347e2f1862c9a3b155c67d4d1b838e31923b4c7690181346623384a69a2f00b403843af87320eba1dac3b519ff030434e87168ee315f42ca44c7899a131c2484101820201c2386c70d0ee2013467f4d15805603fc0384d13899a1242683c399006e341a688c4870602057a687c2d708ce183a686c2570b99342e2cf85b09a1309e464b4d0788260eb2682c51709ad340e2ba85cc9a0315d41da4ce1830e00cc058449989321b5a3b5c5e7068d1d5e3b887570a551c6665985c48c3b15dc1c98ce108f21c6430e87490ed507f60e381fc99ff1c546624cfd806604140c38081047602ba67dc5a30b8933e617f81fc8e371c6c2e04cf78d4a1b0267ac221068d33ce2c08c9a99e31dcc3a6852499df000c0078465027533b623382d7027d33ae1c6831c99d318c4319858309591c4e389870a99cf14fc2ee471b8a7e182224cc6ff0e360ed224bc497098a1262672c5e30aca1522671c38d036933862bb8479076d0c4e028807686230c44199831299bf15642cc4cdd805e015403b47698daa1a763b4869c99b7001c001815a99b3000c0ae43ed87da01e2639c51707761242632c06118c918461c08c7282c700ac038800d0165057e0b1800f02bd18360e2803503bd045e08b81388b931844298860c8b8f172429785c68eeb1dd436fc7670dbd272e2fa85f71395335e10b826c99ab178c2b2860a85f70bec17b834699a7045c0ae4cd18a5a14bc2ee48b1811e22c2389c76f0e260ed203fc07f01b918d62f1860e8c6318c429c863483ff162c0ff440986e6102237ac76d0de9333e1278255043602c2666c62f0c5a0c242494ccb8602124a664c07f0161331e0e4821b003d33162bc83b587260ed2661c393009a0eda660c2b3068d32fe0e385870a9132f62c3805303f532ee10c82828e5f1db43974cb98a92192c2f484d6996f15ec2ca43a587220e9265ac76f0e25179632585e4996708f41a345e58bca135a658c21901060372657c6050cb519ae08b813a816f14841c1866a816b02d400280b6995b192428c86290cd132ae0b88367028a0652654c6010bf6152232ec64906ee1454334858309e219742d18140895b1454653440984320a841444405880a12b42044ca78c920ddc3354ca588fe328e34886c2994319bc50f467393a2287c3398a1c8d1313ec32e41418c8e196c32e85e30abe152209ec13d000e050203dc1c5005e159c16a81e480f301ec00180788d0f000434486868d5f1db43574c9f870219b264ec55d0b2d326e0e38c9a8d1f0e6c3474c9b85fa07f264cc37d0ccd11a623384a488b7116c23484d6992f071c2c081fa8da30c243684c9585760d1a649c2b30619324608b81608cdb19243364c8b8732322a647c399038a00f400f4c8d887e135a645c3b1084e0eba644c4f509ad1d8e3b787628837105c20d848b09ad321e2b4803d07591c463a48710990706640ad801501b91b462f186328d1f12141ea83c484ef1a3c368408582f60212138c27704e20d1a63bc41f19051afe63b86be990b19243354c83883a0a22640c64903fe161c2c5866c98ff162c0fe4c7d838e07fa63dc11902b531e608b815a98ef1de43a54131826a04c400f4c75868e17ac3194c738c9214742ed866a98e3071c2c681fe98df1c3c34cc7690d3131b650e85bf127531ae2788c698c8e1972633c7710e1931962c681fc98c71d2c39ac7790e691ce6352874c8db71dcc36d46918d221ce2630c6ed0eda1ae2333c6490ccd317e0348baa8b3b0864142459b8b3614b42ce4c5d8392072c1a34c5b8432094235bc7030d4b1dcc35b46938d261a92375c7730dd51e061ce839f09ad1dfe3c0877f003d316621d845098af10ec23f4c558596314e10c834698a305bc27681828d2b1a5439a847e989f09b419782ec8eab0ac417646858d0a1d5429546e58ece1b92371c7790dc5313621f847298971c04624c7790d7d1b1e3a986c6988f05bc045818501da311635b87730d41310e2d5834109ad) (ReplayFast.packedGroup 6 0x294a3e6c0fd01b91f1e3e187c714da083c1008a83192e29c23e5c0df1a4d03e60bd817701f11f1e26184d507c600c420a834104a21f0c3e080310f961f1c56347cb8062083c100893108022cec64b8ae48f87130c26a817b02f2323c20a83e3005e0d0412887c3144e081c53881fb0b02084c54147c384561f0c3e3c40112611f0e523820715ca07ec2c0821316750f8e1a082510f920d0412883e30f8205e40bd87ca8f831f047028a868f83089c1158ad287c71f0c1a0825109aa05e419b84c302f605dc5858a73161e2b041f1822d082a0e6400f81c7050a2b743e08265151a10ac06e47c38682094426a8179098605ec3e18b0b14e61f3456083e3082a0e6400f81c715ba14f429a82051ada2c1a1f1cac1045a05e40bd87c708022bfc1cc801f038e14d456e83ad07c6381e1018a3e8f9b0d0412887c88f870d041288e070f8605e40bd8e0904561f2e3e687cb003d1f260bc817b0f9138265388201041229b46a98a828f93078c0e28533003d1f1e0bc817b0f8e1f2400f4abd957a08041068a3a957b2af41038a369c0f0d0412887c302f205ec5788e07003e07147044e07868209443e18af11c0e38261008ad29c0f14cc0f140f981f203723e1c17902f6071c00f85330f86381c0f18ad29c0f14cc2c3820f16c208342cb83eb14ad1f0e3e182290f991f0e29987c304561f323e1c1e314d91f060bc817b0f861f0400f4e05845229b20c9c14703251c2627b87089c070b540f04e01812206126ffc5610abe11ba6fec4e11b5d37ee0a78155003d37e624b849b087e129a6fbc43f093e11c26fac5fd0c0615226f9c29d00d203c26f8c5390a5a183a11bc4e11bdd02ae055818c846708dc19282329a6b145c69a84249bdf0d5c04581849bdb0fcc20a4deb89fe31a2145c34b052637aa143c28b066a0a1a6f5c217046937a62d68c689bcf0e0464241f98b1607e26f2c4450239378e02c81f69bc314646534ddf86a2073c1644ddd87f602126edc56303c536362af8d8d0b89339e29c8ce69bb30bf402e8c788dcf1b9c1364dd78a3a329a6eac56303c1374e34186f305d11b9e36386e69b9f0cbc16246ff8ace158c32f46ef9b9e0b2225bc2c70dd21bbc37c86ff096e11426e8c5af09d219526e7c6ed0db937360a18c569b97157c67d40c587f603140424dbd89e214541be8c690cd232142da8dbc9b8f02846e34dc984320a8c06685db07020a226e3c097003d0ebe2b083ae9b8b13c432d4dc385da370637a86c29b7f161c0fc4dbd8b0605026ddc203183536e635e87329b6f09346dac56303c936ce21f84929b6307ac17546f78dca1bda6d7c125030536b619a824e9b5712c42034da98b5e231222bc45709ad369e0a482ec9b4b0ac437c4da19b42100a6d1c0c90511368639486ba9b3f159c0f046ad8d4a1ab26cec24d043a17026cdcc610591077e01c81de9b33233404888889b2f023c05f8295032e36560768d938d461b126c8c55d005e078a6c7ccc10c1d0a0602c828091d3112c474440f8ad20f7c207446180b211826c6c53f0c1d362e01a81e29af315a46bc4d89871a149c08881bc9ae700e46b94d87868e179c15e4d858a3a19a26c1c303068d360601c856705b207926bfc73708f50ec62b4803d076135f62d482229af714fc297860e9af300f41d74d77871a06fa6bac527094d128e29384a2881f00dc20746fd880e1ca437e4d738aba35c616981e49adf15742ca4d6d87c2165a1fac3f50b5535ae159830e9ad30f9c2cd4499893207ba1edc57f07b616626b3c58d03f5359611c83469ac7148c0df4d6180a634526afc3e91abb043403c43b988ee0ee26adc72f0e45356608680729aaf159c0f24d558af616626a9c55d03c5341621f8d049aa300ac0394d4f8ad207926a6c56903c531f601780708ecf0fa403c42818502161c63e446185021d9a22cc46108b11b462c586d09a97063c0dc4d01848602062d3808099ff0124680826119fd352615982da9a8f162c0fd4d4584421522236c46d0761350e28f819e9a8316a4040c081044531be2a8807d004e08ac04a8c6f074934ce29181b899cb15ec666c5570b2932be2ac877099070df41a34c818a4606da623c05100e104060158100933b0dc41c748e98aaa0e9a46cc8d911d205144ce48d98292051c46c4c438a3e30261bd819e8eb715e412e875a95970acc16e4ac9856a04723bccc13180a082460447738a42067a3b7c3f701091db65648acb09ad1da62c283c484f709ec3b3c58703f51d6e3b481ee8eb316341e247198abe1c6208dc78102351d4e2c58ccc8e930d5c62347478b0634ca30ec04b0c391d1602b8c828e87071c64047418c9a310a207c399081d1cc61cc8ce48e13191c657465d8cba12b20c1c16f030506460b88190832f05c40cb46558c7e19520eac1c103a906160b7818482ff05bc0bf418182de06021d4c391075106560b88194832705c40c941ef838607ba1dbc393076d0ee61c983b88d931c2436446bd8e121af2359c7090d651a9e38486a68dff1d4c398468d8dfe1a32345c7490d151ca63b387288e3f1d9c38f46a38ece1a8a376c76d0dd91aa63b986a88d071dcc34147278ee61c9a37dc7790df504563bc81148de31de437843f18ede0fc2000c76f000114ae3ad852a8e7f1d6429544b98e8e12e2391c74309711bf63a284b88df71cfc25c46a98e82)) (q (ReplayFast.packedGroup 6 0x7ec549825700fa0ed234bc20715da1cb459145a18af600041a0824d0ac616522adc3e30002294c527857b00410fc60bd8179191e0f1c20e83f11aaa294a1f8c3c707e20f2c6aa8b4687e30f1c6aa8b3a87c700041a0817902f60fc42ad81e1191e09341f141e1883a16641e783cd03c1166652583c9148d156e03382130ab60f94033455b87e2019c1a08179066e05ec647855b148e0f24525841f051208246b38a3a8ae7024442d455b8426019a1f8c0670426156c1f88067149e0f5420f8a5b06820cdc515828904c2256a2adc06707e2296c5278a27149610f4515855382ea05dc07e86ca887b01f40718cfe87e3289c033841d1496132c26882091476290c2c384610e5a326c5158a631466126c0718479110210bc4f743e5841e28da1f1c5a30ac210342e241e1883a2cca0aec03b022d02262d18cbe80cf05745838b0503c20224108820b15822bec56e8039153205dc5438066875305d40bb80df0d9507860bd8179160a0ea400f839b16020574583800103aa2bfc1e486cd147e01142b7854f14e6009c0f084490e260e9a1f0c21115f635c456041e1960a057458386cd147e0784588820b15f62b74396863916290ea60ae8b07038a2b040e3820515b907865838d7507d228fc57d817902ee33b454c863b162a344403341d58ac20f7c20683ac82db337c32d415d9ad22c1204ac42d036d02263668a3e8043155c1f3859280030f8c000802115fe00f40188ac1147e2c141088203160e2b742ad83e50b021662033c165156100860008a7316160f8c1a0825109aa130c1d085510802105404a822d15822c1401c8a99074205d426184d1004207842b38b1108ea112c4c48125115d00860178a3f03ba00841e783cb160e0f6c580402180722a640178a3f072200840ba83a50e16057440388a900ce02243af415d80722a640178a3f02f205d40bb816515622bec66d815d062e12840dc4095898613541d08415000229cc585840107c60d04128809500722bec0b68a9905aa1d74487416d95320e8426184d1162211d43a04095898613541d08415000229cc58584010aa20f8c1a082511582025451f803f15f605b416b865f12662c420b6c40102ee232c0ba813d00de080c48f8add1bb22ac40a3892d093e2c1204acac102ea223c010802d153204940ba81d50d9e1c4404a83a881272174446808d123d0006000809314ae03de3668b5681270004049821316c1024e1068ad30aba081c57880498b021652000c3e30682094407b83e10002012426884c3006200b423884d5082a15cc1158093080224ac5508175012b049c447409380622cda024c00107c2293a000c3e1068209441f180f70d9a28942b9822b004213540b68175098605dc04983a10722154420084150f8a223c4658527084624bc515850909c2149403e80e30e96025434b8699083a1c3c52583a90092000421e86fb0b420fc2049c34104a20f8c07b83e10d9a15cc1158021151a291c0e0803b07be28bc2a9841d14960e4c0248423145601f40718092809301242118a2a8ec7083c3b0cd6914a5154e2a981cd0456075455e820f0582161c5298cdf14bd024e0498a2e8d9b05d40bb810d0d97149c0db4573944e00c4017802d0f8229b41078a830ae615ec1f58cde8ae7299c5368a7b09860cf42688a8b05c211d42b943e187c203dc1098a830af62a0c1068d6f14d90f8607b83e307c21d84365821308462a4a365c2130ec62cec01e8121841a2b3a049c6cb0d9a000434c812101251d8e07383cb0b611d8620e8213168d1d7e090800087c308341f0475d82ea04944474741889624aa1f0c0f70af635bc1f045b1880231ba1f0cd69159909de19e84d10e5a16c207bc3e30012002c1a0825109aa132c19b84c3067a13443a087c3050a03dc10682130eba09dc56b8b6507c22caa3aec33d09a229b45418a7707c315742c0872d0ec109de26184d507c6132c268874106820cdc3e1828501ee08341098277082a0a2401080090016094407383e10eba1004538475d8456033442f43e187c22cec2a88d0b08020f2c2bac75f0e220e921f0c575072608ac2cf858107c22b1458c855d0aa2342c20085490eba1f142ef868487c3160419e84d119e61cb41f0855d0ec315242d8ce030bdd0f8626583b309a2126c5638aad15b2100423c892c84ef00f43e340f786820cdc3e182850986132c26a84d10e820f8c004800b067a03dc13b83a1151a083c5298a430b02156c39685490bde0f8466f427781ee289c1a083e3066e1f0c1448a970b3e095c5238d0b0eba1d8c6818ae481ef0d0419b87c3051203dc1f1803106820cdc3e18289152e09dc546820f16760fb459b427786820cdc3e183e3005e1f0426184d500621054016859f050a095c01082510996134413b8a6d1a161d743b185cd0aea31dc3b6427789860cf4268820f04ee10045418a6707d6160466f83ed151611cc170857388960b0448842778aa2167c0ba888f0b621d743af87610ec61c4413b85cd075207542b58573025a07f454d82ff15552a5e52d8a97041e2d9407b83ed16b52b961a0833718ee292a54bca5b005e2b5a546ca8d007a00c451b4a8d948e00bc5634a8785fa336a538c41f16651f1e01d8a9702f205dc0b28ac5155a0bf40ad47c38f861f1c5388a37157a084c0fd8581159d29c63e387c3157a083410781fb0b02) (q (ReplayFast.packedGroup 6 0x14841c1866c826f04dc0c6477f8bae15223b9c6210a911d662d787588edb14340cb440d817e10323b1c5d107e91d861bd83468ebf052c28681948ebb04dc056818c8eb70cec1294759811e08d23a0c18705b51cb60478df28e370dac6cb461d89f2187238bc50518ad0fc614d83f0832714340c9417386a636ba08ac17302291c4e1ab869688670d6c2194711805223a2387c3591ba11b4624386d08b43147c2d043b58aca0ed2367c03d1a991b3627f865a8d9701843ac469b86ee329c69b86688d33373c117469789d63802343c4eb0bca380230ec3ff0ac607942efc135031916fe272812706b6060a14fc34b053e0e1a2d8c4e71bdd0ee627583b88b430dfc06d819e8b3313040c64597950229fc26b457786ce05140c886c50d861b9437a8c4e8ab7055c6214553994a0652268c1971b2603ba236c50d028e065221ac521070619a2219c4ed030910360a2819087cb16fc34443e18a4606f21dcc08d03090ca61c1877285e30d7c1c342ef85e20ca417743b5807611b21d7c4f507e6341219ec33d075e084c1058bd0875f2f641038bd4867b2dec5be820917050cde2af871a8243029c2e0405b89960cdc64240498a9e0e92012c40d190d00060008021876a0084012805b02420ffc02280610042009409083ff008a016c02c80488243048458382111581048610981208093009426a84cb00921092012c0210182009451f8a5307fe0f92024c02100b6161c0248c9b067a084c1068ab7159e158c1ff804500060794169816515490cf60108ab1160e0844560856307fe011400183e102ca2a62024cb2304262bea010c3b9004201241ff8ce5008a017c26a84cb00ae1092010c0c100920ffc012833d1562081c557858100422ad219ecd690986134402480c107fe009466685810aa635cc2ab80450006079416a8473067a0cdc18a84cb0afe126c0bb865b08660ebc2ad88d8886714dc2ab817502ee17042198435036d154e570820715f50ffe01a83fe8093030402484788a5331dc0894479957a2b747038ac08773155c3b840498aae01221dac3b9076a2c7a21ecb4707962cea1ffc5630496078a1f1c3eb1a490f6e2c083eb0b2d030606086cd163d0f5e2ab85c481830f6c1eb802b000603041c6804487b70f5c001802b021601121ebc10d00f201c41f483eb00a62ba41eb826116a6082458243d7959a08145a94261848e376a07bc52708e5000600083d7161603dc029805d14ae2aec109820d16c22b4c1308b2681ef0f5c5858af101ee081c52b43d7876a2d5a1dcc177022205d467143b582ee04440ba86ca80030ed40008107076b05d40bb86cb16ad05ee1a0817502f602c405a8035049d0006088800084c335cc0b28aa88383143c0cb411380c2359a07ec6df0e0d03060ba81770369016e02d8add04262bb202dc20704162c1a012c045000628fc0128a2b00b203f41a080c101fa01140128a2b00b6016402b8557147628fc1a0833719ca296c142825f0ee2044a07ec045004a28ac51f80fd14a5044e5198a3b1496132c19b833d09a2298c18a849b08f20b9c4a540fd80b2082451d4025947e01140128a4b00c228ec07e820914a503f60128a4b01fa155c1ed8a4e81fb28fc0228025149601841a08003018309446a98abc804b28fc52780250181039e1ff86fa804b039c51f802504c2296c12b8dbf0226294c1728587008a01745198a4f0766289c033801301fa291c2cc85b114ae168c2b185dd197e19842ef86210c3a298a089c04500060d046a98ce504a103f651f804500060d040ea82511a9a03063b18a36804b01140338a27149e039c07c805d14660e4c03e804102ea10bc21580c10d3607040128687022628bc67780fd0ec100960128027146e321c52341c1876614a40e083b5146e321c64e83a98b32294a13bc17502ee06da07ec3b30ade16641da40e78766289c03e80b9147e019c022804102ee28ec031825d0af21d6c06082e50d3a057c38b83b880cf037c03380e681f305d40bb86ca81cf05d40bb86cb14fd019e07c806701be05d40bb80e7036e149c52740f98d9a019c022804f14fe038c548406787522c12022c04501fa00bc07c8067041e1b3456640fd808a01c4086804481f303e402286cd16a503e6022800109aa0d0426583370aae0fac2cb857b0b0215fc14280f908490256437885301222172022c0fd07c602545298067008a0d0419b841f0512081c6b38aec81fb0f8c04a8a5300ce2a0c022834102f20cdc0bd8b4707ae0a141448277168e294c0738b3b079603f42a983ee81fb05e40bd817701fa1dfc1068acf164600e45528165150e2ada1ebc3e3012a294c0228b651506019c0bd817707ae2cec1e5843d0f9a2a4a1ebc06702f205ec13bcc8f0241025604a804509aa132c13b857f084909de04a80450002155c2d083d70b2d02560bd834104ee09340228175066e05dc07e80dd050a025464e427784ee15dc0ba8177085206da2d0c4d5099610922bbc42b04ed0fc6149886084ef00042ab85c50a6e1652022c001008a0fc413b455b96860f2c59b416d898605b21f8c55719f615ec213859284ef000402283e300ce294c2d18207041a2bb45678b23038e161c2b187c904ee002c2a4404580020f8c0338341049a158c1f8855b0b422a0c0228587040e2bb2022c41d168e0114073869716d615dc1038aed08c2) (ReplayFast.packedGroup 6 0x2c0628e8c850cd2173c3b94aff8baa37d257dc6030b761962523c00d03ed258e0f48c711b7e07e46f181f700ba266452380bf12c52ba64cc8aff182d186e046818080db01b430d837306fe2a62570c35b07712ac6109820718452a3e57486c28c3701b430d837707062a624d9c35b18a1186e4b48ab100da0e240368371136631c40f48afb1b7e07e46f181f7100e01741b883750c36253446e80bf15c1186e5478ae1017e34d448088f700d2186a547ca8f11a12b8614c8a46936701b41ba83711366253446e89b5053202fc287835d00d213424d9cafb00da0dd41998aff15c2037c4688069028a2fd44d98b9895ff07ac4b34afb871601b230dc61b02922e2a56ec4c9033d24ae28c8de6921f037c0db48d982ee086464d88d903fa243c0cf801315ba24ac26485a30f8924ae4958cbe80db01b450e8af18c22328256ec003001a0764127824d0b7a02c2554c2b306151fde10c8aa8855b2ec45c482e7173101b650e806d0fee2b745768a9912d2287403687f715ba2bb467c82ad05fa19bc4ea86210f812bb618b880719f236fc0fb805d158a2bb4337866712d52bb63378667136a240414c8069028a2e1a574c6af02d12b764b48add13a1214e028885295cb01a414c81eb0eee013c5178bd087db037c14c81eb0eee307431e8c1b07da306256ec06d158e1fda55ec06915792b1e18b89b100d2259c55ec0df053207ac3bb807907d230623bbc29903d62e5a32ac7770ca9266614c896690bf09041a347fb805601c23fbc06d12d22b744cc80df158e06f442f82b30fee1fec06f81fb0b162af41874ac792a60a640fb8de300ba2f5c05f8d4311c126664b48add15ca266406f81bd05660c2c3fb87fb01be2b1a572c96915ba254c03681eb15c30a6460b4add80da0e3a560c4bf08492a3e03481451711258e4a68c2b0c3234d44b1485f80b22b023aec3f3084918a65cb8bd101c22f022ccc14517ae1d145fc4309996201fc12842ad83ee01746f180df1a8606f2036c30901be01b418b82ac861333ac036418990be09141698598820313e43ae406d943a04040e3811303120acc3148309061e162c0fd801300b2014c650806d15b22b5a036c06d145e2a3a036ccad0c920acc52d83470ee608e451385650c0e28bc5bf806d13e612941f74ad983b2156416e4309943a04040c4805d061209ec64c8ca08d631a8c3584629820218a43a04abb82ee0acc187858b03f601640cf84c90a360d1c11c8d1f144d1d066508a1c8e63162c02c81fa8c5310d405b8c7f0c43118419441898202201c6f1862112ce23f405f81888c432b14080418980d22dfa080cad90566040406f8a1d036e05d452d8abb061626cc1868ca10c92189c3148621068e1d0462e8239047a289c09b82db08d20624398860919a6156402f83ef1bda10da56cc1011362259c06f81eb11fa02fc5e98745028a2fd2569c04f15a601c256bc595196e15f43334ad3800a0372567c5cb1bad040650e80df02ee0404159830b02ae26cc65082b30c920d1c11c82db05ba2b362348c5e8203259c4d88101155d2ade37886b4955f01a45574101956e28744d880df03d605dc5718ca118ba148408089b300a2311c69f82b71a2e002c0eb875b0d36157c171410182ee192429084350652317402780710202345c00581d70eb60b8c2af85e30d3526ce02889b300e12b1e0a98abd829a2af40df49b383ae26ca562c1f71bc62b0602e8d42957b05dc55d8cc7003e0d1c04d84d30332021255dc1d702660b6a55bc0df05592ac64ea866f14392abe0f58b98955b172c6424aab8b06339c3174aa981b60a0a552c05719612a866df81f90ccd24ae325892a9537036c2044a71870229c254cc0df037928ce66d8c468cc702a412642678d8a02fc372826685d70bac197826704d202e43318a33033d0bae17482eb0286198c0cf80b904dd2a5e0a282ec95270cec16d413789f204da548c04f1a851f1e1dd87c6951b143c6554a8b80ba34d2543c00303ed2a0e0fc8c7103ee017424b4a8181be06fa4d9c02d05b525a633e8a1c850314841c18280881b25a447f840d1365299e53389b294ff0cec170474182ea1d041a3426183ae0984167865894f70c941c3475b8eb60b6a539c5ad0cb129c62eb85d112550a2e2c4842481fb0a7c07e828a94770d1c19485a914751d0e3c0814085031d0c14087c0934f257c0f589a694db0d341dc4a6783d625a2531c1cb1259297e19982da94b7193410e834694af013c03a4a2f945e259a488c0ad12211b8628e8c848d271a4c3704a2b81ae28aa529c36b032d292e06c8d2e81ab05e415a8c52819f035406740ab826602aa523cbd71bc6305a3b6c0bf06d61db2521c6df0d7528ee06882228e8308fc3a04a37825e04cc00f4a3382860bba517c0bf11f928ae068801e8e8707fc3a1805906510a06140874300ba067a513c33b05b9033e067801e935b26b40a388dc944b0adc2f7494b85ba0b7c01c81e2926720cc41b85488b570fe42d5492d856a007a495cc5318ba0adc2a4491189fa06323b9c6270ee5243e14288d9051123a662e8d45068d236602c81fc91970adc1a3488f8a6214b4319488d8b12018a437cc4b070d217e1658d6490bb00540b0485b8bd21522429c04f0651201e02981f68f9b08640008c5504991f2604182228f8f127c6d947c5849e1f0e16583468f83)))) (q (q (ReplayFast.packedGroup 6 0x5240a288f68a7f14fc29b863291831abc36148b19bce199c28c858b0c6522861fc8d048cdb146433648979b820ba2448c2db16d6078a403c50f09a1170e2b185c28fab193467a47778ba617642a4475982a6053400f450381b61684281805d05051c3e54d80808d3f022c45f45b18c96232a2ccc29d1275140e14482830b0e07f21acc96913a1099e27a8c8c82771a7c448808d125d020e0418d7c8103037c133864702760d640ba81bd01020e0c07ecc5d0c51020606f813b037a099c1ac817500da191c2cc80fd05660dec1a384ff1bd61b3404088d081fb16c438785030276099c1ac84ff0b3237ac36685ad05ae063404380fd13a11c3e09d891a8b63037c09d81bd04ce0d643ea85b10c5313fc0ba8deb158a168c05b45b18276254c33b896a86b32a0409dc2670c8e166403680df071209dc09d84ff1bd61b3416b82cd16ca063209dc2670b321c2406f82770c8e0e2462e806d071a0c5c0db835902760a0453383ed00d216c21f6c4fb0d1216cc562413b80da1664133870906b201a406f83ed0e1204ec13b838d07120c5c32385b109f61a2432d85b3059a0d1c1118081000a003404181f700e218a40f589b08b6304ec06f80b50b621a7e04588b08b632ddc4038b0717822eec0f589a7024e22821f6c13b071a0c5c49f891514ce185c0f58069100e23021acc8971216257c175c069024e1ab42d8426785d6099c0d1835912d2274a1acc67d05d6099c0d189d0815713f4055426785d6166403680df037a0c5c1c4813b0eee2a844b38a05042e0d6447f836b04cd0d6610b806d0b32037c0de813b07120c5c1ac83ed11ba02fc03481970d3e1aac36c80e90eb2021c4d184fd16f606321f6c59901be06f41c48317154201b409d821701be06f41c681eb15ca01a45cb8d1707da1fec03885f1031a336c38784fd17e605144774a0581be06f41c6831714411dde036859901be0bac0de813b071a0e2418b893b12ce085c480826715da26c403480df03d62b943bb8d170ff606345e084fd011e2812175c59901be06dc17581bf062e0e344b389b1016e0e0c550806d0b322af403483ec957b04ec0bb86490706037c16683471a8216a41118005001a020c03881eb0c51299e4858a21957a2452460cb9719f22ea2175c06d0b32037c0db81bf062e24ec1ba896713620bac6508a2085d704ec33788c114ce147c175869f1be52dfe30c8da696fb10fc23a8473093e341a5bdc11f02d51d7628b875c96671b0c58fc6af02cd2a665b58d8b05b5166659981750b32192458f84ff1bd62a641c180b718ba168c5624b1f943a19f458f4b6b85b6159c16f45998b322dac59589d496d719dc58fc59913a11d86159876095332a642cccb33034623f40368967163e037c3ba80bf01be0dc44d8838b0b31252e4d886c7995a285a198c6c706611b9e16e8563129510362e586e684cf23fc2068a6704cd28163378a0496cb02041a34b61871e0dd40db4b5b948608d2175c36d0dc61bc41754b5780ae056a5a9c06902d52d1e02780709687146c0cf4b3b9656274259bc3f30235246e036891b0cee24fa599ca81121e01b41ba80df0eeb0aa41c7470f86b21c3c3ba8758955b146c0ab819e8a070d941b689b4832f0dac62486e3032e09b42818aac96472bfc6eb4b1f852a24ea32ac6bd0ca924f61bb838e92030dac1b68900918324f404588c09633133c260847082770a6414e890a80db01b458c84ff02ea04ec32380df163e16d459181bd070631745624b2396462cae33b8a1e964f14843c04b238276274258fc06d1bd62c6609d8a80962b1864588c43b0aa714342a94aff8b9e2bfa356c6ad02d52c162738b049617346c21247478e8e30346dd8ba68e8f1d1c1058211180507d652581f4960b049c0c141f59bba176400f81f505192ba6027805305052b1e19d82cf049d2b163238435016e14842c1874295770b64557c24b03192a6e1b9838e8fef283c45f84e702d61ab40c046639b5a0e3a09dc06d02761fdc33148d98c8e1f1412784c305aa197a3fbc37301be09dc4b180df036e0a841b9831715361fdc2c388d88cc704ec1c686629523108c19449638c8e13fc3668abb1bd5198e06f813b0cc609dc03683170c8e258c6f181f7000601745488aaf09fe1b3455dc2d7059a34ac0c64aaf81be350c0db4a9187ca37ac32c82d5199d258e563813a91a30b5c0c64853988e2a44038475b8596217a3a3cb8f040a2e5a331c389027704ec145c37305420e3a130c1d70cc504ee036828b15f61c241bb838f0c8e258c0bb81a3086a317413082b314b62c2c3b9800b003a04ea130c377071e068c57d8ad70c8e05dc62e870901be0a040348747056e098458281a30a42214c5838d1500e21d6c005869a8e8f0d1c5858239160e2c12145cae906ea05dc468806d0c8e068c55782b3068e08e411e82dd18d217f425d84bf056605dc52d828b02262aec4a6819908490a2e159830d155206640ab8747051618b2557c06d0e12037c4b38b11158a2abc4d84b11900e2c1c4d881eb17c622fc0938a0e961f1bc41744b0b868e08e416d4b079a2e00b4007813a960b2e445d6820517312ba6468896380da191c06f83e5071606dc0ba84ff0d9a37ac2da82490e320b440c648d191a20dd41c7494d8b0e1772468c38f06e226c4468899903d623f44b18c1691a32534468896315d1) (q (ReplayFast.packedGroup 6 0x37c13e814d03790bce1a382f3050505360a683770c22188428e8669194e184c2e5899904fa259c51788fd0aee26c22fcc1750bf1188613e814d0c2232b4034896711fa285c3b68147151d182e46589ac803b00744b445f989fe1d0a2f3c3671409177e2b3860a860b04641a34015802a2d5a13ec27d029a03f40d1835881fb0e0c0ba864901f90c06180831882330c1408c45998bf204b45c241e59aae07942b1865884fb037c13e81be86570c043fb427d81be06dc13e814d06ee0e3c0368435016e1dfc1808a9084fb037c0df838d04f9005600a800f01b909fe3c0885b09ad09f613e814d04fe091c540806d06ee0cac6348659097613dc2b385398c6a19a213fc90f029a10d405b853915020534036827d0656246c27b827f027a166410a889d024e26322cccbe317d208145f045399a6218821f6c51d083a329a13ec27d15010cc60bb864918ba0fb213fc37715ae15642ab865884fb09f44874119823214e213ec0df029a01b413e877f01be053430882a884fb02dc21a817706ee09f41c7827f066109f629080b7086a0aa413e88ef060a067a29cc5eb05790db61b3853884ff192417b8301068e09fc19443318c920bdc1808a3a829b287c036814d13250b1627c80a90bbd0abe02e8c7a829b2cac0a6426f831a36041264215824a22e20a6c14d00da27444198837042a05d43a086470d9a37ac2af826f055e266410c8373068e0e3c2f382c506350abe1378deb0d9a157c32381a302ea053441b883300da01a44d18371071e0abc10c83470bce0b1617989d2855f23f4287836f145e1342137c14d051e0a844b381a306da01a447e8a2f100d08560a688bf0e820f9450184eb04dd07d66cf8dd50cb10536036869713261d0436685f1167624ec1a881cf03ea26c4158814c83eb24ec0e7806d0d9a367c6f5864706e20abc1b8893b039e0d4441b88330abe16b42f884ff0c8e05d42cc81a311fa0dbc16282330462021c0478215031a280c1a385b305720aec4998d8f026a07d2162c8fd12761b6436e8c490dda11b46ef8a170252240450742af82ea166406f82a90662068c1578a2f068e2f3c2d387c8829b0b143748c490346053447e433183460cc234bc06d13261d042cc88bf12760d4c04581cf159a280c34b86bb0d721b7c3768699046629ce2f88a72959b24ec0e788bf011613ec344865b0b5a17c411986dd0dda04946ef4ac584920632560c1570b410aae12482aa957b05541e08062955b13e468240b38166354212cc25905d12a6e2c48cb8953304a462c4a97951a185c502c6c30dea2812533c36706de26d2510c21706a21a0a502c2b1152d274e3bb8284934f12cc65549a3932623f44d8814d05620dbc30b81451b85240668283af07f21712040c51701010cc6320806d1276259c517899311fa0d4410b8901038205c419849698bce046a15bc353056e060a4afc0170022037248ac383122924fe0928166925f121c3fb491b86ee2456324817718ba31a42da8ac492170d946d248f798c205ca314c353024a18a40b945ed8bda111415e401d8a8a007415e48dd802a001c058470f8bce1c3a135c35304d6287245cc12911711fde2118d428eff0dd418d838e856f04b415b475f8a5a1772135c12518a107a60f4826a8247051c0b34115824604522bfc57f0a911c3e27b860e8dcf2c7c35c408384fe020a346c06b01e104ae091812b0d191a7e15c83468657287445f806d132613b4137c069024a1ab40b9426b84de0cac135465789da05ca0c1c35309ce04b40c1465586ce1d7a281c21906fe140a327c03d1a9d18a635c86ed058514e60a5850d05da37040ca4447839e24ea1ebc6ed0d850ade63082c6856b13b41ad865508650ab6128824f051b00d46ab4275802e0024058414d951a287a099c56107dd046e2e8877e810310941dd843680db01b446e864f02ea191c04080df037a0dfc62e8629167501b646e808101be0dcc08d82770c9e1b3416687d511ba13fc36682d7031a37ac301806d0822171208dc0810c22046c15988dd00da02040a684ff06e6037c13b864702760634099812f0e1e09c45548c47106e0dcc15981631552191c1a3821f18ba007c0ac8acc82c71b9c32f414d86e6037c13b864705660d1c3ea8c5d036e2a6c138827504e61c24554830d155a066c0a681fd02c614e42968589088e2b043238c6909ae0fcc2e241fd8cd622420b1c00b1bea0b7c01c82dc8277061c54c411b81020dcc46e806d01be046c19d81630cb61b3432c84bb097e13ec0db80b50276036c14685a307ad058e08d82b5056e237430182d10c9e13fc0d18deb031a104403680df0b8a058c29b862f016607f40ad89b100d20ab2059c00d000602ca327c8dd0c9e01b448586570d3e04ea32bc8dd0e121fda08dc8dd00da046c3738658823702041b988dd071e191c036811b09fe068c6f585ad11ee063408f89b111fa287c034848b82d62304546411b81020dcc46e838f01be09dc323834704e609d43ea8709036e242c32b87190b42147c1f9842509ae122c08d490b91ba1c24036868902761fde45f8069141e049c3fb469f8d3e31b247fc50f06de06521ebc5c507ae180c5e2863d178d07061b781c091ef2a6467e8001068d0a36585828c84f305dc1bc82fd04f22b7413848ef82ee192469080b6813b087c04e876e91bb287457880809197) (ReplayFast.packedGroup 6 0x191c6c0804680c30a1412f895a80bf0d0c030404796321822020c64d0c8e1702012c025078e166a012c02500be01041e3833f15ba2d24367864f190e35e40808af1008e118c23282df00ef149c0888d76804b010402f8077078e321c012807d0a4e294203ec3cd0a4e2d1203bcb07149a0f245244025804a010402f83c7067e01f452683c914a201dc524407d808200941e3833f079e0f3459a8b4500ef1b3c3278d79008e04042318465037e0e3416f40258082017c1e3834300ee0f2c3678c87014e0094088825080ef017c03e83cd079201dc524407d8082017c52683cf166a01de088804680c3040c087825080bf0f1c6ae404783aa1b3a020c3ff00820f1c0238d790c7613241cd81c50982193426983450ad22a6c5af84630c7a2dca023c64b0c922ce402385891681011e31c8b1b081e2cfa020c39b0c9a192c0e280410a920f0c0e2864b0c9a0e6c02085490b0a15ac26484c109a60d1454d896907fe0f3c2a78391078e011c51e8a6514ba107c516826500be0824520405f8386170c52c859f0b9a1d943ab85e114c2103c5224047838a0e6c1a1833f099e00bc03a81e30626348c08e801f1b8e0312020c3ff079e0f1c2b385630a9e0e4420f80470082017c0308055146a28f45288a5914c228b42b8841d14ba167c132807716ca299203bc1c30bc20b9c29586d703dd011e296841f0ace158c2a783910742134c26084cf078a107403b802f007200d40ee8a5114b229845168a5d146211d40c68a29082a2634241856d0b3e112c200807d146a299445789891022011c2f0812b0a5501de29683c50ace01dc5288a61090618e453243ff861e01bc52a83c719b90c3e0e2855d0afd0b965b28339067e0c5420f841d16ca2ae419f8165154e0b4c187404396ca2db42078b690bc215541c883a100be1a3c2428c650ed215ac20f8aef16ce2a540e1804304ca128c17281ef0da61b543ab869d0b3e2d8c1ff8a8501c234f2251c4c1099e324423a84a292d31934325839b12d126b66bc846513592dc632586490b1618b25b2c64b0c9216262c484830c592d5e5a7863916a1177e31c8b7083ab00f41a181d4881f192c32382d50bbd075620781d504a115fe326864b073615fa58fc4010749170e3268647048e170a585c41d14b92c1e1e683cf16692bc65aa83cd14a10f2e5288b4507962ce2576c63b16612b9658e804d15c52b765a48b3d07962952566c565145d098e1b1834905620e1c13187009563049c3738b0494e319245384aaf86ee19a254bc145166632aa187cd1b0226077c1bc8409063e0c3a547c3f319110a3616a828c950315e466145758802009c2ba8d0a94ff19c450a4a53830228ee39c8524945f13bc24e8c4c940b37fc2e0864d1a5927f64d98cf7032927ce0b98cf708d9199e1c0866687eb16cc1fa49018b72180432f47318e622402496c92d079e0f34616491b82ea1d6c260891a8c3713ac30d476384421d8a4e9c3531bf90d061a080010b5a0942343c3570d0d270e51b8a6305c12636242898c91f7141c284850511f526b623182de93470d8c236499980ba334a374c0bf14a5124e28b8492898b1314374498d80be0f124b4c58d0a9124b661783cb1861246e1698aae921f2e9c5d083c91745240663f8c4303f1054e6df81fb06f6054c6a148f79a261092465c1c5119523be27f865e906720cc57e489780b2225a3b0c1770ec11d262708748906729141098b248df320cc37c48b5916a30fc1e58c409197072412748b9916a2ecc1e48bb4916b0f341e78c38913b137426d89c2912f378c6a38d6a90bb15642ae82dc90b737d432f4833956220cc1048b9890672ac45d64807900e2e6c1008b92900f08341038c0688bf137c27084dd11690016002800301b9115e22f845680eb015401780748f931afc0ca47418c920acc64142118e821f24102821117311f265c8820b18091d066098c2304062eb237ccc17173e082c61440338aba15646678255049e00cc53f46f182ea317449683468ddf308461a8205041630440178baa8dd7137c26e84db13f91ba626684248dbb2fec5d2816517c91a6603583d08d2f141423d4447801a2172131c36b02e2098a198c383066109f627b8c6883eb07d44c9426b86d611b20fac27d03ea06b445f41f583ea18444b3851d04fa069c47e836b06ee19a4309844713620ac41358db085870a44161444783ea18444b3827d034e23f41b58cad142e0f5e0a3846d118224fa182c177060a067a179c6cd1b9637aa0fac1f5035a09f20fac1f513250b0e10b826883eb07d413e81a7143e22fc47e82c3136107d60fa899285d3130c6f4800083eb0ba413e88bf024a1d040fa83e5140613ac0b986b90d5e05ac164c06f085e27ca143c10704a907d61b8838f0c8e22fc0928353106e20cc223893b03ea0f5c4b380cd059216b400082f304420a1c2458a0f0bee366c0c1448b89ee32a432d428783e6176414342c9824a0d4c32c8c690be2136447b82c887af0a4410b8bdf027a13dc634865b0b5a17c4377823085d3044413e42c38562049416182e90406122a161c2b106a6049454683d705850ba61b7814505d118d60a38b3308d909ae37986a50dd618d413542b78bee0ada1b4c369152d18d61a9812502e60b1c26c85f10cb518866248caa85d3225c546426398921bc437c819104c60ba213ec883029b))) (q (ReplayFast.packedGroup 6 0x1d6005852705ca108441b82ff00f60f1c03a8437018a0f1c29d839b073213ec3c0816d03c210f41d4407b901a0bfc41b82e50a8214ec21085dd0016109c03d807d06e603cc0ee81b70fee050c07c81ef10460db435c86a50d5e1d340b38525024e141c3d741ef873a0e641cf845908ae07ba1b6c82310321e9c3c681270c350bfe41b864701890b96210800b085e10c4009810b01e6191c084c78109ee129a03ec07d106d01ee17f864706d9006601183430542093a005c10f106e0ecc1e1807b084e206421185db0a3a19242a085330732002c0ba81a303ba1e0408485c103162f6c5dc840117b9002e3d383b701be01ec2138019001602c41e18377021e20dc40c84230bb6023433d88451772042417287f709ee208c33583c487870f0c42543c5824e2ef21e1c10f0cea20da1dbc07b085e1e32080c2a10201042603d842f02121e321d9c68110010d16270834485ff136417f81750f010e9e58281270d590b960bb82e4874b201c36e436d89be137440e43458a4a1ce44e943398d7e1492189c36b13e50c3e0e782b10c510bfe27084dd0f390be662486e885cf297c1c742e58c922c9a16fc1831b721142146c06f02d50a164d18147166509e65c88265871a2e3a12fc1451799041e08f8106841713f4052818c820f13fc083818c840f0c5c4ce41ef89ee11d20f1c2b10c320db20efc4f708e10776323817509fe1e020eac2b3062e0dc41854189824e294a09dc14302ca067c05c80ea80bf05d4279805e823b0a8462d410f885a01ee03d880c82170444083804482131eec05f87dc8207083c1008c2480f7004c00583c71ab201ea080c373197501f64008679109501ee1cc839b00f622d41e3853300f903ce2a0853b0a66151449980c5909619c4422407d8a76164a03dc5330a760f1c1cc839b1172164c5db407780c22b8203ac013001601ca030c08d1b41017e32485150f01012617c8d388087168c2d38288808314b429b85c4807b24b448740298b461d7c2e04027821606f2011c0290046193c01382d5164100a60118027005215a409584c1099e11cc01e8c8a80532c84013c0230c9e0cfc01383df1359009e01186cf03aa008c327834506721b3c0c48076804b05f40dc4023805201042d68023004a009c08e8b48804f15741878a4d07d636446aa805f00ea2d32012c023008200a4012864d0c96130432384cf038a009c59a8b49072215442ae80491ae6103c54f8475169e1c44225870b008601f42a440438ad615ec2be8581169a2d44573859f0bc2070c342402780460c3c5928027061e008c59e8b55061e00941ea8b6500862db455c82e51a362bbc08882e700d221a2013c023061e2c2410380f315dd008e011802700c204045854061805229346af8b44804f00a40138049081e18f45a7404980522c72013c023004e103c20e8b6f0092082c57a40499a360bfc2ef402780461074596402380c2031457e8061018a042403d8041148a043c63380410a9a009419f8b1b0046009c024810314f1043e2b6859f0eca082c0878ae2818b01ec062410f9a1a044a062c40f018a18f45308b73041607bc57b40c5881e163c062410980f600a45268b1d04162b9c0f7840f16ad040e1fe8109048a02d409d860c80f700a40808b03021e01d41f48b4480eb00bc2e584d30992295c212406180c2040403a8213149101d603080410a9a00942ba8075042628a41468a61020618e40f78a6480eb0a3c2c7883280c300a402080250a9a2cd42ba8a7d0412084c5738d611499010601480751696170c5818041169201845268209163a2b9c69d807b16ad01860208b490b86084c58140418b862c0c2b1804100c229341038ae7084e3272030cb03004a0d0c19c83eb07b635545738061169901d60e2830f00ea2d8c2b185c312d22c245778207023b040452a4075823a170c03a8a59067e2ca41058af30226346c13c82ff03ba0f545ac41dd8b1a326c26484cf0d96362424a407587b2043c03a411d86860ce4294810315be082c08081dc820708241098a3d02030f6466e40f386860ce4294407d8ca2209a023c0f30ff5009e0138b1e8053011c31e80288097318c292404780fa04045924029820201f459281010052153c58d402980522d742b38046805304045978d810ace15bc0808103004a192c3238b3116362a74014860908920e9c3858cb5023a1b445b88ab308ee012c1db411d8ade0ecc01283390c920cfc5728ae3076e082c23b8a450c6204741854101820601f40f1840f03be2da45b981ef15ee082c1048a6102022c4a0efc10300fa077c31e8b6c83df192c324858b05fe18ba0efc1e3004a01f40ef863d167a2a9c388870b196a07bc2c58cc515dd07be32586490c5a18bc23b82ff15022bba0efc07d004a192c324812b05a6077c2a5852d0ac60c6c31682ff08ee07bc31e8b3d14aa2d8c57780231502081c38a8b0918ce09141d28401150907be1f4805f00f1078e08183b3004a192c2648649099e2ce45af840f16ba078c551812b0a5a18b4665862e83c70ecc32584cf0c9213243a98aeb0e1a1c42081c10300fa078a081c07d02062c920f1c40f0189077652c85c31481047601783e90625040e08e8102825700e46b8411d881e184c576410380fa0312080c3e91a49031631d863716d101f62cd83e70aba16542be804716be18dc5ae40478c96) (q (ReplayFast.packedGroup 6 0xa7c1c08580853f16240d285890a8a16741be858d1bd6164c278801b0022056c06f895f070a0a7c3db87d9028a154414d8bcd17960c6415588d08b3b16042c645938d9a16222c6c58d0ff9163e16b83188b1b06c42c4c5890ffa037c13a86470392072c2c2838b05d20d1a2c4c58104561f2a2c2c1c9038a0934022456982ee191c2b445818cee211a2bfc541017e36521cdc1c702da0a841b988cb004233941cd4575838e071406245718a1232aa2b7c293070d08ae0bb822a873f051458a42c1828a2ac215ac679108d0a46045817e845719240e481cb07060d1a100c67d108104e633a8804815f13fc0c64045815e01141b9837106ee0dd4008801b02721f443df87df0522056c0e382b48273151c022837706e214f431780af06e60dd4008801b02b604e411581c7038a185c0a28bf104022fda09cc61702710ad60f5814517e504e60e38c1f17fa07ac0a287b2815f01141b887ec808b02bc0228649027208a633d866f107904e602280af0c8e192407fc84d0cea20e2057c0ff073e01143248009002e04e40d981b1015e08a42d6856f056a19bc3c942b58c920ad433787e6856b07143d1808b056a0b04537456f8c8e1f943c787a90116049453540ff808a191c07f439f871e0c5c02285470c9214f4317856f0c8e0e7c42686170fdd15be0e381c5162e2b6c1008af8873f011432481c70012004433787d10cf620f40d980710f260a741cc439b838e07141cd8b091586081456f439b838e07141cf839b15a103fe32487cf0cde1f42022c56f039200440e5834702ea0114004801701fe02ba2b7c1c70392072c0e28479068d15b61048b948ad7301c1048c14804307240e588cb00420d1a2b4c37518b9155620d88f68273002400d81b1027115463c480bf0fb1153e0c781b48a9b13b44f942758012005c05783e504e915160ba864718b914ce1ea8c9885771894299428986f208641448175068e0ae415d82ff013602a400f452b8512022414140b180da21ca006c00d000602c2294c6e71365052e0a5861906ce1d521fac22107e9138e32383ae87470f3c4cd8529053f06bc43583cf13361fb40d288df06c6138c4db852b05be1b341c085f1129e0a6c05f83a30d461c1c21489a5070e0a7c1a48544874703bc03583a28a5726e41e786771335138e1e7867d13350a7e27187ed05be0a7c1c0894e879f0f3c0d889b0879f0f3c33a89b8879f06b443581a311be14242958c490e960f3c292454b898219a21e7c4db079e26a22a4c6250c3e0ea22a2c9710e1226a22a0c5090dd114ee0458b5b046d0f3e26e89a509be26dc26c84e1114624043f6867513721b346f585fb0a3a0f3a29bc3bb09250bfe10c82fe80bf086402f82a305ff0a0c62d82ff049911be28a8aae82bb11cc0ae846e8a671464332452b8dd218444a743259666065214fc7ed0766266c05f829b053e1ba42578325074710b44cf4325874601ac22680ef0d4e1cca14fc29b017e0d8c3628c490dca1c041c3829f064a245c13685cb0a6e14ac1bb899b06ba1fb428e86650c261a044d884f118d216d40a086250a6514de32d84bb09e226c429b8ca70d02266a29bc65b09ee26a436688a30cb216ec25d84bd0fda13f429b89710bee04b421d89af0c3e17bc19986688a6f18444a7836b0fda19642dd84fd0cb613dc4d484bd144a184c30f85338a0e26ba295c533135214ac4cd8dd70fda0b7c4d8850907ca269426e8649084214742e785d512e219a42fc88a31476060a299c7ed09ee31a42da83b70baa1b82295c7ed05be14a634089b085bf1454278866909823212096c4e7025a0b7a283c147162113f62ea85cf0751133e2be85eb075113260a687848983160c63485a3028106162d18585075103a60748c450309128e288846a891714243e48524890b18cc3a0862c8017002c4e144838016216a232c00b14c5116600586f088af002c245444b801628da21ec00b0eb1109600587768237002c08d442180162bfa20ac00b1645103e0058b008803002c52543ff801628aa067c00b019d0f6e0058a7087b3002c47443d580161dca044c00b01110f3e005869a879b002c6fd43cb801637d2098c00b02610f260058dc6878b002c6de43c38016331a1dbc00b19510ece005865c8283002c0a043a98016152200fc00b003d08b632686470aae1702114c02304522b0c53a822d16190e7e011820f04122afa109c023041e084c51c439d94421c0a1cdc20f04022bba160c2c114d508ae3d982910f6108a6011822904562b52114c229044e2a22115c22b14dd0e660118adf1586080c520436d887e12742374181824e06021a1c3770cd908ce0e7823285ff002c2b1808885cb001c66c405f84320a8c144400b80be002c1d98836841b0dfc6d141ef8a2a1992079c4670d99002e02f88370016375c07941e18a42329a084c3710211077618b8c9282db0dcc150859c821f028c126410b86ae2c12084c3171ad503e61b7846c80eb1de403a820f0402308a079c675109501ee1a1807a818b0e34108407d841a08041078b9c80eb305c1028c2880bf149c0874013827e0632005c0750016147402f883703ba19ec422400b80fa004c03a851d106e19ec4228649001606dc0bb83830fee07bc25284870cd1004e03e80750a3a10bc41b867b108a01d4324800b0026042c084407d8a4e002a03dc023049d) (ReplayFast.packedGroup 6 0x11f43d284ff04ea140a23ec15b089a20c4417847d0d021fd223ec7a508af13fc25c444d8cf615d2097c445029e04bc56443d180c2137c274881482b7113422b815b028e11f43cf850b07a21e62285c15b028e11f40a4814300c20e140df80df0a3d11f622b815b0a06051c29a415b88ae11340ad847d0a1614d60d187b88a17115c281c6810ffd0bb62a882ec88fb056c3cf83d10d021e621e8c7950cea1eb4290825f0cf61eaa12fc4f704bd0656290840082b70e4c1cb850508fa1cf4364873b0e3e05c429a81950caa23fc19683d109b2137426f815b0f5a1e643cd847b0f55056e47f815b0fe620a4409882508f71474200415b832a0dac47f884907220e4c0ad847b0d3212e440d8427101d12e628e825e82b7200c3f487d30fe216340ad447b835a1e0c3be87910b1a08a222bc0610f4211ec41f806108ae12e43da445780c214d428684570ff21cf40d686c90f0e1db430887d688f7142c03083970726185433b847b0ff21cf40d186c901f21ed2229c54908a511360308503089a1ed43d080610973068425c444d889a136c2858397072614943a587350c2a1a5a28fc7950ef61e5c28f80cb18111136281844d0f5a01843d084db0a0a140c3ca8397072610d4309804b80961a5a226c44d0a8e1ee42ba867f03461ffa2bac061106915ae0d187f88a8f1ef4030883b03461a0440142ef83d60bba226c391072e151c28284db19e211342a4c5f10d99151e030883f01fa1ed2281c061072e0e540b885350a1a051c22b873d0d221b240ca832d0e46136c3d087f9035a12e60a6878689070e5c1c9854681df051c2a94077878201ca030c07700c21ffa03bc1b100ee06cc3c540778a0603bc0d583fd0972120c2a487ad00ee213a2a4c3fd09060e441cb83950c821e940b7808d08061c9439586fb0d7a143c21987bc897331ac2d688490c82152425c87a48a93143c3dc450381de06cc0d8804507fa120c421878b0f4a01de1c8839500ed13061c6830c8907120c3d584eb10350f461cb8393098106a6288850280c30184077c429102d018603081af0a9210b43c5880b07220e4c0d487b90c2201ac3ed83d1017e0a6c39086a701dd01863d2806108621e2a2b4c3ad06d9152633b8848835306940d487a500c21e2a2a3c4211afd150e1c883930d3114f61c88393187a18f461d45358a1a115c65189a28a670d342f2817289fb0e0416f412d8bee04b2260c4210e6e11f225cc16f097101861c8839514da13ac03040098546002225cc397072a13ac04686fc893305c41cb839509721b240ca448389da13a43cd447986fa0b7a22bc3970726051c23e4455862e2aa2229c45309561152225c6730d0219cc33d867513b5040e081856a847f08fc207443d819e067a212c173156e1d52210c395072e1aa220ac5b3003d10061bb84fb033902c6058898084072eac1018c10809b013424c43ff87fe049409488aa87ff226c093897e80bf157c2d2801e8013002402f419d8012067212fc00904bd09d60048274853f002414f42b580120ad20adc00902b50f560048532830b00240c243cf801213f21e6c0090a910f2e00484c085bf002416f428980120a22005c00900150f26004848284ff002413f43c58012115a1dbc00908950ece00485688753002421e439b8012109208dc00902350e660048420863f002420a422980120f3a100c0090801072600483fe819f002406741c780120f520e2c0090afd050600483cc827300241e54131801204c207fc0090791037600483c4818300241db404580120eca010c0090281007e00483a8802f002400f40118ed6196a004c011070a002400b853d0a6a071c0e481c50b2a01d418f831d0b02150c3a084f118d2030423c40118ffa002432380170a7a14d40e381c500420e240084009802e080402280090736005c06e87d905321e22004c0170a7a14d40e381c5001200462ca80748013005c10081c700120e641c480208013005c1008045119616b400081390012004403881b3045203fa00bc111002d150e34085350a8614f42a38932802f14f429a80090022005c03885950ae9005e00b820184021ff2281c43f093a125200bc0170f11139e1bf812088cb0a84281444183ae1192183c3071b050de615c8de482f311045474161800e000c0b0405f86f2086414181f10c8e017c1e481790d3d017e323837904320d0464a805e899f008c42f439f86ce0e7a0c0c4e70301054e23081528397072c2674593805a311a251c49d094507761b881dc86db13bc1b6458d89f624022c2c3a3114515fe32387428ad3191c2fc455186460bc200ec1cb0039152e1c088b082a7161c0a9454582ea258a264c0230eb5103e01187c287eb035c55e43cf86fa103a15ac519193e0fd42a4429f8a32152433442758a32097e1bb819c845710fc24f8536833b152c653415b9a52176c1fa83d4827307240e5864906ee0d1a090c647068d03762a18535039207141268121119500860108044802f191c00b82e918b9006e046857e802f037c06e856907120e2c1b983710b0a09d400b80df003600440ad83cf0f6e0ad412f40dd81ba0a7c09c40dd8456037c14f80dd06ee06f206ec22b053e037c2a240178022005c0ce80dc827304e426445458a8a06da15ac5510f6d04e615a81388993037c26445898a121c6a155c35307710a7e2c685890a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc0e8818702a20de208ec11d0a3e093a071c0e30411040e0818c0b18320814619459f916a2e02101c20318410b3e16783468b3b29fc5094465958211921aac355113d163615082191b6e04722c0cc7d049915fe2ad81b68adb06640db41f99b3a095203ec06900f907de6388de31b7e07dc0fc8a8a8673142419c85408427084c52a407d8e8e01f42b68b8c84132de41048b74825709342b5812a8aeb2ba468a456b84a2158c1264077988e14dc03b84928787296c00f430782a20f0c18345598cf625ea163c2b1024a0b1a272c4e50d0221b2272c4e50aa30f942a1c6810ab1139629184e50d0215242ac84f7122a06f215dc5d505751396340889d09ca15242ac861115f6151c47185510a8515964bc89c9114e03cc4cd45598cf6275a272c4e507c11546284833889cb1a046b184e50a9319d44ec44e5995a02dc21a838301fa0c642e484e5125e30da2a3c0b7086a187c1e7454392aa1504471453d8cea285229ac12713fd0f2627d83c8897b046c15a44ad897a110c32d84ad18d1139e10c84e68a3f00d466443df888611d204fca91016d005e0e483df013e005a285c5b51af623ba281c15902a2005a18ac461062913964e5897b0be625d218ac2b30629138e2de85b7003d0f7e2718016807f0fa41ef803e828305540a083c30109004e25e8445002510f61bf843c89c70f0c3b744db8152134601680ae8973131424941d181360742256c5bb0c1d12662b3860e890b136c26e89fe868736fc0fc8342882719ec442432b8cf6240a17dc67b120d05ae4438671110904fe0ce8c8105da07a41ba8177032e191c21a80b70b0604fc10c82fb051504fe4408197033a22f448a84f70a460f9409f832b051e28045068069011a049c07886b102d50cae05b843503d20dd40ce832b16c104fe2918197122a13dc252888103d2067445e8435016e160c1ba817707ca191c31985e30bd619641a3823d0486280404684131785003e0078003027d120e25c82ec88430a8410c826e833b07a40d88881033a0ddc176814c833b07a40d8819709fe067450b82ed8cea286a136c4ff02ea191c63486cd0abe16d411e871900220b44307419d8a3a06720f4c1e9085210820f4c9cf03d2184417641e9939e10840cb888103d228044b2836104da22f41a685e514d909b6289826d05db19dc50d426d81fa11e447c89af017e0d840a282ed03221b1462486130dca1c04136866483a70fe406041d18152005a01bc1d103a600da23ac5bb0b6a007a231c0fd03791086440814d0842114e4e78679143510860de8421037d113634089ce884303f40cb4413853225920f4c9650536273a01bc1e9006d07be17681910c261b1462481ef0dca1c04136c5cb04d90bb61b1814503221b0c62486f50e020bb20cbc1971431100e3258c94865f071c21a4037806e1cfa0f4c0370d15065e33e8413139e0e5c21481970c22100a0cbc881117a0d6c1cb8403095a172c500837715c206ac35a86b918921b8c37688f912ca0dac05f8191028605144d781e9132204942fa82c7065e0a640cb41e9840e075414781e8846b085c14a823485f70bec63a4413872e06c44e744038cde286a136ca7b04d90f4e2d8848487a326444e988bc872f0e540a68880872b19ec50c4393828a122a1c8c0bf06d601a414c84d083bb04244cc81dc84b31b0436186830dea09620e2c5e71955012e1e58185092100de1c98575072a07141c88377006e10d430985cf053e20b4282804a806f1ee41c88377072a071401b832d8b9e0a7a01bc82d07220ddc01b80ef8c26361201bc5750a1200dc270816f072e120c19680ee872b0e446eb8393909219d42ba41c587260e442ba86751092071432c85570ac20fb429e41c58a5e0e4c29683c5104204e40e287e2872715d433d88428723140c2ba404b806e15d427083970726012a15bc2a7040d071601b8397025907062218a2482b7192402d81c509ae169463440f385620ada070c51b0282067a030c57d0b2a15642ab88ee806f113433a844d0f4a056c030882b00c2147c030850b0f6a00dc40f845302521f840368548806f018428587b5035a1e1c03687e1006e0da43f5403780c203cc28587b506de143c0b88641072e0e5407080370df6126438e814302ca145c0e087c7101107061c883930b220f4a01bc06109f206b43c3843f02ea00dc6fb8475101214d421f806107a220ec32385430a2e34141fc871d0182312431583bf11fe050c24d403780c213e40c6843f02ea00dc0e084730aca100c1e883ad1076191c68283f918e618ac060440380c2138c209883b075e194c5ac41c180c2118c23e84e481c3018407984f9035a1e1c28587b502ea0e441c9854701c20f4441d864708fa17ec3008d0507f2007c31583bf098e118c5f540f380c2142c3da8175023e114c40f80f30a9203860b886410a1e108436081c1072a0e5c37d86ab02d61c9403083910a8e038420188148a9306b43c340f380c2047c28587b50a1e114c40f8a970fd613e40ba854707a220ec32385171a0a0fec0988159078203cc6d9454780c214d627184e58cde20ea229c50f02e21904030839109ca20ec22980610e661acc0b581ad00d21e1a272c397072a13946ad8391072e1394227451f8cee1fe2285c0610cee15aa226c44d0ae913a624f8c7288fb02bc27f8b7d11dd1136424844d1086) (ReplayFast.packedGroup 6 0xbf417a84cf00f900fe18d81f70df100ce27f86470776145c1f380610aaa12e2017c4e50006068c1ba802d006600bc6a180d718fa01e40e583eb07d2040a017c5230ada055c04083fb01c200bc21b83eb07d22a0c081403389ca000c6f0802d06ea0e3c0d1851b00ce148c21b83bb006602e40cc822b0cea012c103813d06f2072401f81db00d2014424d8443095a183c027859c80a3188c31582f6809f231c5118599132d00fe11583bb0a3600fc398807d07ce0e9201fc675092e126c01f84ad010e167407586a10d4a0604463404b87760dd41c78de30efe012c03e83e7041214dc02a84968067148c21b83bb09ca00b41ba80030102156c1fd80e100e61dfc0eb807d07ce131c3b885570065012e0eb82cb05a637940e440478c8e091c11c807b18d219641a381db03ae1c3a016c4e500a2034403c804f00e231f4002838d0332072c1f1802d009e011c02541cb87761cc41f4849682ab12b424d407b8c8e091c11c807b03c9034602880d109ca148c1c58277036e117c3238deb09fe09240c6826d08322ab2068c4e502aa014400180d101ae0dd40bb859b1a120e340cc81cb07ce080a0e5c59b0776145c0118247047215742d583470b2a072c220820903fe126a0aac52302aa06dc02880d101ae13941ba817702aa145c291838d0332107c20c8437045609ec39881fb112e37c4171427b8422008c123823907620d1c1f7844103fe126c26b85eb0a02126432c41ff89020c442f6415580a2106427281a302ea0e2c22f8deb077a054627f826d1589014627280031bae145c2918081099a12fc028859b07760f9c2488caf0afa196c2ca85310c5e156c22f405182a2139400185230102133428b807907760fa4249849100a2164c0ff807118fa1fec1c6804a82a3148c0a881b702a213940018523010212fc21b841702aa12fc0c6838b08be1b3413683b5093e0fba11fc4d309aa01741834155849231a422f415189ca000c291808107f6134c26a84bf0a2e0dd40cf8073071a053c0aa841b086e054424383ef191e08420a8c3750a2e067c0a783fb01c201cc26984d502a1054e008847482a30e342ad8375042208e40eb8d8705c505062af82e081c719ec505407f996201fc12640c58cf601ac4fb407b859e1962001c4230005003603d87c5071d000e00184e50a4603145b0857f063600346728033196d0036062800d00f20fa420e8523000613945b0831b01c600bc0ec8c4704a62aac24b40e38006003403c83e9197a040a006c523018a038c006815101c6148c00184e5018a2d84033831b02820e2411f4141800607dc03e40e58cea25ba071c523000613940628b61036e0e242ad81530efe05040eb833d0e8e039407141338cd20a7c243813284a70ddc196424386e2100a0c2c4df09ba19d450540c589ca000c0d18067074606142bd85dd0c9a168c1fc8deb155a031419541858746339c66884e50006145c033852304f6094c32386cd1bd613fc1258089030a090c1e582dd051e01d216ec3711b1e10fc0ac849a851f0c6c1c4854484f70e8c6738cd10a2e000c27282530d9a37ac27f80af030a09bc1e58335071e1514687846b0c1d094e27282058346117a062c6eb067200a633d896c80270d9c245400389ca000c0148013048a00343fd827b19a232dc062401389ca0e2c014800319ce004c2918205036e008c28b81770ab6067c0a08347029e075c15e42058052000c6688cb719ce004c2918253011206dc28b84e5033e05041c682110476164c025c03f0ddd00a6272838b09ca068c00180290492012a014c517034600a4025cdeb08bd00a66738cd100521b3427f80af04da119c21f804a8007145c00984e5051e148c3248377195a19a41a185cf079a0e8c18281d915f6000c00687fb05ba067c1c684870405000e2e7851709ca0ddc33483cd0a46004c3248cad07460c1457d81d906860a3c6ee825319ca157c16e80e1071a000c1028210860b0c140db43a38b9e145c27283770cd217540d183b308bd0b76195867b118a25b400d8a068477148c21b41378cf6284a009c2390436087419a833b09ca148c0e28013074633446738cb7098206dc2728239047a08ec19d81371bd618241c682dc898303841c682db005a08421d1c5170746087419a829f15f6117e19585090cf60e444b643a3843a0cd414f8239067613940cf838d05b62b64144c593042107160fb8cad1299004e10e8523038a33442ee8cb7077e160c1d181b7066a0cec27284c10a2e08e411d831b0512125c2488cdb087e004a1d1c23904360cd427280e1071a1bbc144c7670421071628b823d066a148c65686690c260a240db8deb0656142433d83a3038a2652207c22b086d0a262728335195a0c6c28b8669047a086c0d180e1033e050c24382890cb232bc37742898a2e19a43098cad08be19ec462896d136e26541b2842483e30a8408081f10511047615082190239019e000806702f716b40bd43c3881e0932075c06901d50ef632383bc85ef0bdc1e143bd89ee3412184cdf10b290b8e0348bad176218e45d7424f89c206220efc43f03bd05066a1814f01c20fec0a04209877a15f424b42059a2e31f41714187833200143a28aa500ae3304184807f1b6d01ce2ad8a8701c10156221862e806310fc018805500e500c6018802d08e1015602880551b6505660ac81518ab6)) (q (ReplayFast.packedGroup 6 0x1aec35c8047024e1ca439784b1095e03d62038a7308a1038e0018860803719d40308003003624d443e80e3007a085c14a833911e6068c45b8def00ee1ae435285ad0e5e1d3463486590a4a13dc2f884af13fe14d4228401b81ea00f433a806101c6000c0628943003616240bd401b842e006c482837506ae01dc3a485ad017231a45a184f702862ac450a40f580c200ca071c67501c601840018675007a05ac06280f505f6250c08081a3118d040610b80770b5e288a07ac5891285018603080f5195a26941b28393020200f207ac06101af19d450440d3828a0c92030c03d027e046413a84ff00c2034c0d3888881a7018408c803d027e035c006827509fe146412f81a7015223d446680d31b32015402386bb0b5a03d206bc519195a097c0d388f511ae03cc46f4061823232b41b5806107261612030c03d023204fc28c8ca706ee19a40c3836b195a035a006c51906ee19a4312861f04ea130c153806108ea087400640d78a121494245874d028a1a9406b85cf00c1061e656836b030d062628c83770cd2189430f825f054e11d432c860f0ace0a1a0c3c50909160d140a2897082f7231c0d1890482f314242458345028a25ca08cc03d0cea04640d38904823304fc33a803d02f605e408c89970e1204340abc111040d0436284815719561b0450a810d128505e60bc817b835a231a0bcc2a706d605e41038393137105e62848159868a265a0abc5091232011c4d54155824e0c920a9c67b140d04fe01e813f02a3069c195414f8cf6250209fc03d002a14641bb86690c2632b4284867b136e32ac0a281318d8604ae37a82ee823314241a2411386ae0e9a086c6a5021504060d388f081eb1ca46d540eb86b60d5206cc8950e262422033c647015a0fec27b817500320efc1e080c100cd035e2c28713122d034e466871311110346068808d011e222a068c57310a1031614a8942815b05d455640a984a6375a04dc353058d01362bc804c812f0dc466040818c9605e203fc54306b101f618182ae80f7000c09f407786ae14ea039c36106c6234a02bc1390cb500f63408073007a254446784dd00ae32b44a3807586ce0e4a039c6810a92271c03984dd195a0dac2458145133501ce01e88e280cf04c423e406195f60f3201ec5430d0200f44aa40578cea255a023c4dd00ad00f602385490196156c0d08547086a0ca41408487091a123c01e806109ee37fc13e40618ab6159201ec0550ac2155c2178111021a26f401e88b90b3e22d412e8b9c80b30e0c050809701ea038202bc09103110156301865880a31a34024c4dd0d421a8c3938751080e12c429240478d02150c2a48523007100fe29185430073118c0df4035876e02ba015c1e7007200d4057400b80561342001c00b00061844019402f800205ec1a0400b8016148c13b84e503ee0dc401783e5007e0ef420c8048807f07dc1b885170226011c1c7804b036e1cc401f8157112e0552023c1f7062e12b4023404983ee09dc01f81b709f20b1400c81c5010208fc207404783ee145c0898cf905fa126a017c00b03ee32b4017400b808e148c13b84e50a2e002c1f28049087e13dc3848c690cb6006406083bf00a22d8430e807504760184274405189ee31a42dd865b0e1210fc323827707120c6c02884910936119c0c38159015e15fa024c00b07ca011c272852300920e3c5b083351bd613fc366826f0b76092c04d8ce100ea0b9c18440498016000c2728389009200ca027c4c905aa1962024c517195a321418d8afb04a5011e272838b0a4609dc005864707ca08ec023843f09ee127c115870918e631a432d801902321c62023c4e5071a002c1c5852304ee011c1f280491abe13941c5838d00160f942918277008e012402581b710a60f8c377404b87ca0e2c0a88dea809308ec10183e7042100fe2ad8a4700e500ce33a8886805f000c0b540198c9a2282005c41300071394001828b05420864291800b003206dc016c911015a04aa00cc4e508ca000a005c4e500060a841b9828b005a036401980db01a6019c29181b7007e01a411d800b063600bc00c822d04262902017c21904860dcc1508347009200bc0b6856b073500fe0db828b06e6086432384ff0d9a04840178420806708642ba858080170364069851705160dcc1508219001a246c130824d001608040c58337088a127c502402f836e02a40e8845905720c6a016c4e500060404204858708ca1844150806706e6086429181b7002a191c6f584ff02a5001630880148007000c2138079000a000c1f2802905320fcc28b8523018a290451f8267094e2e92002c003084e001200bc67b136d0016002800307ca005633a867b144500160028523036e1394656834306ee145c64280790b36000c21183f50a2e0ddc6428253033e0e340a7801703b60842002c4e500060f94102400389ca00b40028207005e000c01f84e5005a001410381f70a4600bc0db8033002a117c6f584ff0d9a16d455d813900fa166c1f3820880671394016820703ee019c00185230102117c25f8deb0d9a2aec03e8033086d00fe03c8a3307762b4c6af84b8800b08ec291802f036e00b422f8deb0d9a16ec01f8005168e36d403f805900ae01f41158308807f148c01781b709ca000c22f8deb0b7608ec1dd802d00ce1314019803f09b6357c03b403f807e0dc41c780511a6a) (q (ReplayFast.packedGroup 6 0x4ce0d3807b0a0a14841ba84dd02661494046874d0ea21d3c35286a30d5e186c09d80508267148412f8523094a069c03d80b7086a160c1ba817710fe10ec096886715f60f6c1e98ad7063e1cc432c823d0482040a073c01901ce137417680d1021a048e282819e81cf010c00481a700f6141426e85250e961d3435286b7021a05cc073811d0e1214f208ec675132d043633a88c6808700240d180090032010c086850509ba053c0cf818a821b069c0cb40438a46006400481a7072e141426e85250e9e1abc3a68523003200240d38397002a02dc21a858306ea05dc099841307a60cec10c80f5002e1cc41148185023a0c5c185885d05110026004810d0086115c4718009021a010c22b8deb0d9a157c27f81750032048c2e285a50b4619244e781470a3a1b8433284d706ba184c21c855282470024086804308ae148c0de8009021a010c22b8019139e051c6f586cd0abe148c05180af08d208a40af858f17fd04360048523008606e400c8123003204340c381470a121374245832106d6064c308889883271374292874d0d4a064c58287130e1224da0c3c019021a142426e88bd033e24e2086c10d024723e4444850509ba14941a2874b0e9a235c35286b70e12061a086c523021a06640a383770396048c3848afb062e129456b815f156a3004027838d17de083c5fd41cb86ee1474308825f0cd222640e588ba8247074435a86b918921abc236812306d60494308894483a3051c1bb84dd02e61474308825f0cd225144c781cb8c260dac58841998a46043445e85090a3a184412f8965141a0dac0938325028a26bc18b83d10d4a1d340cc404380120064021839483271374292874d0d4a0d1438989128087010c195418b8cf62312021c14709ba122c1b5801b8c2200a2004c0090316072c0328019002a07446f586cd0abe171447d84dd0a4a1d2c624801911f60364236819319560d741b580b91372039402182a5003600ca0e5c0090032072c0e8418b802a002400c88fb09ba0744032818b0a4a1d2c62480d90c8e11b40c98cab06d602e44dc81f101c907460e284528013006447d800905da13740e585250e9a1a94463871301a1072e26e818b83160362004c019001200520e4c1250dcd002647d82ed01b213740a3852509161d2c3a6832106d60dbc1b38c490d4a064c05c89b9118e03941dc8009006505561b58154838b06b40ce419f94761c4a0ccc4dd0a49062e0a3836f0915062629f8666830f222407388f481070f4c0418223088e0ca20c2c11d02f70c5c6a44179823a0c5c565416d9bd605d43a085a7019905ae0af82e505660c5c0fe41338d4a19ec099415984722a4a09fc38302ee10d405b853f111e160c00f83d30bc608e45134133932a274c462411d8c921d8410d837d056605dc52d81d903ae071c1d487c1062a0ca2086c93d054e06da073c16f08762c140c0812701cd04062fb8a9881eb052402840e7889e0c9c07340f1881205b408e81f308e903b634089c680a301a40b440198032014433a86111411014602880190c220192071c6811239014600c80510c22069c001818f02ee00cc00a80d1011e03b433a80e281db0ef427b83f918d201041e240e389ba05ec07a8a1480eb137409f405180a20064291807501c614641c0892b0cd20cac2e885d7076606da071c07501b319d4482407580321844028852300ea06f2063c08d049d01d600c80c700a2000c00d84dd0cea01d44dc401b81a200543238c8102ea37ac36685ad0abe171411080970cea006c4cb40d18cea250a063c03300a300642918051018e034428c8381125619a403f85d10bae0eca068c05100c9033627f8deb0082015a063c0511a65027e34088e280cb1a042a44051835a006402886750c222412028c01900a219d430888c680a30064002867500a2027c03287090c22043204fc2a50a1232b4103815880a3006433a850900a201940068709137228540a2836702a9019600c86750c2213744dc836702f1018606a88d90b5a16ec00087cd0b6203fc063852a80a303340044049862e0a2a01ec36503d60b0a00cc01912ba012428c803d00321374030827504be13fc028800301a2226407a896080a3006401e804900c209d427f8cad00ca01440d388d280a3137428480510a490196006818880c3006401440518e961d3462486a519560362024c01901c9006e047829d0e5a1a4c1194019807a006c26c84dd09be006413a8a068033006c26c804918d2196c2af806500c2000c028817500321712030c03d035a0182032c6750909018600d805189ba138433a88b68093061400dc03d00c2000c00d8cad009221ec0a9827509fe24c410b8295134a22cc6f780770d7216b437680a90cb201542f8809b1315012601e80610006006c6568519194e038c04f825f04ea13fc05a816b02020a54047821706720ddc0548889117616141b280490cb201542f8889f027a061a024c5cf0a3216b468e8051009222b407680f1077602e403281330651061e1a882b1025229a425b416b84ea13fc28c825f000604fe49b88930233023407ac127049e060425884af0d761ae4394872f01e9027e01e80610036038c001814f0b120cac08081a30b120cac00185c7011e14641bb8669016a36a404f84871791040638986bb0d461cb2071c519082609d412f84ff01c62154048871310fe) (ReplayFast.packedGroup 6 0x104a03ac03f034601d402d85210c9205dc02a867b014602040c28179023e02842f884e1080201ec0418c59026d020e39986b316a5020605181a300aa1484200807b0a0a000c0bb80b7086a17543198081026e10ec0938b53136e1aac39a80828147068c02a85210802062a050c45d151d020e0a4861908fd01d602d803f034614843248177016e10d42e78083062e01d400c83af0802104c0a7813700d2044c0c5408380b600fc1c1877480eb160c1c18177010500fe01f805a807300e403f405b80b601940d1810c80b701d405081a700b6035a050c523034e112a03bc3e501a101d606b867500e9013e14a804e80eb00541f286890b5a00cc06880c5009d018602a80fd01ad016e1988064809f085c03b401182e2051412c819104ba096c6e9400f89da14ca006c42b0022191c007800d02ee013c10c82a3041a03241bf84e70b620bfc14180d5014203fc2c3805d08ea10f409c84bb0cbd013e00681a700ea013c18e8b3b001e1c240088afb001a151c09f84a5184d013e007801115f600340bb82b306f6296c1978b3a801b003c008864701460a9c006821905160dcc030400d801e016c051800d0e1206b447e89b1028a299c0278a8d0c2e1b0c0958966809f230c5088141024e2ac40b38323161e1aaa006c0110e122bec153893d06ee003402c8aa115ae013c2528102814700440608219054606e405184ff04de1b32060c1b900b60c7403a8b3b0022016c366800f1bd613fc55d85b50e122bec0608111021e2fe419a829f02bd03060a1801100b6064c305405b801e004415b805a80eb274414b896680b72cec09081b880b3130c265807500b5003e0fa800f16763724008400f93a2264c06583190022003c0608b2b11fa245427b8011027a08540dc8521086a02dc2c180e700b2187c23a86590222061a060cd4b001f068447e8011014602bc08f800f165637ac36685b501820aec1428a16801f37ac00880cb0342028c057800f18f2142c18c8b2b002206840b081938a2e16ec1e6842f094e37e424a83bf07bd058630584a517fd032e0b0819313aa254c4bb89c506fa066447081a1019622940a184eb020106664bb836b024222940928635195a27320c9c19316560df428e8cad0082264c47e866909ee13fc10a80cb060204f4073419396561b1c0208993050a13dc27f8214830f09541288567066a14e20a9c36f0c2a141a083c2d7015d039e2528be68197032c6a140c7824a059c07381008023054c0c38a1f127600444e8810702a600444e8893b05660c5c0638a0f035a22fc1ab82c9074d041e4d881ad034e22fc47e8a8d0d821a940858106830f24ec00889d1035a22fc1ab81530e12283c0d388fd156205140a3894a82a700440fa89d0828325ac0f589b481cf039c355412189fe0102083c709141d0046008842b140502261e58c690112324a039c0730b6616e425e83cd0bfa0702039c4fb0cbe1d8c1e486030bae0ad2020c65b18d2157c11440258b720f2200ec70109661882008cb2b002224ec47e834b034222fc27587130d4a1c0c023896701920ca40a1810115620482008cb2b003a00444c989b1028a24ec1a586110e12259c507804715621c1445f86af020e059a00ecb2b031e0df41c2851d00e608a4334852d0a5e0ecc45f401196560e140c78025030e0afc1fe864700220e042c288bf028205d46f586cd02a6285c020855f0bf624ac00e83d880eb0f2c3344011857e24ec4b3807502e216144d38010805713fc37f802a830f0d8c0c384eb13e61b1c59541879656061c6f588be830f08a445f855f0d99058e447827e8023259c49d8993002226c20b0c6611675055637b82ee82a737ac6c686cc82830e7c0f18121941e1c244c940739676184449d807312ce0a4c34340f1853a290c119402f89e2015a008c36105620e7402340079b8a31ac2af84f10c8e06cc1b982a104320a2c0178121002206c4166839b01e20af400388dd0b1904ee32381d308b504e656382ac826707e419d814080ab010c0768013808622cc00c804301ae046400980550a4210d40f0858304be05dc1bb86490a461294447853f0c66178c2f58659068e171410c823d099e2a8456b810280ab0154500898b024714141a240139902006406b8119034e010c4598a0102661844478814709c204044c587090a0a23c42708013024504ce00c8043140204640d388f1028e22cc2708523025a262c3848207062e1294153816b17fd04b60a381008247236c4a48155134104660218152820307240b940e789561a5202ac6490ec2078418b84350b52189c0e3813900aa158c51340d78086035a063c4f70c0a058a03acc4b008f0d2c1b0856e80871a04004804300ea011c07e806480eb01d402184dd0032229c4e78123123901d602380430012006445389cf0a0a019448a84f7139201d4063886c80eb273c48a84f7139210ec05b84350b060e0c4538177025a25e457d83d307320cec06582290cb20ca426781610cd60b82023c543008700240d180190012010c07381a7020210d4309852104be02dc1ba84dd008e22f445d85050a4a1d2c3fb87351b99011e08c8505008e01d41ab8192808f141443f804710c1046626e888102322832080c1a700f6141421a86130a42097c05b837509ba04cc45d85250e961d3439a86b70e2e04040a18149113e0ca42c2846108a9)))) (q (q (ReplayFast.packedGroup 6 0xafc00b801501ae0f94013810d0056007c12b80d1000600cc034829d039e002c132842700f1002e034800318222e44005807900e2014c62383dd078e30145f68c0f028a0132013c017002a035c00180270065007e00b801501ae000c01980e5003e0434014802d83460362014c017002a000c01980d707ca034414a821706a21a242d685410d821b6c0e78230804f005c34483e50b5a034404580f1046d007e00b868907ca16b402780d080331ae43578b52802f005c291807f003203f400181be8033148c00b80030379005e00c80170037065403040178c2200640d1818b0006104c05b85cb0052006c00b801f029e00b403d401f86ca0ac41a9816f046e022c10b82950d6a1aec48586e30dbe12d43218645018209a411780b9017602f40e181ed065200dc0a18114803700640d1818b000632b409181968033006422b80031901006619580190006104c08c8509068a062c1c8802905160a8400f40198656053c00d80030826150405f836b0d8a1b9456780c080270d2417840038006009c0028013010604740d68055080214644c84013804e004c0208013004e06b401c40138026009c00a803f00960ddc28c80170cd20ac4312861f003206b40c584e10c520c3c0e6814f054e138c3314013857e0c6c013804b0026010606b81ad07ca13ec08680d10cb60d4c4e98125039e17c46cd40138096009c65681ad0082004c4e9812507ca13ec35c80430cb61bb42f88dde80970054656803e8087000c49c4041800622f201fc67b00062862013c42b0101000e29180270006009408684e1034e001406c812d0239000e3088002806b1a044bc4003807e009c0868003023a00d427080e50626069c06c403f804e00d401c80350006009c0c58029010613841898150807311ec02a402d802e062c270802c806b1a0400180270a0a25e41a288a6805b05240804027835a148c0128027000600b436684ff08ee148c07e8041013e02040af8319028e082c2348bfe805b06b42a140278c2206b4032402580ca2cea001c2bf000500260ad8664800b00240028551010100260028009057e000c29183730516009408c854500a9009610c837305160a8400f81b7014e0d041e14005800a046400282bf0006035c01282b3070201643ea80cd00a9009600280d700320afc0018055019a0bcc0c44005800a13ec32d85fd0d1216cc02b8025007e002415f80030a4600b403281bd0372009c03985d70072041407d83d50cce152c01a815f111900b627d82bf00061a242d980570e1200fc0048523054a0e340db80ab1bb6109c2cd84a700f200b40e2804303e60842021c17d02be02845ff402d807e0afc00182a5071a148c00481b70d1202ac6ed842700f209dc1b984fb0cb616cc02b80430096166c0164043877e010a016c009005a0842025c1f30c56324a021c4110c8e02bc1688271068e087c1398063006900fe0048523084e00fc195807f040e005c0a285710d861abc0b4806f0cf627da01fc42b0a46002415f8003037a06dc1b9838f0d121b3420881068073087c06183f701320212012c52d0a5e0092016c05d00fa31e4448401f843200b2004c0090346148c0d0803900c9002615f80030c22005402a82bf000616840bb864709f6196c00484770e12066c59b40098012069c00f8019033a015200fc009003e065c0ca82ec803f007c002c2bf000a000a00fc2bf0006146c1bf8177007e2d0c27d864707e6106c3ae84d70bb2174c22183c90b72007a01fc2bf01b6000a004c03f00aa10ac004403f8342002615f80030a4607a400c81bf06fe04bc05580cf013a0382001c003001211dc03a803f00860dac03b804b002a051c23b80890c26154c255848a8113081c18b82b306e219a408481dd09960b94044404b8e12012c06b84fb0d120f942d98057014606b40b581d50b160422051c3e50552081a025c709040e11ec02a804b02d901de0018075007e002403b8015023211dc02180a309ea10ac1bb86490232148c13b851d07e6375c2ea85cf02c619a2051c37706d604dc077850680ef00fc001847702be01d40048043028e148c38484a50146035c03b80a5085600ca052c29517f60e345ff40a388f6115c02a40438656010c23d80d88087010c47840a182921612044c2db0046359444840098a8600241f280808013150c032803f0a4606e4001803f02ea13fc04f86cd1bd6180c2fe800906fa1d0468085a7015e0f5416b8088801311dc38486cd07c2057c08880090103010c07640098416029416c84770a4612940a38009177e2fbc11380e28013148c2528bfa800700fc050800307fa0e1400440038142000c1ca8a0109f6120a001c0a301020284001807481830a5466b4003800614241c880328007006428c840100060dac2848413029e378437480bf042e0a5420640a3814200fc195801909f609d406c40a180ea00fc22680810a4606ec04f86810a4601fc6f584ff0006038c032886d0b1203b42d982bb00ad0206215801880eb00fc03a8385010200244ae4081805211ec072403f807e020407280a100862572050c521080200a2040c03f00eb1a044aa403f810201d4290803f0d0201544bc8401010719ec4ca40818d0200fc03a81a301fa156203ac03f0239016e5b58228807f016c01f81a1034e148c02a833100fd00fe02d803f034601d429080550802) (q (ReplayFast.packedGroup 6 0x9c02b826b0d861bd430c82ee804f012c023803f0036002400e81ad0082013c001803506ee14646f0803d0cd20134309861f02220bbc37986a5136610cc08f8087079e10ac0ec8026807b0ddc28c8de10cd2172c30981550079013e023803f028a013a02ec019003600b202dc6110095011e00580090006011a027c1a700a9011e03f804f008e0062027c01b02ae0022023c05d008e013c0204047857e13b401a800b195a00240d38046809f06b4024c00b001100d63378034808f015400c812d00ad00be112802f012a022c454403b8ad20db401d8a2e805f00bc04a4043808626fc33789c0808719f433b89fa805f02340478892805b01fc0018008805316e420a402784aa04cc1264017800e01d200ac015138e010c0d58043002a271c00b81b30011005e01488f1053202fc0218015138e11bc3098515194e172c00b85771349005e1b58cad140211b40a38016802b010c0168009005e22cc0248a01004e25741b086771412069447889a3002a1b0c191834b069e1bd45bf8931140e03744d24027804e010c1c080468093009c0248cad1349012601788b3005a0024021867d140e19dc50484fd01fa257401988f0805f19dc504802f11e20e0c02180478cfa0b7c503402f82fa01cc016c431008500a6308895c804f19dc50440218342010200ec00300b90026030800110b206ac436804700c2000442c8009005a2212004c06d0002013c42c400180022214036801d1102051c286800900c2008444381b108de215430980c6804300744408001110a00241b780210a9a2152010c1b100c10076030801d10da01c4010886b028a0d9c00e886d00022214004806109da049421289fd0c26143c2378886804300044428cad00dd007601380018002063c0da8009000221b41b1834900c2007443f81290cee221c27e847900b6218c435832500260ac42598010803b0004436804700422204030800110da002427e86cd08f209f443185fb10d6004c00e83f080430004436800900c2268c36186f5029619dc4358479110d00060048061008a221c28780011102051c30a81b1018e2152000c06100e2002403084f118d216b4022888706d221ac010887f000237142fd849d087e14442788c690c8e135c02f862b00521252010c12506a601842888dc509e231a42af82bf0892060c5588d7b0c1e37c435c81430042110c357849509420a3443a400980c2006400488870a1e0dbc017886b00ee22146e28605009221fc42a812701a501de004806f8cde221a024c06100de06c4436402f80de21b400488870032018433788850c8e13c46e28c690c0a21fc0a988810092007c01785a705d2025a024c061009201d61b882b30c8e13c4634820705d232cc154406f8012011e33b8886803b0aec23a40098032018400e885509e606c4436805b0cfa221416f84fd1bd611e4199886310d600243618c490d5e1c040b38047023e21840c6824b063a0b6a02dc061028a21ac23c8026803b016c0308515003201bc435807510da0114653846f003a22142f1886306b6046c160860710fd01d60be8073831e349a037c06f0031016e00c807300b621b2039c0611b8a009a038c1b110a901be030837d05be221402d806d8cfa21b202dc04f10b201840d88855008a2214308886306d600744358cad05660c5c440850d028e27f408f805a803b013c42c806108de184c0a281310039013e0d5806080130074436865511020d9c0308145032202e400480278cfa2212004c4f30a2a1b3415d83990012199424484c4803b19544408061008a06c4442885506b60514558887f015213bc21f849d0c0e11cc08f852880270514009801d04c5008e19f802305b5007e159820706e20c5c315830d03e60aa200cc04f0032235c00f801911ae013c01389950cee265c016c38305bd009e027801911ae19f400fc1ab12f1006600c800d004e153a00cc431009d0036027800d0366219a006c027113e013c00c8997008a26540758611128a02fc14c8069003e00b2001c0030019019600180b080c7000c0fa40618006220a02ec0031439016600189ec80af000c50b4055800623f2029c0031375014600189d0809f000c4c9404d800624ea025c00312cd010e0018a028083000c45f403f800626c201cc00313e900d60018a1e8063000c43940198cde265400180df003200c436186af0d821c9c013889f024e263c08f899318d610b42d6898300d600d44c8814702d100d60018993093a10a40ef898b0742023420240318006264c013889f024e263c277811f0a2603e447f8a8d1322050c0b28971093a10fc0d48a2f045611c4315803119aa293c09d4019804e227c00c8034806f0d5c14840358006264c30d802d8852262a013c003132600b40138677132d00b60d88978804f000c4c981b112f2009c27e8479128a25c40168033828a0d8c14d80bf03dd00b60d788668053106c25140278006264c0d889790cfa265200fc4eb011a03a200dc00300d9005614d836110de1db2005c00302990016056819c8007000c00580050069000e00280150006002c46b801b0239000e005811d0c22000a00bc8c100a1000e0018015001601d400b83e51316137419c40178006002c03a85410d821a9408e8015002e08dc22b889e802f002c48940038016000c43340158106002e00b8523004a005c013810d005a) (ReplayFast.packedGroup 5 0x215c1dc842911c90066006800b115a007446a870911ce049c08588c907ca239430d8018803b003400588ad06a605cc09284eb02fe23941f288c90116006600a8856801b003c015800f003a011435c86af001a1c2400c81b3005d006600e800d0d6a312447f814300322a344cf4019801e37142fe870918d6002c45681d5021206cc2c5847513ce24941758008801b003400c402f801622b44f58879024e2d4a00ec02f11d61ad46248021001e18444ad81b3003a0022010c02113f100be0d5800e801b00bc00786b90d5e00c4006804513f206ac47586b5189203e44f74031805e003c00588ad09da27bc096802a801b003c00588ad13e224fc0a3800c805f003c00588ad0d721bb4017899f01e600c4019c429001d00c64cf8511057e002c456809b0be217d46e289e909de127421f803b02ba14c429681a91b660fb4317402f801e06cc00782bf005e009435c86af16a60022017c00f195a06cc214802b13f200044f0402b835623aa00ac1b3001d004600781b3032d00360d588ec8017002c00189bc801706c40088003035a014a001c00f0852002c00688ad0006003a005c00b000b0014004400d800a0024006899f002a19f44fb40158cee27e423c800e801b0054006895a802b19dc1a6835f05360e1c38186a514da00544f2400d8c2219dc4fc40058862003a001c1a511d50006001850f002200e401087090002003449283fd000e256c37486c10d4a0012010c66f13ed001615580208007003c0018677036626f2001c66f13ee089400283fd016a22b404880030d8223fc0a180f9151a267c4f784ef0a2210fc24e81a90c56188c6358dc500be165a002c0030d8200bc330803280071a9438988ad0cde00d400183fd0d4a1c4c456866f006a089401e806500620afc33b802b00a6001405780b3053a073c0348278800b0dbc3528713115a19bc01a803d00ca0da44cf811f0c6a016409a8647000a019c28b83fb0a0636cc68c86cc807b1a9438988ad036200e633b89bc806b198401c80338362010a017c00311fe050c07c819d0a2212740338db2800706bc001402d8366219200ec0bf06d61db40c88197028a0072013c97d03062772012c1b107fd00860d888ac803700bc049400b8cfa19dc00589f713f20b7c1c0837d0036256a00eccad133d006e019899e80270eb456683aa8023002c018400f801e006c15f8062801f009402d80510022003c02a401180360d24023803f06be0ac4009829b0022002431f801c801f0144007829b0059003e0288049008e00fc1af801b003a003c010401b8032017400d8009003a009c3088034804f006c00481a700aa013c023803f0096))) (q (ReplayFast.packedGroup 4 0xf9449081831219000606f800f002e01140088019001622b400d8007024a261c000897c800f0034007800b115a186c01b8959000e247a00ec00b115a27e41b7800112fa0f5c4ef401b802e003c02280110032003400588ad07ca006c4fc836f003a04944c1401d801622b401b86351245006e0078c6b0c8e144420582e904cd005e006800b115a005c32b817309d600cc4f140178022003c0168011001622b4006898515c200cc4be4011802a004400c800d001e002c456801d008a005c43c89eb024e042c30d892907ca279200bc36f0a1e003c6e285fd18d6003400588ad13ce049c085818102a6034c4cf801707ca00a400f8922802f003c005801700350076008800b115a003400e800f0b7e21c4570842913b90076006800f001622b443b89e9024e00aa008c02100221c24103800f036621dc00e8317001a002c45687130c360234493811f02b205ec0118097048a29da010c0110e120c5c159800d001622b44d9811f16d608a40104011801622b40068011023e26cc384800f036621dc015c61b003b10a44f140118032267c00e802b0e12004432a86c30d5e267c4fc800f0cde06cc07a8876805700740078a2f0c0a008200ec00f003a28bc30380a8803b11bc2778ce90bfe17a407b4019801e06cc007800d001622b400c88ed06b6) (q (ReplayFast.packedGroup 2 0x11463580110032002c06f80070bf600041f28475003a144424e83bf094636cc3158cdb022e004c0ef4001801622b40068019001e005c63585ad000224941ab808b1bde08d425482f90db1001e00780170022003400588ad004a186c01b801b004d000600780170022003400588ad0002009401b80070037) (ReplayFast.packedGroup 1 0x48d5d000e166c002800300022eda004c42d001d001e293800e80031644000400380d6000600189bd001e06ac00080150011000600780171b8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21028 : (runProg 6 (evenMask 217) (s21028,get4 s21028 0) p21028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h44 h56 h60 h64 h76 h80 h94 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21028 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4540 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z990 20),(R (R Z5803 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1943,(R Z7377 u44 44),Z1943,Z1943⟩,Z2989⟩,⟨⟨(R u65 Z226 65),(R (R Z4890 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R Z6076 u44 44),Z1193,Z1193⟩,Z2218,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z391,Z5306,Z391,Z391⟩,⟨Z1396,Z6458,Z1396,Z1396⟩,Z2381,Z3614⟩,⟨⟨(R Z693 u16 16),Z5612,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1594 93),(R Z6741 u44 44),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2605 113),Z4012⟩⟩,⟨⟨⟨Z35,(R (R Z4659 u56 56) u120 120),Z35,Z35⟩,⟨(R u93 Z1083 93),Z5868,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z7581 u28 28) u44 44),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,Z3038⟩,⟨⟨Z285,Z5133,Z285,Z285⟩,⟨Z1229,(R Z6206 u44 44),Z1229,Z1229⟩,Z2273,Z3393⟩,⟨⟨(R u12 Z460 12),Z5466,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1468 29),(R (R Z6508 u28 28) u44 44),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2424 109),Z3660⟩,⟨⟨(R u80 Z805 80),Z5673,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1712,Z6819,Z1712,Z1712⟩,(R u49 Z2687 49),Z4171⟩⟩,⟨⟨⟨Z88,(R (R Z4714 u56 56) u120 120),Z88,Z88⟩,⟨Z1128,Z5984,Z1128,Z1128⟩,⟨(R u109 Z2115 109),(R Z7776 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z323 u39 39),Z5185,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1327,Z6354,Z1327,Z1327⟩,(R u109 Z2316 109),Z3462⟩,⟨⟨(R Z511 u76 76),(R (R Z5504 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1496 93),Z6564,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2516 113),Z3735⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5716,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1809 103),Z6959,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2781 u120 120),Z4314⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4809 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,Z6020,Z1158,Z1158⟩,Z2175,Z3211⟩,⟨⟨Z354,Z5263,Z354,Z354⟩,⟨(R Z1358 u94 94),(R Z6406 u28 28),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2333 45),Z3533⟩,⟨⟨(R Z562 u76 76),(R (R Z5568 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),Z6654,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2554 113),Z3817⟩,⟨⟨(R Z931 u84 84),(R (R Z5757 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u104 Z1856 104),(R Z7204 u28 28),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u49 Z2895 49),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4571,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z996 20),(R (R Z5813 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1950 u40 40),(R Z7501 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z2993 u124 124)⟩,⟨⟨Z255,(R (R Z5069 u56 56) u120 120),Z255,Z255⟩,⟨Z1198,Z6084,Z1198,Z1198⟩,Z2229,Z3320⟩,⟨⟨(R u104 Z395 104),Z5419,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1406,Z6472,Z1406,Z1406⟩,(R u45 Z2386 45),Z3620⟩,⟨⟨(R u80 Z710 80),Z5618,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u80 Z1638 80),(R Z6768 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2615 113),(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5956,Z1108,Z1108⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z7637 u28 28),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3044⟩,⟨⟨Z290,Z5148,Z290,Z290⟩,⟨(R (R Z1250 u84 84) u120 120),Z6214,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u45 Z2297 45),Z3401⟩,⟨⟨(R u12 Z475 12),Z5472,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1473 29),(R Z6516 u28 28),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2498 49),Z3675⟩,⟨⟨(R u80 Z812 80),(R (R Z5689 u56 56) u120 120),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1737,Z6827,Z1737,Z1737⟩,(R u113 Z2720 113),Z4182⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4719 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z5992,Z1137,Z1137⟩,Z2136,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z334,Z5212,Z334,Z334⟩,⟨(R Z1333 u28 28),Z6366,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u109 Z2320 109),Z3467⟩,⟨⟨(R u12 Z522 12),Z5523,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),Z6580,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2521 113),Z3756⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5734 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R Z7017 u44 44),Z1821,Z1821⟩,(R Z2786 u120 120),Z4336⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4839,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1170,Z6035,Z1170,Z1170⟩,Z2179,(R Z3260 u128 128)⟩,⟨⟨(R Z374 u16 16),Z5271,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1381 u28 28),(R Z6422 u44 44),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2337 45),Z3563⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z5579,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1566 29),Z6664,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2558 113),Z3854⟩,⟨⟨Z936,Z5772,Z936,Z936⟩,⟨(R u104 Z1862 104),(R Z7242 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u113 Z2933 113),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1005 20),Z5846,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u104 Z1966 104),(R (R Z7515 u28 28) u44 44),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2998 u124 124)⟩,⟨⟨Z267,Z5097,Z267,Z267⟩,⟨(R u20 Z1202 20),(R Z6142 u44 44),(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2236,Z3333⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z5436,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1410,Z6482,Z1410,Z1410⟩,(R u109 Z2409 109),Z3639⟩,⟨⟨(R Z745 u16 16),(R (R Z5639 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6795 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 (R u20 Z2648 20) 60),Z4043⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1117,Z5964,Z1117,Z1117⟩,⟨(R u104 (R u103 Z2065 103) 104),Z7654,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R Z3048 u124 124)⟩,⟨⟨Z295,Z5160,Z295,Z295⟩,⟨(R u29 Z1255 29),Z6246,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2303 45),Z3436⟩,⟨⟨Z492,(R (R Z5477 u56 56) u120 120),Z492,Z492⟩,⟨(R u29 Z1483 29),(R Z6528 u28 28),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2508 113),Z3713⟩,⟨⟨(R u80 Z819 80),(R (R Z5698 u56 56) u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1763,(R Z6837 u28 28),Z1763,Z1763⟩,(R Z2757 u56 56),Z4194⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4754,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u94 94),(R Z6004 u44 44),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R Z2159 u44 44),(R u64 Z3169 64)⟩,⟨⟨(R u103 Z341 103),Z5230,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1343,Z6380,Z1343,Z1343⟩,(R u109 Z2324 109),Z3496⟩,⟨⟨Z554,Z5533,Z554,Z554⟩,⟨(R u29 Z1505 29),Z6596,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2528 49),Z3761⟩,⟨⟨Z900,(R (R Z5743 u56 56) u120 120),Z900,Z900⟩,⟨(R (R Z1840 u40 40) u44 44),Z7095,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,Z2828,Z4366⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4861,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1175,Z6050,Z1175,Z1175⟩,Z2184,(R u64 Z3267 64)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5281 u56 56) u120 120),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1385 u28 28),Z6430,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2358 109),Z3572⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5594 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),Z6696,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2579 49),Z3868⟩,⟨⟨Z979,Z5777,Z979,Z979⟩,⟨(R Z1894 u39 39),Z7318,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2946,Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4608 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z7571 u44 44),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u60 Z3009 60)⟩,⟨⟨Z277,(R (R Z5111 u56 56) u120 120),Z277,Z277⟩,⟨(R u20 Z1207 20),Z6186,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2240,Z3375⟩,⟨⟨(R u65 Z446 65),Z5453,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6494 u28 28),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2420 109),Z3649⟩,⟨⟨(R u80 Z755 80),Z5658,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6807 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2678 u84 84) u124 124),Z4147⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4702,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,Z5976,Z1122,Z1122⟩,⟨Z2083,(R Z7734 u44 44),Z2083,Z2083⟩,(R u60 Z3054 60)⟩,⟨⟨Z300,Z5173,Z300,Z300⟩,⟨(R u93 Z1292 93),Z6272,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2312 45),Z3454⟩,⟨⟨(R Z506 u76 76),(R (R Z5495 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),(R Z6544 u44 44),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2512 113),Z3719⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5704 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1791 u39 39),(R Z6894 u44 44),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2777,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4780 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1149,Z6012,Z1149,Z1149⟩,Z2166,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u103 Z345 103),Z5248,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1353,Z6394,Z1353,Z1353⟩,Z2329,Z3527⟩,⟨⟨Z558,Z5542,Z558,Z558⟩,⟨(R u29 Z1509 29),(R Z6636 u44 44),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2550 113),Z3773⟩,⟨⟨Z927,(R (R Z5749 u56 56) u120 120),Z927,Z927⟩,⟨(R u104 Z1851 104),Z7112,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u103 Z2832 103),(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4867,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1180,(R Z6060 u28 28),Z1180,Z1180⟩,Z2209,(R u64 Z3274 64)⟩,⟨⟨(R u104 Z386 104),(R (R Z5299 u56 56) u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1391,Z6444,Z1391,Z1391⟩,(R u109 Z2362 109),Z3589⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5604 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6725,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2591 49),Z3881⟩,⟨⟨(R Z984 u84 84),(R (R Z5785 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7332 u28 28),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2965,Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z992 20),(R (R Z5807 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1946 u40 40),Z7489,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2990⟩,⟨⟨(R u65 Z232 65),(R (R Z4894 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,Z6078,Z1195,Z1195⟩,Z2223,Z3317⟩,⟨⟨(R u104 Z392 104),(R (R Z5308 u56 56) u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1400,Z6460,Z1400,Z1400⟩,Z2382,Z3615⟩,⟨⟨(R Z694 u16 16),(R (R Z5613 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1595 93),Z6742,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2612 113),Z4015⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4660 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,(R (R Z5871 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z7582 u28 28),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3041⟩,⟨⟨Z287,(R (R Z5134 u56 56) u120 120),Z287,Z287⟩,⟨Z1230,(R Z6208 u44 44),Z1230,Z1230⟩,(R Z2290 u76 76),Z3395⟩,⟨⟨Z465,Z5467,Z465,Z465⟩,⟨(R u29 Z1469 29),(R Z6510 u28 28),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2435,Z3661⟩,⟨⟨(R u80 Z806 80),Z5675,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1723,Z6820,Z1723,Z1723⟩,(R u113 Z2708 113),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4715 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,(R Z5986 u28 28),Z1131,Z1131⟩,(R u109 Z2121 109),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z329,Z5186,Z329,Z329⟩,⟨(R Z1328 u28 28),Z6356,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u109 Z2317 109),Z3463⟩,⟨⟨Z512,(R (R Z5505 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1497 93),(R Z6574 u44 44),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2517 113),Z3737⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5718,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1810 103),(R Z6975 u44 44),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R Z2782 u120 120),Z4316⟩⟩,⟨⟨⟨Z139,(R (R Z4822 u56 56) u120 120),Z139,Z139⟩,⟨Z1160,Z6022,Z1160,Z1160⟩,Z2176,(R u64 Z3216 64)⟩,⟨⟨Z356,(R (R Z5264 u56 56) u120 120),Z356,Z356⟩,⟨(R Z1359 u94 94),(R Z6408 u28 28),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2334 45),Z3536⟩,⟨⟨(R Z563 u76 76),Z5572,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1556 29),Z6656,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2555 113),Z3818⟩,⟨⟨(R Z932 u84 84),Z5759,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u104 Z1857 104),(R Z7216 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 Z2921 113),(R (R Z4455 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4575 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z999 20),Z5816,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u104 Z1953 104),(R Z7505 u44 44),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R Z2994 u124 124)⟩,⟨⟨Z261,Z5088,Z261,Z261⟩,⟨Z1199,Z6090,Z1199,Z1199⟩,Z2230,Z3325⟩,⟨⟨(R u80 Z396 80),Z5426,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1407,Z6474,Z1407,Z1407⟩,(R u45 Z2394 45),Z3632⟩,⟨⟨(R u80 Z712 80),(R (R Z5621 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1640 80),Z6777,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2616 113),(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,Z5958,Z1111,Z1111⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z7641 u28 28),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z3045⟩,⟨⟨Z291,Z5150,Z291,Z291⟩,⟨(R Z1251 u120 120),Z6226,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u45 Z2298 45),Z3432⟩,⟨⟨Z476,Z5474,Z476,Z476⟩,⟨(R u29 Z1474 29),(R Z6518 u28 28),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2505 49),Z3679⟩,⟨⟨(R u80 Z813 80),Z5692,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1760,(R (R Z6832 u28 28) u44 44),Z1760,Z1760⟩,Z2731,Z4183⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4720 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z5994,Z1140,Z1140⟩,Z2156,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u103 Z335 103),Z5213,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1335,Z6368,Z1335,Z1335⟩,(R u109 Z2321 109),Z3488⟩,⟨⟨Z531,Z5526,Z531,Z531⟩,⟨(R u29 Z1502 29),Z6584,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2522,Z3758⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5736,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z7056,Z1822,Z1822⟩,Z2787,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4845 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1171,Z6036,Z1171,Z1171⟩,Z2181,(R Z3261 u128 128)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5273 u56 56) u120 120),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1382 u28 28),(R Z6424 u44 44),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 Z2338 45),Z3564⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5580,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1567 29),Z6666,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2575,Z3856⟩,⟨⟨(R u20 Z941 20),Z5773,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u104 Z1863 104),Z7248,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u113 Z2934 113),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1008 20),(R (R Z5848 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1969,(R Z7516 u28 28),Z1969,Z1969⟩,Z2999⟩,⟨⟨Z268,(R (R Z5098 u56 56) u120 120),Z268,Z268⟩,⟨Z1203,Z6146,Z1203,Z1203⟩,Z2237,Z3337⟩,⟨⟨(R u1 Z408 1),(R (R Z5439 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,Z6484,Z1411,Z1411⟩,(R u109 (R u103 Z2410 103) 109),Z3642⟩,⟨⟨(R Z746 u16 16),(R (R Z5643 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6799 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2675 u120 120) u124 124),Z4046⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4694 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,Z5966,Z1118,Z1118⟩,⟨(R u104 Z2067 104),(R Z7667 u44 44),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z3049 u124 124)⟩,⟨⟨Z296,(R (R Z5161 u56 56) u120 120),Z296,Z296⟩,⟨(R u93 Z1281 93),(R Z6252 u28 28),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2304 45),Z3439⟩,⟨⟨Z502,Z5479,Z502,Z502⟩,⟨(R u93 Z1489 93),Z6534,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2509 113),Z3715⟩,⟨⟨(R u80 Z823 80),Z5700,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1765,(R Z6841 u44 44),Z1765,Z1765⟩,Z2768,Z4198⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1146 u94 94),Z6006,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R Z2160 u44 44),(R u64 Z3172 64)⟩,⟨⟨(R u103 Z342 103),(R (R Z5231 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,Z6382,Z1347,Z1347⟩,(R u109 Z2325 109),Z3500⟩,⟨⟨Z555,Z5537,Z555,Z555⟩,⟨(R u29 Z1506 29),(R Z6630 u44 44),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2529 49),Z3763⟩,⟨⟨Z901,Z5745,Z901,Z901⟩,⟨(R Z1842 u44 44),(R Z7096 u28 28),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u103 Z2829 103),Z4379⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4863,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1177,Z6054,Z1177,Z1177⟩,Z2185,(R u64 Z3268 64)⟩,⟨⟨Z380,Z5284,Z380,Z380⟩,⟨Z1388,Z6432,Z1388,Z1388⟩,(R u109 Z2359 109),Z3574⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5597,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1581 93),Z6704,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2586 49),Z3875⟩,⟨⟨Z980,(R (R Z5779 u56 56) u120 120),Z980,Z980⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7320,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z2958 60),Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7572,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3018⟩,⟨⟨Z281,Z5117,Z281,Z281⟩,⟨Z1209,(R Z6190 u28 28),Z1209,Z1209⟩,Z2241,Z3384⟩,⟨⟨(R u65 Z447 65),Z5459,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z6496 u28 28),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u109 Z2421 109),Z3651⟩,⟨⟨(R u80 Z757 80),(R (R Z5659 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6811 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z4155⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4703,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z5978,Z1124,Z1124⟩,⟨(R u45 Z2084 45),Z7735,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z303,(R (R Z5174 u56 56) u120 120),Z303,Z303⟩,⟨(R u93 Z1293 93),Z6274,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2313 109),Z3455⟩,⟨⟨(R Z507 u76 76),(R (R Z5499 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),Z6546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2513 113),Z3721⟩,⟨⟨(R u80 Z827 80),Z5712,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u103 Z1796 103),Z6905,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2778,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,Z6014,Z1151,Z1151⟩,Z2170,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u103 Z346 103),Z5249,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1354 u94 94),Z6396,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 Z2330 45),Z3528⟩,⟨⟨(R Z559 u76 76),(R (R Z5547 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1510 29),(R Z6638 u44 44),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2551 113),Z3774⟩,⟨⟨Z928,Z5752,Z928,Z928⟩,⟨Z1852,(R Z7130 u44 44),Z1852,Z1852⟩,(R u103 Z2833 103),(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4872 u56 56) u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1181,Z6062,Z1181,Z1181⟩,(R Z2210 u44 44),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u80 Z387 80),Z5302,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1393,(R Z6450 u28 28),Z1393,Z1393⟩,(R u109 Z2363 109),Z3591⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5606,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z6735,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2602 113),Z3979⟩,⟨⟨(R Z985 u84 84),Z5788,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7336 u44 44),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2978,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z993 20),Z5810,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1947 u40 40),(R Z7490 u28 28),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2991⟩,⟨⟨Z244,(R (R Z4899 u56 56) u120 120),Z244,Z244⟩,⟨Z1196,Z6080,Z1196,Z1196⟩,Z2224,Z3318⟩,⟨⟨(R u80 Z393 80),(R (R Z5309 u56 56) u120 120),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1402,(R Z6466 u44 44),Z1402,Z1402⟩,(R u45 Z2383 45),Z3616⟩,⟨⟨(R Z695 u16 16),Z5615,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z6761,Z1606,Z1606⟩,(R u113 Z2613 113),Z4030⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4667,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5875,Z1095,Z1095⟩,⟨(R u103 Z2029 103),(R Z7612 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3042⟩,⟨⟨Z288,Z5143,Z288,Z288⟩,⟨Z1235,Z6210,Z1235,Z1235⟩,(R (R Z2291 u76 76) u124 124),Z3397⟩,⟨⟨(R u12 Z471 12),(R (R Z5469 u56 56) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1470 29),(R Z6512 u28 28),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3671⟩,⟨⟨(R u80 Z807 80),(R (R Z5676 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1735,(R Z6822 u44 44),Z1735,Z1735⟩,(R u113 Z2713 113),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4716 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,(R Z5988 u28 28),Z1133,Z1133⟩,(R u109 Z2122 109),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u103 Z330 103),(R (R Z5188 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1329 u28 28),(R Z6358 u28 28),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u109 Z2318 109),Z3464⟩,⟨⟨(R u12 Z518 12),(R (R Z5517 u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1498 93),(R Z6576 u44 44),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2518 113),Z3738⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5720,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R Z6986 u28 28),Z1815,Z1815⟩,(R Z2783 u120 120),Z4333⟩⟩,⟨⟨⟨Z141,Z4828,Z141,Z141⟩,⟨Z1167,Z6024,Z1167,Z1167⟩,Z2177,(R Z3258 u128 128)⟩,⟨⟨Z359,Z5268,Z359,Z359⟩,⟨Z1360,Z6410,Z1360,Z1360⟩,(R u45 Z2335 45),Z3540⟩,⟨⟨(R u12 Z567 12),(R (R Z5573 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1564 29),Z6658,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2556 113),Z3820⟩,⟨⟨(R Z933 u84 84),Z5760,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1858,(R Z7231 u44 44),Z1858,Z1858⟩,(R u113 Z2927 113),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4576 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),(R (R Z5839 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u104 Z1962 104),Z7506,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z2995 u124 124)⟩,⟨⟨Z262,Z5092,Z262,Z262⟩,⟨Z1200,Z6122,Z1200,Z1200⟩,Z2231,Z3327⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z5433,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1408,Z6476,Z1408,Z1408⟩,(R u45 Z2395 45),Z3633⟩,⟨⟨(R Z722 u94 94),Z5633,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u80 Z1649 80),Z6793,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2617 113),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4679 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5960,Z1114,Z1114⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7643,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R Z3046 u124 124)⟩,⟨⟨Z293,(R (R Z5153 u56 56) u120 120),Z293,Z293⟩,⟨(R (R Z1252 u84 84) u120 120),Z6238,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u45 Z2299 45),Z3433⟩,⟨⟨Z478,Z5475,Z478,Z478⟩,⟨(R u29 Z1476 29),(R Z6520 u28 28),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2506 113),Z3708⟩,⟨⟨(R u80 Z817 80),Z5693,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1761,(R Z6833 u28 28),Z1761,Z1761⟩,Z2734,Z4187⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4730,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u94 94),Z5996,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R Z2157 u44 44),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u103 Z336 103),(R (R Z5218 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1337,(R Z6374 u44 44),Z1337,Z1337⟩,(R u109 Z2322 109),Z3491⟩,⟨⟨Z550,Z5527,Z550,Z550⟩,⟨(R u29 Z1503 29),Z6588,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2523 49),Z3759⟩,⟨⟨Z883,Z5738,Z883,Z883⟩,⟨Z1828,(R Z7057 u28 28),Z1828,Z1828⟩,(R (R Z2810 u39 39) u56 56),(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4855 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1172,Z6046,Z1172,Z1172⟩,Z2182,Z3263⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5275,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1383 u28 28),Z6426,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2339 45),Z3566⟩,⟨⟨Z618,(R (R Z5582 u56 56) u120 120),Z618,Z618⟩,⟨(R u29 Z1568 29),Z6668,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2576 49),Z3861⟩,⟨⟨Z954,Z5774,Z954,Z954⟩,⟨Z1864,(R Z7309 u28 28),Z1864,Z1864⟩,(R u113 Z2939 113),(R (R Z4498 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4603,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,(R (R Z5849 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1975,(R Z7546 u44 44),Z1975,Z1975⟩,(R u60 Z3005 60)⟩,⟨⟨Z270,Z5103,Z270,Z270⟩,⟨Z1204,Z6148,Z1204,Z1204⟩,Z2238,Z3341⟩,⟨⟨Z429,Z5449,Z429,Z429⟩,⟨Z1412,Z6486,Z1412,Z1412⟩,(R u109 Z2411 109),Z3644⟩,⟨⟨(R Z747 u16 16),(R (R Z5648 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6800,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4123⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4695 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,Z5968,Z1119,Z1119⟩,⟨(R u104 Z2069 104),(R (R Z7712 u28 28) u44 44),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R Z3050 u124 124)⟩,⟨⟨Z297,Z5163,Z297,Z297⟩,⟨(R u93 Z1286 93),(R Z6266 u44 44),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2307 45),Z3451⟩,⟨⟨Z503,Z5480,Z503,Z503⟩,⟨(R u93 Z1490 93),Z6536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2510 113),Z3716⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z5701,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R Z1788 u39 39),(R Z6849 u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2769,Z4235⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4764 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u94 94),Z6008,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R Z2162 u44 44),Z3183⟩,⟨⟨Z343,Z5237,Z343,Z343⟩,⟨Z1348,Z6384,Z1348,Z1348⟩,(R u109 Z2326 109),Z3501⟩,⟨⟨Z556,(R (R Z5538 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1507 29),(R Z6632 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2530 49),Z3765⟩,⟨⟨Z908,Z5746,Z908,Z908⟩,⟨(R u104 Z1849 104),Z7101,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u103 Z2830 103),Z4402⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4864 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1178,Z6056,Z1178,Z1178⟩,Z2187,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u80 Z381 80),(R (R Z5294 u56 56) u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1389,Z6436,Z1389,Z1389⟩,(R u109 Z2360 109),Z3575⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5601,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),Z6718,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2587 49),Z3877⟩,⟨⟨Z981,Z5781,Z981,Z981⟩,⟨(R u109 Z1905 109),(R Z7321 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2959 60),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7575,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3025⟩,⟨⟨Z282,Z5122,Z282,Z282⟩,⟨(R u20 Z1213 20),(R Z6192 u28 28),(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2269,Z3385⟩,⟨⟨Z455,(R (R Z5460 u56 56) u120 120),Z455,Z455⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z6500 u28 28),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u109 (R u103 Z2422 103) 109),Z3652⟩,⟨⟨(R u80 Z758 80),Z5666,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6812,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4156⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4706,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z5980,Z1125,Z1125⟩,⟨(R u45 Z2090 45),Z7738,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z306,(R (R Z5179 u56 56) u120 120),Z306,Z306⟩,⟨Z1304,Z6350,Z1304,Z1304⟩,(R u109 Z2314 109),Z3458⟩,⟨⟨(R Z508 u76 76),Z5501,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1494 93),Z6548,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2514 113),Z3724⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z5713 u56 56) u120 120),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1799,(R Z6910 u44 44),Z1799,Z1799⟩,Z2779,Z4247⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4803,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,Z6016,Z1154,Z1154⟩,Z2172,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z347,Z5253,Z347,Z347⟩,⟨(R Z1355 u94 94),Z6402,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 Z2331 45),Z3530⟩,⟨⟨(R Z560 u76 76),(R (R Z5555 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1553,(R Z6644 u44 44),Z1553,Z1553⟩,(R u113 Z2552 113),Z3810⟩,⟨⟨Z929,Z5754,Z929,Z929⟩,⟨Z1853,(R Z7153 u44 44),Z1853,Z1853⟩,(R Z2835 u120 120),(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1184,Z6068,Z1184,Z1184⟩,(R Z2211 u44 44),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u104 (R u80 Z388 80) 104),(R (R Z5303 u56 56) u120 120),(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1394,(R Z6452 u28 28),Z1394,Z1394⟩,(R u109 Z2364 109),Z3595⟩,⟨⟨Z671,Z5608,Z671,Z671⟩,⟨(R u93 Z1592 93),Z6736,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2603 113),Z4003⟩,⟨⟨(R Z986 u84 84),Z5800,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1924,Z7341,Z1924,Z1924⟩,Z2979,(R (R Z4538 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4553,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z995 20),(R (R Z5812 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1948 u40 40),(R Z7494 u44 44),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2992⟩,⟨⟨Z247,(R (R Z4900 u56 56) u120 120),Z247,Z247⟩,⟨Z1197,Z6082,Z1197,Z1197⟩,Z2225,Z3319⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z5312,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1403,Z6470,Z1403,Z1403⟩,(R u45 Z2385 45),Z3617⟩,⟨⟨(R u80 Z708 80),Z5616,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6767,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u113 Z2614 113),Z4031⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5954,Z1107,Z1107⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z7636 u28 28) u44 44),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3043⟩,⟨⟨Z289,(R (R Z5144 u56 56) u120 120),Z289,Z289⟩,⟨Z1241,Z6212,Z1241,Z1241⟩,(R (R Z2294 u76 76) u124 124),Z3399⟩,⟨⟨(R u12 Z472 12),Z5471,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1472 29),(R Z6514 u28 28),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u104 (R u80 Z2479 80) 104),Z3672⟩,⟨⟨(R u80 Z811 80),Z5688,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1736,Z6823,Z1736,Z1736⟩,(R u113 Z2714 113),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4718 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,Z5990,Z1134,Z1134⟩,Z2133,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z332,(R (R Z5189 u56 56) u120 120),Z332,Z332⟩,⟨(R Z1330 u28 28),Z6362,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u109 Z2319 109),Z3465⟩,⟨⟨(R u12 Z519 12),Z5521,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R u93 Z1499 93) u94 94),Z6578,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,(R u113 Z2519 113),Z3741⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5721 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R Z6989 u28 28),Z1818,Z1818⟩,(R Z2784 u120 120),Z4334⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),(R (R Z4834 u56 56) u120 120),(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1169,Z6034,Z1169,Z1169⟩,Z2178,(R Z3259 u128 128)⟩,⟨⟨Z365,Z5270,Z365,Z365⟩,⟨Z1380,Z6416,Z1380,Z1380⟩,(R u45 Z2336 45),Z3542⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z5577 u56 56) u120 120),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1565 29),Z6660,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2557 113),Z3830⟩,⟨⟨Z934,(R (R Z5770 u56 56) u120 120),Z934,Z934⟩,⟨(R u104 Z1861 104),(R (R Z7241 u28 28) u44 44),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u113 Z2928 113),Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4583,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1002 20),(R (R Z5843 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u104 Z1963 104),(R Z7513 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z2996 u124 124)⟩,⟨⟨Z263,Z5093,Z263,Z263⟩,⟨Z1201,(R Z6126 u28 28),Z1201,Z1201⟩,Z2235,Z3328⟩,⟨⟨(R u104 Z398 104),Z5434,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1409,Z6478,Z1409,Z1409⟩,(R u45 Z2398 45),Z3635⟩,⟨⟨Z724,(R (R Z5634 u56 56) u120 120),Z724,Z724⟩,⟨(R (R Z1654 u94 94) u128 128),Z6794,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2628,Z4042⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4687,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,Z5962,Z1116,Z1116⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7646,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R Z3047 u124 124)⟩,⟨⟨Z294,Z5158,Z294,Z294⟩,⟨Z1254,Z6242,Z1254,Z1254⟩,(R u45 Z2302 45),Z3434⟩,⟨⟨Z491,Z5476,Z491,Z491⟩,⟨(R u29 Z1477 29),(R Z6524 u28 28),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2507 113),Z3710⟩,⟨⟨(R u80 Z818 80),(R (R Z5694 u56 56) u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1762,(R Z6836 u28 28),Z1762,Z1762⟩,Z2754,Z4188⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4731,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u94 94),(R Z6002 u44 44),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R Z2158 u44 44),Z3158⟩,⟨⟨Z340,Z5224,Z340,Z340⟩,⟨Z1342,Z6378,Z1342,Z1342⟩,(R u109 Z2323 109),Z3495⟩,⟨⟨Z551,(R (R Z5528 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1504 29),Z6592,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2525 49),Z3760⟩,⟨⟨(R u20 Z894 20),(R (R Z5739 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1834,Z7083,Z1834,Z1834⟩,(R u103 Z2827 103),Z4362⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4859,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1173,Z6048,Z1173,Z1173⟩,Z2183,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5280,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1384 u28 28),Z6428,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 Z2356 109),Z3569⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5583 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),Z6692,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2578 49),Z3866⟩,⟨⟨Z962,(R (R Z5775 u56 56) u120 120),Z962,Z962⟩,⟨Z1868,(R Z7313 u44 44),Z1868,Z1868⟩,Z2942,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4607 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z7567 u28 28),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u60 Z3006 60)⟩,⟨⟨Z276,Z5110,Z276,Z276⟩,⟨(R u20 Z1206 20),Z6178,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2239,Z3372⟩,⟨⟨(R u65 Z434 65),(R (R Z5450 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,Z6488,Z1440,Z1440⟩,(R u109 (R u103 Z2419 103) 109),Z3645⟩,⟨⟨(R Z748 u16 16),(R (R Z5649 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6806,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2677 u84 84) u120 120),Z4143⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4696 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,Z5974,Z1121,Z1121⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z7715 u28 28) u44 44),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z299,Z5164,Z299,Z299⟩,⟨(R u93 Z1287 93),Z6270,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2308 45),Z3452⟩,⟨⟨Z504,(R (R Z5490 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1491 93),(R Z6542 u44 44),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2511 113),Z3718⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z5703 u56 56) u120 120),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1789,(R Z6863 u44 44),Z1789,Z1789⟩,Z2770,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z6010,Z1148,Z1148⟩,Z2165,Z3201⟩,⟨⟨(R u103 Z344 103),(R (R Z5243 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1349,Z6386,Z1349,Z1349⟩,(R u109 Z2328 109),Z3506⟩,⟨⟨Z557,Z5541,Z557,Z557⟩,⟨(R u29 Z1508 29),(R Z6634 u44 44),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2549 113),Z3767⟩,⟨⟨Z926,(R (R Z5748 u56 56) u120 120),Z926,Z926⟩,⟨(R u104 Z1850 104),(R Z7107 u28 28),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2831,Z4403⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4866,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1179,(R Z6058 u28 28),Z1179,Z1179⟩,Z2189,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R u80 Z384 80),Z5298,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1390,Z6440,Z1390,Z1390⟩,(R u109 Z2361 109),Z3577⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5603,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z6719,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2589 49),Z3879⟩,⟨⟨(R Z983 u84 84),(R (R Z5784 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1906 109),Z7330,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2962 60),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4655,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7576,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3037⟩,⟨⟨Z283,(R (R Z5123 u56 56) u120 120),Z283,Z283⟩,⟨Z1215,Z6200,Z1215,Z1215⟩,Z2270,Z3392⟩,⟨⟨Z459,Z5464,Z459,Z459⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z6506 u28 28) u44 44),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u109 (R u103 Z2423 103) 109),Z3656⟩,⟨⟨Z776,(R (R Z5668 u56 56) u120 120),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6818 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2682 49),Z4163⟩⟩,⟨⟨⟨Z87,Z4707,Z87,Z87⟩,⟨Z1127,Z5982,Z1127,Z1127⟩,⟨(R u109 Z2110 109),(R Z7748 u44 44),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z308,(R (R Z5183 u56 56) u120 120),Z308,Z308⟩,⟨Z1307,Z6352,Z1307,Z1307⟩,(R u109 Z2315 109),Z3460⟩,⟨⟨(R Z509 u76 76),Z5502,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),Z6560,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2515 113),Z3733⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z5715,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u103 Z1808 103),(R Z6925 u44 44),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2780,Z4250⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4804,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,Z6018,Z1155,Z1155⟩,Z2174,(R Z3209 u94 94)⟩,⟨⟨Z353,(R (R Z5254 u56 56) u120 120),Z353,Z353⟩,⟨(R Z1356 u94 94),Z6404,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2332 45),Z3531⟩,⟨⟨(R Z561 u76 76),Z5567,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1554 29),(R Z6648 u44 44),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2553 113),Z3816⟩,⟨⟨(R Z930 u84 84),Z5755,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u104 Z1855 104),Z7203,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2893,Z4418⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4885 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R Z6074 u44 44),Z1190,Z1190⟩,(R Z2212 u44 44),(R u64 Z3280 64)⟩,⟨⟨(R u80 Z390 80),Z5305,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1395,Z6454,Z1395,Z1395⟩,(R u109 Z2365 109),Z3613⟩,⟨⟨(R Z692 u16 16),Z5610,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1593 93),(R Z6737 u28 28),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2604 113),Z4010⟩,⟨⟨Z988,Z5801,Z988,Z988⟩,⟨Z1931,(R (R Z7346 u28 28) u44 44),Z1931,Z1931⟩,Z2982,(R (R Z4539 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21028 ok21028)
